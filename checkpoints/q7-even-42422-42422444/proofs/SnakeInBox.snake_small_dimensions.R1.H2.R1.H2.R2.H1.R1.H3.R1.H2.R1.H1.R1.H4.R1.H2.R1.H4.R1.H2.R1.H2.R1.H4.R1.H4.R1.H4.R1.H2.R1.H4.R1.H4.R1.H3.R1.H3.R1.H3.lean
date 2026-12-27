import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s18570 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141301337702438) (lf 90117) (lf 90117)) (node (lf 4094074909) (lf 1126034055449444366) (lf 4094074909) (lf 4094074909)) (lf 138554572898476) (lf 3408255)) (node (node (lf 5570453523) (lf 2818686984) (lf 5570453523) (lf 5570453523)) (node (lf 1053962173398221003) (lf 1125990074983694372) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9372063017957968232630) (lf 9371783744745506291740)) (node (node (lf 1319065) (lf 693631310173945868) (lf 1319065) (lf 1319065)) (node (lf 16443482325) (lf 130849266090026) (lf 16443482325) (lf 16443482325)) (lf 3318163) (lf 9371846809433940754486)) (node (node (lf 3288670225) (lf 9224470992137856385036) (lf 3288670225) (lf 3288670225)) (lf 6375989279) (lf 3522881) (lf 88520081850380))) (node (node (node (lf 9740205152083657228297) (lf 130849266024481) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 8523341871) (lf 1071941381091803162) (lf 8523341871) (lf 8523341871)) (lf 1974385) (lf 6862999522521609830416)) (node (node (lf 1761463) (lf 1098962979258581000) (lf 1761463) (lf 1761463)) (node (lf 44535523139655) (lf 1071946878650204196) (lf 44535523139655) (lf 44535523139655)) (lf 140204713140467) (lf 8043618172535514284062)) (node (node (lf 12081004709) (lf 693631313126834188) (lf 12081004709) (lf 12081004709)) (node (lf 8120901657) (lf 1108000964973576234) (lf 8120901657) (lf 8120901657)) (lf 3244303) (lf 8855419042361449857082)) (node (node (lf 64324987412517) (lf 945846087204503566) (lf 64324987412517) (lf 64324987412517)) (lf 2105567) (lf 3227987) (lf 17247322126))) (node (node (node (lf 81000833945388945089052676) (lf 111061479538758) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564833) (lf 1098962979258777626) (lf 1564833) (lf 1564833)) (lf 8389599349) (lf 6862900447727854010392)) (node (node (lf 102265185861787) (lf 115454224154632) (lf 102265185861787) (lf 102265185861787)) (node (lf 5436448785) (lf 130849266024486) (lf 5436448785) (lf 5436448785)) (lf 9445872513900345000124) (lf 9371765739143089799212)) (node (node (lf 1342104577880981547) (lf 945832893064986636) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121510733439179) (lf 1126015363751493682) (lf 121510733439179) (lf 121510733439179)) (lf 3522847) (lf 9150548944137946316878)) (node (node (lf 3825541145) (lf 111055640805390) (lf 3825541145) (lf 3825541145)) (lf 1958119) (lf 3244399) (lf 738678859909857306))) (node (node (node (lf 9961593105863934074890) (lf 1157559260625666158) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1736908) (lf 9076743924857162055706) (lf 1736908) (lf 1736908)) (lf 1135041812513849524) (lf 9150296715071022415900)) (node (node (lf 1302559) (lf 130849266089992) (lf 1302559) (lf 1302559)) (node (lf 1522266157712302098) (lf 1071967769371164710) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 2105473) (lf 7896134300734210031662)) (node (node (lf 1433647) (lf 1071933684510507020) (lf 1433647) (lf 1433647)) (node (lf 6241869901) (lf 1108019656671526982) (lf 6241869901) (lf 6241869901)) (lf 3195187) (lf 10804871176)) (node (node (lf 67623924949019) (lf 134148203790350) (lf 67623924949019) (lf 67623924949019)) (lf 1925323) (lf 3449251) (lf 1157562553523453978)))) (node (node (node (node (lf 872488965) (lf 141303753916454) (lf 872488965) (lf 872488965)) (node (lf 8389107741) (lf 738675005982015514) (lf 8389107741) (lf 8389107741)) (lf 62129856700463) (lf 3539327)) (node (node (lf 14295670941) (lf 115454223958024) (lf 14295670941) (lf 14295670941)) (node (lf 1679437) (lf 945846087204552740) (lf 1679437) (lf 1679437)) (lf 13872528070710259286072) (lf 8855419025868775440412)) (node (node (lf 24741763391493) (lf 76969169502220) (lf 24741763391493) (lf 24741763391493)) (node (lf 48934106587207) (lf 111055641034794) (lf 48934106587207) (lf 48934106587207)) (lf 3449251) (lf 9371900852629469298742)) (node (node (lf 11879686313) (lf 84665750994958) (lf 11879686313) (lf 11879686313)) (lf 17114587355) (lf 3227975) (lf 1157540562351046668))) (node (node (node (lf 5033271307) (lf 134151224066090) (lf 5033271307) (lf 5033271307)) (node (lf 17114325179) (lf 84665751126042) (lf 17114325179) (lf 17114325179)) (lf 1974511) (lf 8043618164838932889616)) (node (node (lf 10330573028833030774792) (lf 90162772344840) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 61028197523471) (lf 7748542328248197529636) (lf 61028197523471) (lf 61028197523471)) (lf 9372081034555501134010) (lf 9371783745845017919518)) (node (node (lf 161631833489447) (lf 738667307253137420) (lf 161631833489447) (lf 161631833489447)) (node (lf 14564368537) (lf 111055641034802) (lf 14564368537) (lf 14564368537)) (lf 3424537) (lf 9298239979323086733370)) (node (node (lf 12685058213) (lf 1125990074983677966) (lf 12685058213) (lf 12685058213)) (lf 1810593) (lf 3391829) (lf 17247551502))) (node (node (node (lf 112711552966797) (lf 141303216980038) (lf 112711552966797) (lf 112711552966797)) (node (lf 2105533) (lf 945840589646643226) (lf 2105533) (lf 2105533)) (lf 8389566517) (lf 8043618169236979400728)) (node (node (lf 119859250970779) (lf 137447141064712) (lf 119859250970779) (lf 119859250970779)) (node (lf 14027448525) (lf 4698030118) (lf 14027448525) (lf 14027448525)) (lf 115457138711704186097745982) (lf 6863008546213539004462)) (node (node (lf 1417261) (lf 1125976880844161036) (lf 1417261) (lf 1417261)) (node (lf 122610245001371) (lf 1126034055449444402) (lf 122610245001371) (lf 122610245001371)) (lf 3227943) (lf 9372081009808703979598)) (node (node (lf 16711622839) (lf 135247849406478) (lf 16711622839) (lf 16711622839)) (lf 15503794345) (lf 3375473) (lf 88521021210650))) (node (node (node (lf 44531361898509) (lf 1126034058066739316) (lf 44531361898509) (lf 44531361898509)) (node (lf 179226167279687) (lf 9224443978236673507354) (lf 179226167279687) (lf 179226167279687)) (lf 69827109511223) (lf 8043537106642709839900)) (node (node (lf 10551960982613844549646) (lf 134148203790344) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 133055538430163) (lf 1071972167417741350) (lf 133055538430163) (lf 133055538430163)) (lf 1056881) (lf 9371873826633658515502)) (node (node (lf 61026049810447) (lf 1071933684510670860) (lf 61026049810447) (lf 61026049810447)) (node (lf 8389369941) (lf 9076743951245441122378) (lf 8389369941) (lf 8389369941)) (lf 3326259) (lf 115459526115336)) (node (node (lf 138001394393243) (lf 1071967769371164686) (lf 138001394393243) (lf 138001394393243)) (lf 16175161549) (lf 3219847) (lf 90168611094564)))) (node (node (node (node (lf 40134925950981) (lf 17247387690) (lf 40134925950981) (lf 40134925950981)) (node (lf 12685058205) (lf 9002749782979330211866) (lf 12685058205) (lf 12685058205)) (lf 140203907735787) (lf 6862891436130552741904)) (node (node (lf 14228553884) (lf 137447140868104) (lf 14228553884) (lf 14228553884)) (node (lf 14832738507) (lf 90164651507748) (lf 14832738507) (lf 14832738507)) (lf 2056315) (lf 9372026939125384740892)) (node (node (lf 2751766533) (lf 1071933684510212108) (lf 2751766533) (lf 2751766533)) (node (lf 14967038163) (lf 135247849635882) (lf 14967038163) (lf 14967038163)) (lf 3178761) (lf 9372062982216054931510)) (node (node (lf 32439284441139) (lf 1071941381091704846) (lf 32439284441139) (lf 32439284441139)) (lf 14966972575) (lf 3424585) (lf 1125988426924900364))) (node (node (node (lf 2885902347) (lf 137449758998570) (lf 2885902347) (lf 2885902347)) (node (lf 9371806279240076607646) (lf 1071941381091835930) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16577896691) (lf 8043681215233716191248)) (node (node (lf 50029859676187) (lf 945846087204503560) (lf 50029859676187) (lf 50029859676187)) (node (lf 122059751022794) (lf 8781596025174830497828) (lf 122059751022794) (lf 122059751022794)) (lf 2072701) (lf 9150566932148176764958)) (node (node (lf 31338833174565) (lf 7453223273088327909388) (lf 31338833174565) (lf 31338833174565)) (node (lf 67626206978075) (lf 137447141326898) (lf 67626206978075) (lf 67626206978075)) (lf 3375389) (lf 9372080998813587701818)) (node (node (lf 31339772796967) (lf 111055640772622) (lf 31339772796967) (lf 31339772796967)) (lf 2105553) (lf 3318163) (lf 115459526115342))) (node (node (node (lf 112161730035853) (lf 1157540566511796298) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450145) (lf 1125984577425817626) (lf 1450145) (lf 1450145)) (lf 139104664576181) (lf 9372026936926361485336)) (node (node (lf 51131384569883) (lf 115454224187400) (lf 51131384569883) (lf 51131384569883)) (node (lf 14027432081) (lf 134148203626534) (lf 14027432081) (lf 14027432081)) (lf 140204578824415) (lf 9371765740242601426990)) (node (node (lf 11068316686594672508940) (lf 945832893065019404) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 138003407855771) (lf 1126010965704917062) (lf 138003407855771) (lf 138003407855771)) (lf 3457321) (lf 9372026973210245202010)) (node (node (lf 1531963) (lf 115454224252942) (lf 1531963) (lf 1531963)) (lf 16711753897) (lf 3482023) (lf 909815645750247450))) (node (node (node (lf 82209907429036952849072140) (lf 693631310173929480) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1712329) (lf 90162772361252) (lf 1712329) (lf 1712329)) (lf 1684415537855774774) (lf 7600842270470639566876)) (node (node (lf 999903581619609754) (lf 1098989367538040840) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1531287651155116117) (lf 1099009158747635750) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 2105585) (lf 9372062977818008420398)) (node (node (lf 130854635831471) (lf 7748542315054057996300) (lf 130854635831471) (lf 130854635831471)) (node (lf 14832853205) (lf 9076897073632771997770) (lf 14832853205) (lf 14832853205)) (lf 3391803) (lf 141303753916424)) (node (node (lf 1126004373065261210) (lf 1071972167417741326) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980517069) (lf 3375485) (lf 2818883617)))) (node (node (node (node (lf 9740061028098951421956) (lf 111061479538730) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4228341791) (lf 84665751093274) (lf 4228341791) (lf 4228341791)) (lf 8855513644349823500462) (lf 6862900443329807499280)) (node (node (lf 14429708441) (lf 84665750994952) (lf 14429708441) (lf 14429708441)) (node (lf 1712333) (lf 1107975676205875236) (lf 1712333) (lf 1712333)) (lf 69827243499579) (lf 6862972508620426952734)) (node (node (lf 10773132750418941878276) (lf 6051225687487578062860) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8120901717) (lf 1098989367538040874) (lf 8120901717) (lf 8120901717)) (lf 3244301) (lf 9298077849736501100602)) (node (node (lf 1378133375436873746) (lf 90162772344846) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 106390194915959185433296928) (lf 3293515) (lf 10804838414))) (node (node (node (lf 24740957921293) (lf 141303619682354) (lf 24740957921293) (lf 24740957921293)) (node (lf 96718788214909369626001440) (lf 84667093368858) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16577880275) (lf 9372080975723843518480)) (node (node (lf 50031738740763) (lf 2818883592) (lf 50031738740763) (lf 50031738740763)) (node (lf 130856783569098) (lf 3355787302) (lf 130856783569098) (lf 130856783569098)) (lf 14020102025499227422780) (lf 9372080983420424912926)) (node (node (lf 12416524453) (lf 76968632827916) (lf 12416524453) (lf 12416524453)) (node (lf 50033349713947) (lf 1107996566926999602) (lf 50033349713947) (lf 50033349713947)) (lf 3408159) (lf 9372026965513663807564)) (node (node (lf 8120639543) (lf 135247849373710) (lf 8120639543) (lf 8120639543)) (lf 1990887) (lf 3473761) (lf 141303216979982))) (node (node (node (lf 43433863553039) (lf 1157560357721391178) (lf 43433863553039) (lf 43433863553039)) (node (lf 14295867593) (lf 9076707896060143026202) (lf 14295867593) (lf 14295867593)) (lf 139104664330421) (lf 6862900449926877265948)) (node (node (lf 10478164998020239958028) (lf 137447141097480) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8855378520966094717072) (lf 130849266253862) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9445881521099734106334) (lf 9150422825756193669166)) (node (node (lf 103915460010125) (lf 1125976880844193804) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956933029675162) (lf 1126015363751493702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309867) (lf 88521021857818)) (node (node (lf 34638576115755) (lf 137447141163022) (lf 34638576115755) (lf 34638576115755)) (lf 136354878521512) (lf 3277175) (lf 1157555956453589018))) (node (node (node (lf 114361021759633) (lf 909804095508938760) (lf 114361021759633) (lf 114361021759633)) (node (lf 1486230763086635018) (lf 945846087204519972) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 140204310421719) (lf 8043618171436002656284)) (node (node (lf 270361) (lf 1098993765584617480) (lf 270361) (lf 270361)) (node (lf 1745107) (lf 1126034055449444390) (lf 1745107) (lf 1745107)) (lf 3227907) (lf 9371864822732938641460)) (node (node (lf 15973466287) (lf 8781596011980690964492) (lf 15973466287) (lf 15973466287)) (node (lf 16980353229) (lf 9076897078030818508882) (lf 16980353229) (lf 16980353229)) (lf 3408193) (lf 88520081588236)) (node (node (lf 4094124085) (lf 1099009158747635726) (lf 4094124085) (lf 4094124085)) (lf 138554573144268) (lf 3473789) (lf 17247551526))))) (node (node (node (node (node (lf 155653) (lf 130852689133606) (lf 155653) (lf 155653)) (node (lf 8389107765) (lf 738675003834531866) (lf 8389107765) (lf 8389107765)) (lf 1957999) (lf 3441023)) (node (node (lf 12147990681) (lf 3355557896) (lf 12147990681) (lf 12147990681)) (node (lf 128656686547147) (lf 90163309264932) (lf 128656686547147) (lf 128656686547147)) (lf 9372063017957162926262) (lf 8043699236229295472668)) (node (node (lf 1319057) (lf 738667307118739468) (lf 1319057) (lf 1319057)) (node (lf 1810645) (lf 134148203626538) (lf 1810645) (lf 1810645)) (lf 3326211) (lf 9371864823832450269238)) (node (node (lf 7583703057) (lf 738675003700232206) (lf 7583703057) (lf 7583703057)) (lf 8523603999) (lf 3547567) (lf 909815644810723340))) (node (node (node (lf 1006739467) (lf 130852689133610) (lf 1006739467) (lf 1006739467)) (node (lf 8523341855) (lf 1098962979258679322) (lf 8523341855) (lf 8523341855)) (lf 1657395039200723024) (lf 9371765723749927010320)) (node (node (lf 117659959279768) (lf 1107970178647539720) (lf 117659959279768) (lf 117659959279768)) (node (lf 61028197556295) (lf 1098968476817080356) (lf 61028197556295) (lf 61028197556295)) (lf 139105067229403) (lf 8855274911780210950174)) (node (node (lf 30239724216359) (lf 7748326142271943819276) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564384969) (lf 1099009158747635754) (lf 14564384969) (lf 14564384969)) (lf 3293455) (lf 9150566947541339553850)) (node (node (lf 11363716799950966136882) (lf 1071946878649925646) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1826977) (lf 3277139) (lf 10804936718))) (node (node (node (lf 81000834017446539126980612) (lf 141300800766022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2105535) (lf 1107970178647736346) (lf 2105535) (lf 2105535)) (lf 68727597867093) (lf 8043492068447412797464)) (node (node (lf 119857371906203) (lf 130849265991688) (lf 119857371906203) (lf 119857371906203)) (node (lf 7583965257) (lf 134148203560998) (lf 7583965257) (lf 7583965257)) (lf 2089087) (lf 8043618180232095678508)) (node (node (lf 1342097980676988938) (lf 1071933684510408716) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 122610245066955) (lf 1099009158747635762) (lf 122610245066955) (lf 122610245066955)) (lf 3309861) (lf 9371909873022863589454)) (node (node (lf 8120639529) (lf 115454224187406) (lf 8120639529) (lf 8120639529)) (lf 2023655) (lf 3285391) (lf 88521021112346))) (node (node (node (lf 9961593105864873598986) (lf 1157560360137310318) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 47834058006599) (lf 9224317877447106904090) (lf 47834058006599) (lf 47834058006599)) (lf 1135043461982617780) (lf 9297870667660967264284)) (node (node (lf 10551960966121102983182) (lf 111055641034760) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1522266157846519826) (lf 1098989367538040870) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1056895) (lf 8043708253324154880046)) (node (node (lf 61026184060967) (lf 1098955282677383180) (lf 61026184060967) (lf 61026184060967)) (node (lf 8389369947) (lf 1126035154961088582) (lf 8389369947) (lf 8389369947)) (lf 3227955) (lf 10804936712)) (node (node (lf 67623924883483) (lf 135247849635854) (lf 67623924883483) (lf 67623924883483)) (lf 16846282987) (lf 3473785) (lf 90162772344865)))) (node (node (node (node (lf 2483101701) (lf 141304022384678) (lf 2483101701) (lf 2483101701)) (node (lf 12685107381) (lf 7453223280784909303834) (lf 12685107381) (lf 12685107381)) (lf 1648379043718479918) (lf 5756068777307456864272)) (node (node (lf 12080873624) (lf 130849265795080) (lf 12080873624) (lf 12080873624)) (node (lf 12249052440094493458444) (lf 1071946878649974820) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13872528070710125068344) (lf 9150566931048665137180)) (node (node (lf 3020234789) (lf 76970511679500) (lf 3020234789) (lf 3020234789)) (node (lf 52232641470535) (lf 115454224416810) (lf 52232641470535) (lf 52232641470535)) (lf 3482023) (lf 9371927874227233570870)) (node (node (lf 11879686289) (lf 84667093172238) (lf 11879686289) (lf 11879686289)) (lf 14967038159) (lf 3260743) (lf 1071945231396356108))) (node (node (node (lf 1812062219) (lf 134149076582442) (lf 1812062219) (lf 1812062219)) (node (lf 12819226783) (lf 84667093303322) (lf 12819226783) (lf 12819226783)) (lf 16175194289) (lf 8855274904083629555728)) (node (node (lf 10330573028833030774792) (lf 90163309215752) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 131405666967755) (lf 8781559996377811468324) (lf 131405666967755) (lf 131405666967755)) (lf 9372081034554964132026) (lf 8043699237328807100446)) (node (node (lf 161631833538599) (lf 738667307521572876) (lf 161631833538599) (lf 161631833538599)) (node (lf 16711885001) (lf 115454224416818) (lf 16711885001) (lf 16711885001)) (lf 3490073) (lf 9372026955618059157562)) (node (node (lf 16443154597) (lf 2818883598) (lf 16443154597) (lf 16443154597)) (lf 1777873) (lf 3424597) (lf 111061479538702))) (node (node (node (lf 94568470151309) (lf 141303753916486) (lf 94568470151309) (lf 94568470151309)) (node (lf 1515697) (lf 1071941381092065306) (lf 1515697) (lf 1515697)) (lf 68727329169461) (lf 9297996766251510611992)) (node (node (lf 1286173) (lf 3355787272) (lf 1286173) (lf 1286173)) (node (lf 14027448521) (lf 111055640870950) (lf 14027448521) (lf 14027448521)) (lf 115457138711701987074490430) (lf 7600878309163263246382)) (node (node (lf 26941055131661) (lf 76969169731596) (lf 26941055131661) (lf 26941055131661)) (node (lf 138003676356763) (lf 945866977925742662) (lf 138003676356763) (lf 138003676356763)) (lf 3260711) (lf 9372026969911710318676)) (node (node (lf 12416622761) (lf 137447141097486) (lf 12416622761) (lf 12416622761)) (lf 16712081609) (lf 3408241) (lf 141297579343898))) (node (node (node (lf 26939175854089) (lf 1157562559563251828) (lf 26939175854089) (lf 26939175854089)) (node (lf 179226167328839) (lf 9076897047244492931098) (lf 179226167328839) (lf 179226167328839)) (lf 66528440148023) (lf 6862963500321660567580)) (node (node (lf 12819095707) (lf 135247849635848) (lf 12819095707) (lf 12819095707)) (node (lf 133055538446547) (lf 1098993765584617510) (lf 133055538446547) (lf 133055538446547)) (lf 2105599) (lf 9150548926545760272430)) (node (node (lf 34637770711055) (lf 1098955282677547020) (lf 34637770711055) (lf 34637770711055)) (node (lf 8389369933) (lf 9224317903835385970762) (lf 8389369933) (lf 8389369933)) (lf 3391797) (lf 130852689133576)) (node (node (lf 138001528610971) (lf 1098989367538040846) (lf 138001528610971) (lf 138001528610971)) (lf 16175161517) (lf 3244411) (lf 1157559255659610148)))) (node (node (node (node (lf 22541666230281) (lf 4697964577) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091061) (lf 9076536759274302636058) (lf 16980091061) (lf 16980091061)) (lf 131407143362735) (lf 7379400270195359711248)) (node (node (lf 116560313417880) (lf 738675003700232200) (lf 116560313417880) (lf 116560313417880)) (node (lf 1679563) (lf 909817289648783396) (lf 1679563) (lf 1679563)) (lf 69827377979483) (lf 8043537107742221467678)) (node (node (lf 3557138469) (lf 1098955282677088268) (lf 3557138469) (lf 3557138469)) (node (lf 1108007568621101266) (lf 137447141326890) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3211529) (lf 9372080996614564446262)) (node (node (lf 32439284424723) (lf 1098962979258581006) (lf 32439284424723) (lf 32439284424723)) (lf 17114587295) (lf 3195211) (lf 1157562552583929868))) (node (node (node (lf 5033385995) (lf 141304022384682) (lf 5033385995) (lf 5033385995)) (node (lf 516153) (lf 1098962979258712090) (lf 516153) (lf 516153)) (lf 16846332147) (lf 9371864802941729341456)) (node (node (lf 50031738724379) (lf 1071946878649925640) (lf 50031738724379) (lf 50031738724379)) (node (lf 130855844045002) (lf 9076743930354720194596) (lf 130855844045002) (lf 130855844045002)) (lf 68727732084797) (lf 9298140884738121613342)) (node (node (lf 22542605918217) (lf 7748371178268217606156) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232909840411) (lf 945866977925742642) (lf 52232909840411) (lf 52232909840411)) (lf 3391773) (lf 9371873843126332932172)) (node (node (lf 34638307680295) (lf 115454224154638) (lf 34638307680295) (lf 34638307680295)) (lf 1712289) (lf 3375457) (lf 115457378631694))) (node (node (node (lf 918828892453732493) (lf 1071967772794011722) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2105521) (lf 7748542322750639390746) (lf 2105521) (lf 2105521)) (lf 139104933028053) (lf 9372080980121890029592)) (node (node (lf 10478164982626875817996) (lf 130849266024456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16174948553) (lf 135247849472038) (lf 16174948553) (lf 16174948553)) (lf 140204578693311) (lf 7600896323561772761134)) (node (node (lf 11068316686594672459788) (lf 1071933684510441484) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 138003407790235) (lf 1071972167417741382) (lf 138003407790235) (lf 138003407790235)) (lf 3195179) (lf 9372063014101892137072)) (node (node (lf 33539064487979) (lf 130849266089998) (lf 33539064487979) (lf 33539064487979)) (lf 136355549855944) (lf 3506545) (lf 945844442769276954))) (node (node (node (lf 82209907429036952849055752) (lf 76968632614920) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1777865) (lf 90163309232164) (lf 1777865) (lf 1777865)) (lf 140204444672243) (lf 8043591149838238384156)) (node (node (lf 1318945) (lf 1107996566926999560) (lf 1318945) (lf 1318945)) (node (lf 14564368595) (lf 1108016358136594470) (lf 14564368595) (lf 14564368595)) (lf 3162371) (lf 9372080992216517935150)) (node (node (lf 15973351599) (lf 9002920912068589207564) (lf 15973351599) (lf 15973351599)) (node (lf 14832853197) (lf 9003083080138081812562) (lf 14832853197) (lf 14832853197)) (lf 3473723) (lf 137449758998536)) (node (node (lf 1126004373065261210) (lf 1098993765584617486) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980517037) (lf 3391869) (lf 10804871206)))) (node (node (node (node (lf 9740205143287027277828) (lf 141300800765994) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8523341883) (lf 84667093270554) (lf 8523341883) (lf 8523341883)) (lf 9372026984762365821102) (lf 8043492064049366286352)) (node (node (lf 1499289) (lf 84667093172232) (lf 1499289) (lf 1499289)) (node (lf 1810637) (lf 1125990074983792676) (lf 1810637) (lf 1810637)) (lf 1702429936701104218) (lf 8043591150937750011934)) (node (node (lf 99517413531813) (lf 693631310979350540) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973385241) (lf 1107996566926999594) (lf 5973385241) (lf 5973385241)) (lf 3293453) (lf 9371864826031473524794)) (node (node (lf 1482805) (lf 90163309215758) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3342667) (lf 17247289358))) (node (node (node (lf 42333143965709) (lf 141303753916466) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564861) (lf 909811792090644506) (lf 1564861) (lf 1564861)) (lf 16846315731) (lf 5829873772398985314328)) (node (node (lf 50031738707987) (lf 3355754504) (lf 50031738707987) (lf 50031738707987)) (node (lf 5436465169) (lf 4697964582) (lf 5436465169) (lf 5436465169)) (lf 14020102025498824769596) (lf 9371765736944066543656)) (node (node (lf 101166882300068) (lf 76969169698828) (lf 101166882300068) (lf 101166882300068)) (node (lf 67626072694811) (lf 1126010965704917042) (lf 67626072694811) (lf 67626072694811)) (lf 3440927) (lf 9372062994310682837068)) (node (node (lf 3825639465) (lf 137447141064718) (lf 3825639465) (lf 3825639465)) (lf 1990891) (lf 3490145) (lf 141303619682318))) (node (node (node (lf 43432789794827) (lf 1126010968322555978) (lf 43432789794827) (lf 43432789794827)) (node (lf 14228750536) (lf 9224281848650087874586) (lf 14228750536) (lf 14228750536)) (lf 1135043461982863572) (lf 7526983236581629083676)) (node (node (lf 10537361549) (lf 4698030088) (lf 10537361549) (lf 10537361549)) (node (lf 1728595) (lf 134148203790374) (lf 1728595) (lf 1728595)) (lf 9445881521099733975230) (lf 9297996778346138517550)) (node (node (lf 12684992677) (lf 76970511974412) (lf 12684992677) (lf 12684992677)) (node (lf 9224371956933029609626) (lf 1099009158747635782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326251) (lf 88520081375240)) (node (node (lf 67624193450027) (lf 111055641034766) (lf 67624193450027) (lf 67624193450027)) (lf 136355549610152) (lf 3309943) (lf 1098966830100152346))) (node (node (node (lf 936845490254913676) (lf 1107962482066030600) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1486237360156401674) (lf 1071946878649942052) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 140204310421687) (lf 8855274910680699322396)) (node (node (lf 270353) (lf 1108000964973576200) (lf 270353) (lf 270353)) (node (lf 16443416787) (lf 4698030122) (lf 16443416787) (lf 16443416787)) (lf 3252619) (lf 9372026952319524274228)) (node (node (lf 3288719377) (lf 9002956940865608237068) (lf 3288719377) (lf 3288719377)) (lf 8523604059) (lf 3440961) (lf 76968632786956)) (node (node (lf 4094124077) (lf 1108016358136594446) (lf 4094124077) (lf 4094124077)) (lf 138554573144236) (lf 3506557) (lf 111061479538726))))) (node (node (node (node (node (lf 155659) (lf 141303216980006) (lf 155659) (lf 155659)) (node (lf 4094009373) (lf 738675004102967322) (lf 4094009373) (lf 4094009373)) (lf 69826572574799) (lf 3473791)) (node (node (lf 14295474329) (lf 4697735176) (lf 14295474329) (lf 14295474329)) (node (lf 128657491853515) (lf 90164651442212) (lf 128657491853515) (lf 128657491853515)) (lf 9372058511608756486326) (lf 9371864809538799108124)) (node (node (lf 1351717) (lf 76968364195852) (lf 1351717) (lf 1351717)) (node (lf 2007253) (lf 135247849472042) (lf 2007253) (lf 2007253)) (lf 3350935) (lf 7896134305132256542774)) (node (node (lf 11879702701) (lf 84664945688590) (lf 11879702701) (lf 11879702701)) (lf 14967070935) (lf 3162439) (lf 1157536164304470028))) (node (node (node (lf 1812045835) (lf 141303216980010) (lf 1812045835) (lf 1812045835)) (node (lf 12819325111) (lf 1107970178647638042) (lf 12819325111) (lf 12819325111)) (lf 13577380161132323012656) (lf 7527109330774125920272)) (node (node (lf 1253401) (lf 1125984577425457160) (lf 1253401) (lf 1253401)) (node (lf 43435743043599) (lf 1107975676206039076) (lf 43435743043599) (lf 43435743043599)) (lf 138005018534075) (lf 9150422816960100646942)) (node (node (lf 1324087980348211239) (lf 9002704739286475030540) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564368585) (lf 1108016358136594474) (lf 14564368585) (lf 14564368585)) (lf 3490065) (lf 9298140900131284402234)) (node (node (lf 11363716799950966136868) (lf 1098968476816801806) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1810649) (lf 3293523) (lf 17247387662))) (node (node (node (lf 95118293082253) (lf 115459526115398) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548465) (lf 1125984577425653786) (lf 1548465) (lf 1548465)) (lf 68727597867061) (lf 7600842268271616311320)) (node (node (lf 981886983952629915) (lf 134148203528200) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5436416017) (lf 135247849406502) (lf 5436416017) (lf 5436416017)) (lf 69827243729007) (lf 9298140892434703007788)) (node (node (lf 1342104577746755594) (lf 1098955282677284876) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 122610245066907) (lf 1108016358136594482) (lf 122610245066907) (lf 122610245066907)) (lf 3162407) (lf 9372026966613175435342)) (node (node (lf 8120639513) (lf 130849266024462) (lf 8120639513) (lf 8120639513)) (lf 16577847527) (lf 3309935) (lf 88521021145114))) (node (node (node (lf 9346855575561) (lf 1157562559160598638) (lf 9346855575561) (lf 9346855575561)) (node (lf 1468220762757857351) (lf 9003083049351756234778) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 2023543) (lf 9371657643955939688476)) (node (node (lf 10551960982613844549658) (lf 115454224416776) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 119861130461395) (lf 1107996566926999590) (lf 119861130461395) (lf 119861130461395)) (lf 1056893) (lf 9150512897748741242926)) (node (node (lf 25841409253391) (lf 909804095509413900) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241869853) (lf 8781596046065551425610) (lf 6241869853) (lf 6241869853)) (lf 3277107) (lf 10805100552)) (node (node (lf 94905178124558541550665754) (lf 137447141326862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943819) (lf 3506553) (lf 90170758414372)))) (node (node (node (node (lf 2483134469) (lf 3355787297) (lf 2483134469) (lf 2483134469)) (node (lf 12685107373) (lf 7748371185964799000602) (lf 12685107373) (lf 12685107373)) (lf 13503584177088541343790) (lf 6862873421732043227152)) (node (node (lf 14228357272) (lf 134148203331592) (lf 14228357272) (lf 14228357272)) (node (lf 12249052440094493458444) (lf 1107975676205809700) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16712130805) (lf 9298140883638609985564)) (node (node (lf 29139809902597) (lf 909804095508955148) (lf 29139809902597) (lf 29139809902597)) (node (lf 65426781003847) (lf 130849266253866) (lf 65426781003847) (lf 65426781003847)) (lf 3514795) (lf 9150666024534118629430)) (node (node (lf 11879653521) (lf 909811792090447886) (lf 11879653521) (lf 11879653521)) (lf 17114587351) (lf 3293511) (lf 1098966829160628236))) (node (node (node (lf 2885804043) (lf 141303619682346) (lf 2885804043) (lf 2885804043)) (node (lf 17114325167) (lf 909811792090578970) (lf 17114325167) (lf 17114325167)) (lf 1974481) (lf 9297996761853464100880)) (node (node (lf 1269787) (lf 90164651393032) (lf 1269787) (lf 1269787)) (node (lf 131406606491851) (lf 9076707901557701165092) (lf 131406606491851) (lf 131406606491851)) (lf 9298289549712696230074) (lf 8043744273325080887326)) (node (node (lf 1384489) (lf 738667308058443788) (lf 1384489) (lf 1384489)) (node (lf 1794139) (lf 130849266253874) (lf 1794139) (lf 1794139)) (lf 3277083) (lf 9298276008120105762874)) (node (node (lf 1098981675520925860) (lf 3355754510) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2105561) (lf 3424599) (lf 141300800765966))) (node (node (node (lf 112160656195725) (lf 141304022384710) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515681) (lf 1098962979258941466) (lf 1515681) (lf 1515681)) (lf 7852433461) (lf 9371783742546483036184)) (node (node (lf 33537051025421) (lf 4697964552) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027448465) (lf 115454224252966) (lf 14027448465) (lf 14027448465)) (lf 140204578889967) (lf 7896026214343152943150)) (node (node (lf 33538124898341) (lf 76970511908876) (lf 33538124898341) (lf 33538124898341)) (node (lf 138003407855819) (lf 1098989367538040902) (lf 138003407855819) (lf 138003407855819)) (lf 3309863) (lf 8855419057754612645974)) (node (node (lf 16711622837) (lf 4698030094) (lf 16711622837) (lf 16711622837)) (lf 16712081577) (lf 3441009) (lf 88521021374490))) (node (node (node (lf 44531361898505) (lf 1157562559697469558) (lf 44531361898505) (lf 44531361898505)) (node (lf 1646665) (lf 9224470999834437779482) (lf 1646665) (lf 1646665)) (lf 69826975031351) (lf 8043555121041219354652)) (node (node (lf 122608365592731) (lf 137447141326856) (lf 122608365592731) (lf 122608365592731)) (node (lf 1744981) (lf 1108000964973576230) (lf 1744981) (lf 1744981)) (lf 2105597) (lf 9371909855430677545006)) (node (node (lf 61026049777679) (lf 1107962482066505740) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241755165) (lf 9003083075740035301450) (lf 6241755165) (lf 6241755165)) (lf 3424565) (lf 141303619682312)) (node (node (lf 104466222637210) (lf 1107996566926999566) (lf 104466222637210) (lf 104466222637210)) (lf 16980467917) (lf 3277179) (lf 1125990077601628196)))) (node (node (node (node (lf 40133852274697) (lf 17247551530) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091053) (lf 9224110711864247484442) (lf 16980091053) (lf 16980091053)) (lf 9372026984762366017742) (lf 7600761199080276983824)) (node (node (lf 1302681) (lf 84664945688584) (lf 1302681) (lf 1302681)) (node (lf 13758980237) (lf 945846087204618276) (lf 13758980237) (lf 13758980237)) (lf 69827377979451) (lf 6862963501421172195358)) (node (node (lf 3020201989) (lf 1107962482066046988) (lf 3020201989) (lf 3020201989)) (node (lf 5973401673) (lf 945866977925742634) (lf 5973401673) (lf 5973401673)) (lf 3227913) (lf 8043681238323460374586)) (node (node (lf 1378131176279400466) (lf 1107970178647539726) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 9371950412022486253726) (lf 3244363) (lf 88521021014030))) (node (node (node (lf 5033517067) (lf 115459526115378) (lf 5033517067) (lf 5033517067)) (node (lf 516145) (lf 1107970178647670810) (lf 516145) (lf 516145)) (lf 16443662547) (lf 7896134284241535614992)) (node (node (lf 32437673615379) (lf 1107975676205760520) (lf 32437673615379) (lf 32437673615379)) (node (lf 1071978771065200842) (lf 9224317882944665042980) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 14020102025499227619420) (lf 9371927861033094037534)) (node (node (lf 10920724719606218129416) (lf 9076536751577721241612) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 67626341195803) (lf 1071967769371164722) (lf 67626341195803) (lf 67626341195803)) (lf 3490077) (lf 9371900864724097204300)) (node (node (lf 65424633258023) (lf 130849265991694) (lf 65424633258023) (lf 65424633258023)) (lf 9445732885817342951584) (lf 3408225) (lf 141301337702414))) (node (node (node (lf 25840603766799) (lf 1157555959674814538) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105505) (lf 8781559990880253329434) (lf 2105505) (lf 2105505)) (lf 139104933028021) (lf 6198817663272125448220)) (node (node (lf 10478164998020239958042) (lf 134148203560968) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14027399313) (lf 111055641034790) (lf 14027399313) (lf 14027399313)) (lf 140204310388959) (lf 8043618181331607306286)) (node (node (lf 97318390243469) (lf 1098955282677317644) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224371956933029675210) (lf 1098993765584617542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244331) (lf 9372081028500401651824)) (node (node (lf 67624059232299) (lf 134148203626510) (lf 67624059232299) (lf 67624059232299)) (lf 136355549855912) (lf 3539313) (lf 1157540563290570778))) (node (node (node (lf 114359947894924) (lf 76969169485832) (lf 114359947894924) (lf 114359947894924)) (node (lf 1663051) (lf 90164651409444) (lf 1663051) (lf 1663051)) (lf 140204444672231) (lf 9371765730346996776988)) (node (node (lf 270367) (lf 1126010965704917000) (lf 270367) (lf 270367)) (node (lf 14832804051) (lf 1126030756914511910) (lf 14832804051) (lf 14832804051)) (lf 3195139) (lf 9371765743541136310324)) (node (node (lf 130854635831471) (lf 9076707888363561631756) (lf 130854635831471) (lf 130854635831471)) (node (lf 14832804045) (lf 9076870056433054236754) (lf 14832804045) (lf 14832804045)) (lf 3350935) (lf 88520081391628)) (node (node (lf 137451571470490) (lf 1108000964973576206) (lf 137451571470490) (lf 137451571470490)) (lf 16174915757) (lf 3416479) (lf 17247322150)))) (node (node (node (node (lf 9740205152083120300036) (lf 115454224187425) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228309023) (lf 909811792090546202) (lf 4228309023) (lf 4228309023)) (lf 9372026984762097385646) (lf 6862963493724590800912)) (node (node (lf 1761433) (lf 909811792090447880) (lf 1761433) (lf 1761433)) (node (lf 1679501) (lf 909817289648947236) (lf 1679501) (lf 1679501)) (lf 1702428837122097210) (lf 7527109338470707314718)) (node (node (lf 11544101029) (lf 693631311247785996) (lf 11544101029) (lf 11544101029)) (node (lf 8120901705) (lf 1071972167417741354) (lf 8120901705) (lf 8120901705)) (lf 3162383) (lf 8043708259921224646714)) (node (node (lf 64325255864371) (lf 90164651393038) (lf 64325255864371) (lf 64325255864371)) (lf 1827033) (lf 3391821) (lf 2818842638))) (node (node (node (lf 42334217707533) (lf 137449758998578) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564857) (lf 945840589646479386) (lf 1564857) (lf 1564857)) (lf 1126035163149394130) (lf 6862891440528599253016)) (node (node (lf 85232590957988797898440714) (lf 4697931784) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5436448841) (lf 111055640805414) (lf 5436448841) (lf 5436448841)) (lf 16980599029) (lf 8043618178033072422952)) (node (node (lf 32438747504683) (lf 76970511876108) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626072629275) (lf 1071972167417741362) (lf 67626072629275) (lf 67626072629275)) (lf 3473695) (lf 9372081008709192351820)) (node (node (lf 3825639449) (lf 3355787278) (lf 3825639449) (lf 3825639449)) (lf 16242262246) (lf 3514795) (lf 141303753916430))) (node (node (node (lf 9961448981879765196810) (lf 1157560358258262098) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1671368) (lf 8781596019677272358938) (lf 1671368) (lf 1671368)) (lf 1135043461982863540) (lf 8043492070646436053020)) (node (node (lf 12684861595) (lf 111055640870920) (lf 12684861595) (lf 12684861595)) (node (lf 50033618231379) (lf 137447141326886) (lf 50033618231379) (lf 50033618231379)) (lf 9445881521099197104318) (lf 9371783754641110941742)) (node (node (lf 11611185293) (lf 909804095509250060) (lf 11611185293) (lf 11611185293)) (node (lf 9224362949183415074970) (lf 1108016358136594502) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391789) (lf 141296639508488)) (node (node (lf 32439015923739) (lf 115454224416782) (lf 32439015923739) (lf 32439015923739)) (lf 1958123) (lf 3408249) (lf 1107974029354909722))) (node (node (node (lf 3422773267) (lf 90162369511432) (lf 3422773267) (lf 3422773267)) (node (lf 1486237360290619402) (lf 1098968476816818212) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 9372063017957968363734) (lf 9150422815860589019164)) (node (node (lf 1319071) (lf 1108016358136594440) (lf 1319071) (lf 1319071)) (node (lf 16443449557) (lf 111055640870954) (lf 16443449557) (lf 16443449557)) (lf 3260675) (lf 8043618185729653817398)) (node (node (lf 3288702993) (lf 9224317869750525509644) (lf 3288702993) (lf 3288702993)) (lf 6376087583) (lf 3473729) (lf 88520081621004)) (node (node (lf 4094124061) (lf 1126030756914511886) (lf 4094124061) (lf 4094124061)) (lf 131957100478636) (lf 3359103) (lf 141300800765990))))) (node (node (node (node (node (lf 141838208024580) (lf 141303619682342) (lf 141838208024580) (lf 141838208024580)) (node (lf 8389107757) (lf 738675004639838234) (lf 8389107757) (lf 8389107757)) (lf 69826572574767) (lf 3506559)) (node (node (lf 14295670937) (lf 111055640576008) (lf 14295670937) (lf 14295670937)) (node (lf 128657491869899) (lf 909817289648717860) (lf 128657491869899) (lf 128657491869899)) (lf 113643749955258445950812216) (lf 8043735265026314502172)) (node (node (lf 29140078370853) (lf 76968632631308) (lf 29140078370853) (lf 29140078370853)) (node (lf 1761367) (lf 137447141163050) (lf 1761367) (lf 1761367)) (lf 3416479) (lf 9150512902146787754038)) (node (node (lf 11879702697) (lf 84665214124046) (lf 11879702697) (lf 11879702697)) (lf 14967070927) (lf 3211591) (lf 945844441829752844))) (node (node (node (lf 2885787659) (lf 134148203560993) (lf 2885787659) (lf 2885787659)) (node (lf 12819325103) (lf 1125984577425555482) (lf 12819325103) (lf 12819325103)) (lf 1657395039200477232) (lf 7822257235954015617040)) (node (node (lf 1261056277933719577) (lf 90162503909384) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 61028197556239) (lf 1125990074983956516) (lf 61028197556239) (lf 61028197556239)) (lf 9372081034555501134042) (lf 9297996769550045495326)) (node (node (lf 161631296618535) (lf 9076491715581447454732) (lf 161631296618535) (lf 161631296618535)) (node (lf 16711885013) (lf 1126034055449444394) (lf 16711885013) (lf 16711885013)) (lf 3408153) (lf 9371927876426256826426)) (node (node (lf 12416622757) (lf 1107975676205760526) (lf 12416622757) (lf 12416622757)) (lf 2105565) (lf 3342675) (lf 10805100558))) (node (node (node (lf 112711552868493) (lf 130852689133638) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548449) (lf 909811792090808346) (lf 1548449) (lf 1548449)) (lf 8389566549) (lf 9371765728147973521432)) (node (node (lf 119859250954395) (lf 135247849373704) (lf 119859250954395) (lf 119859250954395)) (node (lf 7583965201) (lf 137447141097510) (lf 7583965201) (lf 7583965201)) (lf 115457138711704186634616894) (lf 9372026947921477763116)) (node (node (lf 1342104577880973322) (lf 1107962482066243596) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 138003676356811) (lf 1108019656671526962) (lf 138003676356811) (lf 138003676356811)) (lf 3211559) (lf 9372062995410194464846)) (node (node (lf 12416639157) (lf 134148203560974) (lf 12416639157) (lf 12416639157)) (lf 16711999689) (lf 3342703) (lf 141297579278362))) (node (node (node (lf 26939175854093) (lf 1157560360539963508) (lf 26939175854093) (lf 26939175854093)) (node (lf 179225630408775) (lf 9076870025646728658970) (lf 179225630408775) (lf 179225630408775)) (lf 69827109511255) (lf 6862945485923151052828)) (node (node (lf 86441664369572614550798350) (lf 130849266253832) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 133055269994707) (lf 1126010965704917030) (lf 133055269994707) (lf 133055269994707)) (lf 1056889) (lf 9298086850338686091310)) (node (node (lf 61026049810471) (lf 945832893065248780) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820749) (lf 9002956974950468698186) (lf 6241820749) (lf 6241820749)) (lf 3309875) (lf 111061479538696)) (node (node (lf 94905178124558541550600218) (lf 945866977925742606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16846250187) (lf 3187075) (lf 90164651393057)))) (node (node (node (node (lf 22541129293829) (lf 10804936746) (lf 22541129293829) (lf 22541129293829)) (node (lf 12685058221) (lf 8781388854094412939290) (lf 12685058221) (lf 12685058221)) (lf 1648386740299874350) (lf 5829873768000938803216)) (node (node (lf 14228553880) (lf 135247849177096) (lf 14228553880) (lf 14228553880)) (node (lf 14027432139) (lf 1125990074983727140) (lf 14027432139) (lf 14027432139)) (lf 9445854497302812229816) (lf 9371927859933582409756)) (node (node (lf 3557105701) (lf 945832893064790028) (lf 3557105701) (lf 3557105701)) (node (lf 12618104422856315822162) (lf 134148203790378) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3547567) (lf 9372026953419035902006)) (node (node (lf 16174686353) (lf 945840589646282766) (lf 16174686353) (lf 16174686353)) (lf 17114587343) (lf 3342663) (lf 1157559254048997388))) (node (node (node (lf 5033287691) (lf 141303753916458) (lf 5033287691) (lf 5033287691)) (node (lf 17114325151) (lf 945840589646413850) (lf 17114325151) (lf 17114325151)) (lf 1974449) (lf 9371783738148436525072)) (node (node (lf 32437673631771) (lf 909817289648668680) (lf 32437673631771) (lf 32437673631771)) (node (lf 1071978771065200842) (lf 9224281854147646013476) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9372076526007534436538) (lf 8855419026968287068190)) (node (node (lf 26940786663461) (lf 738667309400621068) (lf 26940786663461) (lf 26940786663461)) (node (lf 51133398212635) (lf 134148203790386) (lf 51133398212635) (lf 51133398212635)) (lf 3293467) (lf 9372062984415078187066)) (node (node (lf 1499191) (lf 4697931790) (lf 1499191) (lf 1499191)) (lf 1777825) (lf 3539291) (lf 115454224113678))) (node (node (node (lf 112161729937549) (lf 945866983227408458) (lf 112161729937549) (lf 112161729937549)) (node (lf 2105529) (lf 1107970178647900186) (lf 2105529) (lf 2105529)) (lf 139104933028083) (lf 9371864807339775852568)) (node (node (lf 51129237069837) (lf 111055640805384) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027432137) (lf 130849266090022) (lf 14027432137) (lf 14027432137)) (lf 140204578889919) (lf 9150404811357684154414)) (node (node (lf 24741897609229) (lf 909804095509184524) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410684874907) (lf 1107996566926999622) (lf 120410684874907) (lf 120410684874907)) (lf 3326247) (lf 9372026971011221946454)) (node (node (lf 16711622825) (lf 111055640870926) (lf 16711622825) (lf 16711622825)) (lf 16174882985) (lf 3457393) (lf 141297579507738))) (node (node (node (lf 44533509398537) (lf 76966753566728) (lf 44533509398537) (lf 44533509398537)) (node (lf 1477229061658451976) (lf 9224480007033692536858) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1684415537923153974) (lf 9297933718055750565916)) (node (node (lf 14966841503) (lf 945866977925742600) (lf 14966841503) (lf 14966841503)) (node (lf 12544308438262711230546) (lf 1126015363751493670) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2105593) (lf 9371927869829187059758)) (node (node (lf 12752126127) (lf 1125976880844423180) (lf 12752126127) (lf 12752126127)) (node (lf 8389369885) (lf 9076870052035007725642) (lf 8389369885) (lf 8389369885)) (lf 3359035) (lf 135250735710216)) (node (node (lf 137451705696443) (lf 1126010965704917006) (lf 137451705696443) (lf 137451705696443)) (lf 15772262573) (lf 3342715) (lf 1157562554194542628)))) (node (node (node (node (lf 40134926082057) (lf 111055640805409) (lf 40134926082057) (lf 40134926082057)) (node (lf 9298010295745849426076) (lf 84665214222362) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9372026984762366017710) (lf 8043483056850111528976)) (node (node (lf 12282224793) (lf 84665214124040) (lf 12282224793) (lf 12282224793)) (node (lf 13758980237) (lf 1071946878650040356) (lf 13758980237) (lf 13758980237)) (lf 68727731871803) (lf 8043555122140730982430)) (node (node (lf 3557072901) (lf 1125976880843964428) (lf 3557072901) (lf 3557072901)) (node (lf 8120901719) (lf 1071967769371164714) (lf 8120901719) (lf 8120901719)) (lf 3293449) (lf 8043699252721969889338)) (node (node (lf 1378133375302656018) (lf 90162503909390) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 778329) (lf 3260747) (lf 141297579147278))) (node (node (node (lf 1155085) (lf 134151224066098) (lf 1155085) (lf 1155085)) (node (lf 466993) (lf 1125984577425588250) (lf 466993) (lf 466993)) (lf 16846348531) (lf 9372026932528314974224)) (node (node (lf 50029859659795) (lf 1125990074983677960) (lf 50029859659795) (lf 50029859659795)) (node (lf 130856783577295) (lf 9224480012531250675748) (lf 130856783577295) (lf 130856783577295)) (lf 14020102025499227619388) (lf 9372026940224896368670)) (node (node (lf 11879653541) (lf 9224110704167666089996) (lf 11879653541) (lf 11879653541)) (node (lf 67626072694859) (lf 1098989367538040882) (lf 67626072694859) (lf 67626072694859)) (lf 3359007) (lf 9371927886321861476428)) (node (node (lf 135252682408119) (lf 134148203528206) (lf 135252682408119) (lf 135252682408119)) (lf 1925351) (lf 3440993) (lf 130852689133582))) (node (node (node (lf 43432789811215) (lf 1098989370558283850) (lf 43432789811215) (lf 43432789811215)) (node (lf 9445588753034933305504) (lf 9002920919765170602010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136905641074869) (lf 6346391615862070296604)) (node (node (lf 85837127663781805736280076) (lf 135247849406472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16174948497) (lf 115454224416806) (lf 16174948497) (lf 16174948497)) (lf 140204310388927) (lf 8855274920576303972398)) (node (node (lf 11879686309) (lf 1107962482066276364) (lf 11879686309) (lf 11879686309)) (node (lf 8191345281055680184474) (lf 1108000964973576262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260715) (lf 9372081032898448162936)) (node (node (lf 67624059232283) (lf 135247849472014) (lf 67624059232283) (lf 67624059232283)) (lf 131956832010408) (lf 3252619) (lf 1071945232335880218))) (node (node (node (lf 936845490254913676) (lf 76970511663112) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 50033081278475) (lf 909817289648685092) (lf 50033081278475) (lf 50033081278475)) (lf 140204444672183) (lf 7527109337371195686940)) (node (node (lf 270365) (lf 1071972167417741320) (lf 270365) (lf 270365)) (node (lf 16443416787) (lf 1108019656671526950) (lf 16443416787) (lf 16443416787)) (lf 3219847) (lf 8043618184630142189620)) (node (node (lf 130854635831471) (lf 9224281840953506480140) (lf 130854635831471) (lf 130854635831471)) (node (lf 16980353237) (lf 9224444009022999085138) (lf 16980353237) (lf 16980353237)) (lf 3375425) (lf 725164211797442572)) (node (node (lf 137451705688218) (lf 1126015363751493646) (lf 137451705688218) (lf 137451705688218)) (lf 16980222125) (lf 3441021) (lf 10805100582)))) (node (node (node (node (lf 9740205152083657170948) (lf 115459526115370) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4228243487) (lf 945840589646381082) (lf 4228243487) (lf 4228243487)) (lf 9372022478413690945710) (lf 7600842263873569800208)) (node (node (lf 14429905049) (lf 945840589646282760) (lf 14429905049) (lf 14429905049)) (node (lf 1695823) (lf 945846087204782116) (lf 1695823) (lf 1695823)) (lf 1702429936633724986) (lf 7822257243650597011486)) (node (node (lf 12080971941) (lf 693631311784656908) (lf 12080971941) (lf 12080971941)) (node (lf 5973286937) (lf 1098993765584617514) (lf 5973286937) (lf 5973286937)) (lf 3211535) (lf 8043735281518988918842)) (node (node (lf 33538661834789) (lf 909817289648668686) (lf 33538661834789) (lf 33538661834789)) (lf 1827025) (lf 3195219) (lf 10804871182))) (node (node (node (lf 80999653353768227677749252) (lf 141304022384690) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564849) (lf 1071941381091901466) (lf 1564849) (lf 1564849)) (lf 2007157) (lf 8043483061248158040088)) (node (node (lf 120409073885339) (lf 111055640772616) (lf 120409073885339) (lf 120409073885339)) (node (lf 7583965261) (lf 115454224187430) (lf 7583965261) (lf 7583965261)) (lf 16980598973) (lf 9371864816135868874792)) (node (node (lf 10994520702001000833034) (lf 909804095509151756) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 104576584825608357357961242) (lf 1108000964973576242) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490079) (lf 8855401038958056620110)) (node (node (lf 8120639541) (lf 4697964558) (lf 8120639541) (lf 8120639541)) (lf 958501) (lf 3211631) (lf 141304022384654))) (node (node (node (lf 9961593097067841052682) (lf 1126015366369067090) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1736904) (lf 9002956948562189631514) (lf 1736904) (lf 1736904)) (lf 1117027414004367540) (lf 8855148809891132719132)) (node (node (lf 8117414157133615939724) (lf 115454224252936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1522263958689046546) (lf 945866977925742630) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 9445881518900173848766) (lf 9371864819434403758126)) (node (node (lf 846773498580074636) (lf 945832893065084940) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9224371956382669815962) (lf 1126030756914511942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457325) (lf 2818842632)) (node (node (lf 67623924949035) (lf 130849266253838) (lf 67623924949035) (lf 67623924949035)) (lf 2056427) (lf 3424633) (lf 1125988427864424474))) (node (node (node (lf 5570256915) (lf 2550251528) (lf 5570256915) (lf 5570256915)) (node (lf 120410416455883) (lf 1107975676205776932) (lf 120410416455883) (lf 120410416455883)) (lf 9372063017957968363702) (lf 9297996768450533867548)) (node (node (lf 1319069) (lf 1126034055449444360) (lf 1319069) (lf 1319069)) (node (lf 1777877) (lf 115454224252970) (lf 1777877) (lf 1777877)) (lf 3293443) (lf 9371783759039157452854)) (node (node (lf 7583703085) (lf 9076870017950147264524) (lf 7583703085) (lf 7583703085)) (lf 6376054815) (lf 3506497) (lf 88520081686540)) (node (node (lf 8389107771) (lf 1108019656671526926) (lf 8389107771) (lf 8389107771)) (lf 138554170245292) (lf 3383707) (lf 115459526115366))))))
set_option maxRecDepth 524288 in
private def p18570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b42788401006e13ac39c84e107620e84129824307f230f41ef83e106321a14022863301f6060c16384270ba61434292807102ea0ad436f80590e650c6627584ed0e7a13841d383a10492090c07b836f041212ec2fd850d0a6a035c05681f306b61c6c05987368313142c2e740ab89da00dc27584ef0e761cf41d8825504a6110c39a8089010e1a1432780f706de082406c8321038a14cc28385270156062435f801300f218ca0c4c4ed049e13c40c4840085df094c124815e834b0c642454163834a13ac277871109e213b41fc816306320c741e4870882c7058c27884ed034a0fe427584ef0e221c4c27083a707420bbc22184450e121bd404380890526191c33a80f906de082420e85070a6617cc06a84b9015a0d5c385833b067a214220ec4eb09de1c440e280f90a4e029a177c4eb09de1c44278870f09da1c4c27083b104aa094c177867501ee0dbc10482c3097608dc2f985fb0a0e14342e58535084e0364163803700f6188a177c4f109da06941fc83fb09d613bc388870f09c2107424585df0a12173417786230adb060c16384268407080c25d441d838a06fc32380830de90b0e104836f091612ec2ee81c38bea17ca0b1c4eb09de1c440b186bb03860b6c276871309c20b0c17c870885df0ec412a825305dd0f2612c870085df011c03d42c388860c641b4848b05de16a42ee416382c610d45d6416389d60f2427884ed034a0fec1278163041e1bd20b1c4eb09de1c44380831d09e21c3c16184ed0e2613841298243088a06fc24583d30782177c40388610a121734213816302e21b421e4c4f109da06941fd84eb09de1c44389824f0492090c20e83c9077a10ec10786f5088a1fac61b441d886a0f241de41a589d613bc38884ed0e26138420e81050cde1bd40908445040606fc1f781a50e0615b41b585090bee12ea337c41d0cde0f7c1db84eb09de1c4427884ed0e26092412181ef0dfe1fac2218709171e0964200811b07a919be1dd866e883b0f7c1dd84eb09de1c44276871309c2092412186c110721bd422e8445040606fc435882d083a0fbc381836b097617dc284856d0346077c61bc1ef0dfd1b061dd84ef09da30dc62186c090730eec27784ed049e092441c845b035920e60448838988713ac277871109da1c4c1278249088a06b437a483987620954129841d07de01e402647eb90d620b40ef8838883b107427684f1053a100220ec4eb09de1c44276871309e2094c124815f07f610041db83bb07a6096422d870908861b0220dc41d076e106a360c82d0f1e13ac12982490fd6057c0a786c0988310ec5ec4c3f805e09e25dcc081177130f627884ed07ba0fe261dc2e30b47001c2d185c309f930e61e284148bcf00742a2c5450a23179c2884bd989da13ac25383510955153e2a78bd904d130de182845a986b0cdc170466f89de13b40d5845c8313062408d813a8cd719ac0ff81fb0cdd19ae33582070cfd308661080d889070e84275848281e3090c1d080f08b670e6426385fd0b6530ce21983bc9863161c1344c2785960e1c6168c27076a09fc617c32504c130b61b8837304c130ae13f82b0985315e411c4c2785960ac2612c2e505ce10ec1ad448385620adc1f28416890312041dc8482984714242ef4c21873214cc2fa85b4983f0a5c15845a98bea16a22ddc50d0b760e6260ec39d056117f62ff85fc983709fc1ab4c19956a0ce4557456b8bea15aa60bc3df07fd1fbe1ef83fc8fdb1fb43f78256982b10dc1de420f8236083c0d64c1387be0ef2407c811101e095a3f9c7f30fea095a608c22503d9303e2e18556973309e45cc81448a3f147c2f48592981b16542d04c0b80c630266018588980f2e042c94bfd84122ff2602c0630a92300e2eb852098030f141de44f78b0e13dc2c982788adf17fc2b74bff8782133424244fb8a4213ec2a481268997138c2654bfd89ca0dbc11c80d90af22fee2fa853297f308e42e785d10af92fde17c82e897eb17d42e54bf38b4217ae2eb85ea97e3154c0a14ba39746154a5f7c1ab02412fb60b3816d0f412fae19d8bb297a72f4c133458d8b6216325f4c27d17cf2e640a34be5805a2f8e0b281468a0b14142ad4be18ab2140600384ff8a0213fa5efc27d17322e2a5c8cb9104cd2f76282854e97b7153c1358bd98a0a163a5ebc5e90a3d2f5627884ef07a60f54136812d04ce049c5e9c58d0b6215325e8c2ed04c12f3e1718bcd973609aa5e5c3c107792ece186826b16f62e6e2c385e90b3d16562eb8594895713b427583df17662e6c2554bc9836a06625d9c3a707422ecc1ab83df17752f1e14a8260978b065c5db82e0978716c42d24bc18b86168a5dfc27f07f11c3627884ef09d61c4438684050e0d2ef60b38142977713c4276829307f12ee61718199176f16942d88566976b05b40954bb387be10ec27684eb173612a25d8c19b032d2ebe0d08196975b13bc27682fb08b52eae2e18564975309ec5d3c0070b2a2e962eb84f897472e040934ba18786218a378c46d0de12e7e01a827a8e8f11ac3a34b9d8b3209f25cdc249048607b25ccc5590b3316c42cc4b97806609f25cac27d172709ac5c8cb870b252e3e27884ef07a52e365c18146971700c40a34b898ab2051a5c3c5e90b0d15562eb8554970b04ac5c1c553170317a42a34b7f854609aa5bec03102ce051a5bdc07f05c5) (ReplayFast.packedGroup 6 0x1014431454f8492090c0f983c109d6094c3df87b902ea1e5c1e181e30f361ef45f684c50db915062f48c3080e320bc1298243049e09243f98071101d11ae3d683c308d514de01a84ed09d61ba4373849509262fa229ac4c5081d110e27784eb0885120e3a184070e7d11ae1e084828887110c235846908ce1b32235c4eb09de110c0b1846b0dd914ce2f485be8a572f6c095448384a6090c3df82b50f721ef40ba84c5090614a627584870dd1149e183826a8a4b17a4136858704cd148601a8b98808b13ac02286ef092e1b7215ac3b10742106c15a450f8926126438c45098d86125436245078fb2078c432448785461ea2241cbed0f35106e1d883a10562106a222c063000e2e94290441b89e213ac129824302de106a221c6cf0de21baa212c1b503be04ac16bcb830281063e16b818f00f110261648c2a874f0b3c1b983b486ff13a4212436d88b20ddc260435b841212e219fc4370786304a18bc32307160b2c1da42bb81ca0cfc29b854085170fdc13040d981f600ec1b680d8846f03dc102803901b108d621a82fb05d108ce2a78128808b13ac27683b104a6095403c8639048601141e0816f06d1081e14a804c808b0ec41d082530486011202cc34f0625011615b817709da13ac3a480450de6102427684eb0e9213c4379841b00b21ee2101c5bd0a4906fe27784eb078611f20d2c43101d30f0c1de40e3860a0232055c5fb013f16f429a409988620ef2037c06f0d1e1a0405c866480df01bc35480b10e4d025604a809903c2078c40840999066077441f40978a1e150204ac7c70fc2077c3e5407797f2109a037c0b3015e1ad2036c3e117750116036806f008a01dc3c7404589da13bc022830508c5011627584f1008a1a44124806f04a602240d5815f0ab901de27584f10762094c12a806f00f618dc036876d00ca1eea036c4eb09e2011434884ed0eaa13bc3a98443088a0aea035c3e100d30a4c14240678a1216ac178404589da13ac278875506de019c283804509c213bc3a985f304061bec10484bb087e120a022c0670a0e14cc27684eb09e21d541b780f700de13bc3a983b104aa094c03d863700d6111437d85a900721b1c08d820709d613c4033850700d201143a5406b89e213ac03385070be613b43aa820906de138425d406989d613c42f984ed0eaa08241b784ef0ea6138422184ba808b13ac27883b104a60954037807b0c6e019c283859d0a6613b43aa820906de03dc1d383a104b2011401d82c101ae0a2c05684ab04ea1e4c1ad809480cf13ac27880f709de1d4c29380670ca20c840e280a680cf01bc27584f107620954129852b09d613bc278875300ce1d3c18b85b50a7213b43aa836f01ee01bc270806b046606e40b180970d6e0dfc1cc80e900da01a43ae406b8bba13ac27884ef0ea6019c3a7831700d616d42bc853909da1d54104836f01ee01bc2708249048608e42ff848708d6058c04b86b706fe08641cc872b03da02b42a880e300da1d72035c23709d613bc278875309c217fc245406789d613c403386fb0bba13bc3a984e1013e058c0dc85ff010e06943a540678af214e429384ed09d613c43aa820901ee01bc277875309c20ec412a8253037e14a432880ab072e0c5c3a78099013e1adc0b1821d047201dc31b806b09e213ac11a806701d2026435b406b89d613c4277875301560c5c3a783970a4e14a432881bf0af214e42768755041203dc03784e10132027c35b8163043a08e4074806b0eb902ae27584f109de1d4c0df84ed0eaa111405545518b6a14e427684eb09e21d541b780f700de13bc3a984e107620954129846b02c6025c35b837f0732038c034852b80ee18da294c1bf01ee0c84053450d8ba21542054c239015215ec2f085288907093c12481ac89030f7420a436989e213ac1d884830835020e1e083d480df13ac27784f10ea601bc32881c5064213b43aa84e101060dbc1b486910e96022437d8445091603e42f2850d0a56029a15dc74b01121bea04ac33d0ea1020e27584ef09e21d4c0378651038a0c8407c803709da1d5427083b10742095405385270a52141c28485330b3a16dc2d4869101b603c435b808307320df41c087510e8a0ac413f827505160112041c4eb09e20ec4129825500f218dc1d082bb05821d1460f804480df00dc27684eb09e21d54277875309c20ec412a8253012a026c04e80830d6e058c240874f00f21a4407a81b9043a0c5c1bf846b0c6e0dbc1048bfd184201bc3b845ff89da13ac278875509de1d4c22184450e96021c37d408582d22012041c4ed09d613c43aa84ef0ea60214041874b088613ac27784f10ea6026c04e816309021d3c23588668b9b16f429545af8ff220540b388488b53082406c4203888a080a2aec4f109de13b422d83bb07f514de28785ae8a17172420ec5ff0a6d0f261e08416863b152c5d58194810713bc27680850106118a18cc3990916308c2db420789e213bc1ed417f860a09820a9c17f040e054c2138bf50ab90bbe11c857b0a12177c24540ab89c217742454071836e06d40b1404580e2011427684f1080213bc055811b07f20edc1ea407189da13ac277873b0e7a1be40388445187a218441684eb04a6090c0b8880702ce1b7a055c4ed09e20bbc200407189e213bc276845d07760fe2022c4ef09d61cec276873d008a111405586f8808b)) (q (ReplayFast.packedGroup 6 0x13bc278804507aa094c127813a837f206c42184ef09e201141ea812d07a609b427687fd02ce049c2a685490b1a155413483070df610041fd8259077606fc17384888df705240ae86f10f091be61f086f5852e0a0a378c0270285066601381df03310da6022836884230f8414140df81be084404746ef88760d4417445798af2099a376c26d07ad18de03e86368dd70a8c13c463783ba18da092c16702491b5e04086d68dd32f840a246e785f2098222fc3d108bd1b961f18bca8d1f0d4434745d982921762371c1ab023d1b7e3c4878704ad1b663ea87d304ad148e09685228daf06d40ca4125810206d409285490a9615545d581430b620652291c11f023a066c0a481950a46050a368c19b023d1b3e611848a8d9b0c3413445c38292170a365c2ed05c116de04080350a0e15642b385b68d9301f42db464f8c9e166a363c26d04bd1b165d584688393072424745ad854a16b2360c1450d7f148c0cb45ad8b5a099a35dc07d03ba2f2235bc32d05122e7a15dc37d05751ad60e7848e8d3309b412e469185ee0982347c43b05d51a1615184f716fd096e136825a8d0309f433acc0d05c119be1f18c328b7b0ce42de4665817e1562328c5a305bd193e28281428c8f05a40a142658546099231bc1b50a8d188e06d80c08c0714fc11c45ff82ca04aa2facb85028517ce182825e8bdf070c2e545ed834206522f4c26d05da097a2f0c5550285177e0b281428a0f2f0c2cc833900fe141a2ecc12d0239175e1528b9304f1174612e826104da0bb41348b9b09f9173e2808567032907a60f481eb04ad170e0e881448087019402145bd84fa30342ce45b980ca002427c8519008516de0ee85b5832e05142d8c19b029204822d6c2790b5709b4144825c8a83150427a40c781b6031a2d2c5690b35167619c8b7a8aeb0a94135439986fe06241cc42bb81ea0aea161c4e50585054e272815286b713941ad448b89ce122a06bc0f701ad035607b80d481a703dc06944c789c6131a264c4e3099112de27284b680e703ec039442389d2108a213c4e9084d029e07c80a68977139425d44b589ca12d225cc4e5097114fe2de853e8a0715d428145698aea15a2297c5b10a5d146e2d8851a8a2f16c428b455f8ba2157a2c8c5e10b59160e2f085aa8b0317842c8457f8bea16722b8c5f50ae114b62e1852c8a33175c28c45138bd2144a1ccc5b9073115f62db83988adb16d41cc42398afe08e2279c57d0471001e27980068a07140c00344f589ea001a072c0f501c9039e07a80e688130e1c204436d89da0db2275c4e90ad9083e0e5820e80f7040c03d4075820601d203cc10300f1037e07f80de89bf13ac26f448f89de123a26ec4eb09b9136e27584da89b313ac26c44c189da13020c7c103031d06660cc8523028915de2bb82388acb08e42c185808a8f06640a38523981e1592283cb9f05c20e7e1448bd085730c3419b82b9000a2f3a15cc30d066e2e52159c16d02d22aea0bcc2b9073e0aca0b9c173047e05e227ec08105bd138616383990b7217442e7856c89132164186885082ef10ec1de4095812a13bc275817688d313f4003446780ca018212ac12d024d07ce0228bd482c706bc183852a81e3301409540bf8b62148a02dc33b16f5011602d8044812b13bc27580950e8e058a04ac46708da1c1a02dc0bf07720edc5ec4045808a0f0404283a107620adc129824302de02fc1db84ed09d6093c12481ef00b613840dc86e90dce1b4c24a83c3091221b202dc249048607bc02283c1010a0e841d882b704a605bc27884ef09d6025436986d70db21b7402d840508d2176202dc045010a169409585470bd2154c02d884d0552219202dc5df0492090c0f9825501e2016c28381e305521f3a2efc8150552209202dc08504a6090c0b784f109d61b5c36e8699080a016c0a3882489f313e400345d987822e82244c1b7091113861a7828689131b2c27784eb0dd211a437244438b86176215ac5c30bd905de15a8742817f0f0c02284ef09d613841d883ad0742094c1278243062606dc1e082b702ee0214221884b101220ec42e886305521b8436586e90dca0c2418581b1036602fc24484910bbe131c2f086028b5317bc40445a58ff20aa440241b98b52169442440bf89da011441781650dce13bc37284eb0dd21384124824310da125424986d317ca1b8c0f980bf0aa619c42f48547176a11040dc82c2810b02140b2816d1049021604287f48bdf1fe418688008b8309ac2dfcb870aa516a615382a91085169615288548abb09ac205854f0b1115465e9812a893f127c2c4454f8bae1702294cba704f913fe00384ff0a9912ae262849f8bae1704207448389e213ac24186e0808b1e841e180448837053c0a242b58e0a11a43a04071806a2f7a022c4eb07720edc2768045094e0cb425481d104a6093c121816f0f361ef42558c4106a61ed43d682b5083606dc3d287b9036a2ee40b3852908ce1c32022c3c1008a0f0c4128833105e1314038446b893e2fcc17140598b6216941714045878611ac1e0854f0492090c0f7825302e21efc3dc824f036e161c022883b03be15742a84045875a0e84262844300b201122c3c1670f35156e2ad849f0aea17ba2bdc26b0af3001c2c385e909e915761db84f109da13ac36e86db09262efc36a455189e213bc27586d30dba1b6436b86c908d2) (ReplayFast.packedGroup 6 0x944120816e81af03f408080ab88f211ec0514057806e03f407f80c50fbe10fc069805708621f243ee81df0d421c9c05582230706131439082c701ae172420e80e480af03f407f80c50fbe00dc21f80d3073218e402b40d783060dfa02bc0fd0d421c9c1c1822301561c840c182c700ae039c29e8189084d015e07e86a104a2090402b80550e3a1b542098174815703fc33c80d70d860fcc1fa87250e2e0dbc104803b0155035e07f867901fa03140cc820500720fc4392836f015712ec05580d68733034c01b80fd01fe03141ff8399077a0fa41f581990d850ffe07e80ff018a18e43ef439981fa03fc06287270e420ef41f083dd0fa21f5c20384050905034e07e80ff018a034c3e4436d83060b1c1cc40d587ba2f2a069c0fd01fe03143ef80d3049a091c128824101aa17341f08bcb034a1f5c3ee87c302ce109215fc3e1052e0a1206ac0fd01fe03143ef81df006e03f407f80c5033218b406a87d08333052408180ff00a61ddc01e80390ced034e07e80ff018a0934081824704a209041dd8431086a1f2436c83370fa2034c0a480d500a60ffc3bb814f0f82114409040d582920a5c3bb814f17de1f02069c241048e03f407f80c5049a094436c80810fba0a1414b8777033206d43e1403781fa03fc06287df0d4a00dc3e4810301fa03fc0ef86190c2218bc310837d06ca088c10080d4806f091c1d480fd01fe03143ef81030d4a164426086330eb203cc128810106da1f240ef86190c3a1834308862706fa0fdc1f983650636189431582bf035615b40af8bfb006e034a352c0fd01fe03143ef81030c5218e60ef87c88c67052407e80ff018a1f7c1268103048e0ea412882410b22130431987c1029e1ddc02982970b9b17343e84633848e0ea407e80ff018a1f7c0818591098205245f746258c4a1264319462d81fa03fc062824d048e094412085cd866e08d436c45918b22125c249862e8b2318b424c86388afb12341e94487891a0f5223bc30d090d072615381690741029e0c182390b9a029a0c5c0fd0d4203fc111821d00de062c37e40a9838202a20c5c3af0746090423b818b0391114e21f848a8127115422980928153004c0c080a8861f15f42c8830e8d2b03f407f80b90166125c331467d81fa03fc35280b10cf9190607e80ff0d2918f607e80ff020218f405886408d171a2c05786b08d6702bc1b786b28c8703f407f81010c8602bc31f449581fa03fc24c84950b0d1cfe07e80ff09261a5634a86a68a1f03f407f850f0cad13de0b3863684cb0a8c12f826104da0a2427b82648bbf00b42ef473d82d2102a0c5c4db0db6137a03dc18b00f50c06015807d0a050bf617e830104ad1cee0408c3a8e73085439bc18502bd13be27781468e6b0f7c21984bd09591cce15385288e57166c13e47198ac616840cb82e103360bb404843938726136a179c2f304bd1c461f282868d330b845f9849c8a6314c438945378d32099a298c7110a620cb4108829f0e320bb413f800504ba09b413385370b151c66108827f04c11c46108827f0e221c6238dc4cd18711c663c080230f4d0c4e18980a28a6314c438d8031004e1c64126824704a2090436f834f0eed1c6e298881f069e1f14012877d0e33040c07f82068e271c4c01a802f0f3d1c4e40c802d0f551c4608180ff009914c607e80ff048e09042988711006a193c40f471181fa03fc1238241109e193e32781ee8a6314c440c80310fa114c601980350f891176246845c81ab0354072841d0a611c3e24683d88e1b004c3ad470b82ba0482384c2a50af50d9e16083670af9118e14a825c859b056c0ab81f682b305540ac81f68427084c1b6428b8516118a15bc2cd070e0ada027c29702ba013a382c7050e0f1c1c15382a916511c1e59a82a516591c164e989cd0546273a1c2c261050a0974192838706e20b2c12b4323870a0c8a340c3370d011c0e26184ae8b7b0c342de432386460e9a380c2a704f91bfe016850283df07bc06046fb87f60ff4109837986f2130236ec3c5099a11f236dc3e3078230ca108c29304211b4621b8c008d2f0a7412e422d88520f0420c822d082910661e0842908310146028804d031601e20f4c42907f9011602281e8874f01141d34317808a0c5a1dac045184d095e02283b483ef011412b41f583ea08ec0fb446d88da103a2c3c5870d651a56058867e828317640a046658db61b7424986d48b670e0c11185b28caf1a0c35580af0e2d193e1a880c28b73195c34b80b30d2916be2f5849c8b53078c0a345878e4a02bc3464071867a078c038455b81b6014229bcbc105c114ae016806089e3036c04844ef8cca018a276c26d09130a945c88c3e890f06d42954253806a2f9c04a424385120e82022c04504a6090c0b74483806a2fa2237c08117890e8601a83a0876304b436843ad87ba0ef21d0c64f04f10da62ad8146849f05b40934249838615b20f9cb9d0ab106fe1448094837311042374095806a09e2042c27f06a9010e011804280db008c2dc404586d201b40228849100a1ee40dc8084808b06fc02282a7090d011603681bf07620da41d082af008a0eb4127824304920f7c1de843b086e0c4c0db8483012a16a44258bed03e50926129824f0492090c24484ed0f421fcc042c08503e513b6276853703e6202a276c1690b0d122640a85af0a6e21320dfc06d037e))) (q (q (ReplayFast.packedGroup 6 0x5608080ff0125004e01c8735006e0e8c08180fd01fe090400a86430026005c274809f09b601bc10d80cf0c2e060c27580730baa172c0e180cd03fe07e4054868c819f13a401b8643087e040c07e80f3015e07f430d818309d617542e58565038606f434d845506261acc25d40cd887e03cc07f84b70aca1a340de80a988aa19ca039c0fd01fe00dc39a809900de197410c8643087e03cc0eb849503c2115433981bd185215ac0d14013802a00e439a848d0025005e07e80ff0d1202bc357401381fa03fc01b83a30482136c0378643020610a41e683cb00e602a400980170c6101ce07e80ff0cd202bc349401580721cd401b80fd01fe026403780150e42123409a401581fa1a8407f803700721cd404c806f0706138c0c581030c520404324867901e6060c16384eb0ba6175410180cd0d7a0f4438a8015063e01cc06785ba819b004c0e08073019a159209ac1030c5204043248429079a1af406cc01301531dcc3b784c50ed502661d1824109ba136c23a83dd0131027e2468039849a091c1d4825104820664260809f077e087c1898441089201a401c87ed015206b437b40a9806e07843f24069806e01a43914039813e091c1d481990982087c189844909ca0efc01b810301fa03cc07f810101b201bc05486790c9218a40c586f7041204d435e83d100721c5400a8772826b060400981c109e6143409a4039820618a407f867906260f441e6811b0e2a1c8428482c50072054a054c0fd01fe00dc0cc82470752130406c806f092a02a206cc24d075e123c1e183a304820362054c24d075e123c232824707520664260821f0626139401b83a301fa03fc120823709ba02a40374313806e03f407f85868153086c01b8643020603f407981ff062602bc359835b0c3617c42fc85fd0312131c27583970d5e02a41e68692862700dc08180fd01fe185c32e8383098e180430281c3031212e4275836b0d12195c1e6822187ea047210fc09f077e091c1d48199098200dc1d783a3049a03f407f82510482087c34a80b301721fb433181ff06c6110425c86610be2123c2fe8465046e1374037837b0436131a10fc09f077e091c1d48199098200dc1d7824d04a2090432084410cfa123c10f87ed04420f341e5811d07ea0972110c2470752130412683af091e0f0c11083e110b60ce442f86e707de04741e8825585f2097a11bc3c307ba10a4110c3bd07f210e4149883d10be20c42db885a843f0f0c01b83a301fa03fc120873f00de036626e84730759027e0cc8869048e0ea426080370746040c07e80ff0482027c1f083dd10ae20a426e833d03c601bc33c86290e4a08241b784bb0bf20624275872107d60fa4284805300721e3204fc19910d2091c1d484c1006e20dc0f0809f080610a41fc80d9067a0a4c42b40d9820603fc33c86290e4a1c84104836f0976060c16385ef06fd027e4348037106e078412383a909820e8c08180fd01fe090426e806f0e7e19e4314872504120dbc25d85f90bf6062404f84eb0e4208dc06c86c307ea143a0ccc33f033210ec0eac3af0746093407e8241020207520ccc3df074609040cc41d5836e0c4a0ccc4af1796137a034c0fd01fe1a2a01bc0370e6a03f407f80c500d21ddc3ed810303aa066402941d581fa03fc0628069053a1dda0ccc15d033105d607f81010119039e18685d081af0f7c06b406981ce00dc1ef806881cf03f407f80c50f8600dc3e880290f8a039c0ba82790b26166c5c0850503aa0f7c0a4814f0f820474096812702c2059c3eb84291796015425083fa82eb03f407f80c50fa21f143e1803702ea052414f83df04a2090410f817108520f0420a83fb09420ef210fc29f08321e5415387d682eb03f407f80c5043e00dc39a87db03aa154c5c083bf0f8205d412a811c843f05943ca41d58bbe1e520bac0fd01fe031401b873507be0ebc126824704a209040ba83f707ea12b41dc843b086e1f2436c87dd091e06d41ea83d3025a09b43e6830d046505d614f83df03a9039e07e80ff018a1f443e28029006e0f7c144817501ce0a7c0eac7cd05461f5c21483c117960fe4250841482eb05240a783fd0f8204741e7825c81cf0a243e287c307be097413687cd04ce16242aa814302c2059c3eb80d788522f2c02a84a107f1034e29f80e480af10dc074403781fa03fc06280370f8901561ee8429079100de07e80ff018a00dc3ef817500ae03f407f80c502061f240ef86a10c5201543ca405781fa03fc06286390da900de12383a900ae130401b405780ae0f741d1824101a6136c055c3c5013100de07e805707ba0e8c120810101ae00dc26d83c501560ef206bc05702ea03f407f80c50fbe0e8c12080e701ae136a0ccc3bf0f81035e06b817b878a0eb2073c403033203f407f80c50fb60f743ac83af049a0e64073848f078a10a420b40e782f603f40798101043e076c0ea84970ca61ae43ab837d00aa0884073421f82f603f407981010d521934398872f06fa015410f80e7096608860e28602833303f41d7824d098612641bd84930cca1a9c110805501ce14fc30384cb08ca123c0cc405782ea03f407f80c50fbe0e8c12383a90482137402b84c106d90e6633284970de50db607e80ff018a1f5c3e481df0cca05a43ca419981fa03fc06287d70eb203cc08087250cfe192c396836506420db4214872882eb) (ReplayFast.packedGroup 6 0x114e261836888a310c4246845a86432eac15a819706421272220c54d049d109e25e83f8884b131424d441d805e008c4ae4419825a1c3a20bc3df07c22cea209c339172d0dae0b0836a881b04b437644078842102a202c3df1865100601583ff89fe2ed21f9c1b517690fc60b0807287df0f3c20043eb879e04721f4c35700250f36013890c879301e409b8014875f00cc01589e687330ce433a8198872f05a40a34393866e077c241431f806a09f20f8c1df005a0c7a0bec2410752091c0f8817c870b0cdc017873286ff0ce4573437b8df604821b7c1670bc10db62a6812886d700c42d44209805a08221acc55906b10d9e017802912090d9653f843114f9025e04b860886bb00c40b385010a9a15641ae436387ce3052198c5a10662169a1afc16706bb050c2ec812686b7123423e43598ace04d219ac33d04f508a611484de866315542b48134864312c4190417787ce05da190c19b08c10c7e5f08be4863b0a9c5a9431b86a60afa18cc35305090c4e261840c85e7009448642098a020822178c1dd16f90bbe0f08b12833300cc0cc42c780660a940ff872a85870a945ca42c183be051a0fec03103f90a365c882788493166c3754237853e149a119c0230a0108be18e8128845b2f5c02f42259816099a111c353050d087e1548a30841315642ef420580561402101c4c3081d08065e682de83ff00ac28141fd83ba05120ebc1b50465054e19c803302a50716186826a8387032c05e41c1976e0b7a0dec22503ed068e03e81968117040407f808a83330ce413d418b82ce270a0c2c1a10dad060e19c80331751060601881dd0d8a2eba0bec3590025054e2d182e082a300bc2d6413580621b22079c0810e3101de07d807681b300bc38440d1805a13ba067c0f50b6503360188636817300c427b40b3806616f2058c385050502be01785d6807b0f0401e4039859200e2021c009008502a61f186d0814f0f0c2be409f8786121a04cc3e30e35024e13982f280e70f7420c406f87ba08b2034c43717fd019e21b86dc80a708bc1c9403d88520f5201cc2cb04b900de1af839b06b9005e0c2816e802b057408e4013806e040c07e80f301fe040401c843f0e6a004c00a806909ce01cc00b86a10c9218a401e832100de0e0c02982050402034410486c30dee1c9422c83f70e3e1c5c033836680a7005407e80170d4203fc01b80390e6a00f40378223002601a40808649038a0c84081862909ce10fc07980530d8605f41774053802a005c079803701fa1a84081862900e60404324801300d2139c0e280ff00721cd401e806f04460c840538721070610fc1f983f506261c5c1b784bb0582092200bc073002600540348039087e00dc3218321038a005c1618312802f00dc00a80f3002601a403981fd0c86071408180fd015e186c07f80390e6a00f4037821b0126005c27383f107e61aac2dc8053007605f43c884f303c6157c0a8409389ce01de0c182c700ed01ce009801500d2139c01c8735087e00dc08180fd01e603fc08086790c2e18fc32e8321038a00f4037838300e607ec0ff81f90cda1a3433983f708b21a0c34386cf06cd01ce04980fd01fe005432e803700721cd401e806f070619e410c801300d2040431f81c50642040c30b84e7087e03cc04c817d030601cc336801706260fd425b868303860b041b5856c8133139c07982ee812703f407f803700721cd400a803d00de19e432e8219002601a4080863f038a0c84273843f01e6075c24a82ef00e703fc08186170cf200dc0be81830cda0fcc00b403d87460904039401580721cd401b83a301fa03fc1208015007a1264037807389ba136c218817a807b00dc00a80b301fa040407f80b90c76004c33081c50642139c081860f00721cd421f83a301e6090401e865b05820d8424585e30bca06242dd84eb06f6197c037842909b900f607e810101fe18ec33081c5064210fc24580ff020603f430785dd0bc6070c0c480930cc60fc4275865e802b004c01c843f006e040c07f863d0cfa0c840e280150c2200f40398677091617742f181c3031213ac33d83f10c82024e1b184b480e703f407f865906fa040c308863d038a0c8427380f305820d8418c403d81fa03fc00a865906fa040c30880370c7a004c33e81c50642139c01c843f01e60cc401e867705820c6201ec037066203f407f80150cb20df408186110c7a004c33e832109ce00e421f80f3007a17742f281c30b760b1c33d83f107ea190433584ba807b00dc31e80130cfa071419084530071005601b863d002619f40e2832109ce040c07e80f301620d9430c80150c8200f419e833500e61a741f884e10d4501ce160803b0ada15fc146403d81fa040c30c80390e6a10fc01b80ff0916178c0c484eb0d460fc41f980530d3a16e401e8790802b00dc31e80130cfa07141908039087e0b0a009c0390e6a10fc01b80fd01fe004c039863d012602c41b2809900de0054320873f096a17dc2c183050d3e0c6c1784093806e01cc39a843f01fa03fc080809900de024c07e80ff0cb2088c1be81030c2218f4320873f06c612d42f885f90bfa062426384c908ca100c275867b079a036433340738e6a10fc01b810301fa03fc08080b30172183c31d809900de12641bd821b002a198c0ff84b70be217e42fe8189098e1324232840309d6197c1e680d90ca9)) (q (ReplayFast.packedGroup 6 0x97c12c82e905ca0eec109449d8c8e0aa42df8266847b0afc37c8387052e022c01c8261064a30b40ea413b830e04ec11e816e88f7059c37844678622075206fc2f90ddd023606f808c85eb0bd4130445787f21ce41fe444b877e2cba1f7c1b50b9d0fa6002827a87b7025401a8ba684e709cc12f43d786ea0b3c0ea404785a2011a1dac9b3096a2afa15ac08117562f0415a819705c2112c24e43b3810201fc51d43a7810201fc52043a3885212020f7c21100d607bc045438387ca0a5614a80b086ab0a8c0b3848286a700d42fa432780fe30ea191c2a902da0ea204bc1d9070607740ef80e5012e131a11fc3bf13fd0836099800b018507b60a7800d17c21bc205ec5590a5e02f20afc20d03da08fc0af42fd8102065a173c00904650b4e52b8a5f066e29b2009c2f900250b3601a8027127d0a1e5e386f505da11ea12dc43505ee004a12bc43b182503460b280d08027004c173425184c2097c14484ec849b2f6c093424785960b4c04c401380260c8a120c01309dd06f600981bc8427004c143420f80260bf20acc01302b1081e00982cc8163004c0584045802601120fbc013074d07be00983b483ab004c12b407b802607da023c04700f5073608e811f04ba097c1fa83d707b60f0c1938457039a123a0dbc21307dd06b601782a50af102be18680ae82fb077c0814175866e09ea081c5011711040623384f881ff0b8413382ed04b503f60a78142801f003c09340e38266179c09440c389fe049a060c2a7082500ee032861e802700ec00980fd01fe091c12080c303d901360268be4807700ec293803b01820d541e181d481830d3c1a981ee8077040c07f80c107d2081c060832d00761dfc07180090ec5038e01d87c9106a01fc07f8101011a0bb43d182e103fe169a066c165019900ee01d80c181fe040417c808c81170a4c12e403b81fa03fc0db80e303aa03043ff808b0ed205f43d8803b02ea14c4061403b818209340718247011606b40ea87ff02fa1ec43b4810101fe02341368259041e047401d831903dd083e126810301fe091c1288241025a083c02583b30dbe049c00480650bcd05d61268247035a040c07f8251048209740ba812d041e012c36f806507660e8c1d443b382ca207a1d4c4fb00c10e8e1528293109d05d61e1811d07ea0f5a060c1d501fa03fc0be80c101860744196817482fb0f0c0be836307d105d60ba82ed0a1211ba1abc2a30519038e08080ff01c506de4228081049a03f407f82410202023404582ed03361fdc3d3876506ae0c1c05181af036e06542b0856717022f0c5da82e1108e0cb405480c302f90d5e04083a3020603f407f83a905be169c2b4819703a2004c060832d0a620d5c39d820700121e02157c6c5032d07be0be80fd01fe091c12081ee82fb0e8c0be41c9886e304a0bdc43902f505c62ef804d970617fa01dc3a307660ac4120801700e601341d1824d0206091c1d9825104820abc0b8815d0076206441187f30f3e1df4287816d0c3e01943b0403b809a05741d183b3055e1c4c128824102e2052408180ff094a0724279884710061edc3c582a502ca00ea279c1c904a209040b8810301fe143c27987990eea059c01dc6710076187a279c251048205c408180ff020214340a186710c8a187c2a9803b17021de43868126894b0e8c1d982af02061e0c42087fb10a61eac154816d0c3e01943b341c989e61e9c0e4884687d30e8c12383a904820fa21aac3a301fa03fc1d480c306aa1294609452781fa03fc12382410c9d1436126824704a20904293404d820603fc123825102be1434026452782d205b43f9450f85460a9c3d341f383e6050a286c251048e0a740af43e983da0fa2284c19b011513de0b28126894b0e8c07e80ff07520d5c1aa84a5018113ce27987b70f32059c15183a089e70a940e483a102ca200a277c2ff0606095a274c9b1136a0a8c4d744e783c6077c503433d89ce2d6419e8a4889cf0ce419b8a5089cb10a41e083d686db08cc1b644e1877e209a0e3c26d0be506f60e381bc89bf077435f81fc89bb01fc28044cb82ce049a1b8c4bd07be1cd4254838906e20d5a264c113032d12ee35d80310d8908e604080090411034e1c080d3047108be090811d033604b411741d7861a075a25cc4b9142a283419b8a0a8973306419e833b15510dfe1bf8aef143e0cf456f437f86fe0cec19b8a1c86ff0dfc51343778a6614d20c4c1890ae507e614f8210837707e40dd8576842b10a41fe83f9042a0ddc26044b7886a0bdc1734323896e097a18bc59d181a0662143c32305220c5c14344b784c20c8c17444b582ca05a457444b382ca05b458044679806119a258c0231255060603e8180873301fc1cc42c3805e0b0a03bc4e900ed033e27180ce895f05942a344a7897a129a250c29f0501126e0b0829f00e5101e203840c893312f460b4497836a17fa24ac42907a5124e1df8b02891712f41fd4487814a028a23ec2a3016511ee14f820088bb162c2c78bab17ba1b5c22e8bc888f30b7c5cd8268881b2e1c5c08267081a049a18cc3e70631088e1f3822288eb0c340e082df0b3e169c5c0856908ba1b5a239c44f07f511860b3814088bb066c0c8811f025a04a20e0c30d03822f220a0c2d70336065c2b08563170215540a0812685af047c090812d02920b5c093445987ca02aa22ac43108b9) (q (ReplayFast.packedGroup 6 0x282418683e9123200a40fb83d98012224a087c10f0b9d0e06014850083b700d41b4874d0d5a076c211850b07010f560b382a307aa04aa0dfc161029206fa1eac4ab0a91070616d843307460dc417681d1038106e614481b8876b09b4272428b840e0dea0e5c1ab17de0c14145403980720ac20dcc14903d106860d081cb143a0f0c0e48a5b037228ec1d98a2d03be05040b2898c8713135402a41cb941606840e5827f860a069413083ed08a106860dc8a59143a068451d83b3148e082e22e845b0bd21b320fbc6510bd215020d0c89d1416287409981b914b228ec07d854b17561b5c0d08a570be609b40eb8a4683730f6450e8a53041629641da8a3b096e295c04981b500261b9c15d8255007e0ee41dd827f065a07dc52d838907aa04b41e780fb082a15242a58a550bd6110c26281b908490f5608f811d034e123c1fa83d48417282c10581ca88070ee400943d98676294a1daca5301260be4130829b0532119a105c25b14a5072e1df8a56837b2dfc151849e814f0f0c12b8363086e12f424680a706e211541ec842f037a082c0e5847f099e01ea1c3c28904da0d5a1bec2c90a110dae5ed812886c30efc520410382d2040a177c0810892113434c42ab829e07e20a3c035028d0a061f2828105560e1a10cc1e1032d062e20183b502da062a0e1c1c312f1078e0f18afb05de28aa0f1c3610432078c59843619472077c52842bb85f20b9210cc1e103ba2c4a0e1c9f100ca23da048c1c3012103c619684a0809b00bc0b283530bfe013407881fb0a9a08642cc8501063e02541be836101ca0aec29c808109690cee21c801280b70cec03f81e300b611ac2d084c30aaa0dac20f43438712017a1a0c3430681144e277807a8a1f0a24021432380460194191450d861a15d2270c02b1209137e0178500874b06d40ee83a489770aa42e08396895f0a9415c44ad836a077c02644a986c20aea253c2f904a112765ee812687030e04072449585a201d20dfc07303d20a7c0df41e987ba07a2215c02d02ca030a1c5c2a702d2120a1c3c2ad03a90dd60e88702858300d41604341868207521b9c42b01050c961c582b084ff0e1c192837506e609fc61241ed804e07b21b8c37107450d6e03e84ba845b0024116421587ba08520c1c07f0305054e03f8152866b00cc19a434f805a127207ec02901f9089e1138206810b02141ad42e9869e0ba2142c431050911d6016864688c700d40a143d7878212521adc37306b50c9619283d688b7020423a41c1810207020dbc0350a51005634b829d02ba005438583cf0fde047413081b704b9102e2f3812687d30a742e842d585aa01d205ec03100fa077405e8b8a878f01f40ee8102871b0e2c1c68414877b0efc58742d9877e2b8a0f9c03503e5011e023842d007209c414c82d8874b00b42574229871a08a21d1c433097a0f7c22d83bd078e17ca1c8c4ad071212a21bbc07d09bd0dd61b9838718350ca61498c2f01150bae1cb816906ee154a171c43905d509660028167171a132a0fcc1651746177a0c6c0090a01012e06d804a81f706d409440f98552093c0b685490a9e102a07bc00b0a0102161ce83a5010903d6144853681c70f9c37a8463178e0b2c12c407988660f7c253405f87820e8a024c58b178216242ca83e905c500860108812807f10ec00940218042207401f877b05f2010614e8260807f1d7c01f8005000603e407b80fb00be09b400d85150a320104144804904c1017e12f804980420be440e403f8042207417c803f0ef62f1c12f8261102e09b414484890f3900fe07c80fb0012097c136801b0a26144427a85850052099c0fc881680432034040875f0f3a0084176803e8043204c010879d009200bc01188170ef611e413684628093204c010805f053e0aa41528821102e0f9437a877b0012194201fc049005e008c01f40498042204c024805f00120a9401f405f81f603d402f8c0904d5012607c80fb09ea144c363801a808f0b54168825c807f1dec5e388168043008401f87e30be6138201fc02104be097401f811d0242021c04480f901ee03ec30582d1031a01e201fc75f04be09741ba852f102603e407b80fb01ea011c01f860b0c1e184c131861500720e4419481d4807f052414480490ef601b43ce402184da1fc407c80fb0ebe00fc28e85110042006c096813300121f8c00a877a807f1d7c13687f10a1e204c07d80e30fc614bc286812d023e066c40681950ac2159c5c38267053e00fc3ce450d81f203ec286812881c7002c071450f84da1fc4293875f01f203ec07a81230a1e006c000805d0f39143e28788128a5f020440645278ebe09b440980f901f60084287c5110b0a099c14f850f0422205a287c813054a1e72286c545004114261ba81d488330f0c20c42df861a0b7a01fc58d0a36142415282a9102e20841f280f701f6047437a81490ef6008c004803e8a1303ec07a805f04ce00bc011826d102e118c3bd44fb83ba120a279c0030002077c360418f87ba0a5c0ae804f031e0ff2277c137023913b621d86e487570eac60e44d98b1a16640a844c7805e1c02116c02300ca08b427a44b58ae207920dec20b03790d6e1c382c903a90d1e26c8389071a0b92195c32b091d0a161e1835a84b30f9c1078259068e0a12122c23b048a05ba1cbc02d072d1296152826685d30be45fb83bb050a) (ReplayFast.packedGroup 6 0x3341f3807f125a015c54c84490a0600244554211819a2a4207fc4410db6108a048c07f05da0b7404840cd86aa0332035c29300d60844196829f01fd0d3607080a2857316345e182de852f0d3421d8bf681e303c417040cd87ce033414b80570572242448a80b9083e244215cc3e7019a0a5c02b800d057200fc22142b987ce033414b800d00ae05dc20f83b6852f05dc4de890700fa003402b85011392153407d81ed82662202066c177019a07b415c829700fa00fc4af429787ce015c0b2820d052d0ae615583a700fa00fc46f41ed87ce015c066816502ee01fc10681ed052f21d41d2887a83db03340b2807f03d903360bb80cd052e111c4a5887312a201f415c84ed12a5111e1f38057001a116c21d8aff11a22c8403e8133088d0a5e1f3805702ee01fc226894b10e6255c09980f7052d113603f80cd07ce015c0bb800d0a0611342198363083f0f9c20f444d80fe11345e582b908a511461df8b1e855704cc15540c388a2030a22dc3e71796004c191c8d102660c8a229c449164911460858208889b03a446b84498b4e163c03f82df8d9a17a416f4447836a0db2191c95106462c72221c9d106b627d2220caff16422c7c0da85ec88472bfc59083f316390ede26e855908460d6c1db89d28847275c17889fa864f0c34193440380620eda1b1c3bf11aa271c15c8b22852f153407d4177804a00c40158906819b05dc1b180cd02ee0f9c6198c13057e0a5c25183f908520efc5b08b0f165e02e45ad40cd82ee0d8c20183e7019a107e14984158852115c06b440387ce05dc61983bf06c62d8458780b9165d05de11e817706ff0034005887686d30f0c1e08b5c82ef0da411e837f02ed0f560a7820886ff0f044b483c1161a053c1e08b0d00fe08244ef4369847a05dc1b4807f06fe0ede26e854d0ab2132c0858bbc86ff0dfc4df43a782ca07b21bfc2b911990da6012802b12150d561f3829482ef0d54595835502ee0f0c1e08b5716a602e45854355880605da066cb2d16ba277c0668b0c857304cc07b844082ef05dc15c433d877e2dca15cc3e71866080e1df8b5483c700a40068528809304cc07d401f803e0f041e181a1083e080c1bf8049144a288450d8a1f084a289a024c3c10786012451a8a6f14ce293c5308035066e0a8c0b3827d03e60ae42c940498782078c19e835514d22974024841486ab0dbc1868a6307aa06d451e433d946228bc2128a3683c70f045158a51067a292c01a84c5145629441e08a4b02ce078c1b44203883e068400f83c107860edc2118203077e10bc51142038342007c1db83c30782107c2118203146a299c52782a3034200d41df82e514d5080e0d0801f076e0f0c1e0841f08460e9c2218203077e10bc532420382ce068415183b9077e0dbc1868a5f06e207441aa8147065a154c03c853304050dbe0b382a3006a0dba221c3bf146610be18283a2874f068400f83b707860f0420f8423077228ac5248a4b006a059c51c81b50102151c0e88371074d108e5018a05142628345048a0f006a0c3415181670d0a2dfc2ae82890b1210841fe855502922ef220fc403003d10561df8a6486ff28545098a0d14121094507436f96fe09342c4810b06dd0d86014803512390b9618285f304c209b4144828c84cb0a8c10082ed04c90b8e19b8528854305240b08462806f0c1c171401f803e0a84501827f006d08de5c08b87099a0f8c0948127035e05840348237083d0b4e14f852085430a84172801f039209fc0d0837f006a10bc19b82db06c202040ef83bf05a629341f6829f00e6017c0b08452880f0a24202c21504c10a8617281a1003e072416d84b9054228121f6c68104fa0bb42c9852504bd0a8650380810392285427382a114220bbc0cb846f0ac6111c2d742a1940e10c41508381851205fa169c1a105a62934532835514650b9600f81a103920b9419d8a63147a0fb421883ad14ba28bc0b382c10aa6095c524417d82ce00d40be437f877e28ca172c1c90342285450684391412281c1d68a0f140a059c12b855305810ae65c0810b09950a8604084e7173e165c5e086cb06410926281824884af059c15181db8a66101a0e3c31105c9007e00f8895003e289450181a1038e287c0ed837f0016286c1868a19142e00d439d41db94060efc2028a22838f007c50183bf04b6288a01bc3bf1445007e12b801f1426068401b88a31486298453783370846002c040817f05120a744938029175100de12d8422803f095c20a801f006e06840e3804983b60cdc2f9830504da098444d82890091076e19b85f3060a09b41308289001604cc0ed8049861a012436641db9472020407d829d0a9a0e0449041c794a222945228133038e075a029c25f07ae139417f86b4806f0b6c01b81a1077e29b41698a4d05720c34212829f0542299402f806f07ba01cc21484c300a6136c0b0838d03b628ca00fc41508860fb400f83bf1141007e12a82f904c209b40058133077e290414e829b01f602342a680a50a2e007a221c25b147a227c099800b01f6153428b85f3060a0984136829b053a007c052808c885f0efc536442585460ae220ac257140a281c50a84ad1305095e12b8415080a108e1df8a6a882b095c0d08415080a0e9e1df8a4d14820e9c18683e9124a003401481f6882b00fc20283ed877e297a12bca130342095c5068a070102))))) (q (q (q (ReplayFast.packedGroup 6 0xac208acafd02ca2cd43828491082e015c59c81c50223162460185550a9e0aa41cb84750e7a14ac207821b029a13ac0c481e4821f022c594410d8546104a084c503020d03ce281859b0825033e1538c3e805700fc01540cb89ea2e040da810f01f501260a9859280570124015800b0196220408a811706ed032e024802b0016220a05ac48d050a058c23f4049809200ac0058003011602d446888ef02ca0e940ee88fb028e155c5d58baf04fe23e205ac0490056002c46f406796422c741e18268809300ac03380cb067202d41528bb30092002c46980a911ad02d615281650169032e045802b0016233c060c115022207e205ac1f3063e04242c98b8109ed029e2d385690b3e2e0407d810d0dad019e033802b07c6002c0018bcb086e236c46683a511d501a6065855501e5019e015800b0116019c02488e680cf002c47140498182164c5c08111049d00ae056808b009201a41d7802b13ce274403e84691756019c4fa8437014e1b944f840a780fa140c2c787af0f660a8c1248b7f0af214a418a82bd06660cbc1874067979206d42f681d1042227ca015c08b00d20ebc0248067054a00ac03e80b48057033c024808b00d2019c21b80d5035a09b421b80ad014e00ac19e40cf819e01f4034804901160ebc03382a5016b02d457f417789ca0f5c09681cf091e05dc09340bb854a2e1c0c080b784da129205ac16501762f5c03180b5016e120a05dc5530b2602ec5f240cf8092022c0348067075e033c0d6826d075e13d415280d5086606061e084e507ae10a40e7848f081a05de1d583f0819f13d45c08469175602b424880cf02ee05b459e81b50bda2dcc2198180819f03640d6831509ea2f5c28185c70b360a945ba816d0492131c031840f057a0cbc067418182ee05b459e81b5179217b40e8837116e505de106812b036a237a0a9c16d054a2e1c5c085330aea11b45da41078b1e166c0a84067875e2ccc03e846909ea2eac5c0810716d210dc1e183bf16ce00ac5b28067083208da083c07d036a0fcc2f68b650db62d9a034c04900d2022c19f810700660ce4193815305da0efc1d189fe820f041c09fc33f13d9041e4e7835b138103a628180998b1e169c16f406981160124163806880cf09b42bc8541053e0c1c04c83cb00cd00ae1e182050b8a00ac27a82a902da10042bd840d035e0c1c2108313090901a603f81ff0b1e08142b385590a9a00ac05681c102ca05dc21585ff025a06bc08380e9027e10a427280690132091c192413f966a06045b640e985e22cd40748b38820f0f7c219837103a204fc0a4810709160bf42148b3483832bf40e083bf163107060e0843306e212f458d81d117621152163c07f06720b1a179c2a904d305b40ed40e9861a0ed4134404981d201244ee421d877e2d9a05dc0bb063d03a60458049075e2c2c0b283c71655012610e80490116276c14e80e88307054c17682610512060a10ec04901160872178c6bb03022dc210ec02b09ba0a7410e80e981d20982024c049085e080a024c08b019a0124485807f09ba140c2b3859b12ca03044b480a912da054c17683a312d606144ad423d877e27aa024c049085e0efc4f04049811608f403f82330a9a0f7c02b815305da0e8c1df8b2f16c20124474423d80fe08cc10ec56700fe0f7c0568057169e2ca40c28bc9169a0744108c43306e103a61768152819b00cc01582f281170a5c066808b01d2084418d8a0c8423033404589a1047a08741f3807d074a0842074c21d011603344998027134208f4458800900ca0bc40748ab285e308740b280cd01160d6c24b8a0d0a9a088c05f8422847b03340458a94843b022c0668a888423015c55940cd86aa107c14b808b019a084410e83e71246263c0a7805714c206d40b8421d852e28f2108c0cd01160a5c5174209861a11e2045c23d011505de154813182ce00b410482db0dfe10ac27a83ff029a08742e3813117ae1cf403b852a81170bc4045817707ce0f541ec890312320594111829f125a11dc10843d9883e0f62137c26f0b0214ea1ecc08b02ee11141ec8442888b05dc0458081140d110e1ea81770116260c17886ff0b1e169c03543d5811624ac04582f107aa2664541802301020edc111829f07ce15ec186805715190f560bb808b14090bc620f808b02ee2822045c41f05e2022c0408177123d0bc620f808b010205dc51489890556226210fc1330499022e20f808b02ee240448e802d02ca0834438408b883e05dc045800d029e009c1ea85010ab211ec4c886db077e264a045c00d05e205dc4c380230a06163c2d3808b05be09b451a82670152087a178c17705e2020420f89211316003411985591456053c2ef42f185e2107e149831885e305dc51c42db805a05942224103805a040a0bbc2db02ed084602b893482ef0d5410880cd02ee0a56481800910f905de108817700fa033414a83a501d20b7649a8009116903a621b83e701d10a5610880cd076d08461f3829502ee0b74066841f09ba1564108835b05e2110c0bb81dd019a107c5f14211819a107c1f38057019a2a3403e82108887268c05489a68883015c4d342dd82ee03344ce8a8500fa033416e4423853e01821d4c29f07510b761d282dc883f0094015890285bb0f9c16e43b79256002445442dd80ae2a920bbc35502ed0846281844882ef033454a81770422) (ReplayFast.packedGroup 6 0x2664017816d09b209942a685c507860c1c5da840f035e130c0f28485086e2a3a03bc1db006a0a8c04081ef02f205cc0e281e902ce0e4c02681bd07be11040db84d9084215342ac85ff177a0e5c0d981b1029207ec03b87ef0c3e0a7424a41bd82ce0a8c0de88b70012014449b41e9854629fc4cb816907260cfc54041db83de29dc0f7816703d211dc55683c303b6154c4cf839703be072455741e98552267a0f3c30d03de2a1c0e2802907d224aa0f2c1ef150e0cdc1518999005e0fb20e7c16900ca01840a8cc0317ae16242c98150809b00d402683da838b02040e0c30d04c906f625c84fb003d06ee15a859683730ad42ab41b7854613642e2873c835b077419c8482833f0c3414985d0832b002407440db852605fa049c255012609c406d81d506820c4415d4193855207120c8c2930d2106261828040830f147c030412582ce020409240cf819e0fca092c1b50a460492067cc07019d000e24b800309fd06160178029121d06065568a8701722aaa0bbc36d0762173a0b5c0cf0b3204aa0b1c07d0431054e5c282c0829b00d401881a0828f115c1bc83fa8283008c0168938827f26c4002899e827b05940a04003836a000c0b88149045d01260248294826322ec004893a8097156c02582d1079104be49b8009116d04ae2a6855906bd04662ec842a822f069c08f4115805200bc01a89068223159c2ac81df0b69043e0ef838a81ff10a41ee81e907f2056c26040f98016100a029c5f300a503ce040820a81cb00cc1b040db85220bd2002c105000903661df8b2681af0a9c17540c3806601fc07940c1853a1a5c130826d05da0822053c29f0499019e00581330102019a03cc08103ed019e10685010a8615342ac85670252019c08981910289019e08c813d05f901362d58578805701cc15081e88043008c4b24005811600ac00f805100420014024c00b001a21ba010c005009200ac02680210182002c01f88d080430304010800b0006000446b80a904fe0d8a010c003014e0c3416f858d0041016601f88e4809b0014060800500162332002c0050092013404083bf007e10bc4f9404d809a0014024808b0056007c02c8067018600d427a805900f20f0c0548257067627c2061c9e706a208d411e4067877e270c08a89c680b3022c02c8067067e01e601a85010a9a032c03c4067827e0c34074802707d2243202cc08b1382016419f89c880b306d418680cb03da04a41b5854d04ee0162026c00500920134040803f13b90136002804d00cd01e64478133099627ec36d823e80cf0cfc4f1404d80920134002808b13b600d4065404d937e0016024808b0056007c2488079000a0134061803f11de0aac4b88051853a1a5c06d827100a1001603c8049011600ac0728067000a035c07c82a5067e00fc1df82e516f1035e06b803f01b205b458e86db08a1036615281b508ca154413685f304ba0a74029832281af00fc58a4067811600ac00f804900f2039406b80f9005e0a9406c84f5060e1a3c59080a900cd03e60458b1b06762c5206bc46501ae137c06c854d0ace0c1c34780fe81af03e41f980d7162903e60da854d0a9608cc5d585ed032a066c01f897102222d9a072c08101f2043c01782a5035a137c06c84f504da1534184830b17ae03940b6833f164a1b6c0bb40e5841a04ac031806103660394162826e821f0cfc58d40f981020c3415c8021836a0204248854d0ace176c07d812b0dae2f24238812f02d6067c27181e70042045a03cc049021e022c07c8079067e034601f8b5680f3059424b854d0a9216642aa80d108c62f940a483bf03a201e401f8b5481f300b404085010a9a125c0a380f9026223ac1b481c882630a9c0984147867e2d3a08bc56f0375045617b86ee821f043c0248115007e2c2a08ac02f0056020426f854d0ace045419f8b10822b020424881b507de03ec1f98185179204ac0cf812f02d6079c0108b0d0ade1b6c41581ba82230c14278410f81162c22068c03f169501360b282a5018601340d9810f0326094c24184a901a1043e0db82db09520f6a07cc1330855030e0b2802d0102030a06bc4ed162d01e639a86b709310126087808b0056007c02484ed01f201e44e88aff01770a9401784290782059420685530b26044203cc3df00ae0f0405d866f00f102ee1e0802f054a19bc05d85530b26035c0b28111828606e404a40d7854a2c1418680d71196058410f40f9811600ac00f810f00920f04337844a809301244e989cd067e04444e8868f060e03e2088c9d313ae0c3407cc36f137901e61df89d480930f7c0888179022e015c0248b3d06a21a3c03c811480930f7c0b68049028e03e459f843b0d1e0c1c25d8375037903e60a985530b2611d4067814905121fbc085842101f101261968351098e012459f414795fe0d4434780790925045e1ef8057005e0a9408b8165028e2d14286830d0b1209342aa810b0285051e21783bf06de0c345a34117960205b424982a502e62c1418682c30dc20cb403cc735045201e208ac3bf16850446217844a821f022c015801f021e1a3c1838afd139e10ec24881651652273c06a8b350e0a0444135410f8116273c087808b0056045459940b5878602d208ac11515fa059405486db16720c3406b811702de01bc14f821f11b9045e0c3824b06e60cac27240d780aa01cc06b84d10592)) (q (ReplayFast.packedGroup 6 0x164c5c386cd04fe269a00cc011133a003c00c805d848e267a00cc011134a26644d4899d001e00d419b899b0102077c15a82ef0b2e155c23484f3037e0b02008c2430022006454f405b80a2007a00cc01114ea004400c842f154e2a1454884ad04fe2a9200cc0110032022c54e8a8502ca2a44040805b15420a9c0d68a090022022c54e82a702ca014449780771159016e0088a8500322a8c548808b153a017402d8a0880bb059419c81dd017a01a45f2405b87c602040458a9d02ca00bc3f387e9015a02a45528497036a15342a4854b0a8e0d4c05f8555175610a40e981d902921b5c1fe819d053a22b4069892e803b0a6c181826080330044548801900222a9c19b8aa3150a01740ef81b8803300440f78a9c8023090c0088019003a29e454a8ab500b62aa4152821880bb0594160405b801e116455984ad1511006600c8a7300b60a9404b80190022020402e8a7f061a08a202ec011012e016c00784cd01020a941d182ed00ba080204bc019150229cc02d82a5005e0cdc13e8597003212bc008843f06ca020434082ed0642077c538405b803229cc00c801100b629fc53b8081061a003c1f28287125204340748009114d016e007845914ed00660088019003a016a02ec3070509016e02d824900b62a6c01782a5001e0cdc13e8593091a2e1c05b83d680b70a94040805b00ba12bc23b8165151d017601782a5036e2ada02dc081086200bc152800f015608d426c8a8f0a9a059427b80b5025a104404f40198032004400ec4330499006e239803c8033004413f801b1526003c1e083e515362a0c54c805b140e09a400c401b802209fc0b68081001e0e0c119801b01d20ae42a68497076d006e55b8a8d05ba07c200cc00f070624b4186801102fe17cc13288ab05aa084c15680650c69004600c800f0486004453c808b155202ec5444011802229cc0088081003629fc0cf81b314ed006e00780a90031004600780190116006c54982a5005e017408380a90a0a007418680af01660b0c144801f065a0044541405d8032022c00d8a93001e02a404b801c803700640078081003606cc054801c8037006c04080190116003c05480c11559006e04080190116003c054801b0366007612b800e803724c4556802303b601e200cc00f0486006453c8a89048e02ec5544019842a092c00c8a71150229f453b81df054a0cdc0dd831e8033003c11282330102006400d8a8f155e24dc45b8165054a01da00dc081046a07c4543401983b608d40974007860e06bc003851109f2300c032801904c6007400d8123014a0d3402e4019835e008c00480070a22019403b822d0246038424380188497091c0074215849609ac10a800e84d7090c54a421594e608541238a92842b2a6c00783c5054a00bc19b827d0b2610a4206816104a20e2403982ff06fa0852134c29f0e220d241418265851e0a440eac24104e6075212bc0bb1519092e00783dd048610f45e54249953612bc54c4243807e090c53a8aa715222a14256833b1549090e1218297001e090c0c8824785261012121c24706760924121824a849b1b94007424b894e05b60b68a868493129c53b424794e62a4c54180bb001d090e21d823f81aa003a11ec8d311ae0704467423782c2090a078c29307c203c412e4097812e02ba02dcbeb061a0a7c02d4235854a06da0d9c2a5061a06cc100403980e601541c78038846700b425840f184c209b417680f082970ca40a5422987460bb410040f18a0615e42d380f0818b0d2c062414b85260984176814a844b0a742024223853e088c3834187805e2c1c4a5833700ca061c13e41c58546071210cc02f05c9064e011894e82d3123c1eb4103805a086204bc28907be1052031c081005a13d45eb86ff0b8e163c15481690206064c207809700c5071e1a281c6822715642b381970226051210fcc35073e09ea10dc1df0433140437485670991008628084df0041084601a83cc841f02041c2414b85c20c0c196828081a701940168077028601740a580d283b7076c457420d863a2772105c25b161d0826006800b10f1081603f8081147107fe1ef8433074612f41c8820e83fb00c403e8be103f907a60ef81e88123165c296809083f70efc59141ed9602109458241e9804e106a0f3c02906ad07961dd801283b7002449841c5805200242944077804601da0dec2a3018506de34081b385da094203cc30d00f104364cb80231251031e15482ea8023156c2e180c6801f004400781ef1556129c4d1400f8022003c54b41018012060a007c011156200444598081151607bc5558a7b0202268c0b2804d02a21364295854d001d040600881ef15560a944d1401180220404541403380660602080c101006a0604008810d152906c626c8558821b04040088035054622ac5398167133605440308065125a1a5c14e826d04ce0d3c2c481490b2a156c0868a06820300440f78a92802304040f78011150e0604017899882030044080803503030be4130838704bd04060f7801114ee04044cf80df067605b655784ad155904060d0833b030101de0048100802301dc5448a7902ce07bc55482a3116205e40b989a1002201f400f8051134222c449980650c3e125416a825c8023059c01a82a309b201342a685590b8a13dc1f98397081e004404b822480ef01dc53881ef150e0a8c04081e7151a) (ReplayFast.packedGroup 6 0x225c48e8007145d01c6090814901160b5c05781670ab227a40728507132101a608b8b1480cf019c2b0856717022f0c09384fd0316039458e406785fa065c0d18a2f04b2297202dc00d07ce02c2014c2070a25004e0948127035e0584118400d80260054009800d00320be412f86e7059e0cec12d81e5003a00a40ea834702e6016c0e381f5011a026c077823080b70a2c10383ea80ab0cd42d281628027004400682f904be09b43738289002610e414982990082007412d802903aa0c4415d832d068a007c06683bf00b6015404b810d0415016e58c8b3716e202e45b6405585f20984144825504da096c253891303ce27e2014c25504e200740ea801307720be413081e508520e3415d84090685006e039838f00a9005e02381d4801b01dc0f7800d0022006c2f9827f031209b400b805b163a2c544a88b0b054600a4172405b80b6020403380d3010208f4099800b03ae15e459282a31635019e4a68b0916220dfc01480ca80b72bec57e81ed160d006e006801108a2003400b805b0022030c06c849301020efc58c895516460cdc15181e2801b07bc00b800d0022019c00d8b3316d6279c5b281df095a0e5c5b4855307860bcc5a5401b80d203d42f9817f04da0a2400d81df00e2059c12982a3041901c65a9848913e1006e59e8167003501a65bb8b5912fa27dc0b381b101f9019e00b8173001a00440c480510406007c0fa8179067a059c10e82a300e21b4c0ee8b408037257c46f80fd02662e8a006c011002e003418285f302fe09fc0c4826d0512012405a801b00d203e44e78067110d03e607c81df0102040a07cc8dd0556257205ac0970176164c2cd8b870a0a02d407c83570d9a27ea07cc9cd03d2242a05ac59b0a0a164c5c081650bbe042c0934097812e09441ab89fc812f2d8c5af89e5019e2cc2006c3bf016a003459b89eb012e25ca006c0f9066e0434087800d029e048c4ea89f9010205f2091c33702ca02ac38381f2821f258c0558912821b2d6c4f0810f165d03e65a48981012e280205ac0f90169006e59d89ef012e25da00bc047003a07541ee80d5085204340c48017071e0154122813b007a113c39b83fa802f10a41ee806f00e6005c09d801a821b10a406a83dd044a10f41c482450e6e051a061c3bd0021016e00883bd08a208940fd83bf16322354151800b0186016a07cc051003e053403f80f911fe23c411a888c81f3002c07c818316d903d61df88f913e60aac4bd40b5844a014400f83bf11d203e45ad409781020e9a04ac03502560a8c2c6859901ea0252042c337022216645e1821e80ef011c05a809703de00640568015003a01dc04240e195fa252c4658101145102160bc807502e602144e18b1511a2254458e82a500ca062c30f4085810a03840868117929e233c00389c0821b02040558337120e27140e2888081c326f457e8705119612cc0c34085960e272c4ac800711b101de00a83dd0782035421480ff087a0a2c144823b00de135c260829f010a01541fd8161044e08ac20680d30b2609e40648b15129e233c4e083b300ed02d604b81ef003202b400a8b13129a2c2c58488cd005200244df8afb0102083c1718b0d053e0f74214806f0515025e05681ef012e02d407040e592f223dc52e800906b201f428040e1803a02b400c80e1002a01240b980e5021a077c08b8461025609642c6812d023a07340a4826d04ce0d3c15189e6822f2d9405289f0821b2dac05289f6816b0074056801903de025c0708015021a02d208ac8e112c22cd40808a3e821b0054024817301ca02040ef81110a02118409e888b00122442072c015009205e438280e502ce04ac2c6859904ce09b412e8289092a1bac30f89cf12ba019446e40e593a6029459a40b580920394040810d13fa27bc48b8891016a04aa086c0a512ee001c47a40e5967602944ec40e1802a0f741e080d5085210f4145823b00de135c260829f00aa0fec0b08149081a01245f840b1852602c2056c5f30dc60f440e540978032005400e80ad012e2d645a588e51656259c5a9800903be059c0be8259025a07344ee8179041a05cc16a803a812f007400c80ad002a025c07281df010204f44ed8885121603844ef40e592b62cb4594802902560cdc2cc84c7139902b600a83dd01aa10a407f828b087a0a2411d806f09ae130414f805507f605840a4804902860e842ac8b29015a276a04bc019002a25bc4768b51012e00a4004850102562d7c4f283dd085205941458077053e01ba003c081004600240bb800703ed033606680e503410386004817c81a704540c989c0818300240bb40bd93a22cf40b58b3281770cdc5cf40b7830a063448740b580520632059c18d06b102be0a68144815b2d2c4b288e301020b9a055c02f010208d2052c165013f041c5ee8505024e17642ef409796b20204598408b8242047c0a4812d03f101a610481da80bb0f7c2134049805a084200cc139022d004600880191342012421d805c809301240088019134210d402ec23f13390126008899900222674007805d002226a4008801913422674007817b134e00d44cb82f90dce097c4cd828904da06d4146849b02a500660088999132e0064045813f006a2674007899b010202a44d380e90182012200cc019002205fc0348293133d01a600c85f304da05fc1448011135226744cc8337173e))) (q (q (ReplayFast.packedGroup 6 0xb40c04059918a01e40f7805880f3002400a894480ef143456d404380ea29dc16c807514ee010c55e407595aa015e02d801500ae24fa02dc01500ee2af202bc05b15c62b7c55e8acb010201d457383df00ad01d601388bf0012011202dc25b00b62b7a021c189127e0b340a780430ab201d40a2405d80ba10b40ff407580ea10bc5734043831224fc0a780070a36062449f88bf0702010a02dc8bf031224fc004810500b62b2a03bcacb007e0794373825504b601dc1e7822080ef2b9c0ef82cd127e0dec45f8149028a156428d86e70a1e001a02bc057077e01da02bc081127e0b3445f818d077e015c53b811115cd015e1df8a77002a015c45f893f059a06545724077802a29da03ac1df1595016e003805f157a29dc04085010222016c573407185662b62027c04f15aa0a9c56c404f85520a945704007807a001c0568010800f21fc4d7803d135a013c4d880071366002c03889b900f206241b3407184fe00f2027c0db007b00f4025c1ef136226b4025800713660cfc4dd83bf002201a44d5404b937226bc43f83bf002200544828009009607bc4d8404b802a001c4d9836700f226b201ec003136d001e4d680710096004401e8007009e24144c2807d10fe02cc4d5407185d200f2025c03d077e06444db403d84b626dc0258015135e26c41b3825b136e0efc00882f90302098412f89b5051209b401e828c80db12fc0ad81a901ba085a011c02301e101a601a80810109019e033807d0102287a033ca1900fe2b32024c5991786012202fc02d005e2af202ccae3070a2be2029c25b094e26da027c04f130a008c48d404f804a1382025c3bf002100ae01a82e30a06140414f859b0ab200ac1448174809302ec1cf8c34801b0f74006401383ba00c4009404583be0abc2d886e8807b0a7c002403b85f606ac25b809d011d004e03e82ae801b10a41bd400580de00640028072800f063c37c804f056e0afa002c20709de05ba001c00d007e00340028011001a004c1aa8003000e2cac4ad89cd11b6107c57d802d001228e4102850306ba169c0a58b2c8027000c006805b000e2cac57d8b29139a00d40b2808b034e236c1ef801d008e005402b81d500ea256c1ce800900ca123c0c18a39007600f4268812d0752017a001c1ef002a019c0038045003a011c0ea801900ce001c006800301a22d2c4b389dd00b206d424b806502ca022c0b8854d0352052405f811d0a5604dc14f820d00de01ea001c0490102012c02981b50006049411789df0292004c00d40538102278c475896d0012046411c404b969e000c4ed404596222c2c58489bf119a06d4040802f045e0574060894c807307ac022820709dd004e0b08352800f00340028011000e004c00c804b02aa056402280eb0c45004e00680050022016c009803903de26f44e7800d000a00444e8809513a602a44eb830d00b6006400e804700a610a40ea832b0106006c268812d02c2029c02f4039801a001c20f800d000a004402d8013083a001c0338069054a029457f894b11962c14032850d0b12300c0308161007212ca034c00d000a004400c806700b623744ae8afd00ca00240b2801d008e075403a839d091e00ec029803d04da04b4205403b82e6088c0bc861e802700340028011000e019c20f803b00da007402381d500d2279c4fa8095036a004c029801b09a209b40b0805f053e1542034c005002203cc0408915111e27b40048095009a004c14f83c108521344240403b80ce00340028011003200ec034801d008e014c21481d504da0cac268808300be04b414f8bd309ed01a601d8067001a0014008801900e20074023805308520754136832b0036129404181610b1e04b424e403b80ce0034002801102e601a4023807500ee05940bc803b054a02540e1861e807725c45b288ef055200ea03bc0f3010201dc1528095009a25fc00488fc80ef23cc5b789750012018a034c067001a00140088019000e01c40348251025a0c0c08f811d0112011c0ab820703aa011407680c480b710cc18285f30dc606ac22f4007801a00140088015000d004e4fd80f313e1001e003806700b6033400680050022004c03b80a513a224244418101131101de0d08b3311ba257459c807f0329004e003806700b6003400280110026021c03e8359066201dc2c689e705be27b2043c99501e6263a03bc07d06b216dc05b888880270594009809f0341004e03e81dd0279001e033801304da016c0068005002201dc0368071094a0a9408385890b2a001c180841311a200244a84071962a03cc58d406d938603cc4e44069820e2f7412780fb1649019e19f800c8027016c066800d000a004400c825f04ba0bb414483df0532073402b8241025a04dc029806d033606a4043811b00f6134c0098077017a045404a812b07660ae459c401381de05cc0bc80cd00d2004c0e88c1100ce0c1c051401381de08c400981af0142153411783950b3201f41968b9f034101a6034800707322c844e180cf163901b6006800500220f7c02b805300b6023400680050022097c12e8299048204841fb83df0be6006417f8057091e0fd41e983b907220744029805b019a01c4006800500220974090825f02920a24176805b00d2001c1cc807d138623440368950811b0974144825f05da033403b808b017a273c1cc898880ef038457f4007930e) (ReplayFast.packedGroup 5 0x7bc00180430b6e01ac00c404d800a000c56b4019800a0104001801915ad012e37f80068083000c55d401980d200ba006c00500062b3400c80ad008202a4203802f03be091c006820700860524169806e8083001401fc003157d00de03c8a208043000c5674005800601340018093008600dc0028003012601dc0214005800a0be402080030126010c1b3803f005e096c0158083157622f449e811100120084025403b8a020074088802e800b01fc0018005010a01dc023400580fe00ec04280030032001c002816100e201cc00d817b07560ac41658168800b01fc001807d00a224f445e800700ca2aec042805b003a00bc160855317ae14ac14f8005009d0216174807d812601f40d08085000601da042c00300fa286a041c00314e901fe001804d002101ee00e802e80f301444a14077894e001a03ac051128100be56e81ef008600bc003404f809e13a2023c00300e900be01782a505ca00ac1df8a8111922b7400a81ef1292010c563804715ea01b601e8006808f00340a48007158e010c56e82a5008e0014158839b003608dc07f406b803a286a02ec00314e5014e00a8940809b096c0164039805a29d200ec003003a10bc015402983fe0a6402e401d877e004400e8019002e0d2c01c806d005203b4064403d806a0a8c0e7403784b62b24253803c8027004c0a481fd157d004e090819b00262afa019c003159100c600181ef008500b61df802b918a2b6c0158a7d00622bc4561801500662be41238043005a01ec575402d805629f40188af115b600540198247005900ce4a280091586009c0188af1006613b4575403380622bc40548af7010603a2015cadb15a200ac0408aeb012600b6029804280572314005803115e22b0c0158093008600d42768ad104362be2015c03115e20f0457583ad000e23140058ac3005a00ac02180f115b500ae0188af115861bfc2c7802b15f210dc03b8af680632b6c0268a7d0062002c4624031806e00cc575807f158600c40de846909ea010c5e08b8700d500ce56d8093008600cc01bc07915a2001c57c8ac303be013453e802d072e156401b8aeb010203dc462403795f22b0c0ef8037010901e65118ad1000e013453e8ac3118a002c06f8aeb00c62b6a026c04d15b501661498042809b231402c808715d601345118ad1158600c404185b706b2010c0c683551289013602c804d083e010a026c08715d6020c56182a300f20132043c03f00b30164003407b80d22b4202cc05900f62bac041c08115a101ee57c8ac30126010c041803795b62b0c1c580d709760cb401b8af680b30164575807b010b024c021408383be2b4203dcadb1586)) (q (ReplayFast.packedGroup 4 0x2600f800500060f04004800f002a251c05680990a0a15a409a80231235003e002800300a50006002800f0006009401680011182002402940018002000c01988c7118600c407340338002000c0048033002a251a019c01f0006026407385050ad204d401b803183820a4c023402d800600540984025800a007c001802500572b34569804b0131009600f8003004a00a45798063000d00a600f80e9006a00c2012c01f000a000c009c013143e01d4013803a8047007421e83ac803f001401f801f0006001a00fc01f0022000c55c80811172005449c814100120064011810900ad007e001800b8016001c0f7805e8017001c019801f003a00bc0128ab9010222e40058029008602ac00c402981e20062012c0050049007e002801f004b00cc55f401f803e00a40128033142d00960f083bf005600cc0c48939004a0c1413082890526010c02a819907320c5c0cd8090805300cc55c401f805e007c0218105005200b200fc10504ea007c1ef801900660efc01581a50db62b1423e8ac08053038c0144033806600c2014c293063200a40af8498806700d400c8007054a0b940164019800a00e4001801914ea01040178abb15ae05fc56480810066016201cc019000600e2020c019000629d4217802c8067077c01a804902250066019804d0082) (q (ReplayFast.packedGroup 3 0xc0c0a88035117624ec00b803d00ca00840308161003500260e4802e800b00440078019003e001400880031182002457481ef00da011a004c011001a000600c80110002001400f80090026000c57680ad003a00bc566843d03be035457480c7000d004e002800300cd0026002800300ce0204001800715a6002400184af00f500260f7804680030044002801f0002002401180030026007c0018029118e00941c18043006a04240034025803e000c4a38027031a01141ac802f003a2892011c005003e000c0154009801200b402e400980020044002801f0006002446088c7013214142b48135112a02b400283c10045) (ReplayFast.packedGroup 1 0x6002c0088015003e00440f78047000600041e18005000e01a40044007803e00440f780470006001c00c82a504a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18570 : (runProg 6 (evenMask 217) (s18570,get4 s18570 0) p18570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h50 h67 h74 h75 h85 h89 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s18570 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6424 u83 83),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1531 32),(R Z7171 u71 71),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u118 (R Z2786 u114 114) 118),Z3882⟩,⟨⟨(R u1 Z426 1),(R (R (R Z6736 u68 68) u71 71) u85 85),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1918 u97 97),(R Z7500 u83 83),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3048,Z5147⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6886 u71 71),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z2179 98),(R (R Z7639 u85 85) u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3326,Z5671⟩,⟨⟨(R u32 Z1218 32),Z7035,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2410 48),Z3619,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R Z166 u3 3),(R Z6477 u85 85),(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u32 Z1581 32),(R Z7419 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2840,Z4827⟩,⟨⟨(R u75 (R u67 Z558 67) 75),(R Z6790 u68 68),(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨Z1978,(R Z7535 u99 99),Z1978,Z1978⟩,Z3132,Z5263⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6937 u99 99),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2261 48),(R Z7671 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3385,Z5743⟩,⟨⟨Z1316,(R Z7088 u71 71),Z1316,Z1316⟩,(R u112 Z2475 112),Z3701,(R (R Z6124 u71 71) u85 85)⟩⟩,⟨⟨⟨Z269,(R Z6570 u99 99),Z269,Z269⟩,⟨(R u96 Z1646 96),(R Z7441 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u50 Z2957 50),Z4926⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6811 u68 68) u83 83),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u48 Z2045 48),(R (R Z7574 u83 83) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3207,Z5453⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6964 u83 83),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2326,(R Z7717 u89 89),Z2326,Z2326⟩,Z3467,Z5825⟩,⟨⟨(R u32 Z1430 32),(R (R Z7110 u71 71) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u116 (R u113 Z2602 113) 116),Z3821,Z6294⟩⟩,⟨⟨⟨(R Z323 u3 3),Z6692,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7472,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z2997 u114 114),Z5070⟩,⟨⟨Z724,(R (R Z6835 u68 68) u89 89),Z724,Z724⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7608 u83 83),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3264,Z5560⟩,⟨⟨Z1148,(R Z6988 u89 89),Z1148,Z1148⟩,⟨(R u48 Z2350 48),(R Z7794 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3555,(R (R Z5982 u68 68) u85 85)⟩,⟨⟨Z1485,(R (R Z7142 u71 71) u99 99),Z1485,Z1485⟩,(R u118 (R u113 Z2713 113) 118),Z3861,Z6348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6444 u83 83),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1535 32),(R Z7402 u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2797,Z3886⟩,⟨⟨(R u74 Z504 74),(R (R Z6741 u68 68) u71 71),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1924,(R Z7505 u85 85),Z1924,Z1924⟩,(R Z3077 u52 52),Z5183⟩,⟨⟨Z895,(R (R Z6890 u71 71) u89 89),Z895,Z895⟩,⟨Z2191,(R (R Z7652 u85 85) u99 99),Z2191,Z2191⟩,Z3333,Z5692⟩,⟨⟨(R u96 Z1238 96),(R (R Z7071 u71 71) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2430 112),Z3645,Z6076⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6482 u85 85),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1602 96),(R (R Z7423 u85 85) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u118 (R u116 Z2867 116) 118),Z4854⟩,⟨⟨(R Z590 u11 11),(R (R Z6794 u68 68) u85 85),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1996,Z7539,Z1996,Z1996⟩,Z3153,Z5267⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6946 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2281 112),(R (R Z7697 u89 89) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3434,Z5748⟩,⟨⟨(R u74 Z1350 74),(R Z7094 u71 71),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2480 112),Z3708,(R (R Z6136 u71 71) u99 99)⟩⟩,⟨⟨⟨Z293,(R Z6588 u99 99),Z293,Z293⟩,⟨(R u96 Z1651 96),(R Z7454 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u50 Z2964 50),Z5007⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6817 u68 68) u83 83),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u112 Z2058 112),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3235,Z5521⟩,⟨⟨Z1095,(R Z6970 u83 83),Z1095,Z1095⟩,⟨Z2336,(R Z7731 u89 89),Z2336,Z2336⟩,Z3501,Z5837⟩,⟨⟨(R u96 Z1446 96),(R (R Z7116 u71 71) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u116 Z2664 116),Z3826,(R Z6306 u89 89)⟩⟩,⟨⟨⟨Z357,Z6706,Z357,Z357⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7485,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3006,Z5083⟩,⟨⟨(R Z749 u11 11),(R (R Z6853 u68 68) u99 99),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7614 u83 83),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u48 (R u32 Z3284 32) 48),Z5565⟩,⟨⟨Z1164,(R Z7005 u99 99),Z1164,Z1164⟩,⟨(R u48 Z2360 48),Z7801,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3561,(R Z6002 u68 68)⟩,⟨⟨Z1502,(R Z7148 u71 71),Z1502,Z1502⟩,(R u118 Z2763 118),Z3868,(R Z6367 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z157,(R (R Z6452 u85 85) u89 89),Z157,Z157⟩,⟨(R u96 Z1557 96),Z7408,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2815,Z4757⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z6747 u68 68) u71 71),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u98 Z1955 98),(R (R Z7513 u89 89) u99 99),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3105,Z5189⟩,⟨⟨(R u50 Z899 50),(R Z6897 u71 71),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u75 Z2228 75),(R (R Z7658 u85 85) u99 99),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3351,Z5706⟩,⟨⟨Z1255,(R Z7078 u71 71),Z1255,Z1255⟩,(R u112 Z2436 112),Z3654,Z6098⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6490 u85 85),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1624,(R Z7430 u85 85),Z1624,Z1624⟩,(R u113 Z2921 113),Z4863⟩,⟨⟨Z622,(R Z6799 u68 68),Z622,Z622⟩,⟨(R (R Z2025 u71 71) u99 99),Z7548,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z3158,Z5304⟩,⟨⟨Z991,Z6951,Z991,Z991⟩,⟨Z2305,(R (R Z7704 u89 89) u99 99),Z2305,Z2305⟩,Z3451,Z5752⟩,⟨⟨Z1362,(R (R Z7099 u71 71) u83 83),Z1362,Z1362⟩,(R u112 Z2484 112),Z3756,(R Z6142 u71 71)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6604,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1655 96),(R Z7460 u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2979,Z5053⟩,⟨⟨Z681,(R (R Z6822 u68 68) u85 85),Z681,Z681⟩,⟨(R u112 Z2071 112),(R (R Z7585 u83 83) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3251,Z5531⟩,⟨⟨(R Z1119 u54 54),(R Z6975 u85 85),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2340,(R Z7775 u99 99),Z2340,Z2340⟩,Z3512,Z5865⟩,⟨⟨Z1466,(R (R Z7121 u71 71) u89 89),Z1466,Z1466⟩,(R u116 Z2674 116),Z3830,Z6318⟩⟩,⟨⟨⟨Z377,(R Z6716 u68 68),Z377,Z377⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R Z7489 u83 83) u85 85),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R (R Z3025 u51 51) u57 57),Z5107⟩,⟨⟨(R Z774 u71 71),(R Z6860 u68 68),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z7627 u83 83),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R u112 (R u96 Z3310 96) 112),Z5585⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z7009,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2375 112),Z7815,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3591,(R Z6024 u68 68)⟩,⟨⟨(R Z1515 u89 89),(R Z7154 u71 71),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u118 Z2774 118),Z3873,(R (R Z6401 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),(R Z6462 u85 85),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1575 32),(R (R Z7412 u83 83) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2836,Z4773⟩,⟨⟨(R u75 Z545 75),(R (R Z6782 u68 68) u89 89),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z7520 u89 89),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z3121,Z5224⟩,⟨⟨(R Z904 u17 17),Z6932,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u48 Z2254 48),(R Z7664 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3375,Z5723⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R (R Z7083 u71 71) u85 85),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u48 Z2471 48),Z3668,(R (R Z6118 u71 71) u83 83)⟩⟩,⟨⟨⟨Z261,(R Z6524 u89 89),Z261,Z261⟩,⟨(R u32 Z1642 32),(R (R Z7435 u89 89) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2933 113),Z4903⟩,⟨⟨Z634,(R (R (R Z6806 u68 68) u83 83) u85 85),Z634,Z634⟩,⟨(R (R Z2029 u71 71) u99 99),(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,(R Z3182 u54 54),Z5312⟩,⟨⟨(R u116 Z1030 116),(R (R Z6959 u83 83) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2313,(R Z7710 u89 89),Z2313,Z2313⟩,Z3462,Z5813⟩,⟨⟨(R u32 Z1420 32),(R (R Z7105 u71 71) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2512 113),Z3761,(R Z6156 u71 71)⟩⟩,⟨⟨⟨Z310,Z6624,Z310,Z310⟩,⟨(R u98 Z1749 98),Z7466,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2991,Z5062⟩,⟨⟨(R Z697 u10 10),(R (R Z6828 u68 68) u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z2079,(R (R Z7601 u83 83) u99 99),Z2079,Z2079⟩,Z3258,Z5539⟩,⟨⟨Z1138,(R Z6981 u85 85),Z1138,Z1138⟩,⟨Z2344,(R Z7781 u99 99),Z2344,Z2344⟩,Z3524,Z5895⟩,⟨⟨Z1477,(R (R Z7127 u71 71) u89 89),Z1477,Z1477⟩,(R u116 (R Z2678 u114 114) 116),Z3855,Z6336⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R Z6723 u68 68),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7494 u83 83),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3037,Z5143⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6866 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z7631 u83 83),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3321,Z5624⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z7018,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2388 112),Z7830,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3615,(R Z6050 u83 83)⟩,⟨⟨(R u32 Z1520 32),(R Z7167 u71 71),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u118 (R Z2781 u114 114) 118),Z3877,(R (R Z6416 u83 83) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6434 u83 83),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1532 32),(R Z7398 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2787,Z3883⟩,⟨⟨(R u74 Z497 74),(R (R (R Z6737 u68 68) u71 71) u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7501 u85 85) u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3050,Z5160⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6887 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R Z7640 u85 85) u89 89),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3327,Z5679⟩,⟨⟨(R u32 Z1221 32),(R Z7068 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2411 48),Z3620,Z6070⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6478 u85 85),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1582 32),(R Z7420 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2861 u52 52) u54 54),Z4848⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6791 u68 68),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1989,(R Z7536 u99 99),Z1989,Z1989⟩,Z3137,Z5264⟩,⟨⟨Z941,Z6939,Z941,Z941⟩,⟨(R u112 Z2273 112),(R Z7682 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3388,Z5744⟩,⟨⟨(R Z1330 u10 10),(R Z7091 u71 71),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2476 112),Z3703,(R (R Z6126 u71 71) u89 89)⟩⟩,⟨⟨⟨Z270,(R Z6572 u99 99),Z270,Z270⟩,⟨(R u96 Z1647 96),(R Z7442 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2958,Z4932⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6814 u68 68) u83 83),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u48 Z2047 48),(R (R Z7575 u83 83) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3211,Z5459⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6967 u83 83),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2332,(R Z7727 u89 89),Z2332,Z2332⟩,Z3495,Z5827⟩,⟨⟨(R u32 Z1431 32),(R (R Z7111 u71 71) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 (R u113 Z2603 113) 116),Z3823,(R Z6298 u83 83)⟩⟩,⟨⟨⟨(R Z326 u3 3),Z6696,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1770,Z7473,Z1770,Z1770⟩,(R Z2998 u114 114),Z5071⟩,⟨⟨(R Z746 u11 11),(R (R Z6848 u68 68) u99 99),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7609 u83 83),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R u48 (R u32 Z3274 32) 48),Z5561⟩,⟨⟨Z1155,(R Z6989 u89 89),Z1155,Z1155⟩,⟨(R u48 Z2351 48),(R Z7796 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3557,(R (R Z5986 u68 68) u89 89)⟩,⟨⟨Z1486,(R (R Z7143 u71 71) u99 99),Z1486,Z1486⟩,(R u113 Z2718 113),Z3862,(R Z6353 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6448 u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1546 96),Z7403,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2810 u51 51) u53 53),Z4733⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6744 u68 68) u71 71),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1946 u34 34),(R Z7508 u85 85),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R Z3078 u52 52),Z5184⟩,⟨⟨(R u50 Z896 50),(R (R Z6892 u71 71) u99 99),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2200,(R (R Z7653 u85 85) u99 99),Z2200,Z2200⟩,Z3335,Z5701⟩,⟨⟨(R u96 Z1241 96),(R (R Z7073 u71 71) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2432 112),Z3647,Z6086⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6483 u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1606 96),(R (R Z7425 u85 85) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 Z2873 116),Z4855⟩,⟨⟨(R Z591 u10 10),(R (R Z6795 u68 68) u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z2006,Z7542,Z2006,Z2006⟩,Z3155,Z5280⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6947 u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2285 112),(R (R Z7698 u89 89) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3437,Z5749⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z7095 u71 71) u83 83) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2481 112),Z3710,(R Z6138 u71 71)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6596 u99 99),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1652 96),(R Z7457 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2965,Z5010⟩,⟨⟨Z671,(R (R (R Z6818 u68 68) u85 85) u89 89),Z671,Z671⟩,⟨(R u112 Z2061 112),(R (R Z7580 u83 83) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3236,Z5524⟩,⟨⟨Z1098,(R (R Z6971 u85 85) u89 89),Z1098,Z1098⟩,⟨Z2337,(R Z7769 u99 99),Z2337,Z2337⟩,Z3503,Z5849⟩,⟨⟨(R u96 Z1450 96),(R (R Z7117 u71 71) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u116 Z2671 116),Z3827,(R Z6308 u89 89)⟩⟩,⟨⟨⟨Z359,Z6708,Z359,Z359⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7486,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3009,Z5091⟩,⟨⟨(R u75 Z762 75),(R (R Z6854 u68 68) u99 99),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7615 u83 83),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z5574⟩,⟨⟨Z1165,(R Z7006 u99 99),Z1165,Z1165⟩,⟨(R u48 Z2362 48),Z7802,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3564,(R Z6014 u68 68)⟩,⟨⟨Z1508,(R Z7149 u71 71),Z1508,Z1508⟩,(R u118 Z2764 118),Z3869,Z6392⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6457 u85 85) u99 99),Z158,Z158⟩,⟨(R u96 Z1558 96),Z7409,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2832,Z4758⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6779 u68 68),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z7514 u89 89),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,Z3108,Z5203⟩,⟨⟨(R u50 Z901 50),(R Z6898 u71 71),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z2236 u99 99),(R (R Z7659 u85 85) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3352,Z5707⟩,⟨⟨Z1266,(R Z7079 u71 71),Z1266,Z1266⟩,(R u112 Z2437 112),Z3663,Z6100⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6492 u85 85),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1628 32),(R Z7431 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2924 113),Z4875⟩,⟨⟨Z628,(R Z6802 u68 68),Z628,Z628⟩,⟨(R (R Z2026 u71 71) u99 99),Z7550,(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,Z3165,Z5305⟩,⟨⟨Z992,Z6952,Z992,Z992⟩,⟨Z2310,(R Z7705 u89 89),Z2310,Z2310⟩,Z3452,Z5795⟩,⟨⟨Z1371,(R (R Z7100 u71 71) u83 83),Z1371,Z1371⟩,(R u112 Z2485 112),Z3758,(R Z6143 u71 71)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6614,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1656 96),Z7461,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2984,Z5056⟩,⟨⟨(R Z693 u10 10),(R (R Z6825 u68 68) u85 85),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u112 Z2073 112),(R (R Z7586 u83 83) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3253,Z5534⟩,⟨⟨(R Z1121 u54 54),(R Z6978 u85 85),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2341,(R Z7778 u99 99),Z2341,Z2341⟩,Z3519,Z5870⟩,⟨⟨Z1471,(R (R Z7124 u71 71) u89 89),Z1471,Z1471⟩,(R u116 (R Z2675 u114 114) 116),Z3831,Z6322⟩⟩,⟨⟨⟨Z379,(R (R Z6719 u68 68) u85 85),Z379,Z379⟩,⟨(R u116 (R u98 Z1858 98) 116),(R (R Z7490 u83 83) u89 89),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,Z3026,Z5122⟩,⟨⟨Z777,(R Z6861 u68 68),Z777,Z777⟩,⟨(R u98 Z2164 98),(R Z7628 u83 83),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3317,Z5586⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z7013,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2376 112),Z7827,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3594,(R Z6026 u68 68)⟩,⟨⟨(R Z1516 u85 85),(R Z7155 u71 71),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u118 Z2775 118),Z3874,(R (R Z6402 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R Z6464 u85 85),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1576 32),(R (R Z7414 u83 83) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2837,Z4779⟩,⟨⟨(R u75 (R u67 Z546 67) 75),(R (R Z6784 u68 68) u99 99),(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z7521 u89 89),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R (R Z3126 u53 53) u57 57),Z5242⟩,⟨⟨Z920,(R Z6933 u83 83),Z920,Z920⟩,⟨(R u48 Z2255 48),(R Z7665 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3378,Z5724⟩,⟨⟨Z1307,(R (R Z7084 u71 71) u89 89),Z1307,Z1307⟩,(R u112 Z2472 112),Z3670,(R (R Z6120 u71 71) u83 83)⟩⟩,⟨⟨⟨Z262,(R Z6528 u89 89),Z262,Z262⟩,⟨(R u96 Z1643 96),(R Z7436 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2936 113),Z4904⟩,⟨⟨Z637,(R (R (R Z6807 u68 68) u83 83) u89 89),Z637,Z637⟩,⟨(R u48 Z2039 48),(R (R (R Z7569 u83 83) u85 85) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3184 u54 54),Z5362⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R Z6960 u83 83) u89 89),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z2314,(R Z7711 u89 89),Z2314,Z2314⟩,Z3463,Z5815⟩,⟨⟨(R u32 Z1424 32),(R (R Z7106 u71 71) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2515 113),Z3762,(R Z6160 u71 71)⟩⟩,⟨⟨⟨Z315,Z6626,Z315,Z315⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7467,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R Z2993 u114 114),Z5064⟩,⟨⟨(R u74 Z702 74),(R (R (R Z6830 u68 68) u89 89) u99 99),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z2083,(R (R Z7602 u83 83) u99 99),Z2083,Z2083⟩,Z3260,Z5540⟩,⟨⟨(R u118 Z1139 118),(R (R Z6983 u89 89) u99 99),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2345,(R Z7791 u99 99),Z2345,Z2345⟩,Z3525,(R Z5954 u68 68)⟩,⟨⟨Z1481,(R (R Z7137 u71 71) u99 99),Z1481,Z1481⟩,(R u116 (R Z2680 u114 114) 116),Z3856,Z6338⟩⟩,⟨⟨⟨(R Z405 u68 68),(R Z6729 u68 68),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7497 u83 83),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3038,Z5144⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6867 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u74 Z2172 74),(R (R (R Z7634 u85 85) u89 89) u99 99),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3322,Z5649⟩,⟨⟨(R u32 Z1209 32),Z7019,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2404 48),Z3616,(R Z6053 u85 85)⟩,⟨⟨(R u32 Z1521 32),(R Z7168 u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u118 (R Z2782 u114 114) 118),Z3878,(R Z6418 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6436 u83 83),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1533 32),(R Z7399 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2795,Z3884⟩,⟨⟨(R u74 Z498 74),(R (R (R Z6739 u68 68) u71 71) u99 99),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7503 u85 85) u99 99),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3051,Z5164⟩,⟨⟨Z883,(R (R Z6888 u71 71) u83 83),Z883,Z883⟩,⟨(R u98 (R u74 Z2182 74) 98),(R (R Z7641 u85 85) u89 89),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3328,Z5681⟩,⟨⟨(R u96 Z1229 96),(R (R Z7069 u71 71) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2428 112),Z3642,Z6072⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6480 u85 85),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1599 96),(R Z7421 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2865 u52 52),Z4850⟩,⟨⟨Z565,(R Z6792 u68 68),Z565,Z565⟩,⟨Z1990,(R Z7537 u99 99),Z1990,Z1990⟩,Z3150,Z5265⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6943,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u112 Z2279 112),(R Z7683 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3397,Z5745⟩,⟨⟨(R Z1333 u10 10),(R Z7092 u71 71),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2477 112),Z3704,(R (R Z6128 u71 71) u89 89)⟩⟩,⟨⟨⟨Z287,(R Z6574 u99 99),Z287,Z287⟩,⟨(R u96 Z1649 96),(R Z7443 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2959,Z4971⟩,⟨⟨(R Z667 u73 73),(R (R Z6815 u68 68) u83 83),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u48 Z2048 48),(R (R Z7576 u83 83) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3222,Z5501⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6968 u83 83),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2334,(R Z7728 u89 89),Z2334,Z2334⟩,Z3498,Z5834⟩,⟨⟨(R u32 Z1432 32),(R (R Z7114 u71 71) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2612 113),Z3824,(R Z6302 u85 85)⟩⟩,⟨⟨⟨Z354,Z6700,Z354,Z354⟩,⟨(R (R Z1786 u33 33) u51 51),Z7483,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2999,Z5072⟩,⟨⟨(R Z747 u11 11),(R (R Z6849 u68 68) u99 99),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7610 u83 83),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u48 (R u32 Z3280 32) 48),Z5563⟩,⟨⟨Z1160,(R Z7001 u99 99),Z1160,Z1160⟩,⟨(R u48 Z2352 48),Z7799,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3559,(R (R Z5994 u68 68) u99 99)⟩,⟨⟨Z1489,(R (R Z7144 u71 71) u99 99),Z1489,Z1489⟩,(R u113 Z2719 113),Z3863,(R Z6358 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6449 u85 85) u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1547 96),Z7404,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2812 u51 51),Z4740⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6745 u68 68) u71 71),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1948 u54 54),(R Z7510 u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u116 Z3080 116),Z5185⟩,⟨⟨Z897,(R Z6893 u71 71),Z897,Z897⟩,⟨Z2203,(R (R Z7656 u85 85) u99 99),Z2203,Z2203⟩,Z3337,Z5702⟩,⟨⟨(R u96 Z1244 96),(R Z7074 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2433 112),Z3649,Z6090⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6484 u85 85),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1607 96),(R Z7426 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 (R u116 Z2878 116) 118),Z4857⟩,⟨⟨Z618,(R (R Z6797 u68 68) u99 99),Z618,Z618⟩,⟨Z2017,Z7544,Z2017,Z2017⟩,Z3156,Z5298⟩,⟨⟨Z989,(R Z6948 u89 89),Z989,Z989⟩,⟨Z2295,(R (R Z7701 u89 89) u99 99),Z2295,Z2295⟩,Z3446,Z5750⟩,⟨⟨(R Z1355 u89 89),(R (R (R Z7096 u71 71) u83 83) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2482 112),Z3719,(R Z6140 u71 71)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6600 u99 99),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1653 96),(R Z7458 u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u50 Z2966 50),Z5011⟩,⟨⟨Z679,(R (R (R Z6820 u68 68) u85 85) u99 99),Z679,Z679⟩,⟨(R u112 Z2065 112),(R (R Z7581 u83 83) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3248,Z5526⟩,⟨⟨Z1100,(R (R Z6973 u85 85) u99 99),Z1100,Z1100⟩,⟨Z2338,(R Z7773 u99 99),Z2338,Z2338⟩,Z3505,Z5853⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7119 u71 71) u89 89) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u116 Z2672 116),Z3828,(R Z6314 u99 99)⟩⟩,⟨⟨⟨Z360,Z6712,Z360,Z360⟩,⟨Z1818,Z7487,Z1818,Z1818⟩,Z3018,Z5097⟩,⟨⟨Z766,(R (R Z6855 u68 68) u99 99),Z766,Z766⟩,⟨Z2136,(R Z7616 u83 83),Z2136,Z2136⟩,(R u112 (R u96 Z3306 96) 112),Z5576⟩,⟨⟨Z1167,(R Z7007 u99 99),Z1167,Z1167⟩,⟨(R u48 Z2363 48),Z7812,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3566,(R Z6020 u68 68)⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z7150 u71 71),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u118 Z2768 118),Z3870,Z6398⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6460 u85 85) u99 99),Z159,Z159⟩,⟨(R u96 Z1560 96),Z7410,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2834,Z4760⟩,⟨⟨(R u75 (R u67 Z543 67) 75),(R (R Z6780 u68 68) u83 83),(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u98 Z1957 98),(R Z7515 u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3109,Z5211⟩,⟨⟨(R u50 Z902 50),(R Z6899 u71 71),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u48 Z2247 48),(R Z7660 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3353,Z5712⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z7080 u71 71),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,Z2453,Z3665,(R Z6110 u71 71)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6506 u89 89),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1629 32),(R Z7432 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2927 113),Z4877⟩,⟨⟨Z630,(R Z6804 u68 68),Z630,Z630⟩,⟨(R Z2027 u71 71),Z7551,(R Z2027 u71 71),(R Z2027 u71 71)⟩,(R Z3179 u54 54),Z5306⟩,⟨⟨(R Z1015 u52 52),Z6957,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2311,(R Z7708 u89 89),Z2311,Z2311⟩,Z3456,Z5801⟩,⟨⟨Z1375,(R (R Z7103 u71 71) u83 83),Z1375,Z1375⟩,(R u112 Z2487 112),Z3759,(R Z6144 u71 71)⟩⟩,⟨⟨⟨Z308,Z6616,Z308,Z308⟩,⟨(R u96 Z1657 96),Z7464,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2985,Z5057⟩,⟨⟨(R Z694 u10 10),(R (R Z6826 u68 68) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u112 Z2074 112),(R (R Z7597 u83 83) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3254,Z5537⟩,⟨⟨Z1133,(R Z6979 u85 85),Z1133,Z1133⟩,⟨Z2342,(R Z7779 u99 99),Z2342,Z2342⟩,Z3521,Z5871⟩,⟨⟨Z1475,(R (R Z7125 u71 71) u89 89),Z1475,Z1475⟩,(R u116 (R Z2676 u114 114) 116),Z3832,Z6324⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),(R (R Z6720 u68 68) u89 89),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨Z1871,(R (R Z7492 u83 83) u99 99),Z1871,Z1871⟩,Z3030,Z5137⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6862 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z2167 98),(R Z7629 u83 83),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3319,Z5597⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z7014,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u112 Z2385 112),Z7828,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3613,(R Z6030 u71 71)⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R Z7156 u71 71),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u118 Z2776 118),Z3875,(R (R Z6404 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),(R Z6465 u85 85),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1578 32),(R Z7415 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2838,Z4802⟩,⟨⟨(R u75 (R u67 Z547 67) 75),(R Z6785 u68 68),(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z7531 u99 99),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R (R Z3130 u53 53) u57 57),Z5259⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6934 u85 85),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2259 48),(R Z7669 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3382,Z5727⟩,⟨⟨Z1311,(R (R Z7086 u71 71) u99 99),Z1311,Z1311⟩,(R u112 Z2473 112),Z3672,(R (R Z6121 u71 71) u85 85)⟩⟩,⟨⟨⟨Z263,(R Z6530 u89 89),Z263,Z263⟩,⟨(R u96 Z1644 96),(R Z7437 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2942 u89 89),Z4910⟩,⟨⟨Z643,(R (R (R Z6809 u68 68) u83 83) u99 99),Z643,Z643⟩,⟨(R u48 Z2041 48),(R (R Z7570 u83 83) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u118 Z3189 118),Z5368⟩,⟨⟨Z1044,(R (R Z6962 u83 83) u99 99),Z1044,Z1044⟩,⟨Z2315,(R Z7714 u89 89),Z2315,Z2315⟩,Z3464,Z5816⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7107 u71 71) u85 85) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3763,(R Z6164 u71 71)⟩⟩,⟨⟨⟨(R Z321 u3 3),Z6648,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7470,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R Z2994 u114 114),Z5068⟩,⟨⟨(R u74 Z703 74),(R (R Z6831 u68 68) u89 89),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z2084,(R (R Z7604 u83 83) u99 99),Z2084,Z2084⟩,Z3261,Z5541⟩,⟨⟨(R u118 Z1140 118),(R Z6984 u89 89),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2346,(R Z7792 u99 99),Z2346,Z2346⟩,Z3528,(R Z5956 u68 68)⟩,⟨⟨Z1483,(R (R Z7138 u71 71) u99 99),Z1483,Z1483⟩,(R u118 (R u113 Z2708 113) 118),Z3859,Z6342⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z6734 u68 68) u71 71),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7498 u83 83),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3046,Z5145⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6879 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z2176 98),(R (R Z7635 u85 85) u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3323,Z5658⟩,⟨⟨(R u32 Z1215 32),Z7021,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2405 48),Z3617,(R Z6054 u85 85)⟩,⟨⟨(R u32 Z1522 32),(R Z7169 u71 71),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u118 (R Z2783 u114 114) 118),Z3880,(R Z6420 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R Z6440 u83 83),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u32 Z1534 32),(R Z7400 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2796,Z3885⟩,⟨⟨(R u74 Z501 74),(R (R Z6740 u68 68) u71 71),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7504 u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3075,Z5173⟩,⟨⟨Z894,(R (R Z6889 u71 71) u85 85),Z894,Z894⟩,⟨Z2189,(R (R Z7642 u85 85) u89 89),Z2189,Z2189⟩,Z3331,Z5684⟩,⟨⟨(R u96 Z1232 96),(R (R Z7070 u71 71) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2429 112),Z3644,Z6074⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6481 u85 85),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1600 96),(R Z7422 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2866 u52 52) u54 54),Z4852⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z6793 u68 68) u83 83),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1993,(R Z7538 u99 99),Z1993,Z1993⟩,Z3152,Z5266⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6944,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2280 112),(R Z7686 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3433,Z5746⟩,⟨⟨(R u74 Z1347 74),(R Z7093 u71 71),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2479 112),Z3706,(R (R Z6134 u71 71) u99 99)⟩⟩,⟨⟨⟨Z289,(R Z6586 u99 99),Z289,Z289⟩,⟨(R u96 Z1650 96),(R Z7453 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u50 Z2963 50),Z5001⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6816 u68 68) u83 83),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u48 Z2050 48),(R (R Z7577 u83 83) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3234,Z5505⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6969 u83 83),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2335,(R Z7730 u89 89),Z2335,Z2335⟩,Z3500,Z5836⟩,⟨⟨(R u96 Z1440 96),(R (R Z7115 u71 71) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u116 Z2662 116),Z3825,(R Z6304 u85 85)⟩⟩,⟨⟨⟨Z356,Z6704,Z356,Z356⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7484,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3005,Z5077⟩,⟨⟨Z748,(R (R Z6852 u68 68) u99 99),Z748,Z748⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7611 u83 83),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u48 (R u32 Z3283 32) 48),Z5564⟩,⟨⟨Z1161,(R Z7002 u99 99),Z1161,Z1161⟩,⟨(R u48 Z2359 48),Z7800,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3560,(R Z5998 u68 68)⟩,⟨⟨Z1490,(R Z7145 u71 71),Z1490,Z1490⟩,(R u113 Z2724 113),Z3866,(R Z6365 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z153,(R (R Z6450 u85 85) u89 89),Z153,Z153⟩,⟨(R u96 Z1556 96),Z7407,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2813 u51 51) u53 53),Z4751⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z6746 u68 68) u71 71),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u98 Z1951 98),(R Z7511 u85 85),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3101,Z5186⟩,⟨⟨(R u50 Z898 50),(R Z6894 u71 71),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z2212 u11 11),(R (R Z7657 u85 85) u99 99),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3339,Z5704⟩,⟨⟨(R u96 Z1247 96),(R Z7075 u71 71),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2435 112),Z3651,Z6092⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6488 u85 85),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1608 96),(R Z7427 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 (R u116 Z2879 116) 118),Z4858⟩,⟨⟨Z621,(R Z6798 u68 68),Z621,Z621⟩,⟨(R Z2024 u99 99),Z7545,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3157,Z5303⟩,⟨⟨Z990,(R Z6950 u99 99),Z990,Z990⟩,⟨Z2304,(R (R Z7702 u89 89) u99 99),Z2304,Z2304⟩,Z3447,Z5751⟩,⟨⟨Z1360,(R (R (R Z7098 u71 71) u83 83) u99 99),Z1360,Z1360⟩,(R u112 Z2483 112),Z3741,(R Z6141 u71 71)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6602,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1654 96),(R Z7459 u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2973,Z5028⟩,⟨⟨Z680,(R (R Z6821 u68 68) u85 85),Z680,Z680⟩,⟨(R u112 Z2067 112),(R (R Z7584 u83 83) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3250,Z5529⟩,⟨⟨Z1101,(R Z6974 u85 85),Z1101,Z1101⟩,⟨Z2339,(R Z7774 u99 99),Z2339,Z2339⟩,Z3506,Z5859⟩,⟨⟨(R u96 Z1457 96),(R (R Z7120 u71 71) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u116 Z2673 116),Z3829,(R Z6316 u99 99)⟩⟩,⟨⟨⟨Z372,(R (R Z6713 u68 68) u71 71),Z372,Z372⟩,⟨(R (R Z1844 u34 34) u52 52),Z7488,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R (R Z3021 u51 51) u57 57),Z5100⟩,⟨⟨(R u75 Z769 75),(R Z6856 u68 68),(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R Z2159 u10 10),(R Z7617 u83 83),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u112 (R u96 Z3309 96) 112),Z5580⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z7008 u99 99),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2364 48),Z7813,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3589,(R Z6022 u68 68)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7151 u71 71),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u118 Z2770 118),Z3872,Z6400⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6461 u85 85),Z161,Z161⟩,⟨Z1570,(R (R Z7411 u83 83) u85 85),Z1570,Z1570⟩,Z2835,Z4763⟩,⟨⟨(R u75 Z544 75),(R (R Z6781 u68 68) u85 85),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u118 Z1960 118),(R Z7518 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3115,Z5217⟩,⟨⟨(R u50 Z903 50),(R Z6900 u71 71),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u48 Z2248 48),(R Z7663 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3357,Z5720⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R (R Z7082 u71 71) u83 83),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u48 Z2457 48),Z3666,(R Z6112 u71 71)⟩⟩,⟨⟨⟨Z247,(R Z6522 u89 89),Z247,Z247⟩,⟨(R u32 Z1636 32),(R Z7433 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2930 113),Z4900⟩,⟨⟨Z631,(R Z6805 u68 68),Z631,Z631⟩,⟨(R (R Z2028 u71 71) u99 99),Z7566,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,(R Z3180 u54 54),Z5309⟩,⟨⟨(R u116 Z1028 116),Z6958,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2312,(R Z7709 u89 89),Z2312,Z2312⟩,Z3460,Z5810⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7104 u71 71) u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u113 Z2511 113),Z3760,(R Z6154 u71 71)⟩⟩,⟨⟨⟨Z309,Z6618,Z309,Z309⟩,⟨(R u96 Z1658 96),Z7465,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2988,Z5058⟩,⟨⟨Z695,(R (R Z6827 u68 68) u85 85),Z695,Z695⟩,⟨(R u112 Z2076 112),(R (R Z7598 u83 83) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3255,Z5538⟩,⟨⟨(R u118 Z1134 118),(R Z6980 u85 85),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2343,(R Z7780 u99 99),Z2343,Z2343⟩,Z3522,Z5872⟩,⟨⟨Z1476,(R (R Z7126 u71 71) u89 89),Z1476,Z1476⟩,(R u116 (R Z2677 u114 114) 116),Z3854,Z6334⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R Z6722 u68 68) u99 99),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1886,(R Z7493 u83 83),Z1886,Z1886⟩,Z3032,Z5139⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6865 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z2170 98),(R Z7630 u83 83),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3320,Z5603⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z7015,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u112 Z2386 112),Z7829,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3614,Z6042⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R Z7157 u71 71),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u118 Z2780 118),Z3876,(R (R Z6414 u83 83) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),(R Z6466 u85 85),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1580 32),(R Z7416 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2839,Z4818⟩,⟨⟨(R u75 Z548 75),(R Z6786 u68 68),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1977,(R Z7532 u99 99),Z1977,Z1977⟩,(R (R Z3131 u53 53) u57 57),Z5261⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6935 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u48 Z2260 48),(R Z7670 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3384,Z5733⟩,⟨⟨Z1312,(R Z7087 u71 71),Z1312,Z1312⟩,(R u112 Z2474 112),Z3699,(R (R Z6122 u71 71) u85 85)⟩⟩,⟨⟨⟨Z268,(R Z6532 u89 89),Z268,Z268⟩,⟨(R u96 Z1645 96),(R Z7440 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2946,Z4916⟩,⟨⟨Z654,(R (R Z6810 u68 68) u83 83),Z654,Z654⟩,⟨(R u48 Z2044 48),(R (R Z7571 u83 83) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u118 Z3193 118),Z5389⟩,⟨⟨(R Z1063 u17 17),(R Z6963 u83 83),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z2318,(R Z7716 u89 89),Z2318,Z2318⟩,Z3465,Z5824⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7109 u71 71) u85 85) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3820,(R Z6168 u71 71)⟩⟩,⟨⟨⟨(R Z322 u3 3),Z6650,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7471,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R Z2996 u114 114),Z5069⟩,⟨⟨Z721,(R (R Z6832 u68 68) u89 89),Z721,Z721⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7605 u83 83),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3262,Z5558⟩,⟨⟨(R Z1142 u85 85),(R Z6985 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2347,(R Z7793 u99 99),Z2347,Z2347⟩,Z3531,(R (R Z5981 u68 68) u85 85)⟩,⟨⟨Z1484,(R (R Z7141 u71 71) u99 99),Z1484,Z1484⟩,(R u118 (R u113 Z2712 113) 118),Z3860,Z6346⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1899,(R Z7499 u83 83),Z1899,Z1899⟩,Z3047,Z5146⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6882 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R (R Z7636 u85 85) u89 89),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3325,Z5662⟩,⟨⟨(R u32 Z1216 32),Z7032,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2408 48),Z3618,(R Z6058 u89 89)⟩,⟨⟨(R u32 Z1523 32),(R Z7170 u71 71),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u118 (R Z2785 u114 114) 118),Z3881,(R Z6422 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18570 ok18570)
