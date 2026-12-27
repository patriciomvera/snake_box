import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s40638 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539285) (lf 945847186716147726) (lf 286725)) (node (lf 1466419) (lf 6862972507520915324956) (lf 9224317890641246437426) (lf 1466419)) (node (lf 1071978771065200838) (lf 9298239989218691383372) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 2023635) (lf 1044950573076250706) (lf 2023635) (lf 2023635))) (node (node (lf 12147990681) (lf 3539325) (lf 7305658333195195957270) (lf 12147990681)) (node (lf 9076626847213796245654) (lf 7527109338470707314718) (lf 9224480052113669275756) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 891801246032773128) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104218) (lf 7305586267904576503816) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 86441664369572614550798358) (lf 1080981565829988387) (lf 1125997771565187098) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 8855419034664868462636) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 129753177489422) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 91262015356940) (lf 3326211) (lf 3326211))) (node (node (lf 128104447402121) (lf 8043681215233716191248) (lf 9076689887159191650340) (lf 128104447402121)) (node (lf 118211393167559) (lf 9150503894947532996662) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789159081) (lf 1157532867380150308) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391789) (lf 1044942872669356044) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 1107993268392067086) (lf 40134926082057)) (node (lf 64324987412517) (lf 7822257242551085383708) (lf 8707809066472044118084) (lf 64324987412517)) (node (lf 14027448521) (lf 9372062995410194464846) (lf 14027448521) (lf 14027448521)) (node (lf 16980549845) (lf 1157562558757945448) (lf 16980549845) (lf 16980549845))) (node (node (lf 1252047979033067543) (lf 1080943082922598416) (lf 8560181045397803286550) (lf 1252047979033067543)) (node (lf 12416639129) (lf 8855364983772758523934) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 10804641804) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366109) (lf 6567779555349635563528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319065) (lf 6862873421732043227152) (lf 1044950569250865178) (lf 1319065)) (node (lf 9371806279240076607646) (lf 9297996778346138517550) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 882794047717539862) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 891795194289242124) (lf 3293455) (lf 3293455))) (node (node (lf 1532079) (lf 6715317487938654404632) (lf 7748434242956652068902) (lf 1532079)) (node (lf 110514274869385) (lf 9298140897932261146678) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 891803996489564198) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359031) (lf 1108000964973576204) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42332338626565) (lf 3441009) (lf 1071986461069115406) (lf 42332338626565)) (node (lf 16443220149) (lf 8043744272225569259548) (lf 9076743949046417866822) (lf 16443220149)) (node (lf 14430150867) (lf 9372063002007264231514) (lf 14430150867) (lf 14430150867)) (node (lf 1684415537855774774) (lf 675614712372756488) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10268893321) (lf 981877083783626787) (lf 9224443976037650251798) (lf 10268893321)) (node (lf 11585104751533025091634) (lf 9371765736944066543656) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869907) (lf 115459526115340) (lf 6241869907) (lf 6241869907)) (node (lf 115457138711704186634616894) (lf 8560090965708674318344) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12080971941) (lf 7379409277394614468624) (lf 1126034055449444378) (lf 12080971941)) (node (lf 1548473) (lf 9150548926545760272430) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 90168610816026) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 137447140966412) (lf 3522841) (lf 3522841))) (node (node (lf 61026049777679) (lf 7600842268271616311320) (lf 9076689888258703278118) (lf 61026049777679)) (node (lf 181425459019852) (lf 9371873833230728282170) (lf 181425459019852) (lf 181425459019852)) (node (lf 140203907735759) (lf 945853789087875122) (lf 140203907735759) (lf 140203907735759)) (node (lf 3195205) (lf 801723200399654926) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187857) (lf 3424633) (lf 1071939182068449302) (lf 1187857)) (node (lf 101717107957911) (lf 7600842271570151194654) (lf 8781695129655400267858) (lf 101717107957911)) (node (lf 16443416773) (lf 88519812939784) (lf 16443416773) (lf 16443416773)) (node (lf 66528306077753) (lf 738665108095483912) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237069837) (lf 981886979388424227) (lf 891803990382395418) (lf 51129237069837)) (node (lf 4094009373) (lf 9372080988917983051816) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 90162369667086) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 8560235080896750436360) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241189) (lf 8855220860888101011472) (lf 8707664933691781955620) (lf 57727112241189)) (node (lf 1459212463857270853) (lf 8043618184630142189620) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 141303082745882) (lf 1777825) (lf 1777825)) (node (lf 3227941) (lf 1044926379994693644) (lf 3227941) (lf 3227941))) (node (node (lf 7583703087) (lf 7600770212876601507868) (lf 8781532982476628590642) (lf 7583703087)) (node (lf 129756332400836) (lf 9372026963314640552008) (lf 129756332400836) (lf 129756332400836)) (node (lf 111225898279995991998988336) (lf 1157554859760517188) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195211) (lf 130849265893390) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 4630585349) (lf 3408225) (lf 882803388063301646) (lf 4630585349)) (node (lf 1378133375302656034) (lf 8043591149838238384156) (lf 8781713126461723738162) (lf 1378133375302656034)) (node (lf 1071978771065200838) (lf 9372081008709192351820) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1728691) (lf 1098993768604794962) (lf 1728691) (lf 1728691))) (node (node (lf 12080873624) (lf 3441023) (lf 7305712376390724501526) (lf 12080873624)) (node (lf 3825655861) (lf 8043618172535514284062) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 1044923633363648520) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980598971) (lf 738665108095582216) (lf 16980598971) (lf 16980598971))) (node (node (lf 104464343359638) (lf 1117012562409111587) (lf 1062957271447273498) (lf 104464343359638)) (node (lf 4228243487) (lf 8043591159733843034158) (lf 4228243487) (lf 4228243487)) (node (lf 9298154428528259072156) (lf 141303619682318) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3482023) (lf 115454223958028) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160357) (lf 8043708236831480463376) (lf 8781596025174830497828) (lf 128105521160357)) (node (lf 14362984647) (lf 8043708257722201391158) (lf 14362984647) (lf 14362984647)) (node (lf 131957033337000) (lf 1157552658589745188) (lf 131957033337000) (lf 131957033337000)) (node (lf 3408175) (lf 1126007667169984524) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205152083657170948) (lf 3309929) (lf 1098987168514752526) (lf 9740205152083657170948)) (node (lf 11363716799950966136882) (lf 9150422815860589019164) (lf 9224317900536851087428) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 9372081013107238862932) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 1157560360003092588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 774704900767768604) (lf 9076689879462610255894) (lf 118209782161559)) (node (lf 16711622837) (lf 8043735266125826129950) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 141297310679052) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 8781388844198808289288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 5829873768000938803216) (lf 1108000964973576218) (lf 417827)) (node (lf 1056831) (lf 8043699246124900122670) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 1157540563022135318) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 1107967979624251404) (lf 3457297) (lf 3457297))) (node (node (lf 11068316686594672459788) (lf 6198817661073102192664) (lf 9002812839971183280166) (lf 11068316686594672459788)) (node (lf 119310502125705) (lf 9298276005921082507318) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554573168812) (lf 1157552658723962918) (lf 138554573168812) (lf 138554573168812)) (node (lf 3359035) (lf 1126027458379579404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143932933) (lf 3539313) (lf 1108016358136594446) (lf 42333143932933)) (node (lf 31339772796967) (lf 9371927859933582409756) (lf 9003056051943247773766) (lf 31339772796967)) (node (lf 64327672045651) (lf 9372081028500401651824) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204444672215) (lf 801715503818178568) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14563877001) (lf 1080958476085461027) (lf 801730896981164058) (lf 14563877001)) (node (lf 12819325107) (lf 8855355982071061905448) (lf 12819325107) (lf 12819325107)) (node (lf 6376087579) (lf 141303082745868) (lf 6376087579) (lf 6376087579)) (node (lf 140204578824383) (lf 9224173752363426136072) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10846928735012546469922) (lf 8043492064049366286352) (lf 7305658340891777351716) (lf 10846928735012546469922)) (node (lf 1515697) (lf 9298140893534214635566) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 97867339808794) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293467) (lf 891802890870751244) (lf 3293467) (lf 3293467))) (node (node (lf 91277957943850287122137102) (lf 7822338305145354944536) (lf 8781596026274342125606) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 9371909862027747311674) (lf 1679437) (lf 1679437)) (node (lf 139654084813006) (lf 1157554858552557618) (lf 139654084813006) (lf 139654084813006)) (node (lf 3162439) (lf 1062931982679457806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 26939175854089) (lf 3539321) (lf 6125057705276382412822) (lf 26939175854089)) (node (lf 105015642841255) (lf 9297942726354516951070) (lf 9076861049233799479378) (lf 105015642841255)) (node (lf 52232641470535) (lf 1157507576733286408) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554793) (lf 945830694041534472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832607389) (lf 1135017065582231587) (lf 1071947978161569818) (lf 14832607389)) (node (lf 12685107357) (lf 9371729710346070769708) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 91270269943822) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 9224317867551502254088) (lf 2105593) (lf 2105593))) (node (node (lf 89462576903014139050622984) (lf 8043591143241168617488) (lf 9224173767756588924964) (lf 89462576903014139050622984)) (node (lf 117111747322053) (lf 9150566944242804670516) (lf 117111747322053) (lf 117111747322053)) (node (lf 2900002) (lf 141303619682330) (lf 2900002) (lf 2900002)) (node (lf 3162407) (lf 1125991174495322124) (lf 3162407) (lf 3162407))) (node (node (lf 7583703081) (lf 8855148809891132719132) (lf 7748524321546269409330) (lf 7583703081)) (node (lf 1695823) (lf 8043708269816829296716) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 1126007669787672644) (lf 132507192074449) (lf 132507192074449)) (node (lf 3342667) (lf 747687700647411726) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 1062947375842476046) (lf 1122313)) (node (lf 12550840499) (lf 8043600157037493141532) (lf 9224471013028577312818) (lf 12550840499)) (node (lf 5436465169) (lf 9298122896727891165262) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 1126015366369067090) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116560313417880) (lf 702640709056036880) (lf 9224173760060007530518) (lf 116560313417880)) (node (lf 3825639465) (lf 9371783745845017919518) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 1157555955245629448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052860663316666) (lf 891787497707880456) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 999903581619609750) (lf 1144046255204073507) (lf 1126007667169984538) (lf 999903581619609750)) (node (lf 12819325087) (lf 7600878309163263246382) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 141304022384654) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 134148203331596) (lf 3211529) (lf 3211529))) (node (node (lf 8560118009301034123428) (lf 9150566924451595370512) (lf 9224416962136467374116) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 8855392018564662329398) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 1157560355171254308) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 1071965570347876364) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261243017) (lf 3309933) (lf 1071972167417741326) (lf 110512261243017)) (node (lf 12416622771) (lf 7822338307344378200092) (lf 9076861041537218084932) (lf 12416622771)) (node (lf 16174948497) (lf 9372026971011221946454) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 1157560360137310318) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419859607) (lf 783713199668355102) (lf 9002956946363166375958) (lf 963870386419859607)) (node (lf 1531963) (lf 9298140884738121613342) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 141298250317836) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 7231871349203642138632) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773132750418941878306) (lf 7526974222785304559632) (lf 1108013059601661978) (lf 10773132750418941878306)) (node (lf 1056825) (lf 7896134300734210031662) (lf 1056825) (lf 1056825)) (node (lf 17114587295) (lf 1157555956185153558) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 97859890528268) (lf 3227927) (lf 3227927))) (node (node (lf 15906250925) (lf 7600770210677578252312) (lf 7748515307749944885286) (lf 15906250925)) (node (lf 128107668906181) (lf 7822338323837052616762) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 1157559255793827878) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 1099009158747635724) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887797121271134789636) (lf 3162487) (lf 738672804676976662) (lf 9887797121271134789636)) (node (lf 65424633258007) (lf 6862945487022662680606) (lf 9076861042636729712710) (lf 65424633258007)) (node (lf 12544308438262711230532) (lf 10805583898) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16577650871) (lf 1044909887320064008) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738724379) (lf 981880382318559267) (lf 1044925280483049498) (lf 50031738724379)) (node (lf 1548349) (lf 7896134297435675148328) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 135250735710220) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106334) (lf 9224254817156718952456) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059377319) (lf 9371657637358869921808) (lf 8781397866791225835556) (lf 100617059377319)) (node (lf 2105521) (lf 9372026949020989390894) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 108862456250394) (lf 2105567) (lf 2105567)) (node (lf 3440925) (lf 1071946878649925644) (lf 3440925) (lf 3440925))) (node (node (lf 12819226791) (lf 6198817663272125448220) (lf 9003056034351061729318) (lf 12819226791)) (node (lf 5167947789) (lf 9371927876426256826426) (lf 5167947789) (lf 5167947789)) (node (lf 139654017433774) (lf 1107983375673507890) (lf 139654017433774) (lf 139654017433774)) (node (lf 3293511) (lf 90162369609742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 82209907429036952849072140) (lf 3277179) (lf 7748371183765775745046) (lf 82209907429036952849072140)) (node (lf 135801968418967) (lf 8043591150937750011934) (lf 9224471030620763357266) (lf 135801968418967)) (node (lf 65426781003799) (lf 141296371187720) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 1098953083653832712) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696870935) (lf 1117004865827602467) (lf 882803388063301658) (lf 34636696870935)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 141299189956622) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 9224434961141814099976) (lf 3195139) (lf 3195139))) (node (node (lf 97318121824421) (lf 8043600150440423374864) (lf 8781532974780047196196) (lf 97318121824421)) (node (lf 14228750533) (lf 9372080995515052818484) (lf 14228750533) (lf 14228750533)) (node (lf 62129453998121) (lf 141304022384666) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 1044932977064558604) (lf 3309863) (lf 3309863))) (node (node (lf 11879702673) (lf 6862945485923151052828) (lf 9002902918560800620594) (lf 11879702673)) (node (lf 5302181903) (lf 9150539935839179931724) (lf 5302181903) (lf 5302181903)) (node (lf 9445818464107209818288) (lf 1157540566243360838) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3162451) (lf 945846087204503566) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 40134925950981) (lf 3228003) (lf 1125997771565187086) (lf 40134925950981)) (node (lf 31339638579237) (lf 9371765730346996776988) (lf 9002902928456405270596) (lf 31339638579237)) (node (lf 7583965257) (lf 9298140911126400680014) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 1157559260223012968) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47832447000599) (lf 837748699420712976) (lf 9002893895968383074326) (lf 47832447000599)) (node (lf 8120639529) (lf 8043699237328807100446) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 1157560353292206088) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084797) (lf 1098953083653931016) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270361) (lf 5829855753602429288464) (lf 1071965570347876378) (lf 270361)) (node (lf 17114325175) (lf 9150404811357684154414) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 747686058896179222) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 738672804676943884) (lf 3244301) (lf 3244301))) (node (node (lf 8560118009301034107016) (lf 9372062961325334003728) (lf 9224471005331995918372) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 9150548930943806783542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639378441600868428) (lf 801732003941990438) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3309875) (lf 1044950569250865164) (lf 3309875) (lf 3309875)))) (node (node (node (lf 109962438312073) (lf 3285391) (lf 1071984262045827086) (lf 109962438312073)) (node (lf 12148170917) (lf 9371864809538799108124) (lf 8560235114981610897478) (lf 12148170917)) (node (lf 185823237144659) (lf 9150666044325327929434) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 1157562559563251828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330428900450345598984) (lf 981871586225446942) (lf 9003056025554968707094) (lf 10330428900450345598984)) (node (lf 67624193450035) (lf 9372026940224896368670) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885001) (lf 107762944606220) (lf 16711885001) (lf 16711885001)) (node (lf 69827243729007) (lf 9224119709167897591816) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 6346391609265000529936) (lf 1099009158747635738) (lf 99517413531813)) (node (lf 1564857) (lf 9298086850338686091310) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 1157560354231730198) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 127550328356876) (lf 3408153) (lf 3408153))) (node (node (lf 130304007577765) (lf 9150296712871999160344) (lf 9076680881059448520742) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 9371864826031473524794) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438094895) (lf 882803394304573490) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506497) (lf 1126035154961088524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43433863667727) (lf 3309943) (lf 891795194289274902) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 7527046288075924013086) (lf 9076897071433748742214) (lf 93696104730989123407855654)) (node (lf 14295916741) (lf 141303216980001) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393833) (lf 1107960283042775048) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1270064576834273307) (lf 981884780365135907) (lf 1107975676205760538) (lf 1270064576834273307)) (node (lf 8389107771) (lf 9371927866530652176424) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051474) (lf 88520752545806) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881518900173848766) (lf 8781541966586139164680) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12215238823) (lf 9150341744470226436112) (lf 7231925407792333471780) (lf 12215238823)) (node (lf 46734412161093) (lf 9150404814656219037748) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 141301337702426) (lf 2105565) (lf 2105565)) (node (lf 3408159) (lf 801731996492808204) (lf 3408159) (lf 3408159))) (node (node (lf 1071961176731410598) (lf 6715326497336932417564) (lf 7305793456577180106802) (lf 1071961176731410598)) (node (lf 130306155323589) (lf 9150503904843137646664) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722695761) (lf 945863684692525124) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457353) (lf 108856348983310) (lf 3457353) (lf 3457353)))) (node (node (node (lf 114359947894920) (lf 3416479) (lf 9076536757075279380502) (lf 114359947894920)) (node (lf 135801968320663) (lf 9150404802561591132190) (lf 9224444021117626990696) (lf 135801968320663)) (node (lf 119311441748167) (lf 1157516372826439688) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 6051207670890045292552) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431771) (lf 981897974504865827) (lf 1062947375842476058) (lf 52231030431771)) (node (lf 9298010295745849426076) (lf 7896134299634698403884) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 115454224113678) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 9224479997138087886856) (lf 3260675) (lf 3260675))) (node (node (lf 97318121824393) (lf 8043618164838932889616) (lf 7748524313849688014884) (lf 97318121824393)) (node (lf 1468220762757857351) (lf 9371783759039157452854) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 801730904430362660) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457321) (lf 1107983372787269644) (lf 3457321) (lf 3457321))) (node (node (lf 16174686381) (lf 6862963500321660567580) (lf 8707809056576439468082) (lf 16174686381)) (node (lf 61029271330831) (lf 8855419052257054507084) (lf 61029271330831) (lf 61029271330831)) (node (lf 2056437) (lf 1157555959406379078) (lf 2056437) (lf 2056437)) (node (lf 3293523) (lf 1107975676205760526) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 17314365444) (lf 3359063) (lf 1062940778772611086) (lf 17314365444)) (node (lf 32439284441139) (lf 8043564128240474112028) (lf 8707908135768241799218) (lf 32439284441139)) (node (lf 122059751022790) (lf 9372026965513663807564) (lf 122059751022790) (lf 122059751022790)) (node (lf 2023603) (lf 1157552661676752978) (lf 2023603) (lf 2023603))) (node (node (lf 14295474329) (lf 3359103) (lf 7748380190965030502422) (lf 14295474329)) (node (lf 9076653869361651826838) (lf 7600896314765679738910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1157533965012746248) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702428837122097210) (lf 8707538817509052563464) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86441664369572614550798350) (lf 1135024762163740707) (lf 891820483057057818) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 9298140892434703007788) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 141303082745870) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 97859890429964) (lf 3350935) (lf 3350935))) (node (node (lf 97318121808009) (lf 7822338300747308433424) (lf 9224263839749136498724) (lf 97318121808009)) (node (lf 117661570236615) (lf 9298077847537477845046) (lf 117661570236615) (lf 117661570236615)) (node (lf 136904835670185) (lf 891802896977936420) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506477) (lf 1071964470836232204) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740061028098951421956) (lf 3211625) (lf 945864778902454286) (lf 9740061028098951421956)) (node (lf 64325524299813) (lf 7896044218846057807900) (lf 8781596042767016542276) (lf 64325524299813)) (node (lf 16174948559) (lf 9372081009808703979598) (lf 16174948559) (lf 16174948559)) (node (lf 16980549813) (lf 1157555961956515948) (lf 16980549813) (lf 16980549813))) (node (node (lf 1252047979033116695) (lf 1134986279256350736) (lf 8707754997987748134934) (lf 1252047979033116695)) (node (lf 16711622839) (lf 9150512888952648220702) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 8657158156) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 7231862342004387381256) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319057) (lf 7600743184681767469072) (lf 1062964968028782618) (lf 1319057)) (node (lf 516157) (lf 9371783754641110941742) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 891801246972297238) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 945838390622994444) (lf 3375377) (lf 3375377))) (node (node (lf 12483674284) (lf 6862891440528599253016) (lf 8560090982201348735014) (lf 12483674284)) (node (lf 128107132035271) (lf 9371927874227233570870) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057627309) (lf 1157533967026012198) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408183) (lf 1126015363751493644) (lf 3408183) (lf 3408183)))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 1099008059235991566) (lf 24740957921293)) (node (lf 16443154597) (lf 8855419025868775440412) (lf 9224317901636362715206) (lf 16443154597)) (node (lf 14698586323) (lf 9372081016405773746266) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 74768535617544) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 918828887084204067) (lf 9224470997635414523926) (lf 12416393367)) (node (lf 11585104751533025091610) (lf 8043618178033072422952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398278171) (lf 141301337702412) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711704186097745982) (lf 8707664918298619166728) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12081004709) (lf 7526983229984559317008) (lf 1126035154961088538) (lf 12081004709)) (node (lf 1548465) (lf 9371909855430677545006) (lf 1548465) (lf 1548465)) (node (lf 729121) (lf 91270269943834) (lf 729121) (lf 729121)) (node (lf 3195163) (lf 747687700647411724) (lf 3195163) (lf 3195163))) (node (node (lf 11142112670088899641358) (lf 7896026202248525037592) (lf 9224263840848648126502) (lf 11142112670088899641358)) (node (lf 22146564172) (lf 8043735281518988918842) (lf 22146564172) (lf 22146564172)) (node (lf 140203907735727) (lf 1157540564901183538) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227973) (lf 882787994900283406) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9346855575561) (lf 3449251) (lf 1098960780235325462) (lf 9346855575561)) (node (lf 101717107859607) (lf 8043564129339985739806) (lf 9224416987425234813010) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 141296371073032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 801715503818194952) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958042) (lf 1080966172666970147) (lf 945847186716147738) (lf 10478164998020239958042)) (node (lf 8389107757) (lf 7600842279266732589100) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 90170758299662) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 8707809033486695284744) (lf 1056881) (lf 1056881))) (node (node (lf 57727649128487) (lf 9150368766067990708240) (lf 8781451909986754379812) (lf 57727649128487)) (node (lf 1459208065542299652) (lf 9371864822732938641460) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105553) (lf 130852689133594) (lf 2105553) (lf 2105553)) (node (lf 3260709) (lf 1062940778772611084) (lf 3260709) (lf 3260709))) (node (node (lf 3288702993) (lf 7822131141761518780444) (lf 9002893911361545863218) (lf 3288702993)) (node (lf 129757137731789) (lf 9298276015816687157320) (lf 129757137731789) (lf 129757137731789)) (node (lf 111225898279995991730552880) (lf 1157555959272161348) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3244363) (lf 134148203429902) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 2483134469) (lf 3440993) (lf 891810587452260366) (lf 2483134469)) (node (lf 1378133375436873762) (lf 6863008536317934354460) (lf 9224434984231558283314) (lf 1378133375436873762)) (node (lf 130856783569094) (lf 8043744299713359953998) (lf 130856783569094) (lf 130856783569094)) (node (lf 1126035163149123762) (lf 1157559258746617938) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14228357272) (lf 3473791) (lf 7748434234160559046678) (lf 14228357272)) (node (lf 3825655849) (lf 8855274911780210950174) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 1157552656710696968) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114816731) (lf 747672307484540936) (lf 17114816731) (lf 17114816731))) (node (node (lf 122056529404054) (lf 1135026961187029027) (lf 1071964470836232218) (lf 122056529404054)) (node (lf 8523341871) (lf 9150395804158429397038) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 135250735710222) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 127550328258572) (lf 3514795) (lf 3514795))) (node (node (lf 128104447385737) (lf 8855364976076177129488) (lf 9002956954059747770404) (lf 128104447385737)) (node (lf 1646665) (lf 8855364996966898057270) (lf 1646665) (lf 1646665)) (node (lf 136355079848104) (lf 1157554857613033508) (lf 136355079848104) (lf 136355079848104)) (node (lf 3440943) (lf 945864778902454284) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92919001391241) (lf 3342697) (lf 1126008766681628686) (lf 92919001391241)) (node (lf 11363716797751741530148) (lf 9297996768450533867548) (lf 9003056050843736145988) (lf 11363716797751741530148)) (node (lf 14027432081) (lf 9150566962934502342742) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 1126029660020228204) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782210711) (lf 918820090991108124) (lf 9224263832052555104278) (lf 118209782210711)) (node (lf 12416524441) (lf 8043744273325080887326) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 10804740108) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 9076536749378697986056) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 6198808649475800924176) (lf 1126015363751493658) (lf 1351717)) (node (lf 499769) (lf 8855355985369596788782) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 1157552657650221078) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 1125982378402168844) (lf 3490065) (lf 3490065))) (node (node (lf 11068532865974057410596) (lf 6420178589958019465240) (lf 9076599816266155704358) (lf 11068532865974057410596)) (node (lf 128106595147913) (lf 9372062982216054931510) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957301805228) (lf 1157554857747251238) (lf 131957301805228) (lf 131957301805228)) (node (lf 3391803) (lf 1099008059235991564) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217805837) (lf 3178869) (lf 1126030756914511886) (lf 42334217805837)) (node (lf 65424767508519) (lf 9372026939125384740892) (lf 9224416980828165046342) (lf 65424767508519)) (node (lf 64327135158341) (lf 9372081032898448162936) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 882780298318807048) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 1135001672419213347) (lf 882795691481792538) (lf 7969822190145161576584)) (node (lf 16845889723) (lf 9150503887250951602216) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 141303216979980) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578693311) (lf 7748515291257270468616) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1324083581899038754) (lf 8855148803294062952464) (lf 7748380198661611896868) (lf 1324083581899038754)) (node (lf 1515681) (lf 9371927869829187059758) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 97865192325146) (lf 1827037) (lf 1827037)) (node (lf 3326235) (lf 945846087204503564) (lf 3326235) (lf 3326235))) (node (node (lf 11879702695) (lf 9371864807339775852568) (lf 9002956955159259398182) (lf 11879702695)) (node (lf 7315529805) (lf 8855419042361449857082) (lf 7315529805) (lf 7315529805)) (node (lf 139654084812974) (lf 1071954578654478386) (lf 139654084812974) (lf 139654084812974)) (node (lf 3211591) (lf 1098960780235292686) (lf 3211591) (lf 3211591)))) (node (node (node (lf 44531361898505) (lf 3187075) (lf 6567779563046216957974) (lf 44531361898505)) (node (lf 105015642841239) (lf 6862999530218191224862) (lf 9224435001823744327762) (lf 105015642841239)) (node (lf 65427317907539) (lf 74769005494280) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775456441) (lf 1044909887320080392) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120958896832669) (lf 927853678659469347) (lf 1098969576328445978) (lf 120958896832669)) (node (lf 16980091067) (lf 6863008545114027376684) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 91268122460174) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 8781695088973470040072) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678582308) (lf 6863008529720864587792) (lf 7305793448880598712356) (lf 89464347826477860678582308)) (node (lf 116561924391109) (lf 9298140896832749518900) (lf 116561924391109) (lf 116561924391109)) (node (lf 1908841) (lf 135250735710234) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 882803388063301644) (lf 3211559) (lf 3211559))) (node (node (lf 7583703057) (lf 9150296715071022415900) (lf 8560181060790966075442) (lf 7583703057)) (node (lf 5436465167) (lf 8855365009061525962828) (lf 5436465167) (lf 5436465167)) (node (lf 132507057856721) (lf 1157562556342026308) (lf 132507057856721) (lf 132507057856721)) (node (lf 3457357) (lf 801730896981164046) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13745036271621) (lf 3539297) (lf 1071954575231434766) (lf 13745036271621)) (node (lf 12550856883) (lf 8855256896282189807644) (lf 7748524331441874059332) (lf 12550856883)) (node (lf 5436448841) (lf 9371909873022863589454) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 1157562557281550418) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 711647908310794256) (lf 7305793441184017317910) (lf 1237015)) (node (lf 3825639449) (lf 7896107270340352737310) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 1098966828892192776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 945830694041632776) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1135043453861691427) (lf 945864778902454298) (lf 1318945)) (node (lf 17114325179) (lf 7822239238048180518958) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 88520752578582) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 135247849177100) (lf 3293449) (lf 3293449))) (node (node (lf 8560081976655523119240) (lf 9298140877041540218896) (lf 9224434976534976888868) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 9150539923744552026166) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 1125990074983677985) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195187) (lf 1098987168514752524) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92369178460297) (lf 3211631) (lf 1098993765584617486) (lf 92369178460297)) (node (lf 134702591025331) (lf 8043699236229295472668) (lf 9076897070334237114436) (lf 134702591025331)) (node (lf 1728595) (lf 9298276023513268551766) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 1126030759531855982) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117659959230615) (lf 918821190502735902) (lf 9076743922658138800150) (lf 117659959230615)) (node (lf 67624059232307) (lf 9371927861033094037534) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 91270269943820) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513899808129212) (lf 7748380183268449107976) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773096719422698307588) (lf 7600761199080276983824) (lf 1126027458379579418) (lf 10773096719422698307588)) (node (lf 1056817) (lf 8043708253324154880046) (lf 1056817) (lf 1056817)) (node (lf 9371950412022486253726) (lf 1098966829831716886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277079) (lf 107756703137804) (lf 3277079) (lf 3277079))) (node (node (lf 12684992677) (lf 7895918115857467949080) (lf 8560172046994641551398) (lf 12684992677)) (node (lf 119310502109321) (lf 8043699252721969889338) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574799) (lf 1157560355305472038) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408193) (lf 1108016358136594444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 25840603766799) (lf 3211639) (lf 747680004065935382) (lf 25840603766799)) (node (lf 65425170161703) (lf 8043537107742221467678) (lf 9224434995226674561094) (lf 65425170161703)) (node (lf 14564368595) (lf 141301337702433) (lf 14564368595) (lf 14564368595)) (node (lf 140204310192311) (lf 1062924286097981448) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50031738740763) (lf 1080959575597105187) (lf 1062939679260966938) (lf 50031738740763)) (node (lf 4094124085) (lf 8043744278822639026216) (lf 4094124085) (lf 4094124085)) (node (lf 8255135771) (lf 141303753916428) (lf 8255135771) (lf 8255135771)) (node (lf 9445881521099734106302) (lf 7748524298456525225992) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100067236446375) (lf 6862945479326081286160) (lf 9002758795676143108132) (lf 100067236446375)) (node (lf 2105505) (lf 9298276001523035996206) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 141300532297754) (lf 1826977) (lf 1826977)) (node (lf 3473693) (lf 1098968476816801804) (lf 3473693) (lf 3473693))) (node (node (lf 16040452263) (lf 6346391615862070296604) (lf 9003074048749571244070) (lf 16040452263)) (node (lf 7315496973) (lf 9372026955618059157562) (lf 7315496973) (lf 7315496973)) (node (lf 1974385) (lf 1157560356110778418) (lf 1974385) (lf 1974385)) (node (lf 3342663) (lf 91262015455246) (lf 3342663) (lf 3342663)))) (node (node (node (lf 82209907429036952849072136) (lf 3309947) (lf 8560027923010472411158) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 6863008537417445982238) (lf 9076861061328427384936) (lf 105015642742935)) (node (lf 65427317907479) (lf 738678858701897736) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302006923448) (lf 1107960283042791432) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52228882915351) (lf 1135019264605519907) (lf 891810587452260378) (lf 52228882915351)) (node (lf 12684992669) (lf 7600977387255553949740) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 107762944606222) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 9076870015751124008968) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335525) (lf 9150404794865009737744) (lf 9002893903664964468772) (lf 101716168335525)) (node (lf 1630279) (lf 7896044233139708969014) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 747687700647411745) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 1062947375842476044) (lf 3326247) (lf 3326247))) (node (node (lf 16174686383) (lf 8043537106642709839900) (lf 9076689894855773044786) (lf 16174686383)) (node (lf 6375989263) (lf 9371900864724097204300) (lf 6375989263) (lf 6375989263)) (node (lf 9445818464106941382832) (lf 1157552660871446598) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3195219) (lf 1044925280483049486) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 22541666230281) (lf 3260771) (lf 891820483057057806) (lf 22541666230281)) (node (lf 64325255864371) (lf 7379535384781250838556) (lf 9076689904751377694788) (lf 64325255864371)) (node (lf 5436416017) (lf 9371927887421373104206) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 1157560359734657128) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47832447049751) (lf 918813493921341456) (lf 9076680872263355498518) (lf 47832447049751)) (node (lf 8120639513) (lf 8855355976573503766558) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1125988426656464904) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019293) (lf 1107960283042889736) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270353) (lf 6198790635077291409424) (lf 1098987168514752538) (lf 270353)) (node (lf 12819226783) (lf 9297978763947629002798) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1157516373765963798) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 747680004065902604) (lf 3293453) (lf 3293453))) (node (node (lf 12550791341) (lf 9372080975723843518480) (lf 9224480012531250675748) (lf 12550791341)) (node (lf 114912455614661) (lf 9298122883533751631926) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639371844329504812) (lf 1157522971909570598) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3326259) (lf 1062964968028782604) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900812294652559497) (lf 3309935) (lf 1099005860212703246) (lf 900812294652559497)) (node (lf 16443154611) (lf 8043708243428550230044) (lf 8707809067571555745862) (lf 16443154611)) (node (lf 185823505580115) (lf 9298239996915272777818) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923154006) (lf 1126035157578367094) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10330573028833030774806) (lf 1080950779503992862) (lf 9076843001849941131286) (lf 10330573028833030774806)) (node (lf 67624193450011) (lf 9298275992726942973982) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564270233) (lf 141300398063628) (lf 14564270233) (lf 14564270233)) (node (lf 69826975227999) (lf 7231925392399170682888) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 98967590600869) (lf 6420178585559972954128) (lf 1108016358136594458) (lf 98967590600869)) (node (lf 1564849) (lf 9371873826633658515502) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 1125988427595989014) (lf 761945) (lf 761945)) (node (lf 3424537) (lf 129749620047884) (lf 3424537) (lf 3424537))) (node (node (lf 130304812884133) (lf 9297870665461944008728) (lf 9224254833649393369126) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 7896134307331279798330) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648386740367253550) (lf 1157532868319674418) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3522881) (lf 82465117093902) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1216014782356914191) (lf 3342711) (lf 945838390623027222) (lf 1216014782356914191)) (node (lf 93696104730989123407855638) (lf 8043555122140730982430) (lf 9224471024023693590598) (lf 93696104730989123407855638)) (node (lf 16443416787) (lf 141303619682337) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393817) (lf 1125974681820692488) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1270064576834289691) (lf 1144014369366392867) (lf 1125990074983677978) (lf 1270064576834289691)) (node (lf 4094074925) (lf 9298239969427482083368) (lf 4094074925) (lf 4094074925)) (node (lf 137453853442267) (lf 141297310679054) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105473) (lf 9002902895471056437256) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 9371702673355143708688) (lf 7305712384087305895972) (lf 1384489)) (node (lf 42336097181701) (lf 9371765743541136310324) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810593) (lf 127554154201114) (lf 1810593) (lf 1810593)) (node (lf 3490079) (lf 882796790993436684) (lf 3490079) (lf 3490079))) (node (node (lf 1450033) (lf 6862900449926877265948) (lf 7748515314347014651954) (lf 1450033)) (node (lf 130306960629957) (lf 9371864833728054919240) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695729) (lf 1157540566109143108) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490121) (lf 115454224056334) (lf 3490121) (lf 3490121)))) (node (node (node (lf 114361021759633) (lf 3441021) (lf 9224110709665224228886) (lf 114361021759633)) (node (lf 7010591510958326464662) (lf 9297978755151535980574) (lf 9224471042715391262824) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 801729253485199368) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 6124994647185017716744) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696838159) (lf 1080977167783411747) (lf 1071954575231434778) (lf 34636696838159)) (node (lf 4228341815) (lf 8043708252224643252268) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 115459526115342) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 82464848592908) (lf 3285391) (lf 3285391))) (node (node (lf 128104984289447) (lf 9297996761853464100880) (lf 8707755005684329529380) (lf 128104984289447)) (node (lf 179225630408775) (lf 7896107283534492270646) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361843598065704) (lf 801730902282879012) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506473) (lf 1125997771565187084) (lf 3506473) (lf 3506473))) (node (node (lf 11879653521) (lf 8043555121041219354652) (lf 8781596032871411892274) (lf 11879653521)) (node (lf 100949364644900102929432590) (lf 9298140910026889052236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007251) (lf 1157559257941311558) (lf 2007251) (lf 2007251)) (node (lf 3342675) (lf 1125990074983677966) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 872488965) (lf 3318163) (lf 1098969576328445966) (lf 872488965)) (node (lf 11289668611578937106466) (lf 9371729701549977747484) (lf 8781695112063214223410) (lf 11289668611578937106466)) (node (lf 130855844044998) (lf 9298276018015710412876) (lf 130855844044998) (lf 130855844044998)) (node (lf 2056403) (lf 1157554860700041298) (lf 2056403) (lf 2056403))) (node (node (lf 14295670937) (lf 3383707) (lf 9076545764274534137878) (lf 14295670937)) (node (lf 9076653868811560468630) (lf 7822257243650597011486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 945844441561317384) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936633724986) (lf 9076473698983914684424) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550765582) (lf 1144031961552699427) (lf 945863679390810138) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 9372026947921477763116) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 141303216979982) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 107756703039500) (lf 3416479) (lf 3416479))) (node (node (lf 128104984289445) (lf 9298077826646756917264) (lf 8560235096289913225252) (lf 128104984289445)) (node (lf 13826064583) (lf 9371864823832450269238) (lf 13826064583) (lf 13826064583)) (node (lf 136355549880520) (lf 945846087204503585) (lf 136355549880520) (lf 136355549880520)) (node (lf 3522861) (lf 1098986069003108364) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205143287027277828) (lf 3228009) (lf 1044943972181000206) (lf 9740205143287027277828)) (node (lf 11363464596172608782372) (lf 8043618171436002656284) (lf 9002956971651933814852) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 9298140914424935563348) (lf 14027448465) (lf 14027448465)) (node (lf 16443416757) (lf 1099008062255956076) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985504407) (lf 1143993478645309456) (lf 8781541974282720559126) (lf 100615985504407)) (node (lf 12416622761) (lf 9298086841542593069086) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 17247092748) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419804) (lf 7305649318299359805448) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 303139) (lf 7895891089861657165840) (lf 1071972167417741338) (lf 303139)) (node (lf 516153) (lf 9298059828740921819182) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 1157533965952270358) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 1062931982679457804) (lf 3408145) (lf 3408145))) (node (node (lf 1417261) (lf 7895909108658213191704) (lf 8707664934791293583398) (lf 1417261)) (node (lf 114912455614601) (lf 9150666024534118629430) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127393965) (lf 945847192018108454) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424567) (lf 1071984262045827084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 1108015258624950286) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 9150566931048665137180) (lf 8707908146763358076998) (lf 9002857885867424759972)) (node (lf 119861130461395) (lf 9298276037806919712880) (lf 119861130461395) (lf 119861130461395)) (node (lf 16712130775) (lf 738665108095467528) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877015) (lf 927836086473162787) (lf 9224480004834669281302) (lf 14563877015)) (node (lf 12685107379) (lf 9371783751342576058408) (lf 12685107379) (lf 12685107379)) (node (lf 67626206978075) (lf 127554154201100) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711701987074490430) (lf 8781451894593591590920) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368103) (lf 7600770206279531741200) (lf 6567788577942053109796) (lf 1368103)) (node (lf 1548449) (lf 8855419035764380090414) (lf 1548449) (lf 1548449)) (node (lf 1056849) (lf 141298384551962) (lf 1056849) (lf 1056849)) (node (lf 3244315) (lf 801730896981164044) (lf 3244315) (lf 3244315))) (node (node (lf 11142328850567662002214) (lf 9371765728147973521432) (lf 8560235097389424853030) (lf 11142328850567662002214)) (node (lf 22146662476) (lf 8043744288718243676218) (lf 22146662476) (lf 22146662476)) (node (lf 132507191861423) (lf 1157552659529269298) (lf 132507191861423) (lf 132507191861423)) (node (lf 3293509) (lf 891795194289242126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 26939175854093) (lf 3473785) (lf 1107967979624284182) (lf 26939175854093)) (node (lf 135802102669479) (lf 8855220868584682405918) (lf 8781713144053909782610) (lf 135802102669479)) (node (lf 1761367) (lf 88519812956168) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 882780298318823432) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 918844280247222307) (lf 1044926379994693658) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 8855220876281263800364) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 90168610816014) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 8781596009781667708936) (lf 2105599) (lf 2105599))) (node (node (lf 57727112241161) (lf 9297942718657935556624) (lf 9002812838871671652388) (lf 57727112241161)) (node (lf 1459212463588810756) (lf 8043708256622689763380) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1712289) (lf 141303216979994) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 1098969576328445964) (lf 3309861) (lf 3309861))) (node (node (lf 7583703085) (lf 7895918118056491204636) (lf 9076680887656518287410) (lf 7583703085)) (node (lf 129757137707204) (lf 9372062992111659581512) (lf 129757137707204) (lf 129757137707204)) (node (lf 111225898279994892218925104) (lf 1157559257807093828) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3260747) (lf 135247849275406) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 4630618117) (lf 3473761) (lf 945853783786012686) (lf 4630618117)) (node (lf 102816619602099) (lf 7527091322972686172188) (lf 9003083062545895768114) (lf 102816619602099)) (node (lf 1712209) (lf 8855401038958056620110) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1108000967859552338) (lf 2007157) (lf 2007157))) (node (node (lf 14228553880) (lf 3506559) (lf 8707664925995200561174) (lf 14228553880)) (node (lf 3825655833) (lf 9150422816960100646942) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 1157554855733985288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114816699) (lf 801715503818293256) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581619609750) (lf 1144034160575987747) (lf 1098986069003108378) (lf 999903581619609750)) (node (lf 8523341855) (lf 9371756733043346669614) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 141303753916430) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 129749619949580) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160329) (lf 9150512881256066826256) (lf 9076743930354720194596) (lf 128105521160329)) (node (lf 57729259987013) (lf 9150512902146787754038) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621220008) (lf 1157555957124677668) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457327) (lf 1044943972181000204) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 1044950569250865166) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 9371783744745506291740) (lf 9076843027138708570180) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 9298140915524447191126) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 1157562559026380908) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100066162573463) (lf 981870486713819164) (lf 8707809041183276679190) (lf 100066162573463)) (node (lf 16711622825) (lf 8855419026968287068190) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 17247191052) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 9224110701968642834440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29140078370853) (lf 6715317483540607893520) (lf 1071984262045827098) (lf 29140078370853)) (node (lf 499761) (lf 9298077843139431333934) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 1062938032812687382) (lf 17114587343) (lf 17114587343)) (node (lf 3522833) (lf 90162369609740) (lf 3522833) (lf 3522833))) (node (node (lf 11068532865974057410572) (lf 6862900447727854010392) (lf 9224173768856100552742) (lf 11068532865974057410572)) (node (lf 128107132035269) (lf 9372080996614564446262) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554371571884) (lf 1071947978161569825) (lf 138554371571884) (lf 138554371571884)) (node (lf 3506491) (lf 1108015258624950284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9887797112474236461060) (lf 3277173) (lf 1126034055449444366) (lf 9887797112474236461060)) (node (lf 30239992635415) (lf 9372062967922403770396) (lf 8781713137456840015942) (lf 30239992635415)) (node (lf 12544200349672429731908) (lf 10805583884) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775308983) (lf 891787497707765768) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437673631771) (lf 918829986595848227) (lf 891802890870751258) (lf 32437673631771)) (node (lf 16845856947) (lf 9298077839840896450600) (lf 16845856947) (lf 16845856947)) (node (lf 8255135827) (lf 134151224066060) (lf 8255135827) (lf 8255135827)) (node (lf 140204310388959) (lf 8707745983091911983112) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1324087979945549858) (lf 9150296708473952649232) (lf 8560036937906308562980) (lf 1324087979945549858)) (node (lf 2105529) (lf 9150666020136072118318) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 141299189956634) (lf 1827033) (lf 1827033)) (node (lf 3375389) (lf 1044925280483049484) (lf 3375389) (lf 3375389))) (node (node (lf 16040468655) (lf 9372026936926361485336) (lf 9076743931454231822374) (lf 16040468655)) (node (lf 5436448781) (lf 9150566947541339553850) (lf 5436448781) (lf 5436448781)) (node (lf 131957436039342) (lf 1157555958064201778) (lf 131957436039342) (lf 131957436039342)) (node (lf 3227975) (lf 1107967979624251406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 26939175837705) (lf 3219847) (lf 7231862349700968775702) (lf 26939175837705)) (node (lf 100617327796375) (lf 7527082316872943042590) (lf 9224444009022999085138) (lf 100617327796375)) (node (lf 65426781003847) (lf 88519813054472) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360920) (lf 1062924286097997832) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302559) (lf 981896874993221667) (lf 1107976775717404698) (lf 1302559)) (node (lf 12685058221) (lf 9150404810258172526636) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 141298384551950) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 9076842994153359736840) (lf 3162371) (lf 3162371))) (node (node (lf 89464347826477860678582280) (lf 7527091316375616405520) (lf 7748515306650433257508) (lf 89464347826477860678582280)) (node (lf 13691846853) (lf 9371927873127721943092) (lf 13691846853) (lf 13691846853)) (node (lf 66528037642313) (lf 141303753916442) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 891810587452260364) (lf 3227943) (lf 3227943))) (node (node (lf 11879702701) (lf 9297870667660967264284) (lf 8707755013380910923826) (lf 11879702701)) (node (lf 6375989319) (lf 9298086866831360507980) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107210014928) (lf 945864784204152902) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3359055) (lf 882795691481792526) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 40133315338245) (lf 3162467) (lf 1098976173398310926) (lf 40133315338245)) (node (lf 102266796671155) (lf 9150404801462079504412) (lf 8707755023276515573828) (lf 102266796671155)) (node (lf 7583965261) (lf 8855419053356566134862) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 1157554862176436328) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 774698303698001936) (lf 7748515298953851863062) (lf 30238650343447)) (node (lf 8120639541) (lf 8043681222930297585694) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 1157559253780561928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 1044909887320178696) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270367) (lf 1144052852273938467) (lf 1044943972181000218) (lf 270367)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 738678859641421846) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 137447140868108) (lf 3326217) (lf 3326217))) (node (node (lf 8560118005452542083208) (lf 9371927853336512643088) (lf 9076870031144286797860) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 9371900852629469298742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129722466349) (lf 1125990077601628196) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227955) (lf 1107994367903711244) (lf 3227955) (lf 3227955)))) (node (node (node (lf 109961364504713) (lf 3244399) (lf 1108000964973576206) (lf 109961364504713)) (node (lf 103915996995749) (lf 9150503880653881835548) (lf 9224471022924181962820) (lf 103915996995749)) (node (lf 50033618231379) (lf 9372062999808240975958) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 1157562559160598638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117659959279767) (lf 927828389891694622) (lf 9224317875248083648534) (lf 117659959279767)) (node (lf 67624059232283) (lf 9150666011339979096094) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 97867339808780) (lf 16711885013) (lf 16711885013)) (node (lf 9445872510601273245884) (lf 9002758780282980319240) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773132748219717271556) (lf 8043483056850111528976) (lf 1071986461069115418) (lf 10773132748219717271556)) (node (lf 96718788214909369626001440) (lf 8855364992568851546158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 1157559254720086038) (lf 778333) (lf 778333)) (node (lf 3326231) (lf 108856348983308) (lf 3326231) (lf 3326231))) (node (node (lf 15906218149) (lf 8043492068447412797464) (lf 8707745999584586399782) (lf 15906218149)) (node (lf 128106595131529) (lf 9150503897146556252218) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574767) (lf 1125991177113255974) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440961) (lf 1126030756914511884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43432789811215) (lf 3252619) (lf 801723200399687702) (lf 43432789811215)) (node (lf 65424633159703) (lf 6715389548831227346974) (lf 9003083073541012045894) (lf 65424633159703)) (node (lf 14832804051) (lf 141302814277665) (lf 14832804051) (lf 14832804051)) (node (lf 1144050661371592886) (lf 1071931485486940168) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1270046982769180699) (lf 981883680853491747) (lf 1071946878649925658) (lf 1270046982769180699)) (node (lf 4094124077) (lf 8855419032465845207080) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051474) (lf 137449758998540) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099733975230) (lf 8560181037701221892104) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11678318759) (lf 8043537100045640073232) (lf 9076545771971115532324) (lf 11678318759)) (node (lf 9445588753034933305504) (lf 9372062977818008420398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 115454224113690) (lf 1810649) (lf 1810649)) (node (lf 3490077) (lf 1107975676205760524) (lf 3490077) (lf 3490077))) (node (node (lf 16040583343) (lf 6420178592157042720796) (lf 9076897053841562697766) (lf 16040583343)) (node (lf 59928551661581) (lf 9372062984415078187066) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 1157562555134066738) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408201) (lf 97859890528270) (lf 3408201) (lf 3408201)))) (node (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 8781388851895389683734) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 7896026205547059920926) (lf 9224435013918372233320) (lf 135802505322663)) (node (lf 65426780905495) (lf 1157515273314795528) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854496202495295672) (lf 1125974681820708872) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696870927) (lf 1144026463994478627) (lf 945853783786012698) (lf 34636696870927)) (node (lf 16980091053) (lf 8043699245025388494892) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 141300398063630) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 9224443968341068857352) (lf 3227907) (lf 3227907))) (node (node (lf 92919941079177) (lf 9371765723749927010320) (lf 9076680879959936892964) (lf 92919941079177)) (node (lf 47834058006599) (lf 8043618185729653817398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098120) (lf 747687706754334756) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375401) (lf 1071954575231434764) (lf 3375401) (lf 3375401))) (node (node (lf 11879686313) (lf 9371702679952213475356) (lf 9224263847445717893170) (lf 11879686313)) (node (lf 7449731087) (lf 9298122895628379537484) (lf 7449731087) (lf 7449731087)) (node (lf 9445818463007429755056) (lf 1062958374515998790) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3227987) (lf 1062939679260966926) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 40133852274697) (lf 3309923) (lf 945863679390810126) (lf 40133852274697)) (node (lf 33538661834789) (lf 7527109337371195686940) (lf 9224263857341322543172) (lf 33538661834789)) (node (lf 7583965201) (lf 9150666037728258162766) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 1126027458379579425) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252030385236410391) (lf 927820693310300176) (lf 9224254824853300346902) (lf 1252030385236410391)) (node (lf 12416639157) (lf 9298077834343338311710) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1157562552315494408) (lf 5973401625) (lf 5973401625)) (node (lf 68727732019261) (lf 1125974681820807176) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319071) (lf 6420151563962208682000) (lf 1107994367903711258) (lf 1319071)) (node (lf 17114325167) (lf 9371765740242601426990) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 801729254424723478) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 801723200399654924) (lf 3211535) (lf 3211535))) (node (node (lf 1433773) (lf 5829873772398985314328) (lf 7231925408891845099558) (lf 1433773)) (node (lf 119310502125765) (lf 9371909859828724056118) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441399271468) (lf 882796797234806822) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3391797) (lf 1071972167417741324) (lf 3391797) (lf 3391797)))) (node (node (node (lf 15944059559941) (lf 3375473) (lf 1108013059601661966) (lf 15944059559941)) (node (lf 12416622757) (lf 9371873816738053865500) (lf 8781596043866528170054) (lf 12416622757)) (node (lf 185823505596499) (lf 9372026973210245202010) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 1157562559697469558) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107210760) (lf 918826688060915747) (lf 9076861016248450646038) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 9372080983420424912926) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 108862456250380) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747998) (lf 7305712368694143107080) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 98967590600869) (lf 6715326490739862650896) (lf 1126030756914511898) (lf 98967590600869)) (node (lf 1564833) (lf 9150539919346505515054) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 1157562553255018518) (lf 761937) (lf 761937)) (node (lf 3473689) (lf 134148203429900) (lf 3473689) (lf 3473689))) (node (node (lf 1062952877965025444) (lf 6862945483724127797272) (lf 7748524314949199642662) (lf 1062952877965025444)) (node (lf 8560262142083443753096) (lf 8043708259921224646714) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1648379043718479918) (lf 891810593559330866) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3547567) (lf 738672804676943886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1216014783430656015) (lf 3375481) (lf 1044917583901573142) (lf 1216014783430656015)) (node (lf 93696104730988573316399126) (lf 6862972508620426952734) (lf 9224480031222948347974) (lf 93696104730988573316399126)) (node (lf 14564368581) (lf 134151224172660) (lf 14564368581) (lf 14564368581)) (node (lf 66528440393785) (lf 675614712372772872) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 918836583665713187) (lf 801731996492808218) (lf 1286173)) (node (lf 4094074909) (lf 9372026945722454507560) (lf 4094074909) (lf 4094074909)) (node (lf 137453719216338) (lf 10804740110) (lf 137453719216338) (lf 137453719216338)) (node (lf 1056895) (lf 9076689871766028861448) (lf 1056895) (lf 1056895))) (node (node (lf 26940786663461) (lf 7600842263873569800208) (lf 7748434241857140441124) (lf 26940786663461)) (node (lf 46734143692805) (lf 7527109350565335220276) (lf 46734143692805) (lf 46734143692805)) (node (lf 1777873) (lf 141302814277658) (lf 1777873) (lf 1777873)) (node (lf 3178789) (lf 891803990382395404) (lf 3178789) (lf 3178789))) (node (node (lf 3288719405) (lf 7379409283991684235292) (lf 8560172053591711318066) (lf 3288719405)) (node (lf 1062970472298815684) (lf 9371909869724328706120) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 111225898279995991999184976) (lf 1157552660737228868) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3539273) (lf 127550328356878) (lf 3539273) (lf 3539273)))) (node (node (node (lf 936845490254913672) (lf 3473789) (lf 6567788570245471715350) (lf 936845490254913672)) (node (lf 9076653869361651925158) (lf 9371765731446508404766) (lf 9224480049914646020200) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 882794046778015752) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 6567716504954852261896) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882882575) (lf 1144027563506122787) (lf 1098976173398310938) (lf 52228882882575)) (node (lf 4228341807) (lf 8855364991469339918380) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 141301337702414) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 1744945164) (lf 3293443) (lf 3293443))) (node (node (lf 101716168335497) (lf 9371783738148436525072) (lf 8781541981979301953572) (lf 101716168335497)) (node (lf 179226167279687) (lf 9371846809433940754486) (lf 179226167279687) (lf 179226167279687)) (node (lf 136905372803273) (lf 1157522971775352868) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522857) (lf 891820483057057804) (lf 3522857) (lf 3522857))) (node (node (lf 16174686377) (lf 9297933718055750565916) (lf 9002956961756329164850) (lf 16174686377)) (node (lf 131405666967751) (lf 9371927886321861476428) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007219) (lf 1157560357452955718) (lf 2007219) (lf 2007219)) (node (lf 3391829) (lf 801731996492808206) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 2483101701) (lf 3375457) (lf 1125991174495322126) (lf 2483101701)) (node (lf 1378131176279400482) (lf 6862999529118679597084) (lf 9224416969833048768562) (lf 1378131176279400482)) (node (lf 130856783577295) (lf 9372062994310682837068) (lf 130856783577295) (lf 130856783577295)) (node (lf 2056371) (lf 1157555960211685458) (lf 2056371) (lf 2056371))) (node (node (lf 14295670941) (lf 3408255) (lf 7231925400095752077334) (lf 14295670941)) (node (lf 1515577) (lf 7896044219945569435678) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1157540562082611208) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114833147) (lf 9224047651573859532808) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365592727) (lf 1080983764853276707) (lf 1044942872669356058) (lf 122608365592727)) (node (lf 8523341879) (lf 9372080991117006307372) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 134151224066062) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 108856348885004) (lf 3449251) (lf 3449251))) (node (node (lf 101716168319113) (lf 9371864802941729341456) (lf 8707809048879858073636) (lf 101716168319113)) (node (lf 14362935495) (lf 7896134305132256542774) (lf 14362935495) (lf 14362935495)) (node (lf 136355549880488) (lf 945846092506480676) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359023) (lf 1107993268392067084) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152083120300036) (lf 3260777) (lf 1062958370958917646) (lf 9740205152083120300036)) (node (lf 93091568025198314593337380) (lf 8855274910680699322396) (lf 9076743947946906239044) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 9372026969911710318676) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 1157559260491448428) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 981868287690563608) (lf 9002902903167637831702) (lf 118208171548823)) (node (lf 12416622745) (lf 9371873817837565493278) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 88520752545804) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419772) (lf 7748371176069194350600) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 319523) (lf 8043465042451602014224) (lf 1098993765584617498) (lf 319523)) (node (lf 516145) (lf 9371846805035894243374) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 945844442500841494) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 1071939182068416524) (lf 3440913) (lf 3440913))) (node (node (lf 59926403915789) (lf 8043483061248158040088) (lf 8781451911086266007590) (lf 59926403915789)) (node (lf 128107668906183) (lf 9372026953419035902006) (lf 128107668906183) (lf 128107668906183)) (node (lf 138554573168844) (lf 1157540564095877158) (lf 138554573168844) (lf 138554573168844)) (node (lf 3473719) (lf 1108013059601661964) (lf 3473719) (lf 3473719)))) (node (node (node (lf 42334217707533) (lf 3506545) (lf 1126029657402867726) (lf 42334217707533)) (node (lf 1499191) (lf 9298140883638609985564) (lf 8781695123058330501190) (lf 1499191)) (node (lf 1744981) (lf 9372063014101892137072) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 747672307484426248) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393353) (lf 981879282806915107) (lf 747687700647411738) (lf 12416393353)) (node (lf 16845873339) (lf 9371846801737359360040) (lf 16845873339) (lf 16845873339)) (node (lf 6376087635) (lf 141302814277644) (lf 6376087635) (lf 6376087635)) (node (lf 140204578889967) (lf 9076599799773481287688) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 30239724216359) (lf 7895918111459421437968) (lf 7231871364596804927524) (lf 30239724216359)) (node (lf 2105533) (lf 9150566940944269787182) (lf 2105533) (lf 2105533)) (node (lf 663585) (lf 97859890585626) (lf 663585) (lf 663585)) (node (lf 3277083) (lf 882795691481792524) (lf 3277083) (lf 3277083))) (node (node (lf 11142328850567662002190) (lf 8043618169236979400728) (lf 8707809049979369701414) (lf 11142328850567662002190)) (node (lf 22146662478) (lf 9298122885732774887482) (lf 22146662478) (lf 22146662478)) (node (lf 140203773255855) (lf 1062947379399721010) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342661) (lf 945838390622994446) (lf 3342661) (lf 3342661)))) (node (node (node (lf 44531361898509) (lf 3506553) (lf 1125982378402201622) (lf 44531361898509)) (node (lf 135802102669463) (lf 9150368773764572102686) (lf 9003074072938827055186) (lf 135802102669463)) (node (lf 48934106587207) (lf 725162012505718792) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 891787497707782152) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164998020239958028) (lf 1080973869248479267) (lf 1062940778772611098) (lf 10478164998020239958028)) (node (lf 12685107381) (lf 9297942734051098345516) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 141298250317838) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 9076743914961557405704) (lf 2105597) (lf 2105597))) (node (node (lf 57727112224777) (lf 9371729694952907980816) (lf 9076599815166644076580) (lf 57727112224777)) (node (lf 1459212463857246212) (lf 9371873829932193398836) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 9445732885817342951584) (lf 134151224066074) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326245) (lf 1107976775717404684) (lf 3326245) (lf 3326245))) (node (node (lf 3288670225) (lf 8043492070646436053020) (lf 9224254840246463135794) (lf 3288670225)) (node (lf 1062970472298815684) (lf 9372081006510169096264) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507192107241) (lf 1157560357318737988) (lf 132507192107241) (lf 132507192107241)) (node (lf 3293515) (lf 137447140966414) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 4630814725) (lf 3490145) (lf 1044932977064558606) (lf 4630814725)) (node (lf 12282405043) (lf 7896026204447548293148) (lf 9076897060438632464434) (lf 12282405043)) (node (lf 5436465229) (lf 9150548944137946316878) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 1157560358258262098) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14228553884) (lf 3539327) (lf 9002812831175090257942) (lf 14228553884)) (node (lf 8120639543) (lf 9297996769550045495326) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 1071945231127920648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 882780298318921736) (lf 16846119099) (lf 16846119099))) (node (node (lf 122058542678175) (lf 1135039055815114787) (lf 1107993268392067098) (lf 122058542678175)) (node (lf 12819325111) (lf 7379517380278345973806) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 137449758998542) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 130849265795084) (lf 3178761) (lf 3178761))) (node (node (lf 6789194545579406164104) (lf 9371873810140984098832) (lf 9224317882944665042980) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 9371873831031705026614) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1098968479837356068) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 1062958370958917644) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110512261177481) (lf 3244397) (lf 1062964968028782606) (lf 110512261177481)) (node (lf 101716973740197) (lf 8043681221830785957916) (lf 9003074065242245660740) (lf 101716973740197)) (node (lf 14027399313) (lf 9371927891819419615318) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 1157559260625666158) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117658348617879) (lf 1134992876326117404) (lf 8781596017478249103382) (lf 117658348617879)) (node (lf 16711622809) (lf 9150566932148176764958) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 90170758299660) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131196) (lf 6567788562548890320904) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29139809902597) (lf 6862891436130552741904) (lf 1099005860212703258) (lf 29139809902597)) (node (lf 466993) (lf 9371864819434403758126) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 1157554856673509398) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 91262015455244) (lf 3211543) (lf 3211543))) (node (node (lf 11879686309) (lf 7379409281792660979736) (lf 7305793449980110340134) (lf 11879686309)) (node (lf 114912455598217) (lf 8043681238323460374586) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399170220) (lf 1157555957258895398) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3350935) (lf 1126029657402867724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797121270329483268) (lf 3309941) (lf 1126035154961088526) (lf 9887797121270329483268)) (node (lf 65424633258023) (lf 9372080982320913285148) (lf 9003074066341757288518) (lf 65424633258023)) (node (lf 12544308438262711230546) (lf 10805583886) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17114783927) (lf 945830694041518088) (lf 17114783927) (lf 17114783927))) (node (node (lf 50029859676187) (lf 927837185984806947) (lf 945846087204503578) (lf 50029859676187)) (node (lf 1126004373065261234) (lf 9371864816135868874792) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6107586587) (lf 141303619682316) (lf 6107586587) (lf 6107586587)) (node (lf 140204310388927) (lf 9076680864566774104072) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1324087980348203042) (lf 9297870661063897497616) (lf 8707610890496253411364) (lf 1324087980348203042)) (node (lf 1450145) (lf 9298239972726016966702) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 107762944606234) (lf 1827025) (lf 1827025)) (node (lf 3391773) (lf 1062939679260966924) (lf 3391773) (lf 3391773))) (node (node (lf 131403519221927) (lf 9372080980121890029592) (lf 9224317884044176670758) (lf 131403519221927)) (node (lf 7315497029) (lf 9298140900131284402234) (lf 7315497029) (lf 7315497029)) (node (lf 1144046262788145326) (lf 1157559256599134258) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3260743) (lf 1125982378402168846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 44531361882121) (lf 3244411) (lf 7305649325995941199894) (lf 44531361882121)) (node (lf 135801968418983) (lf 7822230222052832739358) (lf 9076897078030818508882) (lf 135801968418983)) (node (lf 47834326425623) (lf 74775447945224) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 1071931485486956552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 17044242358287) (lf 1080976068271767587) (lf 1125991174495322138) (lf 17044242358287)) (node (lf 12685058205) (lf 9371765739143089799212) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 97867339808782) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 9224416946743304585224) (lf 3187075) (lf 3187075))) (node (node (lf 89464347826477860678565896) (lf 7896026197850478526480) (lf 8560172045895129923620) (lf 89464347826477860678565896)) (node (lf 14228717765) (lf 9372026952319524274228) (lf 14228717765) (lf 14228717765)) (node (lf 66528037642281) (lf 137449758998554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 945853783786012684) (lf 3260711) (lf 3260711))) (node (node (lf 11879702697) (lf 9371657643955939688476) (lf 8781541989675883348018) (lf 11879702697)) (node (lf 7449731143) (lf 8043735291414593568844) (lf 7449731143) (lf 7449731143)) (node (lf 9445818464107210014896) (lf 945864782056669254) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3490127) (lf 891802890870751246) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 40133852209157) (lf 3195235) (lf 1107983372787269646) (lf 40133852209157)) (node (lf 1482805) (lf 9297978754052024352796) (lf 8781541999571487998020) (lf 1482805)) (node (lf 5436448785) (lf 9150566958536455831630) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 1157555961688080488) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47830836387863) (lf 783705503086960656) (lf 8560172038198548529174) (lf 47830836387863)) (node (lf 3825541145) (lf 7822338308443889827870) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 1107974028146950152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084829) (lf 1071931485487054856) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270365) (lf 5756068777307456864272) (lf 1062958370958917658) (lf 270365)) (node (lf 12819292319) (lf 8855256906177794457646) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 738672810918182934) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 82465117093900) (lf 3178765) (lf 3178765))) (node (node (lf 8560118009301034123400) (lf 9372026932528314974224) (lf 9224443983734231646244) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 8043744286519220420662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 1157562554194542628) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 1126008766681628684) (lf 3277107) (lf 3277107)))) (node (node (node (lf 109962438246537) (lf 3260783) (lf 1126015363751493646) (lf 109962438246537)) (node (lf 12685058227) (lf 9298077833243826683932) (lf 9224480030123436720196) (lf 12685058227)) (node (lf 1522266157846528083) (lf 9372081014206750490710) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 1157560360539963508) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 963857187447529502) (lf 8707908120375079010326) (lf 1253401)) (node (lf 34638576115739) (lf 9298239963929923944478) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 141299189956620) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 9076545756577952743432) (lf 2089087) (lf 2089087))) (node (node (lf 10773132750418740527108) (lf 6198817656675055681552) (lf 1126029657402867738) (lf 10773132750418740527108)) (node (lf 1564861) (lf 9150512897748741242926) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 1107974029086474262) (lf 778329) (lf 778329)) (node (lf 3375385) (lf 115454224056332) (lf 3375385) (lf 3375385))) (node (node (lf 15906349229) (lf 8855148807692109463576) (lf 9002893904764476096550) (lf 15906349229)) (node (lf 8560262142083443769540) (lf 9298077849736501100602) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856700463) (lf 1157562554328760358) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473729) (lf 1126034055449444364) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43433863553039) (lf 3277175) (lf 882787994900316182) (lf 43433863553039)) (node (lf 93694038668630720082395158) (lf 6862963501421172195358) (lf 9224444002425929318470) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 141303082745889) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 1098953083653816328) (lf 2039929) (lf 2039929))) (node (node (lf 1270064574955225115) (lf 927841584031383587) (lf 1098968476816801818) (lf 1270064574955225115)) (node (lf 4094124061) (lf 9150566937645734903848) (lf 4094124061) (lf 4094124061)) (node (lf 122060556427474) (lf 141304022384652) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445881521099197104318) (lf 8707754990291166740488) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12215189671) (lf 8855193839290336739344) (lf 9224119724561060380708) (lf 12215189671)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 115459526115354) (lf 1810641) (lf 1810641)) (node (lf 3359007) (lf 1125990074983677964) (lf 3359007) (lf 3359007))) (node (node (lf 131404458746023) (lf 6641539521041959993372) (lf 9224471006431507546150) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 9372080998813587701818) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946257) (lf 1157533969039278148) (lf 62129856946257) (lf 62129856946257)) (node (lf 3424585) (lf 107756703137806) (lf 3424585) (lf 3424585)))) (node (node (node (lf 96767761850504) (lf 3391869) (lf 9002749780780306956310) (lf 96767761850504)) (node (lf 135802505322647) (lf 8043600158137004769310) (lf 9003083092232709718120) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 747686057956655112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 675614712641273864) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 963883575726948387) (lf 1044932977064558618) (lf 52228882915343)) (node (lf 16980091037) (lf 9371864818334892130348) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 141300532297742) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 9224470989938833129480) (lf 3252619) (lf 3252619))) (node (node (lf 128104447402149) (lf 7527109330774125920272) (lf 9224254832549881741348) (lf 128104447402149)) (node (lf 1468220762757857351) (lf 9297996782744185028662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098088) (lf 801730896981164065) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424553) (lf 1098976173398310924) (lf 3424553) (lf 3424553))) (node (node (lf 11879686289) (lf 6715389547731715719196) (lf 8560235103986494619698) (lf 11879686289)) (node (lf 61028197523471) (lf 9371909871923351961676) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023669) (lf 1157554859894734918) (lf 2023669) (lf 2023669)) (node (lf 3277139) (lf 1071946878649925646) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 40134926016521) (lf 3342691) (lf 1098986069003108366) (lf 40134926016521)) (node (lf 64325524299827) (lf 7600896313666168111132) (lf 8560235113882099269700) (lf 64325524299827)) (node (lf 14027448525) (lf 9298239990318203011150) (lf 14027448525) (lf 14027448525)) (node (lf 16712114357) (lf 1126027460996972648) (lf 16712114357) (lf 16712114357))) (node (node (lf 1252047977422454807) (lf 981863889644052496) (lf 7748524306153106620438) (lf 1252047977422454807)) (node (lf 12416639145) (lf 8043708244528061857822) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 2214707212) (lf 5973385289) (lf 5973385289)) (node (lf 68727731888189) (lf 6125057697579801018376) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1319069) (lf 6715299469142098378768) (lf 1126008766681628698) (lf 1319069)) (node (lf 17114325151) (lf 8043618181331607306286) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 1157522970835828758) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 882787994900283404) (lf 3244303) (lf 3244303))) (node (node (lf 1532077) (lf 6198808653873847435288) (lf 7305712385186817523750) (lf 1532077)) (node (lf 128106595147973) (lf 9150566945342316298294) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091597) (lf 1157532867514368038) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424565) (lf 1098993765584617484) (lf 3424565) (lf 3424565)))) (node (node (node (lf 24740152582149) (lf 3408241) (lf 1126027458379579406) (lf 24740152582149)) (node (lf 12685058213) (lf 8043735265026314502172) (lf 9002956972751445442630) (lf 12685058213)) (node (lf 120410953392339) (lf 9298276025712291807322) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 74767730311176) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330573028833030774792) (lf 927833887449874467) (lf 9003083047152732979222) (lf 10330573028833030774792)) (node (lf 11584834534455804051482) (lf 9371729708147047514152) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 141300532297740) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747966) (lf 7748434226463977652232) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11544101029) (lf 6862900443329807499280) (lf 1108019656671526938) (lf 11544101029)) (node (lf 2105535) (lf 9371900848231422787630) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 90170758299674) (lf 729169) (lf 729169)) (node (lf 3490073) (lf 135247849275404) (lf 3490073) (lf 3490073))) (node (node (lf 1433647) (lf 8043537104443686584344) (lf 9002902911963730853926) (lf 1433647)) (node (lf 6107553869) (lf 9298086856935755857978) (lf 6107553869) (lf 6107553869)) (node (lf 1648386740299874350) (lf 1157533967831318578) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3178821) (lf 747680004065902606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1216014783430770703) (lf 3408249) (lf 1062931982679490582) (lf 1216014783430770703)) (node (lf 101717107957927) (lf 7527055295275178770462) (lf 8707908153360427843666) (lf 101717107957927)) (node (lf 14832804037) (lf 137449759055994) (lf 14832804037) (lf 14832804037)) (node (lf 66528306077785) (lf 74768535633928) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537051025421) (lf 927843783054671907) (lf 882796790993436698) (lf 33537051025421)) (node (lf 8389107765) (lf 9298275998224501112872) (lf 8389107765) (lf 8389107765)) (node (lf 137453853434066) (lf 17247191054) (lf 137453853434066) (lf 137453853434066)) (node (lf 1056893) (lf 9224263824355973709832) (lf 1056893) (lf 1056893))) (node (node (lf 22542605918217) (lf 8043564121643404345360) (lf 8560090981101837107236) (lf 22542605918217)) (node (lf 46734412128261) (lf 7600896326860307644468) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105561) (lf 129753177489434) (lf 2105561) (lf 2105561)) (node (lf 3195173) (lf 945847186716147724) (lf 3195173) (lf 3195173))) (node (node (lf 3288719377) (lf 7526983236581629083676) (lf 8707746006181656166450) (lf 3288719377)) (node (lf 120960239378628) (lf 9298239987019668127816) (lf 120960239378628) (lf 120960239378628)) (node (lf 111225898279995991999184944) (lf 1062957275004371012) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3162443) (lf 129749620047886) (lf 3162443) (lf 3162443)))) (node (node (node (lf 936845490254913672) (lf 3506557) (lf 7231871356900223533078) (lf 936845490254913672)) (node (lf 9076653869361651925142) (lf 7379535385880762466334) (lf 9224444023316650246252) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1157532865501102088) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243499579) (lf 7231799291609604079624) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431767) (lf 981902372551442467) (lf 1107983372787269658) (lf 52231030431767)) (node (lf 4228341791) (lf 9371873825534146887724) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 141302814277646) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 90162369511436) (lf 3318163) (lf 3318163))) (node (node (lf 128105521160359) (lf 7896107262643771342864) (lf 9002902910864219226148) (lf 128105521160359)) (node (lf 179226167328839) (lf 7896125297933001785398) (lf 179226167328839) (lf 179226167328839)) (node (lf 136905372803241) (lf 882795697723179044) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375405) (lf 945863679390810124) (lf 3375405) (lf 3375405))) (node (node (lf 16174686353) (lf 6715398554930970476572) (lf 9076743938051301589042) (lf 16174686353)) (node (lf 131406606491847) (lf 9150666036628746534988) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056439) (lf 1157562556476244038) (lf 2056439) (lf 2056439)) (node (lf 3424597) (lf 882796790993436686) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p40638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21429d9c6eb0dce169c2d486e5174e1ba45d5856d16fa15bc560856b0db6157c2ac855106a20d341ab83690c5e2e542fb85f9027213540cc8ba3005e0e844ba848d023610742268b9ca76338842668e02a75f034433e8d70a75b003c9d5c363275315a43df8d6990d6205258ecccf0dca158c2ac835306a20d1c6b480eb143234249c9807b14fa25d4066804300a62de4577819b16394e9e1a3833f0ff20b3a9d2cdff07de38d29d1c43d2623000c3fb88390df11da601387690e1f21ac387414fa5da053a3b9c77326220df29d0c48507114e7e37586e70b4d0c46188810ea73b15fc33a539b83ea04e40c749fda7360b6416a89fca73727e41718a2aa733126c370828f060618dc19a8665272f4dc43da5383884e4e0a9cad36f01cd4e4e19f8551021d4dae2a4936b08a14e462a486c11106201a9c7c79d04594dde18a815126ee4dca9c6d37d09ad4e2e02b805513554e0e1b483b8a6f314849c193788beb1bac21685f4a71332e465d8354a70f0da427e83dea70b1bac2fa538389ea13dc1b849c19362014c4e053818f660cd29bfc5d50b794de621093790acd4df6222860509b54d9e9b38334a6f704e40cc5379873a100a9bbc60305054dd63868812a6e7054413d53718e0e21829b7c5490e9e21e4404444d89c211323c0c8790f011136286844ca6db047c28280ea889b126421a8549089a4dae404936990f21ff2407c70b101e15229b3c7b111072214441472f90da1cba9b2c4cf231d4d7e19a935f04494d8e43c879ca6c30cd49afc79d10f21eca3a2c8550e894d762c18674a6b707d41768139196332c46578354a6b30da423153579b2a365c1aa535582424d0c2af8354a6a7039c116875110c61e7a9a8c139269f0bb41224109823a04229a6c5030d694d2e36485caa69308f40b98140896f12dc9a15347847202229a2c1210976032a9a1c12101954d061f89212a67f047418881088e3b1c7443687e0973f2e7c3b5533d8fc61fd2439c80510e54cee02f871f0f994ce694687e0a66f0b94998533580be1db438fc8550e3d1ea644287a88d8b1b7428c86c4a6671b7436253318dbe13cc19a80e70f664cbe43c874ea65b1b8c2f1932b866a210c42287b6a653036c3a386fb0fca0f1a993c7f5264b21544374383873e0e0a3f6c8850fd920b6435882ca647090c0a15321a5da052a98fc8170ad11cce41c8732965f1bac37386e516ae2d442c88b2ea63b158c1a9835100f54c36986837a8fa320143e8531ba57a0f1a37ac6f500054c6612380b4a62f0fa495146ff80061bf637f86fc8e071c0c3b953158ee64c4e1bf93118e061f4a3a1c0ef01b6017c3a1930390da1c7296ec3f125452e6e09392dd029d1fe63fc86eb0dce1b949818b9aa61f049c37586e90b0a161c1c5815b06f6052c986c7d1100a1dc2985c46d25df0dfc970c43d25a71f2c5cfc86d0fe52e6e34881a10b951f8e42a87e28ff3049c37386e526061a442fc85ff0c0a181c3fc8b9f1b9e370c6dd844b173615a2964c3671a9b1efc37786ed8dda000a5cdc81b0df61fdc5cd843a973f15642af8463068e0ac409383530ad2206c37d87970412085c075808e9727003c09b47f98562049c3fc8dc325c2383a3fcc12725ea1fe25c7c12725a51fe63fc8127171e093c6b684cf0876111c9648370971f1ba43728dd3173610f431b863918811fe615887f9067e05141a6827d024e2e4c5c7843d25862e6e2678d4c97271ba43738dd31c6e35b42678b9f25fe2e825c7c6eb0dce1b945c992ef0c662e8c5d38b8f175a16dc58e819b0b522bbc2c984cf1ac12e4e2b18551080d1fe60a2833f069a09f409386e91b9a381c7178e31049e082c3c987990de61bfc42987f917262e6c232846d1bf20e1c1cf92951c2e19645cf4b9b9c0e38c437586e90dce157c2a8863f087219643078e17173616141cf848c9727381c71786e90dca157c2ac84631bc6112c21c8b930c662e52984c6fb25a11d9e3818766a60f4a9c3f852f18dd61b9c978530582b604fa981c5590aa24c0630284d6971716e42da8b8aa5cf049c97352ff8c22183c10492fda5d210ea97dc8050ff14bd697a8568a5f3185497bc56908764bd640d92f390721fda978c1b50b514bbe37586e90dca2eac5d285b317194bb62b4876b10da205a975c43d04164ba63fc88050f314b9e0e0814ea5cb05840a652e3824e4b8612792c38ad24b0c10552df87d20e2296ec76b0de61e4c10552db833e050a96cd28d0f254b5e10387930de61dac0a652d5849a34e2969c24f04154b4640d8568a59f1e44966c86b0eb94b2e96592c30ad14b2e11082088e2f21ac38b52c987924ac2963c459011d4b1694787e2a587206c960c8390f2d4afe1e292bd80061f8c42a86f4a57711641b852b98c722d5295bc639256b18dc61052a3a55e0f1a573c6eb0dce4a8c57352b3900a1f9a958c3c5255f1bdc3f152ad86fe4aae94b87e0a5531f7c953c86b0f7d4a962038388a5471bac37385950b2e2d3a573cae70b222b92950c6eb0dca2d145a585b3078d4a7e09a929d80061d7443586eca53715a41bf9299902e4a5e43687caa52b35942678e068def1bdc40cc8190ad14a4e60d85b518294a462ca859718754a3e42a8818a51b21b43b5528b8dd61b940e985caa5130fbc1e35287824e053a102c12904094a160948206a5070d441a681510321) (ReplayFast.packedGroup 6 0xd646f043958dca14fc5c283950022158c1a9835100fe21444ba453f8106158c2ac88610dca1bac5d386e9175614fc560856f0532020c3738bad0db6158c2ac8b950c1e1284275866710be1c143fe845111b70d5c1ee453f872a004404186e90dce158c2af8351069a14fc53e8e2711b615ac1de819906d2090c31748db8a7e020c53e8e270792158c2ac8e1510c20e541c580830dca236c37486e70abe154431782170bee17ec2fe8e291c0a372410387910dde1efc62b8de1073e37dc246846d1739315e004836294fb020c37286e917561b9c5d685630ab2183c5ca886186d20f7229fc0830ac615641ee86e50dce2eb429f86e917561b6c1ab8369172a183c25084eb10c215ac333885f0e0a1ff422848618dce1b945d68369172a1ba45d5860f0dd62e9c1ca80110b262bbc1a8834d0332065c09c81590c5e38642ea81d31c5d0e5604186e50dd22eac3758ba70dce2eb42b1855f06a20d341ca856b0ade2b044308c8d077a06642c9859115de2e1409c836916b618bc3088c9490c31b943758ba70dd22eac1ca856f158200bc4ba8861170a214637286eb174e1b9c5d68591010615641a9834719920114428486181061f562b1855907c511ae03a84158e4e1c1c39d80be81ff024c37386e5175a1b6c2a88353067e13cc1728549066a03fc0868a7c872b020c37286eb174e1b9c5d685630ab210542c88b850a7e11ac1ca83e68a7f1b943758ba70dce2eb42c98aef01061ba45d58351068e0a6414a8ac116b604e40de446b8dca1ba45d58b950dce2eb430786eb174e10542c98aef01060d441a3846b1916325431781bd0272161a235c6e50dd22eac5ca84a10dce2eb430786db0cce219438487790dd62e9c20a8591170a164c57780830ac615641a883470a7e0f9c0de83b5025638640b7862f02722b0220ac0830dca1ba45d586eb174e1b9c5d686db191a38541da853f082a210438388610faa11ac5ca860f0942199a235c6e50dd22eac0418c8d0faa38541d583b50dd62e9c29f841510821c1c3bb8de11bee0e2c223846b093612a44e28031158205bc007837d06ca2e8e95387c88fab0a6414d8ac100622712235c083191a38541da86e50dd62e9c29f841510821c1c430873b18ae1ba45d586e7175a1b6c33386650c2211ac5ad80bd2791105604186e50dd62e9c36d85630ab2179420a854787ce2e1229fc1e903d62b04017897488d7024c31880830dca157c2a88e15075637dc24a847517390e5604186e50dd62e9c3738bad06d22e142c88c8d076a3852041c46b0b1e1b943748bab0dd62e9c3738bad0db6157c2ac85510b4e151c1ca853b0a7e126c25084a509522e745ca8b7d138a0da4231860d0106286417285f70d5a124443b80c10e0a4f1c41f897503d617921cac5470dd61b9c2d3846b0b1e1b943748bab175a1b6c2af85590aa24efc306860f0c222e545ad8463010a021c1ab8369138a28645be811909e60b941ca87050e9e21dc07186ab09ae134c5d143958dca1bac5d384190dd22eac14d81190db6157c2a887390faa217c05d83950cca024c23a863109222e729dfc46b0b1e1b943748bab0dd62e9c3738bad0db6158c1a98351277e286427982e527761ab41978299053621dc56089c50e0a20fc2f28419083a2df44ba803100fd4efe375846b0b1e1b943748bab174e1b6c9df866710be218443387050e0e1c2c43b88410e7e4f0c4e28119017e00449e38975278b07ac20e85e4a7871b9c3728bad0db6020c0408b9516b613ac9e0c2df0d594efe14d8295138a02045ad53bb85ca13cc33386ad10be2c7643c88768a8f1b943748bab163a2b0414c84330dce11ac5d686db277e2e549dd93c12786199c3088b5b0a8e4f149e3897500364f2604289c4a78f158c1a9835100fd4f1637586e90b0e322a2a3c6e50dd62e9c0f486e917560a64235858f0db600440b787770ef21c1c38488410e7a17942a38419083a02fc5be8975005a27129e1c6db0dce1b945d686e9175611ac2198b1d15820a649df8b95093611045ce53c18dca1bac5d381e90dd22eac14c846b0b1e1b6c2b1835306a2218443287070e1221043bc85e502de1074008807f12e94efe30784a109d6199c227936910bd4eee58e86eb0dce169c1e485a9034a11ac37288db0dd22eac5d68b95277a116c22c8e191bba184400793bb06cd4ef637486eb0b0d4eee3e38767026d4ee63b293b3900a1f1258ec6eb0dce16a437286e917562eb41a685fb0c124d4458e446b88d617ec9d986e50dd22eac37386eb174e15bc560834d0b524d4437286e917561b9c5d68b1d96b6184458e53b781d602229d9c60908d71b943758ba70dd22eac2b68b7d0dce11ac2d393b306d21b9c3728bad0dd22eac5ca860f16394ece37286eb174e1ba45d5856d16fa15bc560856b0ac6157c2ac834708c60ef4018936d01151d06386874088d71bac2c786e70b4e0f249d9846aa76b04e40c8446b8dca1ba45d586eb174e15b45be856f1582158c2b5855f077a00c44e284a9053600bc4ba811b002218343738bad0db615641a9834708d618945ad82df017e1ce438288770d5a13cc428c0eb143111ae37286e9175612a414d86eb174e10740f5811b0c1a15b43738bad0db62e5427580bf0e721cec39f87050e0e1c2c3fe87271016219c228844f00ea1524331800d06c611ac32087bf10d6)) (q (ReplayFast.packedGroup 6 0x1b9c1a8834d172a0664121862f08b617dc5d54ac181fe0e4c5604bab8aa2157c24686e514722f745d3cdf71c0a11b47144aef8f7e27142af85630772021c63f8dd71bba0e4451c939f1bc12b3e37586e90b0928e637586e70dca2f9c2c88be08f7f021c37586e9069a0cfc51c85870b0a0e2c9cf85fd174e1efc2fb8de7159e1e5c13e876b1b3d2b3e5678de093971bac37386e513962bbc62447bf82b6021c2fc87bf042e090c5678129191a38b46c58009026a1d74377879104120af46b047bf8bf617e437486e70c5e111c5d58c8d1c0a38b400483650f7e1bbc3f8843b09a235825d5c3cf010d2e9e2fe80871b9236ec1ea8cb694fb049494f46fb9b9238a41a6833f0df528e604385630abe0ef49cf8a3914fa2e545d58243159f2e9c2c88ace97571b9c3728141174e16442ca853f160d2e9e37586e70dca312429f89ca972b158c2af83bd0dd61ba43728b951c2a311c5f08b9d8ae62b7253ec351067e0d1c1a693550332065c1218143070e02a40ce8158947315641a98351069a0d1c51c819904864eda51cc5630abe0ef437486e70dca29f45ca859118962f9c4e78ae10ada28e25cac5630abe0ef437486e51c2a37846468393158e2f925c2c3cf1bcd2b1e2b78ac696fb007c6454b638dce1b943748c4b0dd631242b1855f077a2f9c2b6801d19152d6e57b8591188e2cbe31b8c3095ef1ba437386e5189618dc61b4aef8b2a2c1a567c6e70dca1bac624856306a60d441a3807f037a266c58380470b2a33224e5c6eb0dca272a560c38f1be529f637586e90b1a1b9462389cd15ba2f842b98a398042322a50ccdd325aa36ca4e5c5910b2e2c124e2c6eb0dd2158c2af83b90b09261e230837092eb09e432a481b899a38e2396c3b506d90e5637586e90302161a043c087273e1b943738c090dd6300c2ac835306a20d1c0de8af7263a0e52386c70d0e591fde0af8da88f3b006c6454395930e0e540758a3886ef0ddc34ed2990ad1081e08b9352810f04ac37486e5180e1bac60180870ada15bc5ed8acf040e261c34e811b0fee04e45b186e90dca301c14a86e718120b7c3758c030ade2b3c2b68bdb273e08b43ce87050e72206c00880311396210625480be903715ac2b1855f06a20d341de819706e2118471385d5251638ba3fbc69d0dca1bac601939f0dce302457b85932646389a34ec6e50dd2301c3758c03010e15b45ed856f159e081c4c3939f0dce3024308860f16c62fcc09c8af7072a2102103c56306a60d44017807e810f4e7c37486e5180e1b9c60486eb18061a745b1881b040e04e43fb8af71472164c71380870c1e2fca103d3bd040d23d612787f91c79206e372869d04862d8a3fbc6e50d3a2d8c103939f0dce30243758c030ac60d4c1a8813903162bdc03f8395130d1e5e37586e902ee161a34ec207273e1ba43728c070dce3024375834d067e184434e8e270bfa37242fb85871c5205dc37dc7971b551a7637486e5040e23d43758c030ac60d4c1a8834d067e1a742fe85f70bf6161c2c2818b02ee01fc13e89870106046c0f585690716085c37386e90c5e111c37286eb180630242c98af705be301c2af8551102a206c37786fb0f7e1fdc1b0897504062ee40cd8b2f27322fdc21c848d073e376a4bac4471ba625d46e1469d8dca23d434e85688f2f09f43b5c24f01051a7640b86f30f961dac40a86ef0f7e1ba43728c070dce30243088c5b199e0b7c10388f50dd6300c2b1835306a2161c2c2815b031605dc1c5807f192a36c44c38005029605340f58363273237941be839f1bf5081e9cf86e50dce302470a88f50dd2301c34e8e190c221a543078e210c0a181c2ff8e031b8a386c98487970fee081c4bac6370871236e40a85688d3b183437286e718124e7c70a8cc702561ba460385f90bf63884121869d16c618bc2308447052a380c36d8ddd001a0d9c11687bf0f3a1bbc38287f110be10e424d866690a315a496283c29083021c51c47fd8e9e21e439c47dd8e12210a2a3cbb90cfa2ff229fc351068e06f21cac5930086332207fcc8318fe0e3464540838dca1bac5d3839516fa10643748bab0ada1b9c5d687dd15de164c36d81e50bca210c384880d0f6e2104383873b0a8e020c713861116b61ff44e2829b023214fc2528087017603fc50c47dd8dca1bac5d386e917560e545be856d01061b9c5d68351068e236c3088b5b0fba2e142c88e15037a1bac37481390b191f7642886e50dd22eac3738bad11b618445ad87fd138a0a6c3758ba7072a2df42b684a50832020c2b1855906a20d1c1f381bd06ae04ac09c839915821f740f4816f0e1a1df246dc6e50dd22eac3fe89c50536151c3758ba7072a2df42b684a50832020c3738bad0db6158c2ac8e270cce16444328b850e121f6442888db0731214637287fd138a0e545be8011003a4f1c4ba47fd8a7e1b943758ba70dd22eac1ca8b7d0ada129404186e7175a1b6c1a8834710a21ff40428b5b05be0a54333885f037a1c14095938e8ffb14fc37286e917561b9c3fe8bac90a3151c29f86e50dd62e9c3748bab01061b9c5d68aef0b26389c3fec6110ff9151e37586e9072a161437286eb174e1ba45d5839516fa15b404186e7175a158c2ac8e150b222e142a383e68ffb02145ad454788c214fe1ca836f0dce1b945d68b950dd62e9c1ca8b7d0106158c2ac85470b22) (q (ReplayFast.packedGroup 6 0x183c61384a1270e2f8411dc01d0d1d01be03785630ab20f8c2c786e50dd21bac6238351067e0d1c1a68065012608b49aa89cd053612a41a9807f132e03743738c490db632549dd8ccf003a006c2b5804317c22b74582938717ee0242037c5630ab20f8c2c786e50dd21bac6238351067e0d1c1a68065012608b49aa89cd053612a41a9807f132e1b9c62482e509e6045c36d855f0aa218342fd86ad10ee1c14404885f0cc618c42488c3108e211cc6618c8700de1522116c6e70dca1bac62482e509e61ba462380110476309c250822d139a12a43d9470787a632b2347c1170e9d08b625086e70dca1bac62482e509e6045c3748c470db6158c2ac8351068e375c0428b6f01c61d443aa87070e161e7c43f822d0d5a04ac2c781bd0eb1128603280930dd61b942ac855106a60cfc0868ab9019a033c5e98c3d0d1e136a11dc06501261b9c37286eb18920b9427986e9188e1b6c2ac855106a60cfc30784a10ffe043455c80cf187a136c26b867708661aa443d870704751ffe37286e90dd6311c25086e71892183c17284f3022e1b6c2b1855901c61d443aa87070e161ffc43f84510d5a0d5c1ef808708b60f5466747b3822e0a6c3a7c0bf0ffa038a227c20d059d08ee3ff844e80cb1b9c37286eb18920b9427986db00ca1c1443b87b30b1e1aac11d8b050cee1b9c37286eb189215642a8819f158d08ee37386e50dd63124279811700ca1c143a78c070ac60d4c1a8804304751ece2ac856307c61eca563cbd309b64b523d9c6e50dd61b9c62480650e0a021c3a784f3022e158c1a98351180e011411d475987c6272c043423b80f6265a116c611052a08b2103c085007501ae08b80e680cb1b9437581170dd2311c39c8065139a12a414d80ba80cb1b94375806516de217c3748c47069a0cfc0358dd7010a34d4613823b0942081c14780830bee09fa103c34d1bae34d419f86e50dd21bac62386db0cc618c413f80830bf62cba035c6e50dd6158c1a9835100d6265c060807e80d71b9437486eb188e2b1c618849b10121d643738c4909e6045c36d8207064a0a3c04180a501822ae428b8549020a01ac0338c62840f217c37286eb00ca2dbc3748c47158e30c424d82070f661b9c62482e5022e1b6c19a8dd70cc618dc04180a515720c2417f8b5103422f4a103c6eb0dca0cbc0f381e315ba2c1437286e90dd6311c36d8dd70182081c3334ac78dca1bac0328b6f10be1ecc3738c4905ca045c3748c470db6158c1a98351014e02a455c8083051e0c1419a8dd70182021403f8c27132e12840f381e30cce2b7458282078ad62fda032c7b30eb21ce437386e50dd6312417281170dd2311c36d856306a60d44308829526f627341038537093612842528c31184e2f8465480a701522ae40418305066a01ec4cb8065158d32a696b8d3480cb1bac372855f069a0c9c0f3806515ba04140188ab9014e4d0a563c6e50dd61ba46238207094a2f8424d8c310a6e1ce49bd89cd052a1ecc3ac86e718920b9408b86db1952029c0548ab901060c1419a810503ce01a456e803118c5081e37286e90dd6311c14a86e71892184436d885f0cce1ce49bd89cd1012081c37386e50dd631243748c470c22085c5638d350c5e4b5e22d84611a5d2b1e2b586e50dd21bac62382950dce3124308821705ca13cc08b80dd0db6158c2ac855106a60d441a680c100fe265c0228087271e2f84563841b03321524095808f045a34bc3cf84590e0e1d4443d80e30d52132c96b538f8ac6157c1de8369011d081e2b586e50dd21bac62382950dce312430882e509e60d441a68ca9040e03040958c630332059c56e537b852a045c25480baa6df1cf43bcc8450ef1214e08c8852965f1b9437486eb188e157c2a88d3909222cba9a9c335017a1ed439dc8630e754c263da8334a5af19dc26c8c3ca5ab19f461e52c58dd61b942e5529fa72e0cd2235c11908d54a6639d88630e4d375e37386e50dd631243748c470c1e1844613808516dd1e8644287a09afb045c067851326de0392697c5630ab20f7a65bc8110e7d2df62b88b7c98b737cc1f78e16980f0b940734ac18c224f0207fcac101fe375c1c88ddc98071c2c08c873f017d2e7637586e70b512b1e37586e5158e15b45ce4ac78dd61b945638be097ef0d441a6937a8f3b15bc3ce4b5b8eae201a51cc5490e531cec431880a8e131c243944757910a1d5a429c0bf0ffa039a3dfc6eb0dce1b9455e859115711bce3c986ef90da214a22dc45b0dce1ba4317823b04862f7410b89870f7e1bac2fb85a71472378437d8e2916b6362c060800f17e615a440a88170dde1bcc3ae8853026a056c0ab8465048e19025f9c353272602ba51cc6eb0dce116c37485a70c5e090c51c808688b74e7c22d4be5857a4b0a5eec125025235f222dc087130e1efc22d85fd17ba272c312853f02ea05025eec4471bc2372409485f716b603045ed838b17ba00346644bdda7520d925edc56306a60d4403d80348df31be40014b5b9a5e37241a6833f04fe38a4128808288b717f422d89870f7e021c37586e70ab20d4c1a38bb9010617dc31285a70df62d6c06093b696b7157c2a8849116b628625dcc34d067e17dc13e4bab824e4b5a5cac0c101652d6e37586e90dca2d6a577d39f0a7d28e629f89ca8f7f021c3df89c515de2b049cf855f0ac60ee451c89c50dd2) (ReplayFast.packedGroup 6 0x2b840188175139e197c6d8829b095202fc2358d090e7e210440888470e56178232fc6e50dce1ecc3748c4b00ca1df42b78ae10062273c0ba899b023600ac1d0858d03d2004436d85630aa20d4419f86610cbe02fc235873f1022211c42085e1108716c40ec84071399210637386e50ac615642c787bf07ce293c0228c088efb1b94373899b02361ecc2c681e9002204ac3748c4b00ca1b6c4fa85b10bc6210c42488450f7a1cf43be8a2d15c200c44e7829b108128b614c816e93eb00ac3d983ab19fe1b9c37283530aa20cfc29f81750066217e06081111a5628b455e453f9c2e33fc37386e506a20cfc29f8da88f67004401583730dce1b943748c4b00ca1b6c1a8833f17ce10642b684a5072e1f6c4088847159e33fc98e899b006e07ac0ba85e31b521cae2d8853f838227d2015c7b30e560d4419f86e50dce158c1a9802b00fa266c2a88409139a308c375819d021e16a455e80550a7d1ece395928b0dca1b9c2b1835106a600ac03e899b0f661bac374834d031e161a395c6e50dce158c1a88353005601f44cd86eb0abe154442f83bb0f2e1cac502c4030b91217e37286e70ac60d441a9802b00fa266c3748c4b00ca2f9c2b68acf19fe322c226c063198d00ae37386e50dd2312c0328011005615b42b78be715c207a4018802f139e266c14d84a9083a1134235475980ca107437386e50dd2312c4e784a90536046436d80bf0e7e204442385e10f7e293c3ac8045160e302409c836901191efe1a98559068e03aa226c0650dca1b9c3748c4b005615b45f3856f15c200bc4cd80310ac6157c2b583b706a615641a3844d01d6022a226c6e70dca0d4c2ac834706d2302402280eb149d00ae37386e50dd2312c01587bf0056113437286e7263a266c08d801110be204439f86e91896281457080311082273a502c15b2779217e37286e7263a266c015844d0b1a07a400886e91896019436d877b108e178c2d8872b028a0604570829902d9163637386e500ca0d4c2b183510b19113601581e900ca1b9c37286db06a6158c1a88cff1be6281422685e30b1b107403d899a889b004437386e51086211422689cf01822922226c73d10ca31546f986e70dca1ba462586db0abe154414d84a90cca02f431884750126217a0f4c0650dce1b940f481eb15c200bc4cd402b8dce1b94015858d0899281637386e50ac615442d883f70812308a395c5630aa20d4419f8a048b1b02dc5ed402b97b61b9c3728551067e0d4c0888abd022a01945f3841900221bac37486db149216340c5802b133607ac52580730e562044423853f0b1e4f1229fcce70dce1b9429f8b071a06069c6524a4b8dce1b942b1855100aa100c6114a498dce1b942a8833f06a6044455e8cff1a5628b60778d5c940b10240ec89cc93eb07645ab49cd8dce1b94611806516ae16dc4e649ef9906018c65f49cd8dce1b9461186eb16ae173c02b8d04932f2044395495b83d61074038485f892a30da3cec99b0f3a2b823dfc29905362b8422dc031139d03fe22d80ff1a5d113606089ce81ff03fc3df822d0dce1b9403286db0abe15642a883570bf611846148b9d06de17e42fb83b509aa12346218c37086a2e9c6298e030bb2113207fc22d0dce1b942b1855f10be0eec5f380ff10ef11841b7485f8f7e08b437286e700ca1bac37486db0abe15642a88351069a27141ab85fb08c230a45ce93230bf217dc2c3848d031e30dc5d384d5188610d4629844d0bae4a2c70347ff975a195438247bf8dce1b941a985630ab215441a88347067e17ec0cf819d09ae03ac03d810f0d1e2d5c4cd8abd00a6337a3d9c0650dce1b942b1855f06a20d340cc83bb15c22df45f3474f89e6301c3a786ac8f3f121405744a18dd61b9c25080868eb3019437386e50b26010c527475587420db2382c6e70dca2bdc3828c368e9f21fc385c8110ea91c1604c8d388d1f1a3c5248a2d01a627ba347c70b1522033c5e8422d845a158c2ac8b9d07c6116a239d32b0bc908b61a993930ac60d4403d8559068e03ac03286e90dce1b942a8834d033a067c962840708e61c1457783df0d1e17ec0c884d70d221d64116879f0e9e29342b789f48f3f019437486e5133215bc4ad4759874200da3a7c5590aa2135c1a993930dca08b43a7870b195a337c0318c708e9f019437486e517aa15bc562470b81a2033455947058ac615642fe81b507c6021c38285f70df51c162ac834706a603ac03286e70dca164438387bf149e03345eb468f870a0e7c34744738aa2158c0ce92c5080e067c2ac834706a603ac1a8834d02b20e141c48155048e119434785fb07420e7c26b81990bf217f40da8473045a1c146b28e351b9a4a547038129057a4baa382c0650dca17542db8d611c5a134c60d468f8ac615641ef845a88e71b9450286e70dca2d5c5a593af164508b62a8855909aa158c1a8835300f61b946638c8b19fe380c7108063099a265203fcda91c36093c6e240658dd61b942ac8353068e01940758a4a80df0e8401a40658dce1b943758c490dd2311c2b1835306a20d341a3833f00ca024c116807f26aa265c4e6806f010e0114631801b15ba116c667861116de11cc250c5af13963322239c351068e04e49cf81bc80df1b9437486eb188e0d4419f8347069a0194049822d26aa273414d84a90ac60d4c03f89970dce312417284f300de)))) (q (q (ReplayFast.packedGroup 6 0x29e3b9814c805b046c14d84a9082a01ca015c6e70dca1ba4625806506a20d34015802d014e032c4208cff0ada15bc5f38ae10742066207dc39f0b09032e053802b01fe1b9c37286e918960d4c2b1835101f6180442180cb133601f41d58ace81f7029c67a80ff1a121b9c372855f0ab21cac67e40cb814e329437386e506a6158c2ac834701d6293c02283df1811029e1a98551067e043c016802b014e03ec1d5834d06a2032c0c793bc81971b9c3728abd014e00ac2b1835106a603ec1d5807d133601546118381069a157c07e80cb016a014c5ab8151277903f637286e70ac60d441a9802b014e03ec1d5807d13360e7c01680ff0abe15642a8834d068e0cfc4e781e90eb2118c00d80fd15c209140c78603089a04442488abd0e0a014c5d6815116ad1136016834d06a200ac05380fb07561b9437389cf0ac60d4c03e899b073e07a43ac801b15c2063c07f83470ab2157c23180fd048a154419f826d103d07a637386e5139e00ac1a98551067e07a4242880283d31b94373856306a20d4c01580a701f60eac03e899b0aa20d3419f8111157a014c02a8b5718460e0461b8601012e1c146348bad00360a0c0a88ae081fb1b943738b710056029c07d83ab0ac60d441a9807d133603fc3748c4b1852184c64a8063199d03ee053802d00561b9c37286e9189601941a9855106a20d3419f80fb0ade2b840cc802f0062266c4e780fd02222af4029805516ae308c94183810ffd03f60168351069a066401586e50dce00bc4cd803106a6154419f881f250627341c08bf281f7029c01686e70dca0d4c2af8351069a362407d89cf01fa322c065819903d21fdc57040fb8dce1b943748c4b095203ea0f4c02d03d203fc70c86e70dca1ba46258351069a180c1368e1b02ae196c0cc80fb08b507a607f8e191b121b9c372834d068e09146e2822116e103f637386e506a6154419f885e81f703f4008858d01f503f601686e70dca1ba4625806506a6158c1a8834d00fa06643ce40fb8dce1b943748c4b053600b46c48c55071600ac48a80650db6322c05f81e907421cfc6ee8811001e1dec42385e50bc616c429f8569028a207440a816d100a21ac3e2875d06c6165409940a780560dcc37386e50dd2312c0328be7083215b425280a7072e1f64422873d159e315407d89cf053602fa07dc6e50dce03ec5b880650dd2312c5f3856d014e2b3c62a8c8b083212940158373072e1f5c431880b0db60d4c2a8833f0182021404081111a5630a45278abd01fa13b42a440fb814e019437386e50dd2312c5f3856d159e322c0168c5501fe38646c48419094a00ac1b983970fb2211439e87db10221ee436d83530ac615441a8833f052a088c05f89cf018204446958abd01f601ec19a81eb1335029e37386e517ce00b437486eb06a6158c1a8834d002201f44cd801f15c216140cc402d8dce1b943748c4b00ca0d4c2b18351005a01f44cd865f014e2f9c567856d0899029e33080b70cbe00ac07f86e70dca1ba462586eb0716029c23b839f0b0e056c2508d0919ea002401487150f5e1f1c1b183650792184c2258b7119fa08e409c8601139616bc37d44a18dd611dc374802b0b0e0e7c1c58661016e1b9c372865f0ac60d441a9802d00fa266c095806302b603fc37386e50dd2312c1a6833f1976333c00480290e2a1ebc3e3836306ca0f2430984a126b62dc223bc0a70dce1b9432f856306a20d4c016807d13361ba46258065069a065c570856f089b113467f40a786a600ac2a8833f014e0e0408787970dce1b9423b865f0ac60d441a9802d00fa266c07f86e91896019455e80b504f2210c031805316ae0544570856f198d029e3cb802b0cc211dc37286e70ac60d441a9802d00fa266c07f86e91896308c1c480a709162af402a88439a1233fc32c8d0c8cc31b9c37284770cbe158c1a88353005a01f44cd802b0aa20cfc4e7801d00362f9c570866117e60e044e68151103f043c0564803821e02ba330c6e50dce158c1a88353005a01f44cd811b08ee024c3748c4b09520a6c05d873f1022211c32f801b15c2019420e81eb0db615441a6833f032e15ac42185e288ef197c37286e70ac60d441a9802d00fa266c08d802b06e6157c2a8834d067e032c08889cf157a007400d8be715c211dc1c08c23139a015466d809526ee2eb223bc6e70dca1ba462584a9053603fc1a6833f186e025c28b8d3501761cdc442880308ee18c432c8af71a562eb43cb82828cbf00b401586e70dca1ba462583530abe0d3433080cb139e12a414d865e8cc319843cb881f10830e7c567481f8cc21d6424287590dd61ba42c3815b18f21b9c37289150c02326457b87b3a5da05323bec81f0ad11d6663f80ff192a1b9c372855f0ab2321c395c463089630a2330c0ff192a1b9c37286e9189601941a8834d191615bc32c8ae11932065c24589748cbf019437286e70ac60d441a9802d00fa266c20e81eb02361ba462580b7017e11ac39f8811108e197c2b5856d0ade2d8c5f38ae10eb217549788c8c8cbf019437286e70ac60d441a9802d00fa266c20e81eb00561b6c64585e5159e0e7c420402d82561b9c37286e91896019400887b303d2197c017802d15c2273c2b78299145a0464254936f017d197e3d9802b074216340f4801101fe1b9c37286e91896019436d8351067e266c08d877d0ade) (q (ReplayFast.packedGroup 6 0x15442468a0506a6158c2008c3515e609b49c980b4986b15642a8867709aa2e1e1f78b86982b157c2a8848d042636a46d98bed182a19642fe8db097c3157c2a8848d140a2f847184c158cee1ba437386e50ab215446198c350cf213646154be1940a19dc2ac855109aa2e9e5f08d04810738f447a80831c6a1bac37485630aa210045c593a5174d2d8e3fc8b6298274a3494346f78d721bda5c6c00f06c92b660568651015d084e56c8563140a154420082130c0215642ff8e1309aa38d47108d71099e4e9437586e90dca306c60b8c150ade16d43e24ad998aa084c0a286011be213346f98a051bf215642a8867709aa158c2008351069a2e344218bc7182616cc978819115b12e365c68c2898ab2e34109860118aa316e614885f8ab2154433b84d50ac6281420083ef1087210c48a885e98ab084c5c68601140a381c26685590aa219dc26a8563080230a442f8c071a0930a633b8347067e0b3a5c6c6030425217e37386e510bd2b8e32c8b8c8427316c10985fb028a28143fc8ae3067e0d3413e85630aa210046148dd51c7a388471c93a5049e19646188c10985328140a2833f024e0d442b4881710da1f2c0ec8a05028a0cfc1a6827d274e15643fc855109b6257c631856308022b8c5728c55180e30a2631cdcd049e38c262dc609042531562ac87f90aa2136c2b184011ada343460381c109a62cca5f9c6b900c9084e1098bf3028a0cfc50283510ff231545714bf3940a1ba437285590aa2181c2fe84d917e6181c1098a05028a0d4419f8c5583b215442ac84d90abe123450286e506a6158c1a3840927262d8c07589cd10de308c23686b90d1e3562109d3a7140a1ba437285590aa2181c2fe84d904262fce6fc8dfd1be637fc6a98df11bf61ae432c84d11881084e30382130bfa28140a28351067e07642a8855909b2157c2468a050dd2158c2008b63179227342f18bf318b61f645ed8e2f0cb230aa502c6eb0dca158c2a88a04988f04a46234b419682082a629d2970f25311e11081308e4320143904c3d88ea0dfa598cb311b6d30de533805512c52a9e5538053131d30c637486e518624ad40414c318c6618e45c64c139bf217546fb4ba798262e9a53ccb8d14f201544b94c298dd21b9495b837e984f196431f4b3f8c1e2cfa609c633171930461bf863f0f9e215e41c8856972704945c94871907221c25ddc6eb0dd21b9c3728bbb181a304c6078c1115a215bc33d8e20962b2c546094c2397b638c25f9c5510ab213642af848d0dd61ba437281bf17e62f9c5e48c17182a306c31985b51c612fce5258bf31c692f9e6ff8be71c792fb65f68db291eb23d46ea4af98dd61b9c6068c110b262be2603c3f507e237e25f9c5590aa213645c34bed9b4611b46d34beb8ade38525f3c46d1c252f966db82551a792f862a88563081238d46fc8bdb17bf0fc45c34bdb9bf211b47034bd58252082a5e9c86d0f960dea3aec5691ad21d725e4c4cd09a6356256cc6e90dca0194620856f15b12b965728d1092bf257c48a86e70106257c33d8ba0978f1bac3738065187619ec5e54bc186fe16f45b887cc977f066c2d44ba7a62a4a1a5c3c6e70dca3044609867918152df6986928690df1b9c372886f122a2f2433c8bc696ef381c2378d3096e3215441a4b6f899e302a4e6c6eb0dca38c470783ef099a27325b1d3a51c7a384c6b88b5b899e4c2a5abc4d3078d27369498b3290df1b9c37289cd17891bde34286f710dd2d4609492c2968736bc6e6824d1a612d06989879a8dfb000c37e8770966337541268d3c965f04a45f24b078cf62e6a571c33f069a09f46fc8dff1bfa368c5718dbe8b7f1ae442a88350b7d2c162b480030dfa2072579caf3160e37f2579cb0515e5292e37586e514962cc258acb870c6a303a583cdf108e23492582c46d08ea34a257bc26d01692ae631a92ea94332ae468d8a1904a2366a4e5c6eb0dd21b9c4e54af39c1e11bc69c4aef8d0a4c9c21e4ae5867e0d3413e8d0519da34346788ae38d721daa570d2c31ba52b7631a92c295b7119494d4acf86fe2b1e00187cb10da1bc2562d2f508792ae650c824f04aa347a526c6b90b7d178e37486e50bc5292e60985b51819178e2f18a4b0c6a18cc58a4a4b8dca1ba42f180830c6e2d0a419c86d106529261a6833f04fa01fc04149f59b4e093c6e149cf9c6e17ec70749cd985a19ec617414f849e053a4e5cc4515b615cc5ef49759b5638a41278dc892bf1b9c0418b750cf22dda48ac67f0cfa00aa42fc843183619ec60c48438dce1b945de8bc10cf22efa40fc6e7010e2edc33c8bb2902b1b940158b4b0cfa2c8a401cae50b662b8a383c70709a61fda383c7071ac11ffe578867b16051fde66b83d31c591f662dc85b700c91f5e6b284d31c691f1609393208f3b134c09392dc8ee71d644a4805912bd1d6602a805714c51cfe5fd8bf90b262bd2395c0870dd61b9c5f585b315e6164c5f64729822e0a5c05f4705803a078c021846a8cc307dc03d465f8b7a0f0c959883a8bc72c6495c8b408b7716ec2b7863c8b5f10c40ff807c8b1b0bdc359453f8dc6178a250c42f00f511de0f085e088b718b427f86b0889b1b9c15486290ce1105617286aa83d3152c2a783e2822315245ad810481ff045c16b80d101c5039e08d804509e2039a07ec11705c2010c07340cb853612a42a487290175) (ReplayFast.packedGroup 6 0x1b4a368c6e50da11ace37386b28d631b9c35846af8dce1aba2d7c1230b5d1f5e179936c8f6b0cd43da877790c61dda3ddc3350a924dd43dd47b18f620cd2205c3350f7a1eea202c12725c910062368904872b15a494788348417102c2a784048107082c300808286a70fbc94d4083841618140414213879e4ac2041c213140a1b941a985630aa20d440418409080233dc6fc8dff1bfa1ae41ca807d180e27bc4c744018426020c3cb87e717ba10041f78adb0416084c2ac8551072a271422c937c880315442b18a05081234146038a0504261e5c6c68dcd041615642a8834d068e17ec1228e2f0442136c3eb8b648107281437285630aa20d4419f80831bf237fc6fe8da30d72100467b81d9180e070459d4083940a158c2a884010fce2b946038083122a156426d4083867e0d3413e80828fcf18241054787910a1e1a105c20b0bfe082c3f38a051bfa181c6df855f0aa212342b1840115a233da3f3c5510ab2135c50287e70416181c5ed83ef0ac6154420082130f2e2f742af848d0dd61ba437386e506a60cfc34882b1021e2bcc2c380b5048e054452588432586370a421cbdd08da2b823f3c20b0fce1fe46d147e7841619dc5028b631629082e1058cf71be21f9c3018dbf025237fc50286e90dce158c2ac8551080213542668c071086305c60c82b125fe17dc6fd47e7841621ba3e5c127014d082e3f389030c06084c3cb8bdd140a1ba43728351069a0d1c19f820b04f219540ab846503021f2c71a9357193a0fbc0038ace8f971ba410986eb0fce1b94481820b04f216141c587970caa11942fb85590aa213542b18a050812180c5ee87cb07de0dda3e5c347069a09146e68e071a0a38bc6c684cd07e208845b2420b8ab2154426a8563140a1f9c204860304261bac37486e50abe0d3419f848f0caa16142c3838b26e6082c71a8e131a7a0fbc2378a4a84171ba4372855f0aa2123c32a85630812180c4e683ef1496210c1bd82b10f9621b43c9820b1b8611bc68f49cd9a0a2ddc5ef4903842628144818e351b6e34441f789cc9207281419f87e70c06084c1a38bed120527360e0930e841704a4123820a920736bc7038127099a240c2328ac49207049c37586e90dca1954123858702b61eca3f3c7e7140a2dbc502890307de15642a884d50ac6102448ac347067e0b3c42147e78fce28144818c3516dd240e2ac855109aa157c2468ba71c611f9e502833f06a207642a885630812157c24687e71c6a2f9c1f78a4a8fcf15642a884d5140a0cfc1a881d90ac610242af848d0fce2e9c4e64083810636da3f3c5510ac628142008ab9024e15a440e88050fce2f249444213920618144818601042633dc2a88563140a10246fc8dff120637f435c8c071be61ba43728c210cb217ec6fd4903922a17fc48a821319ee15442b18a050812240c6df855f1bfa1234568c1290dce1b946038add0ad2091c40e92c3100a0ac43f38691097e0f1a48ac21319ee28146f889031b7e04a46ff8569103a20143f38c07099a0f1a437ca051bf237fc67b85510ac610246fe86b910dd240e1098a051bf2158c2a886070c0637fc6fe86b9081233dc437cdff1be21b942ac855109aa301c2668c1a842721bc300886f0bfe084a42fc12925d5205e1f78904842721bc301855f0aa2084c481881708ca123c13c85f702b2217c6ea8d1102520fdc94d485f8aa2158c50284090dd61b9c2ac84d507de217c0cd85a917a21b9c6e18dcf1b92133434a8c18902f21bc1098903140a1b94374865504f215442b184090c06156426a83ef102e0ac44218e131a7a11bc5dd8a4a9207084c502886f0c0638d47038d05120611946038905899a4bba481cdcd1c0e04a471a86e90dca1954123827915a22ddc48a8ac484272814437860304260d1c19f8daf17da36da40bc247102e384c6ea8d3d025211bc5a04817848e2d4437386e51b86347c23792ef06fe1f2c43688170ad2240c33c890495a32d446e6486f90de28142b1855108022f8460a8ad107de181471e8e211baa04a495783c307921bac37485fb273e38e471686590baa3072568cbe1182a0fbc5688dd31c1e35b409484cf25452b464378563140a15442008213162a2f8460a83ef18461b94373855909ae1a44158855f091a2b741238ad108da2d446e14ad18dd61ba43738c0f149630340a8819b15a22be42d48bea95e715442ac84d70abe12341a6833f04fe2bcc56e8c0b1c1e133c6b64c238abe154424686eb0dd238f47108be715ba303c5258c0d0ade05445684b6f8ac6154420093a516dd30563048c14977705445dd4c1590de181c5f08563140a154420083ef16df15442ac84d70abe12347098be716de35c25f0c86f140a38d43028bdb940a38c45ed8e071a0a301c94a92ee962b158c50285510802157c1a6833f1b5e36cc6db83ef0c0e09f456e860509192b7661886e90dca2c52437cadd0cee28142b185590aa2100443783ef09b6210a437c86f18512f46094929a90e71a1443987e695bb21bc5028dcd025238c433b86e90dca15642a88347067e136c1678d650fae0af45e88add179921be304886f17c2316a5f6c2cf10bd2e1e95583c6957315642a8867709aa157c2468bed170d21be5f0855f0aa212345028dcd1c62308c0948e070cee1ba437285590aa2135443784cd056230ac55c8c2e97c32f8460a8c358abe))) (q (ReplayFast.packedGroup 6 0x2bf62328d8895d305840ad81551b5d200e57e880315d12bf63ec86eb0dca2bf42da8afea79b00349e5c38d06c62e8e5d1837aa793158c2a8928b080d4f1e043867907894f162e386d8a7870a8c33953c18236202440387090e7601cc19780bea77f01ec03c81fb00714ef607582ef01190ba628082e901d54eee0f985f0a7730c6c08753b78baa4ebe5b7859a958f2b1c1bd53a78cb215da9d2c38b0b114e7e1f783c298a7314c942539d862a09fa9cdc6a927332c749c0539788e210e26f8c2471be1375e123815683f3062c1d592d5027e0e140fc8dd6a72b093c0a6539384aa05329c7c52f021d4e2e1c68e4ca60b15dc0d29304a70f09445ea538385da07b41aa4cc3998633041aa4d599ab2355c1aa534b83ae4d2a9bec6590af54a4e757929323394dee225861ca6ef093c94253758cb218629b9d2ff03fa0db42149384a6df0e840cb536787a60f3c7ad535d83f217c29adc21702814d56127814d02b64d529abc8570edd4d566f88140a6a340241c78e62a69b030404653378ba615e2998c15b048e0532995c46d06f94c9e2118384a64305dc0aa5313a6ce1b0a987c2a5032d4c365ef886ca5ff17d40fe81f9027d4b9625f843aa5bf10ac33052d788ca10e296ac18b07561622967c43925870e2c2328386a573119432052b780123a7a95ac3cf06cd4abe37a93ab0fc6292a692c3fd1a494a7694e8132a55b13841b352a9854619c294dc3fd07460e12949c38f18294a3e0aa85810b9927361b193b902650a161f889cc85030a1419c8280939b27341bd528981a6017a941c165029938de1cf836c9bff115c1b84a4b8716292a6fec45906dd37ee15686709bf306343384df784aa10125b7c82d11b51fc621c87f50fe21f8c95383c316de0d826f9c3f10fa20dfa0bfc17f04c6055a6f8c2172509375e21185f09b7f0f1c6d1d33d087536263e8837c9afb17542bc4d6d839e05ec0aa4bd1899e2f426b4c251191535961da836e9abb0f0c6a9d2a906c534e61d0836e9a630a6c3dd4d2587360e1268fc39f07092f860af8be09a370fbc1bf437987de0de2686c0070dfd33fe12a928699fb08840038af299ef1d6c19a4a05940a216267ac75b0f5933c61cf83868d3b1a741be4ced8792339e223837099bf0f3c4284cdba7523052663c5890b0a0ab42578670997f1eac9c04cad818200e2654d2a90785329600780071d61322e110928499070e2c223836e98f3057c3e24c718c7e15cc0a64c6987220df262dc24702b6055a62bc6590c3531565028568986b0fc495683c298630df4617d2d3087130ae00486fe98471e649424c21853e09fa60ec4bd011908fe11f8142982f4a1430d880d0f2130561e78c56981f018c0274c0d87160df2605d15b10d63faa603ce79001241b25f6c46d08e241ba5f5c42317d5292e525838497d707f49c24be782ce2f86003813297bf119496f4bdb899e0e141c383e908ca2f461e3933d10d92eee0ad8154974f1f8c1e34b7788724ba49424b6f87162d961f4838496c706fc5a0c5d30b992c5603180050dea1c640274af984422bce94292cf026d2b96005813295c34c7c56ec6ef0c7d2b6e225843895a303040454ac1901e223255cc5d30b91292e1f483c2940b4bec21c49efa5560f0a4e6c3c307160f241b649c58de24a5c1be49c187a60f0a4adcbd50f361fa243cc6b70c7521b6267843c90d70fc41bf48638bc221563ee8808822f045c9ca470588361c12065c11901951d3e08b874e909b1b7c9dd484b89ce35f2422c117266120e609492fe905f4e2c4e04823822e4cda394c4a30e5111de3718476882b1b7c20a48118dc22b02402c6e927391fbe14f93728f7b1ba49ae46678dc2199a332c6e10cc9039608b80e481c7045c07146c18dba1b02361c6dd0d851af636e86bc8d7f1b7435f46638dc2198a353c6df0d4d04ce0928132826f049409b4135824a04d2098c125026101d608d807480e3046c03845df8dc6177a2eec6e30bb9179637185e4817f046405f40bb823202ea05cc119017102f608c80bc8d531b7c35446ad8dbe1ab2352c6df0d491aae36f86aa8bc31b8c2f047858f7a1e123edc8110fdd1ebe40887da8eb720443ad40038f5e000a3cdc7af0f351d2e3d7874a8e6b1ebc39a47158f5e1c523a4c8050e911c6e402871a8e27201438947eb908a1faa3c6c8450f191e9643187a48f5721e43d54821907221323a3c8390e8d207642a882e8e33215438c481390da208a388c86d0e212036435884a901721ac4104569903a15a22a4c8130a9120264068548900f202c2a447b9901215223dbc8070a910cd63dc83348e031edc19a40038e02000a378c6f10005245637586e50b91040608a8100820704540814073823601ca104c12904110536093814c8293049c0a4414b824e052a082c1150209116e373845a8b1b1b9c2c6466182461982250c1230941241608d895a81ff139c07f49038dc64f12442c4b327050c4608e831090df0a949cd4843884e4e1a41ac6e726991f9e152935080f3048c03c4077824601da03ec12300f901ee091807a81d7047c075410d823a04322f9c6eb0be517c637585f08bdf1bac2f745ed8dd617b235ac6e70d6919d637486748db31b9436c46738dd219ca338c6e90ce119be374866e8cdb1ba4336410b823a042a087c11d021d1b5e37286d68dab1b9436a46d38dca) (q (ReplayFast.packedGroup 6 0xe1c2238465088210e47054815999e06941e488149037049c40c481587423254002804f00c634223b5c9510d3f158c2a884768423020c96285630aa2084423bc4070709084623b8083108208440aa8351069a0e849ed4477810608440ac824702aa0fac12586eb0dce16a40d286e90abe156423b85e31bca1a7c6f386b90ed637ac5a986050c0e118c3f38b3d0c2a2c2a34fcde50c0217fc3018deb0d3e36ea3b5c5e31bca1bac37486b90cb237ac6ee86070b0a1e5c1d58dbb1b0233f463f45e38bf217dc6f586b91bcd11de041821102aa05641f586eb0dce16a437486e500562d5423b822d1bc911de3068611161a083c3f3421187d61ba4372855f0ab211dc0158b550bc6084430085f70ed6020c37285590aa2210426a8b4b2762210437486e516aa01941a8834d1029084637486e508ee2d5403283eb01060d441a682111bce210440a8e1a8423178c37486e508ee2d5403283eb01060d441a6882f1082084452488158ade15b455f936f164d084637285590aa217f430484d51696084440d8e0a84231ba43728b550056184432c8b0d1c42084440a482f8dd21b945aa802b0abe156432885fd0c121dae6f28463167d19466cf834d067e09f43b58dba8bc711dc1f5834d067e17fc30385e304fa367c6dd876b1bcd11de1f5824b0dd61ba4373855f0ab20d3419f84770bf218142ff860704fa178c6cf8dbb1bce118c6f2824f0ca22c643078b1a8bc71b9c37585a70106210430385ff0bf2092c1e485e30ff236c22f1c7f91b3636cc6d48129105d11de1f5824b0dce1bac2d383c9010611dc30185fd0bc637ac6db8e3d1c7221040938e21105f196459588508bc7092c23b86030c1210642ac85510d7236cc09384d5099a15a495992a088ef020c2f18bb908ee257234fcddb0ab2154426a84cd0d3d178e1f5824b01061bac37486e70bc62584232848b090a247458c8b17163616cc41c8b111bd60e04420882f161d2586041895da58a248e2b185512549247612586e7010615642a884650916121420c88f5107213542668b4891eb23d46db48398496106435c86791ba604a456245e384961b9c37580830dd21b942ac85510bc618042fb86551072248c598891d169e19e426a8b44923b2cc423286eb0dd21b9c2d9891d16a62ce41c08585164a15b46d48d2b049a371248ec6e90ab2154433c891d09aa2d1a491cdcf1a6a09346d8491d8cf2183c48e8dc31b3610dc09392f4923b19e42ee8d29049a369a41cc6eb0dd21b9c58c8b17163616cc58883810b0a2c3c2b68e211c0638646e286790bb9178e37586e90dce157c2a88a1916322c6c41c86b90bc6124422085fb27ae194241cca191c7a374c5838db2905f15b47104651972216d458945dfa7660d8a23bc65125e2121430544199c1e1ae470943eb86ae094e37386eb1a5e169a125d2c518b2020c2c786e90dca1b6c2ac855107d6091c0ac8daf105e180c30385fd1c6238d4717824b0c12135470384cd04a61064032802b169631040f086990cb2102c42485de8833092c31a8307024e1bac37486e70db62d1c61f8c39028e078434c840b109211dc2ef841927bd20be6d782470dd21b946318b43091619521f5d2c50b1e1bac37485590aa20fac31886010bfe180c2fb8e071c6a13546e68e2f099a04a434f882f10720c2c48e867b0bba4bac61c8515083a4f54999491d861618c437586e7174230ec328841d185a11dc28a883d11064cca41cc6e90dca00ac62086110c1e4bf4942482fa58a0fac3008e070bfe38d426685590aa21354372882f263a2652417c3eb258a180470385ff1c6a133441786031b9a17dc71785590aa2135437485dd263a2642417c5590c0215442ff84d50dce4c744c9469f8dd21b9c3728b4b168e2d242eec67b10710fae9628c590dd61b9c2d485a70106163c37486e50db6158c2ac85511c62101c682931d15d205140ac8155070a0e2423292f101264e8405480ab04da381c6e6882f0d3e257449d896512c624744b0896707d60fcc18684a9124617742b586591c5e0f7c4a8c8430c5e0e845fb4923825220f44238883101e1b0c272867b25d51a7e2c792c50dce1bac2b18551080e341498e8ae9028a020c0ac838925e2024c05480ab105e316437486e50db6248c1f583f300b224644a58951129a253c185829b09521a7a491c58f258a1b9c37585a70b52158c2a884071a0a4c745748145010605641c492f1012602a4055882f04da373409481a507921ba4372898b128a2634491898f03c20a6c2548aa70e6e02f458a8cca954f0c3459b469f83c211dc41e88471092220c34f482f8dd61b944178b3500ae2a9c18581df00a62a8420e85e1107a2cde3c381c4966b316437586e9166a0fac61b8055053612a453281eb0bc2211c65b80bd00c6332a59ac6eb0dd21b9c37286db16762cd459c8b37083a07ac2f0883d108e21244418a61053612a428e830d0d3f102c407869f0d854bc62af8551069a0cfc13f860909212ba696286e70dd6169c2d48563034a020c2ac8ccb07be4bc44208e171b5e36345748ae527c31d7c946814ca7bf4c7c9eec8130af54f6e9788198a7b31bf40a64bd387862f4c3f053d78c1e38e2401c6eb0dca200a9eac47727a71f7444553d182ea05529e7c72718071cec05f4b4d98060cd2595c7d90dd61ba43728b4d0b662d5257fc5b31655) (ReplayFast.packedGroup 6 0x36cc09388510f8a0f245c281650eaa3262587c02b0dd21b9c32c8ba917c618e4586c381186501fe56f8601028e385470d8b0d1c321a5401586b91c2e4a2c9628da9037e049c304931f00fe304a586c5fb15bf156433b855109aa051c372856307c62f245868adf161e388c5888129121a372435c86031c512c460a385630ab20f8c95892f719ce23a2587c1470dd61b949458dab0b92049c98b4adf828e158c2ac83e30dd61b9c56f88e919ce4bdc4858591120d2c360a38351069a0d1c19f8e0519860f4c56f4b0b828e38141e78dda814f049c23a8255014d2c1e126928495df0e2c1bd4ae9891609f2570cbcf019a291a40fc6e7010e2fec33d881e95bf23b4958473f8dd61b9c39f4ad582c21f12474c351069a0d1c19f88e907a64e241e788e9828e23a46f04ac584da02b2553c4cf087529260078362939b4dc44034395872a29324e5c44b06c9084610889cc93274b444abd2c1250923a61e88cc880cb01942c8802a91cf051c09486071b91239635c8aee8ff311c45624099950e29cc04c89ac8e0f19e454846db9c62180470346bd8d461eea34fc3f117a5177637586e711d2239c2c888e486ef18cc1bb4573810611062b984410d7a180471e81471c5a110c1a6833f14921a7c9d0828317ca177234fc4410ae629246db81270d3e0fa442846bd87162d941c58387088215cc34f83c30fca4bcc709846510da35c234fc1470fed185e9458e348ae715cc302838b25161fe46a28bdb1b4d17760a386eb0dd21b9c2b1855917522e942c883e3170115ce1c5869e894b094457044778ff236aa221c4410c2e2a9c22184bf0ada0194252844108ee2a9c04184430ad60e2c1a8834d1b6e049c2b492b30ae60e140cb83e907860f243aa85dc8ae7049c46d882d0ada051c09f81a50e0e166a252c6e70dca1a4430385f90bfe0ac44e587f91b6511de2218aa70ad60d441a6819113261394041856d00ca144422081470ac61564252861708ee0f8c3aa4477954e15ac1a8834d032215cc2b681470dd6158c2ac83dd08ee2b22252c9930ada0194252857307161bac36d85630aa20d4403e89570236106c3dc880f163a22341c284070b621b0c35e83230cb21aa230bc1470c2d29261c58a48957f18c43604aa78716020c524d3c90709272e32c863516a2373a48ac1750071110e22081470886185e71681470bf217fc71386591c51110e1c5844307920db423bc44108ee17761e78dea88ef0f3c2fc85ff1bca19645c244438ada051c37585630ab24ac41f188ee88830e2c0a386eb0ac615642a88677088201942ee867908ee110c1ee84db17f1110e375836f0886241c95844438ab219dc2a8844309a911de2ee84770b2e0f2434a844100ca19e433b838b0dd615642a88347067e0db426d8bc716020b3c0cd92c50c0617f45c286b91c5d177622086770dd61b9c2ac85510bba13545e48c3a8bbb1b9c37486eb08823114487838b08ee18042fd88db105a16641e4836d170a19641e78de488ef11041c581470dd61b9c23b89cb02b6177461d84cd1c0a2a9c03281470d72189471145dd8dce1ba4375844108ee311433b81470ab2154426a85dd1c5219642fd8e268bbb15642a8860109a911de0a3844100ca19e423b85730c4a388c35c8e290c0238142ee86031b91177633c81470bba17dc71344778cee1bac37485590aa2136c61c4441871615c430b84770d2a1644041869f258a4a2c0df891507d22afc2fe87c5088111de04185630aa2189423b49cd8d7218ea312c147258a4a2c0df87c51b55185e2b685710cee0e2c2b581470dd21b9c2b185590aa20d441a68913132627340d28a490baa165460283dd06de111c56a84d5187e13349688e071042185c705928b032218940a14ad5888e1b9c37489130bf6236c40686171c5e4b1494581bf157f1f146d84aa78c0238a2524c38b0ada051c37486e71491273637486e7028e2734524c7d5180a33241b683d11bc11f560a387d4939b1ba43738913139a28665b7859c939b0f241e783d306da32ea4cac00f06cd264e1c586e90dce272c2b8856d15bd26460ba813e931b003c4e6498ba54e049446d49678dd21b9c3728b6916d617745b64965a5fa08224b1c703105525860ad935a828f051c0ce8b9c92bb04a440c4951a7a6178248ecc2f06fd23d632c863a907309fc0ab482f99961ae4669481590e21a123b5c1c10295194695983c48bc72c743dc44198fba1d4a129d2c30af5092e266843c8423215c96841478106094c42086e70dd6051c0aa85a9258a158c2a88351069a06d40cc83a108ed051e37586e70b4e158c2ac83df028e092c04186e90dca15642a888410422180c303860909aa10646d98da91b6e369c32c86b9099a3102108c6e70dd6169c12582110fb20f2420c84419b3604a442844198dce1bac2d3824b04221f641e4812710a10fae95983c2828f0fac125808308821dac20c8841028d10662fb85fd0bc619446f34147810611042fe876b177217dc2fd85f90422092c37586e70b524b1411685590aa2135420c88150b6a1bac1a8834d11ea1ae46d98147099a2b540da8190902b1bac2b18551080e2e2a3b5c24b07d6020c40a88410ed520562f1822c8ed7020c0aa86eb0dce16a42d392c50dd21daa220c24b04221f641f586e70dd6169c1e485a9010637941e187df0fca1c5c979881506de))))) (q (q (q (ReplayFast.packedGroup 6 0x236c9538363001a335a041c0650056020c3748351069a21043aa8e21193a0d1c2a88db7032e0594565455180ca00ac03f80831082388437586e9068e1b945ff434780ca00ac041834706da0e2c4208e210eaa01fc3758351069a15440d2813f02b6065c37388ef0c2d1b9e1a38551034a050c10b8065005601fc1b884470dce164c47988db101a18744c38e388c2f1cfc30b455181061d541a8834d108215440cb807f0dd61cac47793ae8e570194015808300fe210471086e58baa185a2a8c0650056020c03f88411c421bac221882d0b3617542b78e35117a1df4381806500564b1494581bf029636da221c4430ade23bc46d4443917a236a1a3c07f00ca00ac04188410eaa327437586e706a20d346cb81990fb204940038ac9159a164c94e414f80ca00ac37586e90716110c2c28e2080cb01fc3ea80650dd61b9c37285630ab2154430284d70d22067c0d0814f258a4a54203834710061cac2cb8595183d21be28e830d2721209618686c2903f17542ba937f16e22092220c02b01061bac374858517b21104710409d8e6602723ecce21193a059c6cb47bf80fe00ac66b81a71b2d1ece4c583668e7f4c7c4098d7c8df7279404a89a48c4b276404b89a08ae728cc54c80cd17650cfe3df833f012615cc04186e70dca158c2af85590aa218142ff84d709221a441c481a1258a101a2b9c1470ac615641f1807f00561bac37385511ae2136c3fb8d1101de277c54c8a9b153a03442c98a81033e296226ac9d314b6034452b4477887e135a1a3c7d915ce1bac3ec8afe867f024c2a8833f02190a0e38580e2845b11c45e8407f828e00ac716807f0c0a381203fc147005638b4473807f0ad24bec4368d6080ff051c0158e2d0bf2051c1168d8b00fe00ac716834d068e389c14186071b920914110928b028e38a4374834d067e09f44ba86fb0c662d62141c08308ca248a116c147005638b411685f91c4d08b6041822d08ca0e249e48147005611dc716422d828e00ac7168477028e01fc714802b1c5a239c3cb8e150ae6196498f808790261bbc2bd8c5b0c7d01fe01581470bfe38b2015c083028e158c2ac807f10820f74015828309aa021c35c822d1c511356041807f108223a2116c2830c0217dc1164283810601fc42088e90056158c2ac8147010601fc42083dd0cee154414184db0c490a0e141802b0ac615640a3808300fe21041ee80650b621bac3738351067e19e460085b503b22cb2141c02b0ac615640a3808300fe21041ee80650d721bac374858507160eac3cb82831b22360463a8603182a2f749d4406580ca021a0a7c6eb0dce053c57a8b030b222c02141c4d500fe1e5c01585630ab2051c041884107ba0d341a382830c4a0f3c5c286010c062c2c6dd85f71bca091411089668c4b1bac043873f103e2fe40cd85b516511356092808300fe210437586e90b0a0e2c1d584cd09aa18046438cdb1bb51356092808300fe210437586e90b0a0e2c5c293ad1bcd0a0e2ac86770aa2136a0a7c1a50dd61b9c948873e80571ba4375807f0b0e0d442c2808307560d34015818f1082053c9458de2829f020c03f814f0dd21bac2c383510b0a0eac1a6802b031e0e2c9458c911b1a262c60a402b829e020c03f88410dd61ba42c2838b07561e5c312895f09aa00ac1418695192a244c6d842838ac615640a3808300fe21041ee83cf010e18c437586e90b0a0e2c1d586e7069a0cfc4798c050c6a18cc2b48b8317ea4ecc1418c1506c2121464a844b190d00ae37486eb00fe161c0ad85850106210437386e51bca367c34a812700564c7c3e2928d037e05342e786390c6a2c3226ac62500fe1e5c0a785630ab2051c041884107ba1bac37485850756161c33b86e70abe15443d98de71bca180434a84d508c6376c2668bfb187630fc61285950c262c0c4378b6a8f6701fc2b5808310821bac37485850b0e056c1c585630ab2051c1ee814f0c4a0f3c3d985630ab2051c041807f10820f7437586e90b0a0eac33b86e70aa2326464a86010d2a135464384cd17f51ece1e78009182a1f043e187110fc600a401393c70dd61ba43738c010f6630124afcde3192236bc489c12719b51ece14d84a9083a07ac332853f0fba2192312c625029d1b6e09387b28c4b17ec041807f0f2e17f45dc85f70ac615640a3884107ba19dc373855109aa18942668b0b1c1e021c4fa867917051896041807f0f2e17f45dc85f70ac615640a3884107ba189440f895f079e2e146cf824f1b7518962fe8c28845b051c70284cd0ab219dc2a884d5010601fc4208de10ac60f742af8e2708c6112c4748bee829f051c711807f0dd61ba42c3815b0c4901fe0a38adf0c02053c03f8e2325164b146d581bf024e182498f8975182501fe0418adf0c02051c0a78e2900fe1ba437285630ab20d4435c83e3045a33240438e2711d219643aa807d191a26640318d02829f2b7c30084330db6273c36d8adf00fe2c3c489928b258a06fc30485fb1b62373c093814e961f17545f949138db62b7c2fd8e2e905f05940a546db8d2a00ac56f860100fe1bac3738b0f0db617544878819103a16641e9882e8db72b7c03f857308661ba437386db0cb2244c98f92d1102620842bd937502b62c443048dcc9623085c11081411b192c3e2b980830c021bac372834d067e4a2c96281bf0b9218241f4827d161e) (q (ReplayFast.packedGroup 6 0x459c131827308ca0f2c8ad8feb048e35ec6bb8895037e072c0e98151069a458c16883f706fe2f0460887cd0e3e2dc402f805d149a03d40f59169058e082c46f88bf05820a6465f43cb825204947f583cb08ca04a40928127228a091c39883e907ea0e148b1838b03a617342e88155251e174c35b865302b6457c8b385790c82215c4134731824a04a48648465048e2f448ae848520d603bc05187310fc62d5c3029168903f0fd41e3449b878e115699e843c879704a40928127228a3fac1c38389084211542a5852107fe14b48b183cb21923d1440f8155053e22ec7508063093601e444b88a503fa16d4450449b825204947f590c9024e45141c383890842207c0aa88bb0942066424d8cf10b02067c1ef85aa917704940948f4507120e1c210810d074200c48ac83df015e0f4483580ef1165207e09281291e8a43240868127228a072c0d084a109360e848ac83df07a222cc47680d311b9126e09281291e8a3fac0868ea114b6018c44980d3113d0f7632393c287970494094916307120fa41c38421071604346bd8d7722c20f740df93bb11ae457c2ea881f1176241c48089110cbe126c31984e30796459c43784cd159718048ae48d7825204941c483e9070e0e2c1d58cf11d42235c8ac45ed920e244433f88e287bb04a4092916122c6049c8a2838907d20e1c210838b021a055414f83dd1d42235c8ac8cf122be17b40cc85d503f622ec46980531141235e60a83cf19510f76094812522c2049c8a2818102f20e848af938522b20f742ea83cf11dd115622a84bf02520494093914507120fa41c384211fd6043420390c91e8a0f1c0e987e10fca055438893030e8e235c057906b01de016c06b8063008a3a8445983a109ee0f7a46bc15b071604940948001016e00c40148ea088ab04a40928127228a0e241c38421080e074c0aa8129024a3fac08690c908aa41ac0778ac91171115609281291e8a43247f5810d112a11548ae80af0062133c750807900c6227a22ac445096611541a8410d8252049446b80ab021a2b2c1c4915a821b235c0948125024e451454e8afe81570c5c055852b02192b2e46b8317021e2b9c56588df160604a4092852b0a6223dc47e867f22d218142ff915d08da459a581c8d7025204940939145153a2bfc57388d7062e23e4580c525021d2bfe18b852f0416101c086842101560e1a573c1250252049c8a28a9d22c60fd47f548d791ae4ee45734af587ea1c761e3871d00bd2b9e094812515bf049c0ac9144959b1ae447e48d7824a04a40939145153a458c7f5852f0a56149429883f511fa23e447b88d70c72459c2ff860122d213348ae4acb824a04a40939145153a458c7f58311219214bc29283f511f22b2626984cf22d22b16302915c953b074c54d8803062e043a54dc52f0a62174252dc12502523a847f58f4500ee018c44c46518ad617542f788e3121e166c33e86511061295e0bb858a93eb0e0420149a59a2a319c454c123024222a2455c11d02422b1244ac89512cd22a60ba8032912b111c44a8459134a266445588a8939f03bc0318892915704a46e085530246047408f855b19de22ac6a449a5912a116422385530696048c08e811f068a156c1a7833d024a361c6588ce31a7e22ae26b84cf113e22e4456843b00aa4bcc02287e5078522561a58345069e0cf40928895196222a609489991969225609185650ab604a444a88a9133236e40da83e71b8e0f54455889a9333047c09093469317262c1b348ab823e04840448239023a22cc094819d119a014c67748a9912a04946bf811d023e22a40cf8d3f07a222cc45580cd11b9263616684d8915315942ad83de912b15942ad83df0246047c4c688c3112a0114454498d82462634025804311352636091811f1156011c448498ba60e10ea4bac46f25dd259e08f81210115258e09181210065257e178859f08b60dc2491c5a90b560bc4489c5030d6123a621185c503e617ca473c7d11051210621485f29007074c0ac47fd8a56042a3fbc0a306fe1cd43e947d98b9617445f581548fab4a3494b837d0c6e05323dfc127049a4f623dec64725511e5e32692a88a8714ec2a085430cf60c049cd42ad855a1ef239fc78103590a5614a86110cc51cae29483190ca61b52375c2f50b4a1aca03ec1ff00f91ba60b2857b12c60532373c4ad097602ca372c6b30c2f17e435a45dd89160e222b3c7fd0175019e3ad880f00ce040a2b1c52b0621157e06483b3006915662f385cc8aa3023c04582a72685110e2f385aa88834c0c397805f17be028a015c02b27050d56015937886a300ac2b3434d80560d521a3cae115610cfe0678a2a829f2c845918679163d051e0ad929c81074bec427407f8f360822032c15b028100ae0a385630ab20f8c0158065028e1fdc032802b010637ac1a6814f00fe36dc093834680ff0d340a780650056020c6f5807f1c421e5c3df835080ff0d340a780650056020c6f586eb00fe365c52492a7088600ac0328d97069a053c0418deb02b61efc4c6407f8ad60d340a7807f00ca00ac0418deb0ac6157c19f8175193a0ef460a85dd27510cfe032802b069a053c0418deb067e34f4375844302ae0504953824704da085c1b18dd50002264a1a8c06500561bac37485870f2e056c4c68d96869b019422086e911e2020c0158065071637ac1a3c02b00ca) (ReplayFast.packedGroup 6 0x469c8cf81d509f6018402a80631d5e0e141c4838b074211948ce83d106c61f043e187e3078a027c83e93a1234213343f891ad089617e48d4409f8e5e017c44a809f016e23dc0198187069920c60da85ac89f7049c094802f1ffa0fc48cf85710aee0fa40d083850712437425684a11132177c44980d301de13ec44f907d0aae153c9d084d68bbf14ac9dc44fb912a034c066889f1122147c27d83508ae300bc1f48129024e15c48d385df03463ff41f8919f070a0e242e685630bea20c444b8059112520c60ff84a08beb015c02a88b08bbf04a40938f5900be06d48d283d3035e06942b891a7005e0fa42ef919f07e23ff22efc129024e469400083850b9a0e2c2e985f50b36347c41885df233915c609481270ae200ba2bbc02f0252049c0e691a70ae30fd47fe41f9899a36fa028c4cf1b7d00be0288129024e3d64573919d161600bc8d283d307861f949798129024e07e422c91a083f304a4093843b099e437203ec5e30d5100be093812900a23d64573919d00be06d409f8143159a085c0fc88c5005e0f0c47587e10fbe1f9456f83d91026203497991a90c3a1a4c2d4857103163abc03e8b03113915c602f8129024e06d409f85d302b6468c9d391ab0bfe46b430091a10623133421d402f8792296c023836d0b0207f444e802f032d07e602f812702520144573919d036a2b340a1813f112a07e41e4836d0b5616b42c081fd12be0bc4474834d0596068a0fcc12702520144573919d16160f0c3f292f321ba116455391a080a304a4093805f088e2c2c8ce8f5907a22c3c1c58051036a07e4757838f0726467c8d18385070e149c2b885ab08460c422b8c1270252111c585919d1eb20f4458781f91d5e0e3c8cf839323460e2c02f8051036a0e141c38527083e0f7c28185a90623179c20341f98252049c02f8051036a111c585919d1eb20f44587838b027e062c8d1838d233e0e140938129088e2c2c8ce8f5907a22c3c028805f036a04fc0c1818b23460e348cf81f902b60f0c3f088130716107c1ef85050a0616a42e9857700f60e1c86e88a308ca2f4430788fd234107e6094812700be06d447585ab084623a42f988cd03460ffc1888ffd00f622cc029889a80a3111c5858127025246747ac83d1161e0f0c3ef880d105a4a9c38b87e110260e2c02f8001234a0f844758051233e0e3494991a3031604fc0d2804f00c200da028c129024e46941c58f5900be01440fc85710252049c02f81f91d5e46947ac81431186108c03e8b031135230e10b88c30252049c47788bf0b0a164c32b86290c3246a22b8c129024e3abc0008b0c83f3062c0fc813f006e4a6c3304051888e017c0948001024e468c1c98eaf0ae24c8c12181a5159201442ce80dd0d26024431780c9117b17dc33945718252049c8d183931d5e46a42b8844b234115c602f81270252468c8d48b1111e22c4c2b888bd030e18043374b13a60a166a588c60f0ada1662587c0011ab92c2e094812706de0dc41c583c907861f843ef92970e221c5c1bd919f024e04a41d08eaf071600047ac8b0b161b0694581804e961704a40938f591d5e017c000813f02b6009c581c0631ff92b9e00083d119520d9a56fd32300bd2b360a182a5027d2b2e11e8ac9830e0502562c39306c5296e02f8129024e0f241e991a5120306d42d548fd8bf646a247bc05f047f06cc11f48cb80c6009a216c42d0be522be0ba82ec9147232c4578043114523ce27e835085db04fc17681409193122c05943e585e2050a1f0c3e50aae0f8245fc8bf11de230c2c988f2917f22fc2ca8591119522fe45f88c891bf175448848bf8b2e243a45bc7150f8d209e3d293088f6b0e3c1b1405f80be1ed2086c52d2789017e0948125024e45147f581d322c606fc864805f15922bd202fc1250252049c8a281d322c63fac1fa90c90342017c08680ef20d602d42328bd122ba12141058c0b11be1f340698ba68f6b0494094805f15bd148e15580ac89371964473857a8797133424d405f821a04a40928127228a3fac1e5915b0f6a41ac139827922ce017c0e990c907e22d6c8ae860522d2134c41385d111f2148c36a482783a622dc2a785210a5a23442e58827113e014c45c48b783a61b5445f405f824a04a409391450f6a41ac13c916704e6017c1e5915b1fd6458c1fb820b11ee22dc2368ac491af17e433848b7824a04a48b1916722d21b4c56647b580be0f2c3da88b69177072c0fe8154916f0494094915b021a22dc23a916708de2b2a3dac12502523fac07790c880bf0494094805f21911cc6092812700360a5c3da816880bf04a40928feb0796456c23288bb06fe1f3438f88d7037e017c39880ef20d5235e09281290796456c23288bb06fe1f3c42b88d711fa149c45f812502520f2c8ad846511760dfc3e7885711ae082c47ec129024a3fac0868127228a22d446788fd00a622742e891630b6a23ec21885af03fe17cc46ec18102a9235e2328247024a04a435b86530c82459a45dc12502520f2c8ad83f11fd51cc6232812502520f2c8ad8247024e451413c91670e6222ec1f4852706fe1f3c42b86410d6e082c45fc5cb0846100a45dc129024a456c45d85d10d6e190442c87d1181522ee09481251fd604348b183f706fe233c45a87cf00a6215c44e86410b6a23ec452c431104f07fc03d4731824a04a4093914504f2))) (q (ReplayFast.packedGroup 6 0x15941a784a9139a203c2b58867108e4e1433186950bc22a2c0678a268d3719dc2a9833d0ffe1b5c2d886d50c62156c1a286b3024604740898565069e048434d938516722cb45448979179e271c5e68bcb0dbe0b9414d84a903d610744328741081603c405d4b2d8246047408982b5057626d40668aaf156225245968aac9673048c089811f024228945238a45126a269c52182b505762cb636f829b095207ac20e840b10cb21a442486630d2a178234dc6770aa60cf43ff86d50c621b5c2ad83450d66047408f856b165a0af415a82bb0d3621944ffca45019a2aba432c9b50c62048c089811f0dc20a6c254866510ba219443487a10fba102c59c89cd1676033428d851701e624d451d8a4104b6077c2e3865313fd2cee2d88123023a252445981df155a170c5314b398b62048c08e8b37019a25244598411155a170454f4b378b62048c08f89351166104452185c114751a6e2ad83450cee1acc08e811f166a291c34b869b0bee389259ac0cd09e62ac24dac11d023e04844da80cd134d2736370829b095227343324b2d8b62048c08e8113023e04845448979179e28944e38bcd0dbe13cc14d84a90cca219443387dd11662f2c2e08bbd0a36104440747ff8ab60d1433b86b30246047408f8565069e048434786dd164a2c8c5448979179e28944e3851d09e62cb41bb81e303d6079c0ef87ff17962b0c0a7935d270a15fc2c085c5179a2ebc5de84a9003a106c02a93c086ef047c512855b068a19dc3598bcf09e60b9408e8a890a3a0c3409089c7024625e436e81130aca0d3c59a83350816223c43493330c622cdc5e593850ad60ddc5e6857d175e106c25387ba86ef047c512855b068a19dc3598bcf09e60474544851d0242271c09189790dba2254089863309522f1440786670836104434a8baf06ee2ef41c08df4966f044c20588490242271c09189790ac20d2c20e88b30f7615ac254867317992cd608e8a890a3a0c3409089c7024625e436e85610696044c14b828d05360a4c5618b75179a2d845988bcb083a2cd43398b170c6219345e19333178a12645604b358ad6160c29f8baf108e129c4074b318aca0d3c2bf9384965b156c1a286770d66047408f868f164a2c8c2a98565069e16c42f88bcb0b662cae2038bbc965301cc3848700964f02541468cf702092c9608e811f0cfe19ec1a34b23823a047c33c833f867e2a3a590c5530aca101a58dccab07a6357a439c2bd09a62d5c35c887293df2c4c3e9837a86f30fbc1b7837107160f244f783788beb2c442fa40d78e8a035a34ec38d0d392c662fc86d4962f0aa431586749627049c001471d87ea070438e4b11870e10841c44b0f89ee0f8a3afc8130ebd2c36068820896170e841c347b580121ed2581c3f526352ba62258c5695cf0fbc68d92ab16ad11ee1ce836e88a7114c23d844482070bfc1618cf502052b7e1cf858894b7069c57249cf8696047419e8121015a2ba4057498b85620822492c1d30b992456633815f1a2924461d581908f3f0474090879e921f1a5450c48fd81c604043ab874c91f70df46a848f781761cec984456786460c942b3806a91e30b9435446698cd2162a477c05319c523ae223809091c70a840ab48df884a2262469c2a5053a055a28fc3930cb20d94448857a89eb08e40a0447789ea147c23b48cf89a210f2466c3ab070919860198039085e1982462c947012a2492461c3f1159d22d601c8033095a10bc1a848b383d6107429f4497853612a405e929900e5124e24b854d0925228e256848c9143014c1848104913b0a7c0f78151032d12ce25984ab070d06ee0dd81b90699225e21c8893a60e0d9222dc2f108b522469d9882884574d84115482d86da13f41b747c1885a4c9c2f945ef83e623a4216838485db12bc336427384e6056202fc46f0871014656482a70066128448a402f805e01440e5889503a2017c2f782ed069a06744494651a6920d322fac3bd070d17be017805103a2072c02f889502e6225a27cc8a307ea0fc48f7422d863e14c40874051916600bc02f889502524f4444e81b3035e06d403b815502b205cc09c834d062e09cc13a83190fb217bc2fa83e9041613e4302822d0f82014487c8e8d21f63f5432890f68f8304a48fc8ebf23ee47ec806865180c61754450405197b601449a285ed888e0232116c1291e623c747bc822d1edd13e602f81af00ee06d40d281290bda13e47b945ed825217b4761901121f2273c84645ed8f8222cc094800107a60f0c3ef8717105a013c2ce86930bda018c809900f0ca240622f6c7c1116604a47628ec10ca23b2227cc8b300be06bc0da85ef03661f040948f751ee23dec2ea88910bda13e4359489d83461f0601788950f82072c0e8819b1126225e47b834c9127017c0178173047a04ea3e0c05f005e4d240cf802f00be225409f814302e20b9c1a6830f02b117d63e08897116a17d444948979186225c02c889c9187014c2fa88ce8f8304a4807901120261f0446f48b3805e226c02f48b183a20d32451d01307de402a44dc177027e0674990489983e201ea1b1c38d06c5224647189110cf6243a3f8c44b13151f0e33d867f12151f063e088d30b7223ea3e0c5b50b66233a2bbc4b9096a0dba2b8c6170d2113ee296818786321b5204fc3d106c500be2b885770252049c7ac802f07d200047fe83f507e2) (q (ReplayFast.packedGroup 6 0x2a2408f830d060a1a3c3258b749633047c0e38a25023a2a241a2855b05ba0b945b08b1915c12cfe09089c7023e28940918979023a2a242b08113066a4e0465b8b1d16922ebc1568b45178613b42518b3f0f752d2665b84a7148d2d16306862715c213cc3544519824625e40f381eb15862cc45e541c78652048c08e8113023e26d40e380cd05ae252428c85370a8214ec251849d094e12a45548aab152a2abc52286490d1e2004594840b03ce07ac5298b3715592ca62b0811d052e0a4c5298a710c560ab2400c5610696047444788810d8218c4338860d0c4e2002324c5610aa60d2c19e86490d35291608e811f05f60c0453b8a2d8c961a3a28cc11d038e0334091894905ae26d4089811f0a32294c00d81e7052e29143478b29155a1b8c20e87ff05f629dc3258aaf0ade11ac14b81e70036047408f8345069e010c26a80bf037a1cf4095877914591ffe14b87fe9653048c08e8949022615941a785f10b8218b454f8a6308221d6417e8c4f165129164da829702460474066894905ae044c36e83010ffd146608e81c7019a048c4a489b50652044c08f83450ab6291428c8325051a0a6c1498a77155e29c45988aad083a192c34786bb0c62193455585150d8222344078b35163318a435a46bb823a047c066864b0d1e048c4a4841d05ae15841a58113089a19cc9548b3515621a442b5860d1c761aa443e887f0fba203c35d88b28c9715842a9833d0c962c649544519838e033408e8329023e146417e82fb0602298c53b868f02a218b455686bf15622b045a28b478aa60d2c19e86d50c0e09f25a2c8950d8e38ac2c892b09583154c19e88eb8db217fc36b462d8aca0d3c2e185f08a33071c0668a45024604744a483290226047c1a285650ab60d3c31681df03d6298c55685f1166e16c42e285c3152a2a7c34785710836146435986c3166a2b02316c1c7019a2914091811d12920b5c4da83290ac2044c205930911021cec5238a9511d629c43168aaf055a18343148b3510031aa4558462d838e033408e88eb14e226d409189490226291416b93090e760cd45238a95166e2ab438587b10f52102c4008881112a0d142ad8b450d6a18343168aa909da1142475c113038e033452282d726121cec4da88eb017d114605f80e708a2004c9d54b45838e0b5c0668329023a047c59a8ab1082a1aa430885930c1a29c426a87e704020b0259bc565069e16049c24a47803a02fa522c11d0dc61b845568b31155d23ae08e81c7019a0d142ad88eb0dbe1b9455848eb838e047406689b50246252400e8a95042e0b5c089811f0aca156c19a870b01ce15cc4758861155123ae08f812111d52176314862701211ffe00d81e71699071e08f81c7148e1afe2ad83450dc919962a9833d0bee2c620e3c11d023e279c17f8123126a26d42b2869305b21ffc522829b09521afc348885d0ad6071c0f181df03d627ec5018a430b864d720e3c6930d2212a414d86df023e048c49a811d13ce154c089833d08161ec443488490f0e199431886d90b622cdc9968a430b82170c51d8a0300aa071a42ec693053612a435f86910dbe047c09189350aa6044c2b2834f067a4e1452181eb083a102c19a8869196e2174332932d0c6216c436c485d9102047c1a78565270a290c194811d0ab615b4517885d0d4e1aac30784ef147e21842b9485d823e0d3c2b29385148615b45178123126a1074254829b0dbe04744f381130b2215cc42e8549167f03cc05d485d823e15942ad84eb10c228fa35fc6df023e048c49a811d13ce0ca42a981130aca0d3c19e8e2b0d7e1b54347851d10ba15ac9c28a4303d61754989485d823a047c4f3851d0dbe048c49a811310ba290c0f5841d08161eec43486a10ccd217608e811f13ce147436f8123126a044c2b2834f0be216c43618889111a223c9b8840b0cce077c3508a03101e17142088a3a8d7f1b7c08f8123126a0ca408e81130aca18c459f856b0cca217443488830816078c0ef81eb13f6280c521935d0b8616c435f868e967f18c41948e2b0dbe047c0918935022615941a793851c3e290c0f5856f0b26102c4f989fb10d2198c14a860d1412180c3f347ff85b21b7c349811d023e279c17f8123126a26d419485610696044c2b2834f0ffe1a443478e2b167e4e1433986751c3e290c318860d0baa07ac35f8887111e2c7420586a9052613ac5048b438c5628fa59fc329023e048c49a8b3d1936007400d8a2f0b0627ca59ec123024227342c18032939b048c090803491af00ec00d8c9a8fff15842a9834b067a190c34dc8d70da9096e3d887a104b50ca62a9833d0cee1ffc36a864306511a6608e811f0d310ca63ff855b068a19dc359811d023e1a6c194869981a6034433e89ec865319dc2a9833d0daa18c436b8123023e2cec19486991346033c497841d0822289c2e08a1e8d332194254829b0ab60d1433b86b3067e1b7c26584c50246044c08f8565069e2734407856b10ce4e1433186990f762cb4067892f03d6289a596c123023a24fc0f58a8a8653156c1a286770d660cfc4328553067a1b5c2d886d50c622cb41944b3b823a047c54680cf14510cfe08e811f067d2cb6091811f1346033c184892f140210742e18a269347048c08e893f083a104454585c11505219608e811f0242268c06789ac86530c9c19283290996131408e8113023e) (ReplayFast.packedGroup 6 0x52408e811f0aca0d3c2f886bf13da0b6427286df024624a4090899d065215841a58113101e152443f87410d5218340b789dd003a14e44f58b310ce200ec64d86c70d2114e608e8121023e267414d80be82df114408e811f024624a4090899d02de2cdc4f589d10536006c05f4451823a048408f899d094e12a44ee816f13d50526088811d00fa034c068811f0aca0d3c2f886bf13da0b6436f85b1024624a4090899d0652044c29c8411083627844ee81c70b8a05bc34789d513d60c040ef829b2625044603e832902460474089811f068a15942ad834f10ca04444ed893f08a2052459d829b0d7a14e420e841115162a0c2f881c70b8a1b942d8868f14ba0cfc18581df05ca4c4a37ec013112a2c1235ec45100fa21940a48b3b0952047408f811113b6139c08983e70a920a6c091893f112a1974332c013160919763a080be87cf132403e41c78aca0d3c2e085f08293114408e811100fa047c0e383e7029214342888a870c921a3a228c11d0222047c1a2855b0dba1b7c3478a8f0cca1ad21f3c11d0222047c4ed807d10ca15841a584a3093a129c5428a8714fe1924347816f165a0f9c22886730cea2c5c326862714d629cc19f82df05260c1c422445182de2cb408e8a8b038e048c49f834f067a15ac2c18a5100360a5c03a8727132e1ddc423816d0a7e05142d885b503b229721f3c11d024624fc08f89db0aca156c0228861150105be2b2834f02dd071e08e8123127e15941a7841d08362a2c53f816f8afa4e120a4c07d023a047c08889db09ce048c49f8865022615941a7880f0f72152443f877b265e4da43a0814915164e14598857d14a229fc14b8a46829301f408e811f0222276c2738123127e2194194856106960d142b2855b0ba607ac0a4860d0d6a19d419f856b082a16442c98a8109aa05bc54281c714d60a4c523886114fd071e1a285650ab60d3c0de83e702720da42c4416f823a048c49f8345069e185453581bd025604e4528801b052e05ba0a4c11d024624fc08f89db112a0d142ad88f1151e1ad43138629150a29ac14982dd148e1142088c55b068a1b9432e8123023e01f4067892f038e289c20e81eb023a044434786dd0292144c432832902260cfc34884e51c5638cc2ea8e1f0d7a2cec14d84a90f76203c35188670ccd1af6091811f125e2cf464d801d0036286c2c189f08cbb048c08f807d019e24bc0e38a27083a07ac08e81110d1e1b740a4851310ca0ca42b0834b02260d142ad85b10d86222c44687dd0a7e15ac34d86b3067e139440784a91676197433a469b868a156c2b8465d8c1a221c58e888d0226047c27286a9101e0b7c2518a070c5628820e3c11d023e044434786dd0292048c03e80cf125e144c43283290aca0d3c09085f1270a16c42b586bf0d860cfc3488889111a223c2728e2b26e2071c59d8b310afa235c4f841c78246047c4978113053612a4333880f0d4610442058a1f03be171450041118292048c08f807d019e24bc28983290ac20d2c0898565069e044451385f10c5a170435f8a01143e21bc19f81df00a610446808d0f0dbe1b1c2fc8d0b0ce2341c59d865b0cba1af2088c149023e01f40678865065215842a9834b023a0cf409081111582071c59d864b0c92282c05880951a761b1c34d41c78b62048c08f80cf125e2804029841d03d61b8c2898865112a044c254886f101e1edc2a4878f108e1d5c38681c90a7e2284039856f012a053400986fc8223052403e8553067a23ac091811f019e24bc20e86e30a26219408985b10b8e287c02a886f038e2cec32586491416288c04a849d0221071e25481c690df047c1a2855b09ca13845158a210e53188435a41c78246047c497841d03d61b8c2b081130aca203c3db8549108e1fb4386853f07f601cc2b5856d06e600441dd8a1a8293048c08f807d019e24bc4328329112a0474193830d01ea03c418483050d1e2804505862d0c96289c59d841d092e006c00986ff13e21dc40a88149158236d43638b4680fb047408f81c7151221bc5e5807d061a0c24347862d163d01f608f81c7144a04745448565069e21bc5e585f10d7e2b8417284f30b6204844e3807d179a12a414d8729024625e4194811311ee1a3c28e86c3111a223c407840b0822077c5de85c5163d23de2b2834f0be2048c4bc811d1512044c31685c1163e2ef40ef851b08221eea412c51d104921be09081c7138e01f45e68729023e28940918979023a2a2408983450ab614643728ae081f303e420e81eb0f760cd40708997196e241407780ba81f307ac07c451983d612a414d82e50a3203e607c80f311ed146617284f3083a07ac254829b0f7603c4065407d8e52071c09089c7023e28940918979023a2a2419485610696044c1a2855b1632146414b828d05262b0c5ba8b611662192c5e5868f083a147403e86b50ce20ab45708631175e13cc253886e80fb04844e3811f144a047454481130c1a18ac3148bc315c213b4251807c8e53071c08e8a890652047c1a2855b0dbe317c30b8ae08a33071c5a58b190a3204844e3811f144a048c4bc811d15120ca42b0834b02260d142ad834f066a4e049848cb716922c743bb8baf167e2b0c00d872917862d1435a867515c215ac2be84f3082a05bc5e5812b0b2606f45784b3f838e2d2c58c8519024625e41948b31167e10745e54b4b823a)))) (q (q (ReplayFast.packedGroup 6 0x47c0b78a35176a00f40818055257a0f0a0b7cd491ace31441a58113068a196c32c86111ab6019c9718b5d1a86226c122406785fe019a07fcd67163631440918113023e15942ad8cab07c62edc51b8c05130a039617f82d70cb6019e03387ad0585038e03e8b1b1abe154c1a285650ab60cf43598d6f0daa038c6b3869501ca0f8c60440e580fa357c34a8b1b0aca156c072867f07c62eda072c07d1abe1a5458d85650ab60442071c553067a1b5403e8d6f0ab60d143598d6b06960d3c2fd85fd1ab2352426680e501c601f458d85650ab603fc33d811187c62fea07fc5b100fa048c4bc92e306ee350c0ef81d3029d039603e8b1b0aca156c07f40e380fa2c6c2a9834b068a15942ad834f067a17c46b180e31ad61b642b886b31ade1ae40728d670bf6356426680ff87c62ff2072c11f00fa35ac35c8b1b0122357c62888950ac20d2c091860d0d2a243c3388a4f1892310c4cd8bd705aa010c62585d70cb6212a071c34f112a0d2c1a2833d0bfe18046b78d59099a4ac2048c0e507ce05bc0728553067a0ca4088829505ae05bc35b80e50122047403e8d5f18a222542b0834b022604842d886c71ad6181c30285f90ce2359c0718d5b0cb2176c2ec8aaf1372139c98f86ef0c7a23d417d828d0a1a12743dd40e39ace0b5c2e98123023a15ac2c3858502ee03fc557894d09ce22cc20c80e282ef352444a834b068a085c12281771a86093c4c940ff8246047415c8ab1129e22cc423870b01fd0ae62b0811d0ab61644308860f14da4d64537429581ca0d142ad861700fa04740488d5f0aca156c547859107c62a020b7c69b01c905260a4867d0cf62aca0a4c7071511039608e807d1ade357c07286951ace154c19e8295023a01f46b78d5f01ca1a546b38553067a14fa072c11d00fa357c6b7855b068a1acc048811118a2154c19e8ab1151e139c33f82d7157a1b540a480e50572180c6a440e5823a048c4a781eb112a044c19a870b01ca010c0228a188293048408e89bb051a0a6c53d864b1575024603e811d02460d142b2855b069e02443598d6f029217c42878ab1151e253c33f8abd0c5a14e40b78a688a1f0474048807d1ade357c2a9833d0d2a359c287853f951219e40e38a908a1f154c08e833d052b19f433d8ab3038f17dc36a414995162ab433e8ab68123047419e81490d3602443168aa1021b17fc08640918d36052408e809114c2071c53240918d360524088807d023a047c1a2855b02420a542878539156e024435a4539823a170435f8aa48a1f1b1c08e8c510ac20d2c0918113024213cc17285f90ce214e42e08a83136225142878aa28a730b942798123023a044c09089b71516252c55a850f85fa077c14d828306690a5634d8553067a0ca20a4c07d068a156c14a8571024604740a4862d19ba0f9c4a7805714d10f9e1a2855b0c2d05262ad8345023a052455b42958aa60cf4349869106521a4c348867700fa15841a586c70bf219c466e811d00fa0444628812307ce0a5449f8a8b00ae18b452e43e7824604744a48aad0c5a1d6214ac2e509e6047408981210a1e0a541f384110a7e18b44d5853914cd14fe17284f3023a044c09089b7156a14e625487b9265e038a1f3c123023a24ec316894a852b0b9417e80ff0e9a1ea4161411180fa047408f81230aca0d3c4ed89e7125204444f485f10d7e27b433e8d6f0d2218b42e082948223047408f89e713b601f42a9833d02221afc4f6867d1ade1a44194c5ff0db1044608f811d02221afc4f6429593aa27840b7c05719b9052635a811f0242024631180908223174c08e811f13ce276c03e8d5f0ac20d2c349867d0b2635bc4e986910d8e35ac30385f90ce2359c4f586110cb2275c6ad87e70b0d01f62b0834b02460474089811f068a156c090832900fa044406980d1133a24a40a489e90dc607ac20e83e702de16c414a868f0d360c0435986c313da221c445888309ca0b6458e87dd0f6e1aa429f84a90c1a15ac33a89ea852b05bc2d883e7023e01f408880d3024604740688929029227a420e86e302260d142ad8451052a22cc42386e5101d0a5603e811101a60344228816f07ce047c091811d125205244f4841d03d61b8c090899d065215841a58113068a156c1a7856b0a7218c436386b31c5627b427282d90b261ee4403880f09aa2c749b886a90c1a19d44f5829b0ade0a5419a89d113ae0bec09c87e713b209bc0c845398ad6047c08e8121133a15841a583450ab619cc4f5829b0a721af4372c4e509c227b439489e28d7b114408f8123023a24a420e86e30242267408985439806201a29cc11f0246047449481210dfa26720b7c3e7023e01f408880d3024604740688929029227a420e81eb0dc604844ce8329068a15942ad816f0d6a27b427282d915821a3c34883011c5616444ef85390946129c4f1886113b914e608e8121023e26742b081130f6e1eec441828d05361b044ec89eb0c624aa2228c11f023a04844ce849d0952279432489ea82df0f9c08f807d0222034c091811d01a224a40a489e9083a07ac3718121133a0ca4089860d02de27b427282d90d5221fc40784a3093a12a44f189e513d618ac32489d70d1e0a4c2a1416f868a156c2fc86b281231884048414980fa044406880d3023a047c2b2834f0be20524288850f0d1e17044f0414980fa044406980d108a2) (q (ReplayFast.packedGroup 6 0xaf43148a0905264e049b182288983047408f8a43019a2ab2141c11d023e019c2a9833d0daa1a3c2b0834b0ce626d403e81230242179c2bf857d00761154141801b0042260222ac11d023e27cc0668a52868f17dc1a343e780360a5c03a80df08150d1e2b0834b0ce6048c4bc8121138e01f42f3857f0afa2b0c161c03b00360a0e64d8c970d72323a0e3c553067a071a071c06701c62f3211dc067023a047c1a3416f86021b020a7d2d90299051e1a7833d03b2068a07fc1b50345038e08e811f13fd029e033811d023e2dd453980cf1415019e65580e30ac2154c1a583450aca156c1a7833d00ce0f7c30386050bfe35246ac8d6b014e03fc0a3849106de047408f8121088e10e43fd80ad01121e6c6f84147823a04840a3811f01c617e46b380670c0e352419e834506960d3c3028d590bfe35ac2b08671014e03fc09181210126094413f8b9916e6283c4b789c3172e2dec14d865b05ae139c11d40ff9086259a053c11d0242053a033c11d014e038c2fc8d6706960d141a7833d024218142ff8d591ad6019c1b68ce701fe053e2328471028f02bc68940ff871610e43f99297010e356c1cf88fa810f196404340678696158407185f9023a047c2ff8671067a0d141a786051ab2359c33b8c510246044c2ad81211a9e118c1e880ff17622fbc4c18a31152e27245f882d70a2613042548066821b043434840ff86960d141a7833d0896053a053c11d1a8601f407185f91ace15841a58123067a029c1e480ff1ab619d40a381a30b5623a466e85ff1ad6181c32c8d4904fa093c53c41479a8601f407f8d5b112a06940da8d3f02c21d7457240ff87920f446a78d43028e06941e4872d18da22541b680ff1a7e1d745f04147869e0cf40d185ab0bce076207fc1b5027e16042d540a781c617fc0718607014d039623280ae814f0d2c2b0807d01c617e4338811d023e35ac0a38d431ace19dc628858f0aa6044c19e81211a9209f412780ff0db216c405380e5134228544ec84a90cb2144c6ad85e714261a1c19484e5142d039619e867706960d141a784e701ca131c0a7c6051ab103966a4834b0ac219c46b580e51acd029e091811d023e15942ad896b12da24f4496897305ae0f7c28982ff0cb20b0c6ad87ad0bce161c2c2875b02b60e2c1cf8101014e354207fc34b0ac201f407185f90ce2047408f8d6b1ace19dc0918345069e0cf434886051ab21304263814f12d624f407f892c829f314408e8113023e048407289a1142a28344ec8a0b0952169403382d513ed03966288043007a03940da8af91a7d0396021811d02262bb452a80e515d5051e44a92b081c7038c0b78d4281c701f465580e3037e068c0d281b51a7e002c44a814702a9038e03e8553067a115436a8cab1ade0d2c0918565069e048414181d3083217440d185cb080606d42d085a302aa053c071819907a201bc6a74283823e33742a9833d08aa1b546b58cab1ade048c2b28d630d720fd4526883b2566101c1e1898f008a28f20b7ccdd1ade11542a9833d0daa01f41a58345069e143c2668d5902de35ac0a28d6f0aa60cf436a834b068a156c2fd86090d62352413e824f250e1dbc96082830cfe19f45d6416f828a32ac1a58123069e04840df81c10346358c0da84190b9606442d0866107ce05ba287c4550aa60cf436a88950a1e06fc0e08d63262e1742287c07d195611540a28553067a1b541a7850f1a7e06d40d181d9028604fc0ad814b0ee24acc1e383c507d20f241e885c90b5a257c6a7450f88aa154c19e86d500fa143c1f483f51ac617242f385d88a1f225495144559ade11541a58345069e0cf4287445588aa14fc0e98cdd00fa32ac1a2855b0a8e17dc35886030bb606d42d485c50bba175a2edcd491ace22541a58123023a047c1a28d3f048a002c11086f514e225a450487e300aa01141e145d995aa356a2ebcd131a860d2c091811d067a352413d824d12e22e2402a8a768a8f047c66e8cab112a154c09185651aa2100c1f8898914760f1c01e92bc8a7f154c19e8d630dae14fc5908cab1ade151c1fa8cdc8a8f01f4091811f1312306c5de8a3b0cf6010c0228c1915f616945f4453f99ba35bc2a9833d0dae358c22a8cab0696048c1a2855b069e076430185f71a921ac46b3816f00c631b44548d3f048a08842a9856507ea101c5b3867f16bd14e6091811d153e26240298b3288ab35bc03e85f7034606d466e834b068a0d3c19e84550a1f13343008d5888ab04746b38d3f0696048c1a286031a9209141108a7112d2014c58444198bce172a1f3c06318d90dde0f585e0865307ac20e8862857312a469842958d721902141cd6b270e08041a5811d023e0cf46a1827d049e29cc5bc82051416144c18682dd09ce23f20b7c16f0cfa19e44be416f92f619fc4cd4111831604fa081c5c7164103fe27382ff01fd038e0718bfb0cfe302207fc2d702dd038e2a386790cf62eca048c1d302a901f603e8b1b1abe0d2c1a285650ab60d3c19e80910bfe17dc30086b31ade359c6ac8695099a0442048c11f00fa2c6c048856106960d142b2855b069e0cf46b580e30cee15c42fc86070c0a1a1c3388d5907c60a0c08180ff17f6139c51b41039ace357c35081028507144c28b817788aa0f12081cd5f1ace1a8c0bb8103195505de091811f126225dc17f816f85860a0c3d64103912a) (ReplayFast.packedGroup 6 0xd142ad80df0a6e14ec24e84a30952129c5558aa901c62a543248b290d1e102c4008677164a189c35840df823a019c03580cd136a01f42c7811f01be0a3414d829314ee038c538864b0d1e03e411d8b350d222c9420a887f10ea220c07e85151556193414186bb098103f6091811d00ce01ac06689490226203c20e86c1098218c414140f98ac20d142ad844d0c5217fc35840df82460474033806b019a252416b89b500fa163c2b08113023e1594380840b27020cd43ee8881265e32dc5a48a9501be1ffc07c80fd0f762cd427884ed0ae602fc554859f00220da426083bd0ad611ca07ec06700d6033408e8a53152a048c4a482d700fa163c2b2834f0a6a045c2f084c10b0217cc07e823b0d5605242e085c30eb22a7a07ec123023a019c03580cd129201f408f85a101fa135208bc11d00ce01ac06685530aca16c41fc8407153d03e6089806b05ae4e0406f840b11021c043ee87090246047403380cd129201f42c78553023e0cf428c80710a6a010c02284d50ae616942d1823b09821aac1bb8677029216c436b40df82460474033806b019a252416b807d0b1e047c20b841d0ae613042d184d500861cfa035c06700fa0d2c091811d0226047c2b2834f067a048454489c712f2037c035811705ba038c37084a9026217e40e3868f061a147407c8bcb066215ac2f985b109e62ef44748b1f0bee077c02985fd0e022c9c3c680a70392051413e44f38226019c08e8a89024625e409089c705ba038c37084a9022e037c08f807d026217e40e3868f061a03e45e5851d00d6163c20880550a32078c57885a1047613cc407887f0d59146638087bb0e12038403841318242271c16e80e309521b8408b80df024625e408e8a8900ce044c08f83450ab604c45e5851901f22f3c18686b107cf1a1c3474131823a2a240338553023e0cf4098830d06121a3c58f83478b8623aa098c121138e0b7407184a9022e01ac06f812312f201f40898565069e0cc42b585f302620f9c5788043199904c609089c705ba038c25486e100d6037c0918979023a2a24033807d0b1e044c08f81e303be2bc458f81310b46170c11d8bb30d1e13cc35684170a3a178a198c6e10b1e21343338bcf10d2168420581e315e10b7608b806b01be048c4bc8121138e019c03e858f0ac20d2c0898b4b05ba317433a856b08e62f2c402857d158600ec00d8c9285bb019c5a5811700d6037c09189790242271c08e8a8900fa163c089811f0bf2071c34786dd05ba2f2c0f580f9081614ec251888117861ab43138bce85bb047408f80670bf2071c1a3868e822f01ac06f812312f204844e3811d1512019c03e858f0226047c198828d05360a4c05380e316c2192c347851d022e18a4315823b178613cc25186ad0e9e21fc0218045101e2bc42b9841d0b462f2a08bc121138e0a6c071828d014e15843de406b8242271c2b0860d00d60a3414d80a70f7a038a035c12312f201ac57881e301be04844e380670226045c2a0853b095203f4071870b16960cd208bc3450ab6183408b8bcf0d62048c4bc806b15e204844e380670ac2047408f8705175e0b7427884ed0ae62f0c1b4860508c50b7609189790242271c0358af10e0a2ebc02181e30c1a037c08e8a8900ce158408980fd10a61d44385801b0e762b0c05d82ad01e2038c3708334822f048c4bc806b15e2010c0f18121138e0474544806709e6045c07184a90536208c0788566822f1834091897900d62bc40f182dd17961b7c06f8121138e019c2b0834b022619d45a588050afa2b0c5d7829716920cd2035c60d01be048c4bc8121138e0474544806700fa15841a5813104761b7c27983e7065e079c0f58ac3179620142d180e3176612a420b804500d6045c3a880f30e7602ea1f3c1310476048c4bc811d151201f42a9856505ba2f2c2d18bb3082e01141f3870900e2014c02a8b1f177a171420343e7824625e403e813104760b745e585a31766037c3a980e685bb13cc36f80df024625e409089c7023a2a24033807d0b1e15841a58113023e146420e80e30cea2d2c2b58903108e21243ee899708160f9c1468ac3014e0ab43258baf0d1e129c28e88088263037c091897900fa16842d28bcb1766011427881310ea601aa098c12312f210740f5807d0b1e154c2b287090fba24142f083f50b622caa06fc067024625e409089c700fa0d142ad832b065a0b8406f82dd05ca2bc45b08bcf0b422f2c307801b02622b0c30687e70c0e1ac2307c12312f2107409089c700fa163c2b0807508d6265c25184a9108e2f0c07185e50ad62c5a098caf116c2048c4bc8121138e225400d801315861bfc09c87650262188c6c745db8d5a105c2f1447383d6107423945d9823e048c49a8a2500ce01f40f181eb13f6168426045d78b3e2c8a2a3c41d10aa240a161c0670a7e01f42fc860d0b1e047408f8121038e1a3c42e811d023e276c1868513024624bc43285610696048419f8b2309ca1a9443a887d11061f7436086c30c6216c4339856b1206289c2bf857d058627c229fc07d0bf21834033858f0ac20d2c091811d023e048406880d3125226740e3868f0cfe1444180850f13da0b64353887510fa220c3ee86c10d8618c42d886730ad6240c4f4857f0afa0b0c4e8450f8242047c42e4229823a047c03385f9038e1a3c4f382ff136a183408982b5164a))) (q (ReplayFast.packedGroup 6 0x39e0348067023a047c288850d0d1e19244f240e3823a047c59d80d313d502ee034856106960b0c338406b80d215841a5811f00d628a4161880480d701a403385610696047408f80d313d614fc402406980ce15841a58123023e01ac51289350176079c0f589f3098201a407188050afe22f2034c07d00d602ec033811f144a048c49a81eb098201a42ec823b03c627ec2d18a3309de105c0f389f303be280c1978333023a279c09089a70b1e044c19e84a901ce02f4049809501e6284440787ef10fe20441078a0881cf01ac05d85d90476047c091893503c627ec03e8067144a07ac26085a3146613bc20b832d066604744f3858f02261ce439d8b1d100e1aac28d80e7147501b607780f7147202f2034c11f024624d40368069194102ee08e811f00d6279c09089a7144a019c08b813101de0a0c19582d3141203e407184a9017601f408f806b022e04c408e89e7024624d40298a0300aa28ec0818a2505060b4c50480f901c6019c16a89fb0b421304347822901ee03f417f858f0e6e1cf444187dd05ba17942b784548507047408f806700d6045c09889e7024624d40298a0300aa28ec081868f0dba08a407b80ef144a0bfc09089a70ac20d2c0898331066a038c14187b12612220c39d86c1017a18c425186710c4e28fa19ac4a905364d4a198c11f00d6048c49a81210dfa269a16ec11f069e0cf436086c30c6a16c4508815103b108a608f812300d624d408e89e70262019c0778117144a0bfc09089a7112a044c1a2855b0cee0ad435881c70d1e1b7411480e309520a6c984873b0577199405e4131822e03f408f806b144a019c08e89e705fe04844d38123126a225408983450ab604c433b82b50d62071c34786dd0452038c14d87010e12199403941318242047c03589a7024624d437e81308573004c37f88950ad104c608b80fd023e01ac512811d13ce0bfc09189350ac20d2c0898073132e04c415c80e30ce20a0c22685f91412317c16983348573047c091806b126a03f40398997144a04744f382ff0242269c1a58113067a1b8414d8497066a024c04a82d314222824107827e8263047c091806b126a03f403987231106265c512811d13ce0bfc09089a700ce18c409880e3092e025404b80f31422290436086530d1d04c608b811f00d6289408e89e705fe044c14182b9066a0b4c09842b9823e019c08e86dd07ce317a141c121023e01ac4d38293026303e4504411781fa047c0358a2500ce04744f382ff024624d411d81170a6a13bc2758573147e04c4141868f0d220ae416e80730e460aec4418abe85bb048408f89a7024624d444a801d002628bc9d583691bd10aee08b8131023e01ac512823b05b21b7c08e89e705fe04844d3807d0b1e15841a581130e4a265c58e83350d4e0a6c306867101c50ae608e811f00d6279c09189350aa6159402a8a3b080e01ac08f811d13ce048c49a80551476014c501806705061a3c08b813101fa289403e858f0b621714412895109810a0e08f811d00d6279c0918935050628ec15c80530206280a15cc06b023e0a0c51d823b022e13ac51f811d00ce13bc2b98535144a0b6436f80fd13ce0bfc09089a7024624d40898b271422192c071829b0e020cd4384875b00e60414008801d012e28bc520838111090a0e08f806b0476045c2758a3f023a019c27785730a6a289416c86df01fa279c17f8121134e048c49a811300aa2c9c508864b01c60a6c380870900e600744218a2e826308ec08e811f00d6279c0918935144a019c2a9833d0cee19ec34b80e70d1e28ec36a80550bee341a08bc11f00d6289411d82d90dbe03f408e89e705fe04844d38123126a019c08981170cf61a3c0738a3b00aa146c59382b91422192c07140e78cee154c19e811d023e019c11d806b144a19ec34786d50c621b5c2d880e70c862ce208bc11f00d6289416c86df01fa04744f382ff0242269c033807d0b1e15841a581130d5621d443f88811106102c146829b052628440718a090c961a3c28e86c1101e18c42518b430ce103f608f806b144a04744f382ff0242269c091893500ce01f42c785610226151429e8417083a10442b984c11476168c2cf823b13fa039c355888108160a5c146829b13e62844071857f07b9039e0338553023a047c19e86770cf6037e34785c10dad01ae033807d0b1e047403589b5019a039c07e80df064a0aec52280e30952045c11d8b35082a21ec39d80bf00ce01ac066811d024625244da80e701fa037c192807d0b1e0aec08b8b350476105443f8b49152a21f43ee82fd14c60bec53b80110036294c44e856b0b02240c260411780ce01ac4da80cd01ce03f406f8a4501c612a408e811f06021a3c17e8a6305f629dc091894905ae01f42c785530226159408b84c1083a04c426a85a5153201142788283108e265c407807107e62a7c2e384068507048c08e8949083a154c19e8377039316c44754131883a010c0d687830f02265c41f80750bca004400d856b113a294a08bc553067a0d1a07ec123023a019c03580cd129201f437186df09822ac42cf8a99008a3132073c123023a019c03580cd1292154c19e81df03d6298c260834702460474033806b019a25240f584c100fa047c0f184d50b462a642d08b3504760b5c2c78149082a21fc38580e681bf0474033806b019a0b5c4da8113023e) (q (ReplayFast.packedGroup 6 0x2874091892f112a00740098a1b27560da43028dd8805b048c08f892f083a07ac016406d8246047c03480670132033c497806b144e10740f5851300aa219414d84a90dc2225408985490e1a1994036807280d7048c08f806900ce0264067892f0a260154432829b09521b8403e858f0aa60474089833d01e6037c4f8806b0a922024407870d0e821fac43f80bf13f2078c0738a1d0b3e038c19f89fd0cee19e43dd868f06121b5c2e18a00817f03cc091811f125e219414d84a90b1e0d2c1a785a1067e20445038139017e004400e81990b02286a073c123023e24bc2b0856503c6011c03a83d7002200741ab8a1b0b020ef2071c0f30b1e047c2d1859f13fa1aac19f406b80d2019c04c80cf023e037c4f88123125e0154432829b0dc201f408e84170822106c50e8a1f1436168c2c089f900d6078c347830d01c6029a06fc07d00ce01a406780f30246047c497851300aa219414d84a90dc2154c08e8113067a039c20b8411143a287c2cf833f01f219dc33c80de81f3033c08f8123125e044c432851301e6039c20b8a1d0b3e0cfc2d189fd0036079c2c780a70d5603c443d873b017903ce08f84e509c60cfc2cf8a1c81cf006c0f380b980da15243868072814f048c08f892f0b1e044c29e8417143a168c2cf89fd067e102c44086aa81330154033806910ca0a6c254807d0246047408f893f13b6139c0538a51003602e404c8417083a2a0454580bb8b461354170804310a502e608e80a714a20154034806700fa154c19e80b9134623aa05cc865023a048c49f801b023e276c273829b09521b842c78113068a156c32e88810a92132c20a833f0d0e1ac2058c56f1205029e08e8123127e019c03e811f0aca0d3c0538b2d03c6077c26a8a5d0b462a0420b80990172170c2f940a780d2047408f89db09ce048c49f805500ce219414d84a90dc201f42c78113014e1a3c28880b114fe02ec0718099082e10742088a8115162a0c2d1859f11d2135419f8a5d05c21aac18593988133019c034811d023e1a3c071851113b6139c02a886509521b8403e858f0ac2154c1a58113068a156c19e8121101e21fc20a833f0d6217fc30386050196024c13f84910131038e1a2855b0cee1ac459140bb823a048c49f81130ad6160405d40b1803a106c2a140a780d2047408f89db09ce048c49f805500ce219414d84a90dc201f42c78113014e02c42b580b90177151c54540b98aa60cf42f388ea81630474091893f0ac2044c2b2834f01622a2c2f9806b0b62268c2e18a830f6e152452e87ed0e82197402b83fb148e00441b983bb14fd02c62c7855302260cf40e48328814f019c264806880d715941a785c10be50156034806700fa163c2b0834b02460474089811f0242015406784e701a224fc4d68a8d016202e41568675100a29fc2b5806b1516129c3718903108e2d24407828d0a2228b405340b9816201a40338055019e04740688a8d09ce01f42c7811f0aca0d3c30685f9038e143c347833f0a222c8c17286ad10ea220c05c8327165a1b0c2bf85b10be502e6306805500ce01a406880cf023a2a34287833f05ca139c03e858f0d5a21f43ee88751106047c2fc81c70d1e2c8c28880b1024624fc2b0834b01720c9436086310ce615ac2bf806b0bca2a2a05cc60d00aa019c03480d1019e0474546850f067e0b94273807d0b1e1ab4440887f023e17e40e3868f0dba02c4089840b01720c1c05340b9823a04844d68123127e15845a48a7f0b060f72058c06900ce0154067811d01a22a3409089ad024624fc08f8a51003602c42fc81c70a1e1a3c5918963193502c6033806900aa0344090811d019e26b4091893f0036079c546807d0b1e15841a5811f0ce219d403580b900ea010c02284d51502169419f86430c8e19142ff8149013202c469d40b9823a048c49f834b0ac219d4035856b024226b400d81e7052e1c9c4cb873b108e1794545857d01e629fa035c41d08362a2c2be8a7e80ab01a4033807d0b1e15841a58123023e038c16180bb0cea01ac0738865125e015405c841d0836289c2be8a1a8173048c08f892f13e2006c0f380f900e50156091811f125e27c400d8297023a276c1a585610cea15ac2c780ef00aa287c0818a271206211c65b80b88207154c0918565024215f42f3803b0812319c07ec48b070d03e6091811f125e27c400d81e7052e0d2c2b086750ad61c9c4cb873b108e1794513857d143603ce25380be81cf0d2c2b08069058619d42b580bb0c62019c03e8123023a047c09080d31252267407389d1052e079c00d80f313d215f42f3803b13ba323c253841b01f21dec0b680fd279e01ca07ec145023a047c1a7833d038207644ea40f9823e048c08e8929083604844ce84a70aa615944cb87af00e60e5c1b983f708122782079c11d0242047c033806901a626740918929003601f42c78903107a211c44180f308a21a3c33f816e81e732dc14b80be80d7019c03480e30696158416186750ad601f42c7806b055a03cc44a8123023a044c08f8865125e276c5138a1b0a261b8c0f5841d1206129c00e8847132e1ebc40780750732138c270800d259103ce1a5856100d20b0c33a856b00ce01f42c7889502460474089811f0242034c494899d13d2277437181eb083a240c253801d108e1f744cb87af00ea0e6400680030f8e039c40484e32559) (ReplayFast.packedGroup 6 0x1e6226ec7990411135699d837a899711d412887f6899311d405144c5a7520d8a261c24d0983057c25bd3e1026911fe1c7847e894f4a5c57744a382c2128a252c159053e0552251c24d0299127612787ca892f11bc97083f888ff2e8c3da447382aa056414f819888ab1adc06f43998732166a228c2471005106e17a86b285cb11bc172436b87920daa20bc38f06f505b6267816c882b11bc26792ee881705840b38eb2881311bc1bf436b87160daa053cd4d014d0fe6237837c87e703045ca85df01590f9e12282ef01150f76154867487af037406c43b78d2a1a0a09bc1370b3a0e6640e8760872f4ba421c417b86760d240bd8838870305641bbcc2102a90d1e32c8130867f1d9c0df8bbb0269030e06080c30152055c0ac81ef03310cd6131852302ad0cce0be815686633f841f78fd8865f048408f8088865b04d44ab876286570e2c1c34329899e0f12193c7650f320c9609a815b1bae4a12191c1250efa003c001430788da315217ec3a708fe0e1a17dc16105b90b9600187fb10d90b7612a814d26ae309a161c22126ed0aee1d583868573133c95f42ad8fd20f12141c221160d08ee0938229899a4bda0e4c3c91329071e1f481bf0ba106b615e84d110bd065626c802c8107020c30d4193857a13444b2416f811212dc047416da62210ea0a4c0090a3d051e0948992826304a4252406d80da068a08cc11b0ffd045e09493a282270494965410d82361cc202ac2fb00a9040e094800280a305d402840f9801e1eca079c1251a19032e37080ca81cf001460740e3832a0d240c940df83a61742069c4b9055903462578796817f140c37540bd8a0e163205dc7d50af502e6995846d185d02c60da8142814f00241c983648133055c0ac817302e222c203ec42500f501d62f3858680e7137c2a584dc80db03045ca8563015901ae23a837c80d309e40ac406782320a4c9c0405585a60a24380403fa04a0fbc81c402d823a047c033803f0d1e01a4016806b09920152035c3450ab619dc34c81c70d61015608e811f00ce00fc347805500d200b4068812101a62674254812312521b8403e858f0aa6044c19e806d06460bf44ea807500d627b4355887f101e107420889e913c2170c08686d680d701f402a86e100ce01a401680d101a60474090811f133a12a40368323007e1a3c17d89d905fa275403a80a70f0a0c9c09189290b1e154c089833d00d620243ee807313be02c404c84d48163011c0d6407380d6163c08e811f0b3e169403989e880eb047408f83450ab6139427089ed13c61a1c31086b080e7047c091811d125202c42f089d10b6205440a3406d823a047c033803f0d1e0154034802d01a20484069899d0952048c49486e100fa163c2a9833d00da212403984d505aa078c053853d09ca138c4f689df0b3e27a403a85e0814f22042c7811d0226047c2a486ab00d627b2039c11f02460474494811300e6152420b841d13be168c4f44073823a047c053406d80aa019c034802d01a20474090811f01a6267414d812312521b8403e811300e6135403680a789ca138c4f685a513bd01b6033811f023a01a401680d30226015437080d1024624a4090899d053601cc26a803f0d1e12a403e858f0aa60cf403689ed013316844f4832900eb16c434386d680e70b540f1840a80db01540338069005a034408e8121023e034c4ce829b0952048c49486e100fa163c08982d90d56102c43f81eb03c6203c4f484d5082e168c4ef403f80aa019c034802d01a20474090811f01a6267414d84a9024624a4370807d0b1e044c33f8511060200fc4f684e505b21aac43f8881101e102c20b841d03c6277c4f485a309a900fe016830100d2144433f805500ce034408e8121023e034c4ce829b024624a4370807d0b1e15840898565007e138c27089df13c6167c2d289e909aa07ac16a8473081615ac2b6888f13ba1b0c36083690b6618cc1db89e10702279201fc07d00ce01a401680d101a601ac18085110cfe015408e8121023e267414d84a9024624a437088950696044c19e87b70a92220c3a086c10c6218d431989d913ca01b433280bd012600fa036c11d0242047c4ce8123125222542b085530922024c15d406b823e048c08e8929082e10744ef859f13d100fe304827e805b01a408e8067005a17e401f80cf024624fc035804509a63352035c06900ce00fc067811d023e01f401685f9038e1a3c2888123127e139c02a8865053612a43708a8100d602ec08e8123127e044c545841d0a8501ae08e81230dfa24fa01fc06900ce047c44a8123125e219415c811d023e019c03e802d0bf2071c347806913b6144c091892f0c1a0154432829b09521b842c78113007e01ac513806d065a078c4fc85a30b4228742ed833e80db047c0898865024624bc08e89db0a2601ac513830d0172105c05385d7143901ae0f5841d017100fe033802d0bf201a426284c30bf63842016c05500ce01a4432829b09521b8403e81230226047c04c8513019e24bc0358a2703d6107401689f9007e02e427284e3067e169450e403f823e01a40338099019e048c49786fd10c900b608f806900ce02640678865068a156c03684e509c61384261833f14421ac4039806700d20264067811f024624bc0358a27083a07ac02a8865053612a444a802d01de02f439e870900ea00fc5824073823e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241a082c0cd05ae0afa080c557081a10ac21888ed120e17842c785910836242a038c02f024e0cec0ed834302022344038889f03fe07dc0fd88c1035206ac45c81090f0a08b4086852f121a173c1858dad020906ae4688127022a0c24082c105038902f605e88ac835301c444f81ff120e040446881a18b6216d42db890d11f210942968406820b241c37188c7024a1e243c38781020a22b417087b1035206ac14882990096163c2c988d5121223b4485862910690416463812501d61414283890b117e0b8c0d54071820223441a181db024e041446081f503fa231c48380711172014c18481c30f1e265c4828043008e22b49b688ec820b0cec082810902b604044688125024e22e402981a102aa3fa20d0c10111a2049c0ed88b900a60c240e18787020a056c08d81af118e1d746758fbf0342236404a828b114e1ea43d841a1918e0404468812703b622e4029830903861e1c082815b023601840178ceb0342083446a82db05221ec20d0c8c70202234445c830911c20b5428e410582b6040446881db005e0494093810d03423fa40d788c700e222e4675810483430404468805300e222e2086c26d02a504161848093020a0a5c3d488a680e30404468833b005e1824116810f121a142c297852b07f623e447f807111590416049811b024e014c18481c3052e1e3c3c388a70eb61ec4082828b0a2e236405488fe82030cec01781cd0822040448686030db1040619d8411039a07b40f8889f03de23040f989070dc6043c45c88c7039600bc0928127061a068447082d50a3a024c08086030c0e04ec8aa91570d724542080c30d021a229c0ed81008a3b227c460811b005e0494093851d11aa08e43528fe901de41a228ec1db024a04a4148935e82031dd428e830d023600bc092804303521dfc3c087572702040414580cd11b2083447047a985b60b8446a8775810222b214bc02f024a04a4093801b052e04340b482db05aa1dd446a88e10f4208343cbc25711b110460f8889f03de07b40e5854b118e0d0c0178125024e03ac45680431e8608e409d43fb8a960d0c07540718822076c092812700ae0c2c2dc81c50f1e1e344cb87db111601c41fd86c5008611b446381af1fe11e1619d810e8f070304057477b805e18c43198639121223642fe92a88ec710c403d476185920b3436a475d8396055227fc4b90cd90bd62f385ab0b4e0bd427f86b08eb30e44563475387a20f123a8c86d267a0ca23a7c15b06591d361238b948e830dbc1b684ab11e513d60c584f48e7f090c0a04363871e057c3e541e7801a0d8a086c1e7021901461a480508143028439392848bdb02dc2f6441587e2105239ec1b50cf3050c33c813e8e7700043984739801a3d2239bc1cd06991cc60948b048e530e4c0b388ca8e4f085c05b808c8e4b233415d83ab0302149c2c584af09211c8e0c081568e371cbc3f9843c8e1b0fa42ac470b8f36171a384d3430aaa03aa000c4cf00010726007928515e61e640d293b3039216b2383c18b02811c161f7837a8dfb179c2c246c388da1b0a379c1810b1102e61c680b88dd71f3c3e992c10dcb1c0c9aa406588da0192347d297251a0dec347814a8daf112c61846c3801e225a000c00125ee0d7c95843978de618fa032c39708721fcc3fd928d0f3601949bb46c187161afe32b858a80cb085c1018064872f11b41cb8b8e8d7b11b421c46bb8fa24bec1fc835d00bd045e26781168d6b003400146ad88de205a326c4cf25ee193495846ab87de2f42354c3ef08011a9e23882dc8d4b049c09290c68d47133c1e346a18a521b4234dc6b708311a6626787fb0fd24c341e346978bce1622347c15b274919e610b815b1755199e14f827c863f0c7c36c465f84a211c432f4665834a16aa328c23f0ca1198e12792e6888303bc22045e388e210e412685e28cbf133414a847d087919761e88f628cb706d4991465390e62f7c472462b8ad24bec315464d86be2c12325c4d7005918ae43684cf0c5519261e88f4c8c8f03bc06d4643899e368c194462d849a179229ac44b0a6918ae23293170711189e22592f68a1b112c449850c832b0cf42ad8345059e0652311c3d11e490e661cc81328c2f4a7c331458d84a21632307c24d04a247322f2c221028d176607785d90df114fe077853f0df1178e3f987fb251a1e6c0a6896126ed176e00686fe8bb31ccc05145d7a5a2215c14a45a1915216822e3c2bd17a917061f485dc8b4b134c1e245a1915e4f440ba899102ae05040f6831511a60d32032c065029900ae469802a8b3b04a4976859c8b3f00347af459d849a051c4b0814c8b37049c582458da0ca093487643338a5e101a131c263066515fe0068f4a8acf0f3c2b34573995229222b6c3f52479159e9d992b31496292226fc4df17a9158e1fa92a28a93121c2a3c3ff071115163b8814c8a870fd432f4541899e084a29fc74701b514f62388251140a309a23ed2fb10b10ea623e83a9070d14ee32c8471026114de9d992fb0a6b4b3c1b24523849a4b9a28fc2510529146e1f8931a8a330fc45c3886a8a271a4c30e451188de21b2287c44b18a914362258aa689e7040c1f887e9078513c63f4939e89df1c6c3b244c981de1322276c3d5259113ae1fc92d300bd139e01984a100710d8e1ea836289cb056c04844e383a601a2270c28325b2128a26fc0db0e92) (ReplayFast.packedGroup 6 0x49e7ed84d3206d04960ea8736805f00bc033c4cf09a648a2017d111099a441200dc02f0c0e00bc092801b00ce182408641159176172a086c10d21b61334867410d89a64d92084c2370429040657f852f2772056207ad19709a64352040cbed08de4602033c081021a00bc117806702e6067c09d4081805e02040d9823502850206017808101ea006c09386af036a045408440f58bfa00ba040c02f112a02040d781b3069a0b240808315047203d2080c02f0592006c09381010272042413481528203182410a8269020902060178129058a08d417c8101010104a608a810c823707f409f4115805e225402a834d059207440d1410d805e006c09381098c12041608291cf09a6438a082c4cd099e43ba078c4230b8a4eea05ec68510e220da055c1d304de0562052c7e11066293204ac4710e36028a038d0d90d724352033c02f045e097c07a401b803600bc303860900e501560b8875c803700bc04a805501e20254017823900aa03d40388895005e0b241a680950036066c117814280ab025400d8071005e225418a8105069a08bc14f8055017a238202ac07100360c5444a802f012a04141a682a312121b8413080a5117208bc15088a711aa015409482d305fe019c05587ab057d041611a8101833a050a07ac215005d03c61628235042902ae45c811500360c5404a805500e200bc44a834d050e08bc151829f11aa2424082890b015602f60cd813c815722e447080cd034222b2052c315021102560178125024e02f47f48095020202ac136826f0c1223fc7de8ff908e23fc204ac01b024a049c05e8fe903a60294038802f112a22e404a8fbd04da043416283350699025605e8125005e3f4445c8ce5024e3fa467080a500aa006c038889501e203d41a6828704be236404a88a7055e0a9c155890911aa230408d82d305b623840cd88c68237049409481270e024e04984877926c61e940b582270cb20962082c12502520b7c308822a81eb02f4092802f1fa222e40938fe9058a238406688ad05e60bdc463890b0c123fc407a8751013611c446c826f1ff103d609283c90b2e16b47fa40bd805e02f4107802f00e2029444a80f5017a097c1a6801b02a22304137826d03a6015446a8291021200bc16288e105a2049409488b9022a0bfc08d93810f56041416088ad0cee0bdc36987c31219046e6a080ef1a2d02f607a80a500aa006c038802f112a049409488d9020222e4182811b058a066c1a688c7050e02f43d387a30ef24d8c0b488d505b608920b4c287060a049409382a705520a94453890911820254370816902d60a5c008856f113e16bc483411b81ea040445c801b03a60294038810d91c200bc44a8125042a180c30386d3121a04341a682ef05e222b43e180cd21b504060528071005e22540808215021a08dc1a6410d846200ba080c02f014a236400d81d300e2225409282c5267e177c9dc822d069a05fc47f854f0a5e243405985f311f218e415789070caa16cc8ca40f581ea22e400d81010bbe23fa080c01b005e04940938603277208b48aa854d0ef6243207ac0a5003601c40ec802f112a049409386a501de03d4834810104c20d3416288e1019a22b417982f70c0e242c8ab85fd0cf6454c48686950b8616a48a74101805e1a9409281271aea35cc0528055003601c444a88d902020b14166819b069a231c14380bd0f421ec416d82e305c2235448588ad0466141c358410191b204940938d751ae600bc44a812911c2085430380cd22ae22b415a82ef069a0a1c4138256814b006c0178125024e0cdc164831b03a20c7447088b90d4a243406688ad0c0e06843e1915680ab015444f81e3118e067400d4055803606a448381e5033a231a00dc8d1003607840ef89070352227a00dc8d1021a01c40178895024a049c080889f014a22e402981c30f161ddc3d28055058a0b241a68287017a236414f82a11182229c00d8168817b0a1c0178129024e095c12c809b012a18c447f88a7055e242431a890d0a521d8202ac8d1024e0434080889f014a22e402981c30f121eac3c3811b00e2225409488e1020a22b404081a112161b7c16c87b1050e01541a6408185e6068a02ac12911a2043405288b9024e040444f805303861e243d588e1020a22b43c6878702360cdc05e88d911c2068448586df05b201543d888d5051a020445341a18a0e03aa05ec8e111a20434080889f014a22e4029802f03420494093831904d224347f48fd3200e03fc06680bd0f850296468810d0202227c08d80710356049c116890d014a07142d885b50b72241c47c842306650296116890d0dba2384017889502521e2c3c487870f4a1eac0e681db062e0424087834d014a09c42a682d1114e1ec4160829b05261f0c484844d11a9076e3c587a5039a1e34445822d121a23640ed810b0ffa14bc47f88f90c7216e436241db91b200bc09481270126095c12e828f051a18c42fe8909114e12f433841cd805e04a40938339050e042404982610f2d06ae0868071005e22540948127058a0b2499f834d021e024c14382610a5e236447c825700ae1e9c3c681c2821b0c2c184890d045a22e2080c10d11a2049c08081c4835301c43b1410d80e2043446841a18c0e00ba080c8d100e200bc3c3883d00fa01ec47c840d085610c447689070b6e17842ca88c70c0e0402086c1a10ec6)) (q (ReplayFast.packedGroup 6 0x4841e6401f80a6032c2a98123023a047c2ad8121003e008448b8919019e0334493898d1241007602980cb0aa6048c08e811f0ab6048417f801d003e008448b8919019e03344938921059a136407289991b05039602980cb071e039200ec011019622ac1a5834f003a03864cc818e803b0bfc06585530246047408f855b01c2014c065811d024200744d4899911de036a17fc05302be0d3c06588ab06960044095818f0aa6048c08e811f0ab60bfc00e80e1925624dc06680cf12a603844aa42ff8196154c08e811f0ab604844cf89a9019a033c4de89bf01c30b3426d4053819622ac17f899900a610fc0708cbd1b420ee46c1806302be03da070c0cb05fe2664455811d024202b412380e1196632bc1b1c15f000e006a07bc0270e1e0a82070c43f05fe018c002811d0242032c0568247015e11943cf80f7133222ac2a085451b4a0a642da92f3097e0d8c070454582be14e22a0c121023a032c05784650f3e361c2da84bf09a200b41668d948a731da40a640f785fe10fc0658999115604740908d43195603dc69f806302be02b401382470e26151221fc0cb13320bfc455811d024232846748ce3000a057c1e6c0ad04de091c2a24363859a00b217fc05305fe032c4558123023a04841b18da1190202b4123803302b6006a1b1c121023a032c056879f0aa6156c26b820d00590bfe17f83b906c631840058c72877332f40058d8286c7032c455834b02460d3c09089cd122200ca17fc999019503964cc85b31afd014e08e81210a72014c06588ab087e18246d24053823a048407282ff002210fc1b980cb0ac215941be87cb0fa6057c3819287079a0d8c02983b90b66176a029c123023a25fc0298a9286c7032c1b18cfa879b15841b98553079a1234280c60901950bfe1e683730b22047409080e505fe1404630800d0b6631f2280c0cb11561504659800d0b66367221fc3cd06e615842a9811d024210cc2be43cd8a36032a07bc0051955038606588ab1a8636944678db481b717840a540cb887e32d421f8cef019612fc2a9811d0ab6048426b85c3015d032e21f809302460474090802d056235243138d99015a09e405782471ba233bc23286110f3e3704267886d0fe61fd437787450fc6036406d80e101ee18a46e581d30a020fa41e083cd008a18fc06589268c530fd435146118242047421f86271b3202bc2328cef1a92154c2b28dbd08060fc4308806318f622a46bc800b04bd189e21f8d490aa604742b28121028a273c6de8cef08060fc4308806318f602b4057824708ca1502308c123023a047c4998945019e26222f6c4cf0b690836106832e8bc34a341534363933216cc671836319e5176e4cc8d868bb34bcc14945d7a52e0a1a2e2c00f0269170e232843f0f3e14646de45b58ac610f2231c26f184510fe2da8463023a047c090843e8b6f154c2ad84da8b6b118c19e8345040200b430282ce8b67047c0908459011516be1f8886b25560f02231c201032a118a2cac00702be29f22c9c3ef17a5118e23183730b2106562ff81948b2315842a9811d024215f624680ae88c7118c08f812101160cbc2238217023a048405680af048e11945bb4577873e0dba2b7c00504dd158e00187fa88c704740908ded08c614e612380ac88c7080429c84630bf20652231c5610ab6118c4b345398ac614e470682010ac20d2c08e811f068a048419780af0116085c2328461250a382433882450f261bbc6138e01073e295a2b4c26f0f3106562a981948ac708044e7454182460484019803502b60e2c3e5451b823a048428d453f87a607fa29cc11d0242122c057451d8fc60a6a28dc2710159145e32c86e88a1f309c285c8570525141e1bd80030fa51406091811d0ee614e2276c3f106f510fe057843f011513162a9855b033e192a00dc01b27b1127600d87588427006c109430780360c1a1a9c01b06a5113600d850e8863006c35a441b8036175a208c01b0bb5103600d862a8453006c11443fb803619321eec01b0a810e5600d862686cb006c3fc433380361762186c01b0ac50c2e00d84ec8613006c28d430580361312053c01b014d0ae600d82b882db006c0b642e580360b9217fc01b13890be600d869c85e3006c48742e380362c12170c01b11850b7e00d8b0285b7006c97b42d980364a8a16bc01b18a90b5600d83948423006c10842d380364eda168c01b0ded0b0600d92ae857f006c42842b58036337a153c01b0de10a8600d86ec8537006c37a429980361be214bc01b0ef90a4e00d92d08523006c46d428f80362062145c01b0ad10a1e00d931e84df006c37f40038036000a12fc01b159d097600d92dc84b3006c97c4257803630aa11bc01b0a7d08ce00d8b148463006c9d5422b80364b22113c4bf056200b2112c45d08be0d420ffc01b256107de0fa819681a715dc069839f07ba05020f9c80d26f507b6293849083cb15dc33941e3896a30720efc3910af6239c1be41db91be00ea0ecc4b9255107360ab81ef02b1071619c857d0ce617dc33a41c3862e02cc08541b385e21ac20d5c1a92486134c88941a9899e133488f41a1835e060e0c1813e83370c5c33341738dde4a3494b846d049e31c499540bd949a1ae405e416b83ae09ca0b4c713276600a42f6836482a7030433041518112023428080ea827b11b424e413b849a305a094cb0d0875) (q (ReplayFast.packedGroup 6 0x5600a8999005a16cc01e8005190a31ec06680190ac2154c1a5833d04fe124464b847104a2010200ac02d024604841da818b0075004e0238013002a00b406680190ac2154c1a58123023a047c19e81210b66266401e827f0922005a01ec999005a16cc0ca4017802e010404b8625007a247a020c123023e283c01e896e802f0334091811d023e048404d86fb007a231200ac05b0027011c0208013005a0dbc22380cd002a005c64485b3133211846428c7b192614f40ca8c96802f00b42d98121005a048c03780190ac2154c2478045024200b4091806f007622a44cc8043065d00560168123024231842d9806f0091004e08e8121002e004c00a89ae80930cf41a58345069e330c06680190ac2154c2478cbd08de032a020c02d008e04ac066834b068a0d3c19e80cf008213642d98cc308e206546684041805a01041b48966808704e4066804908de36940218dc0809303346d080431b790106091811d023e0124494804113bd0126091811d009200f44a140cf808e03544cc8045005a00642b08553019d035602380cb005a04ac00c85610aa61364067c5b3032a1242065c12b019a00641a58123023a0cf409089471366004c63084d9115232d413d8cb3049a29d2023c02d019a00642b085530696048c08e8345069e0cf409080470016001c6628c610b6601bc4e68cc3091e0ee41c5846f07f21f243e7880b0e66032c4a380a313660a3406785790af610740f584a908d5032e023800b00b7033402bc20d1941011e01680cd003215842a9834b02460d141a7833d024232c40028c730b6601bc6c3848f077211bc02280cd19c603bc69f40458246047408f8947007a2792016c55b0aca0f7c0164043849a19e2016c04301960b3401680430aa6156c21f4043808601140cf802c808b011c6dc8d4f019a010c679812301de047402289431972047c4ef803d02061fa425f83c100ae067452f4045819a011c065804319e6353c0778cb90aa6048c08e855b07a6377c0da8d7f00160a9c98180d5008a016c1df93011291035606682990e8e0352021c0471972010c02380cd19e603bc6a74047808e003c00680090b2232bc63080d7196908360778caa81af03344548cb3049a0cbc10b8146809711bc12f40478096011c65540438086140206ac0ef01aa089c06b404b879a011e1e8820d0455010e091811d023e011c4ef80431285011e091811d023e012c0238928879b0f3406680cb194208dc267860519810f3606582b1005a154c2ad930081970f3426280cb0a8a15f40668cd509a6164411b8ca08b23003c26c457d9956151606584c5079a0f44006834b068a0d3c19e86090a8a35bc6ac80e1899a03822a2c545019a15f42a08e108afb033426782368a8b0ae467d454189a608da28dc00d0455135e23785b4819713141e68cb909ae353c6f484d30195144e23885b48a03048c08e811f14b2274c022893889af002c26b44d9933232ba26bc9991afd131615885b70059115e00682e281af03bc06b829a879b154c1a2855b067a0b3c26d802c81c314741e240cd879a0f24066837109ae006406680e11a66115c26244d78032038469983cd0792329c1e98d2d0b5a188426b80cd80320f340668d2089af0f3423bc3c906e110fe30484d6879b00641e68d3b03fe00642698d12879b006407085f91a65038600c80e1194d0c2e1fa82be81c300640708cd885ff002c17142958ece0a5a070c0e1041a006414a80e51a410a56070820d003216cc693816d1a25038607080190246048400680051a42319c03783f11a450836223896681c303840958967088e0064091812113323474106800d000a348463389a508b201bc68c8d271a4601940ca8d36841b006407089991a3a259c1978447042e0834690845904de349c3cc820902060ac43fd92e5005908360708967088e0cbc10b8019061610441158d2d109e0f24289883081cb0f4411540e18032344c19789670c1a0d2c1a28d150016091410b85530ab6038409a876525662d5c69d82cd005a12fc26b83c108b20f4469040e18032048c090815b0066245468c820f02ad033e0ad8032819b0f4465340cb8032353c67982371a41005e091811d0242250400b891880a706d409f4021824604841da8034803f4a34143401d879e0b0200cc0cb0a36032c00e82cd005a033425f801900a60e2c2a9811d0ab6048405784d708ee318463284650f3e0dbc6408c7d07a216ba00ec11d024202bc232801900a60e2c00e89cd192d007608e8121015a008400f82470aa60cf436a801d0032014c1c580cb02460d141a78121019e0534943815b037e00ec4cc8c7302c2322420c81bd041a068a067c0190ee21f4497d80cd18da326c4678c850f3e32041bf83f118c90336029838b1399008608e8121015a091c00c8053071600843b78857052a273464d4021823a04840568247003a0064029838b02460534973815b0076319200fc01900a60e2c4e68c8e803b0064029838b019622ac4e68c768033032c4558019003a350c00f8da512ce111c0b6401f80a6032c455879f0b6636841c78d9c8033004402980cb11560d2c091834f0242005c00a801901c2246a00ec0cb003a140400f815f133234fa00fc01d0196355c08e8121015e02b42328247029a1dc497d801f097e00b416684cd1add007e21e8d56803b00743cf801f023a) (ReplayFast.packedGroup 6 0x118a3bdc0ed0c450f561e7828b27660d8201dc3d5034e00ec52d4779833e05523bbc8bb270908de83890cf046e3fc2285c6590a1618f20a4c38502920e1a3bac461011911e61ce8479070d176e23885da8ee7001c0058e488ed30aac471433b82b21294239833b04fd0e5e32c847104a20e5c6b4476387422f6a3b0c46516151d760038e4280ff0af403f475b87ea2f423a7c2470e9d053e127814e812b03bc04a4759803e148a3abc4cf06191d4632680f30ec91d161278161029f053c6454741849e130239bc3c90c851c6e26685d88e27021411e934506dd1c1e0b2876a8e03088432646ff8cb2094c61346fb891617743c180c10a5e070a2a1c1c10a8502ee1c88165102602ea260c00709811be61f083e3270a13f46b246f78a4e27d236ec279016919360b3861b800e04d2298c5310db916362ae864c8103024c04045318126163222dc45b028512e60fa93b4863f0e8430d41c58972071208ac1cb02290336298831e814f0024053405580aa03322f7c5ef02a9116e1b8845b0b59199e333836c8deb43dc12690e4885f10bc03c46f1834e2f82070c3d301c11bb60cc80e3053e0562374c31b062a02b2294c5270a5217422ecc5d90879026e1f7904080f700d402d84b100f601e40fd809a8dc73ca41268f7884f709ec37191c108de4732371c47108ea46f236fd0b3049e422a36ed053049e419210cc219043a104a36cd0011fa63ff439d8ffe8da71f8c40f46c5a1520fc47e646b59b120a2a182c00d0609081e1da8d650e0e062c10346a5899e0b7a132c27504ca015a34ec3f52512207a29ad3b325f614d233dc00d1e3519ce1e887f0844f0e44113466780a60d64480466187a20afa25ac39f0b0a12d42bb45bd87ee1dac0e0876d16e216f2328c0c1006919361d9855f019201ec0bc803880d7175c03544138dba4c4a1aac41309d20d52325c221085918ae25684af0df910b621686188c4f10b462b44c7898e145421e41ed870e07b41c2462588520352311c0c1015918865ca80c10c06097c451836e841b0ffc106461b961605241c2461588564efa1bfc3c90ea905c61f8811e826311b4608837f123a184c629411b80120034098811b0c06393c724873b1c85046e09881710012003430a8e3f1c9e3964225846d023518560988009001a3934727840d1c85184612885db81de0b4e61380a30e6a216a098c17105e6226c004800d1ca218043048e591c9204c40ad801382ae05040aa8013027d04c62b2938b0cb215941c5838708ca12140988e4082e305c42fd82d282e305c4169c009001a395a0b8c009001a05c4727419d88da0d4a0b8c2f3113600240068e510e7e05c499181a50bfa090c0ce92db019a03fc72981d70bb60f3c16942f3801e0bca2f1c4d30425176e762873b1d2d075e0eb87d9063205622eac38d044d17260f1866c8b870f3c22745b7871a4caa2d9c35f05b506160c2813e8b5f0f4c61a422587e208941b845918fa24acc1424037830200da04ac251012912ae25c8670832b0aec6b28755119a12ac27e8527032a016a050c7332582028221cc563087100de0aa83b50e5a00dc21588988ae70f442b943b7852621c41db457d99e2347c1cf81488acb19649ee82868ac30fd41e883c28ab7134c0ff426b84d60b2410a4553847e05040a181f500ad01de0fd80768a8b093c941453d870a0e241ce848900b5147e15581968047018c011451786da0dbc20f80ce853b023414e83e689df1f5c28284ef02851406282808a818b155406283fc89df0bbc07544d9870e1e0c05780c5077912f613c8069277202d2122c7650b89030e061808d0116234c12243e787ce0232122c2ef048904de0d3813687270e4c25e44c5879e188a25ec24f0a2d12461a183490489123e1e78304891b0fbc113446ba2f2088491f444f87e20afa21fc61b085b2034148441d879207fa1fed3bd01150f7e1e881fe879b4d0480e43bf987a11d43e788570a3d0ee6136815887330f4c178409d813a0a62173c2e7061e113a1b4c31d0da90d660fe858108590d5624f835926d50d461d8836e855f12f41578670869f44ec830825521d10d3626681fe8697002c0d383d30baa0e621a2d2c125e621c4104843b0c2a1a0a009c31500250cf62f385c8865f175c99542f38012003472242cd902a0a4a146c52b091909ee840908508da420a12fc52b015a124a113c5d706f508961e482be841b0ff402d41c38386043a0f5c3d123bd06ee060808905e605420dcc0ef266902961fa80a5078d067e0bc817d00ad065620f8177875a0db20a4c52706da107c06a4125875600da091c341054a0542090c4ab0919047e26682d8823b0ad48c3411b87e22472073c3f1079500ae0b281488027004c01540d78026049206ac0130e81033e0098224819b004c328409980260262065c0130375026e00988b4812f004c1aa405b80260d4202bc013069901262668176808f04fc1b685a30b1101160dc811a808711b461a4041a54e0a4201ec4cf03fd00ee27780e6805b0fc41e1402182b6008a00cc4cf0a7d005e2eb8408802b0fbc5ab401385c6004c0168015002e002c002802118e5005e00a802d195e001c0108c60802b00b41a58345069e0cf42d98999002a32d4661801710ee0654016836f088e03342b0834b19a219c42f18a571965005e01685b3002a03341cf80570091)))) (q (q (ReplayFast.packedGroup 6 0x17e489f424582c209121c9c39321ca431c86f860721ba1e2c404c5f921d51e2e225822115d21e2c42743938726441c17490ca87270e4c303885d02c2003c2fc880902c2003c87e844b1032205401590550716205c746485d8bf244bc21f844b10b910fe87b82c3225d0e4e868860721920e4c2fc90d68727093c1c9881908fa3a248288465172903e631580e501f2441c86590df05d3058430382e921e103e607280f886c3448487a81c9849e1e1a07cc0f9031b181487140f98bf20fe407c8607001e06341278221065a05843029120831b181487a40f98c0a449a072c5f9031a03e486c910f227e112c00780e51e7d03e62fc843f0bf2063407c81c906460d8242ec78b0f3107260e4853683e7056c34b41c9801e0724875844b01ca3cba0e4c00f10ba112c42f824f04420b0c0e487910d2607ca42fc44b001e181c0728f3090bb181c87e9139049e3cf41e8801b046202360ad808c90a3179c4284537a1ae112c29b48518d1a1a245df84188a6f3cb428dc3d10a3503e607c843fa21a432c86f829325820b0c30390f086c30a44953829325e6434c86b83cf08964b3c1b040f98c0e14dc14992c101f243748758221087e322a07cc2932582181c428844b01f20f441618f3090a30a1c94690fd0cc63f8a29bd0d708960a2c226846505760bcc29b418d831a18ae3029128831b17e44268855031a0fe4429885087f31814867418d8c0a438c8679125224e181c87a82210e823a4c15d83ab0c561bf434b81ed031a0fe242ac6052209214e2b3828a90a31814891484d8c0a438c303828721ea4a343318fda9097057c174c24f0db502ce0e980b28377074c18f878102aa045437640b388321e9c2ac408d87161a5a044c0c10376022404682e9034502b605685df016512f62ee848b0d6614bc25e47c388da1f0a424c00705c5211e0c083ab0d2d0916225800f044214dc12241d98d2e076403a45bb82b605540ab81bf048e16ea422c24310ee00c43ba484385e21a541e48ce70c3920fe0588053036a1604491483d8d9a106241dc15b00a520e6060846105df0dc4568808d05de4db241bc3b510ed20ce110833e905f0e7c07e449b89364caa413c3a1053d01963758064904b11b41c8849b18d109ae11c826b0aa50196032882399064caa378c2950de1077e23681de824b062c96a88a5024907ee32881fb19592066238825508f90a7e3288cad102e07ee0fd829f0321205e5ca86230912043a40ac9cb11224df2408c34102dd10fe2268637087d20262f09394900f06dc0d1475f81822e5422c829c83e31e0c0608b95062e07c2260c221098117169be875f0b89201622c8d648d830a5c14982870e06215c94b814d0c7e0df40ad86c089870e7c6fe433f800e130a157c2d5067e0a5a01cc039055e162a13ec4850b422e543c18317159609f2138c3e904e20fbc86a42718dfa0cf432b887884cf2014232846f20a2099c1388b951d1109c614392970722201c1bd4267a0a20a1c946860d048e099c13c8271218e0534941815b1d12030465683e70716111c404822921b5203e236850e90130cbc2ff90d8900f0fc47e843a580b608341d283848f8f0fd415a43b387661f1a402c28b0fa221ac7e8459387920e2c2c9480197be16d23ffc48508891ed67b087b51ecd00fe01f83f507e2491a3fece5307a23b32370cafd0ee11b4629686d08c2f1b84110821d0c2d1fe698a814c8fef0fc47f247f5899a134c87a47ef838602ba3d3c52d0f4d1fb618b8b008fd713341cf836d0aee0f2422383c5267a0c4221fc44b087d116e0da845a884b109406747dda5fe0db23edceb31dc2058475346b3891602d227bc2bd04110f963e5845909ee14849c640bf817e0f9435947cb88b211123e4c4591a710e6e1cd836e87af0f5c04747c7875e016a3dcc39f10ed17ae2f58cc68f6f0f641d7836c8f6b1ee43da8f5f0f6e0b6c2678f2e8f6f1ee43da8f5f05164acc223837107921eda3dcc7b90c123d7c14592fb1e5e133c01e8ced08751f0e16b8c83065d1ee67ac8f431eca088414b828b0c4e1d9c3e892b3088e1c043dc8e468f7b0dc41e4834c8f7334e47ae82851e011ed67b287b502b615941c58dfc8f6b050409f87b5036a3d8a3dac2170f6a3d6c148880d18ae111c1b883c9051e4dd434a8f690fc618147af87b786523cba3dac291101a4dd434a8f6915d218147af47b3897e07fa151cb1105460e1a3d8c46f0a311ebe1d088768f5b00340048e408f570af426f47a980620ff23d3c64f030d1e9600680091c7d028622380a08aff003c2bf47a3905e2d8c2bc466f8cde002c0028ea28cdf3d1c0038e4a8af305942bc45018a020ff21d3c15f0b890a8e1d3805a81a3034415184ab070d187e2b292c30a1d0aa6154861f0c0619ba1fcc671055e12bc059405f87f2320c02f47a188da21aa0dec1bd03451b5629686d480fb02a403e80348f3f3e242698f328f2f072c16280568f1f0e34197478d88ea2b9a041c44b01062b6a3c5d3b325f64b3c5c64789848e1bfa361c44b0d85077e0b381de8f0f007c202447d95b611f4613450782c2006a250c3f10a0d0ce61108a7c821f0304328803903f6064419c810e869315541fe41f184fa0d242734033807200cc0f884a08f0b11b414592fb119d1e0639584fb07111dfe1f884008a47116411241b9838206e4291477d8442) (q (ReplayFast.packedGroup 6 0x15942bac38b029112d61a68ced04510b7607c81df03b200ac2be82dd096a133414992f30a5610dc748452b8d86359221bc46d0d6a320c21b44b58f86447a16ec15f000e0b7414b83630ece04d410b824705264bcc266821505620b3431c824a85bb15f416e436186de1bf434b845d1bf50b7688f8287252e1e847f340f983be00ac16e8361096a03e429580bb050e4a342ba8405052e1e6c87b8c8b225d15d6123824f010643dc87e8e8d02c215943af86230716120c08740bb86c6093c14390f7017643ca295c3e501060d8c3e48e951d1a3a642708e7687cb4aec24283e5274112d60ef802b05ba0d843049121224e0a5c0b085650e064e4c1c5905b0292444c0a68391048e3a4c217c623172a14ac08743618056077c16e85fd0bf60d8216ec2dd0afa10bc25a80f9a24e03e487a44b5896a37f41da8e910a46397a26dc15b0d7d12d60af80071bfa11641c582970e2a1d9c0148727026910be2fd90f5109620dc74942dd8afa1824889828b25660a1c94b81e3850a3f6a0efc1d90056436c0ef843300e610bc86881e321920aa474482d1063e4332168c46d02e61fcc12542a9849e0b420f1c2dd21a217f486b84cd0cb2434418f8e8901c6059456b866d0552078a217d0db099a3f443bf81ff219a0f2471b42dd85ba43321c9cadf01f612d46fd42dd8efe3f42102c6ad2199077e0ec90db0056433c0ef90d10c124324127820521ae196428782870a16119440986b700e24aec6fe83e507162ae42ba42058bf6433a0efd0cf005611646fe83710aee0e2c1e490cd0d3e3f420ecc20503b2077c89885f9227e058430390ff04423cfc0058a7c83bf076410285f903be181c1c981610e82053c87c82970ece296c79841df805608140ec858b0bf2181c21781df0f6e0e4c0b084db029e43cc236849b05ba0e2c23e905489b743f488d8f3d02e6002c1534393a1ee44bc79c824f0442002c23141df8c0e0e4c0b084db0cb2053c87981df1d1910be0158607040a07642fc831f01c60e4c0b084db0cb2053c7468f311faa018c0a484ff085e25621c9ce9521ee0e4c897458b83b208142fc858a8e8344bc0e490fc8d834b04149458b8c0a181c89091270e8a43d20ecc205005607642fc913f0b161a6e88e828705164a5c95982851fc9162e0ca8e9b0c0e43fc122c2210b2907660158205048a15f42fc81d91aca111c303858b05264b0416187c321e5162e183911a83b317e42be860709b6162c0af814f03b118fe34b8df90df9162e07c8e8c83b343cc1439297251a1e840ec44dba1fa212c74c439384421d02102c02b21b208148688605219e0e4c86685f90c0e435c864824f101d0e4e8688287251a17e486b8607219214ec2a29051104e3a22168c1650db5081686c8605219e181c864824f0afa433423686c083e707cc9ca402b80560e4c88791112196437c10282d1220e0a4c979858b099a0a5c381879b09b643c40b0829325e618ac1c585650bfa443226dc1612726415c2a282db26ee3a3c223821726990b4688884cd221e0a4414b8293259a1c0c97982d11d1e136c2c5c63d22050b460af800706c61f1409a9395048e06fc10b90f10bfa085488682b105a20edc166910b0d364422102c393221e437c01590cb220a162c88190df220a443c88890cb0c1243c41278297050e0d8c36d879b0dde3a3c0ad863f0bf644341108d69040a415c33f92b903e118fe12e8fd68b17162c8838161052e1c0c9c99057090a0e1c2fd838b0aca44322c5c60921e2093c14b828706c61c0c3778e8f05760eac23284850c7e415c32b939302b6162a361c447045118f6236824a89f7156427d84188c5712dc1c345bf842e085415882cd0a6f18d431c8ad705da2b4a283c5e10a89136e15d84b788ca092a23ec0c1277e1942229c54d09b6114a1c9c32305d10dee1e7802c860b101474a42e988ae3cb2138c2b1034a068a0ecc15f272a3f5203ac1bf02b6106403a86b70cae18f2041c24f04aa4152021c5bf0ed900ae0218247010600ac88390cb0f0e437a015c083008600ac86c90ed226206360b080b9848e1b6a015c8150106010c01585f9031a43ac872844b0c0e43743c580b921c1063601585f9031a003c1238506831b003c303877c8057431c868878f0bf2435c40c9051089600ac744824708fa11943c18389062e4e3a068c3d10609020e04180d12196039617f8f3281a30c8c2fc8536810718ac42a818d0086020c1fc800f01a218148899123079e0a2c959802d1fb503461238605222617e4893860721ea08843a084b71d26056c0ec912507de0a2c3e8837b071600e2041c3f90c0a020c429912281070fe4303860521ea438c2fc912701a208843a08e9307561bf442691248087010c86c8323221d010e0728271218e437c870804321ca0e3430290e30d862022021d0c70c0a438c236860721ba0d4c874808321ce0f3c0218fd2810711b42fc90eb04421b0c041838b0cae1bf2138c39304e21e3c19182e9220d1e3e86590d10f1e4332138c39304e2181c19190f10daf093c0a386db025e166a138d0cb219a11b413890d3079e30d47e8427188da181c864824f0bf2435c36b813115b60e2c3f986ef04e1205619183f88efb44bc87b824f0ef90e4e1fc82458c0e181487a86050bf2449c07cc221049e051a072c0e501f20e4c86c90ed221e44c430390ff048a) (ReplayFast.packedGroup 6 0x12940d181b700ad02ce05988028053094423140118052137400881d9096a43ba008c02909ba00440ec90c721be43bc00785f721d6112c16141d98052004430090e2805307840f180110c620cbc26084dd005207640ee826683bf002c13741dd83b20584143829105264a3496692f303ba088c2518249049611941148113188e0ac40d281df0f8909268a08221026a002c7a04229a0c61d340a64223a20243cc266825d1fa907760ec829325e60a449668287251a0584256814d02960c0c11182e9049208a4125849908d221246378c6b1d32044c6238449056607743dd834d081e047a111c3031a96351c88090fd1d1a13343268be707220a2411181dd092e096a0ecd0d1225e44cc87b8221099a0a440a38293259a091c37a92f320ba10f42328b9505a23a52014c1e109ba130419780e50022076401442e9a2821c0474e41d985264b0418f88491d3a0ba40ec4029802203940f181e1065e130426e80292192436c1438293251a4bcc3368e8925060934174905080534344897913321ee0884148814705261c3c12386f525e6417433688c901fa3a5405b838b02be001c01444dd8bfe0042260c5f7002112a61f7811e880b13343d84267a19a099c86b4305a23e419c1b1913c83c3078c0088631065e0c1420290cf1aaa448488990f502c20a1c14887c50db64a5c3888813259a0c0c123824d0492416c0f08e93172a1194606842e83c3058400383910c9a00a42bc857b0952078430b44ada1e6446c14a8e90860b03940088305080a0c7c241c8491d2510163008010876707043e241e383c60394008832f0bfe120c2fb84b507650f1e28e83c6876710144178195076612b412687eb2282130474e44ad8fd64402253c2f506e1126e13784dc8907078c00880e50bfe10cc86d810d0fd610fe866825d1fa110760fc83c7088e1f84253836e880b0a2c9598287252e447c1428fe687671fac833436387de005a1a7c4cd09ad078e0728011060a0cbc30090f50bee449c143829305164a5c96092b30506416c41781e322250cbe3018010860b180486741c383861362174c5dd07d2047a168c15f0c350b0e2b1831084772c4c27841d99cee3a641418e8c81cb0764072832303b30ba4865402b8896010495a40118056004411d90e303b20414156c2db088e0a7620e837083b30044876823b21c607648708287252e1e847e941d9802200ac0ec831f1d15076600885f921d6076487290c70c0e437414ac2950e0108ee00890ed03b24394863802b0c0a43bc14b879b04763a2c2fd90eb0cb2182486e82211ad2192c31390530d2a111c873836f06e20f241ed81ff076612fc2418444847708ec2fd90ea8477439414b87670e02182486e41d9802243b401581d91d1606546b290e1088e08ec18390e28477004401581d9100a3a2a0ecc0111092431a07cc6b503fe02ee23284bf0f95004601581d90022450c86c80bb21fe03e4898828705264a3497984a320ca08ec89484cd05b6092c223846510923a6c060883904b30a745ca423ba1b244c40b090ff052e1d9c143928d0bf644fc0898c4702960ac40d281df837e068a07cd14321fe03e489484cd03be3a6c6b2844705b5077e8949143099a182c003898707922c4c15640f98bf644fc1108595100a3a6a05dc1d90022450c86c802b0bfa44fc05d9131050e0a4c94692f30c1244a426680f91d3619b488e8405048e0a34832846f049503e614b876710364c943268363042e091c07c40bb8c1244a405d84cd02be001c14b829306c61d9c4388247026a085c07cc2150562096434140bb9d363594223823a8023076401581df01f210cc0398011065e126c14b879b069e02ec143928d052e1e6c21f81612726133414992f30dde12b4182853705860b4488d4537a1fa41542b28507871610ba256c4ad0586092c3b08e98895b3a34413905481770a5c3cd843f02c20d3c14992f3050e4a3405d854521fa15941c5862a89370a5c3cd834f0a56126c74c82c31d19126e14b879b069e133414992f3050e4a340af9395086e15f4879434fa2020b0c8a0432f865e126c1a784ad099a21dc1c5850702c20a5c14882930e06202c979814d0af618dc125450790ee0e2c74a91151072125c82e44ada202447c899817382e60a1a24dc31f069e3a540e48e8c869f0d3c200c4610f790d3e00391010a0e44ca197c7b9069e1c6c236832f0a563a42197c87707160d8c197824f21e50d3e88f834f106e3a721a7d10102be04f416ec38b10ed00460ec80f9086601cc0ef82dd0bfa162c008849b052e133414387030dde0c1429b82970e064e4c14386ef0522202c21986db0f8a091c0df828d20ba418c82c93a70cb2100423686a90ba618ec1f4834f0d6e173a146c623172a10bc256828c8a6f0a4c97981610c7a4452182c0e31d223a641828e9508da058429b88f489373a748a0911f226611b40b0849b05f60e2c833842f83f610ba008c01102be001c07185bf0b9118e615882148b93450488f88252265162e0ef82dd0056076407c843300e6162c2fe8639052e1334149876725e61724336c3a10c5517260718e991d2a390c32c8161001604d456b82170b9118e674e914122662c2c1d08465053e0bec833458b83be0b7401581d901f217f400880e3000e057c21980730b1616fe14b84cd06c61d9c12385bf0269162e8a0913302be))) (q (ReplayFast.packedGroup 6 0x4c407280110352073488e914322521fdc08f41cd839a080441c860a839b14dc07081bd039a03ce079828a835301c405980870262039400881a9063e0524100828b01e60a7425640f381e63a7474983251d2d0a767f384011fb50a26230829c837744cc74a8fdd225a448400382d0835300440728131016601c40a48109821a3f4418690d4818704241bc8e8880e302cc043813101ca004403880c3035206ec34d41e18b220a2a0ddc2010376074c40184a504fe0c3c18c81d70346172c2d192ba837717ec143828f05264a5c3f192c103c20a241428fe106620efc7dd41a9a1b243347e8905104a211d40dd8c35079237fa09bc1d3067503860e9816b08e622ec08a86d51249030e05980e50bf600440438201018501c605980870262039400885fb07ca01c4070863104420c9c28e40e18bf618c43e4829105264b34960858a80e3436c86c90d121ae0a1c40986ef20a2094437f850b02b6024403840b3810e04c40728011006e06a409b8537016644748a191291d36133400384bc816700dc15780b30122056c070833705220a1c14792cd252e1f8c52d82851df90cde7ef91370efe448a070d11f1d22444c88b8f35000e0382157c0370ac606f40e683f10c4d07367f38fe10d523f6a0dece91223206ac7ec800705bd04de0728011006e073409b88491d3505ee0e9817b1006129413f8337061e06f2144d0591ad2446a09bc131010e07340d480e5002200dc14480b3012217ec0ad813705220a1c14792cd252e1f8c1428fe31dfa3f7c0d38c46826f447c748911b222e3cd400382210d2a0f4c09b4289802204c404381cd0352039401b85fb0512148c7f38fe31cbe3f841988221000e0aba144d11f1d22446488d8fd9000e0a220e6c1a901ca43342918fd0835315f40724109821a435416f8fd0810f0394043810921e60a1c14792970fc60a147ea4109810e042409880e5002218240e681a9084b44748a19065225210147f241a9839a0a1c14792970fc615d414281a882ff05fc0d4d0590352444a0e6c26d02b2055c0e680ad0ed203040cc41bba1b2433482890d121ae11d42874087821204c40728011010e43248808fd5037605243fa830d21f506ee14587c901e63a32043c0e5063e004407281310c12052431e864b010e19320a4c1bb1005021e2fe85950b7e0a1c0a4838b084a1594043816708e239da2cac595224d19368a1913b22520c947f243039fce3eec1818fda8c9704c486c8e8920a2433c08683790a2518f61dc826d039602b40ab85798ed20662084c0e5026215f4084910121fe43cc7ea877f0a4643d2084c0e5002200dc09886090a6e18f4084857922863a6c8329129069f001c1a74579850e4a5c32583f10af221aa325c8491cbd05fe143929702fe44f48929061080a3f820bfc3ef0af2346a084c17f04da04240ac463da23a447c0d58e9122263f64003851320b209b44018159223206fc0524579987a11b482d4537a1b643648668fd10efe433a1fcc47505c104c62ff8130802f15e411083f90a6e0fc431e87511d26005c73b463d844214dc890801720b918ee1c884a08a6f44543a88e9087f33f7414a8e5e82630fe409880110c0a14dc171800b1e7d14de29b85f90c760884143929703c6002c79b8efd0f423cd231dd13f224e446c7f1846d05c2002c79e458d80161d722bacfdb0f863f622b1c28b01e6158a29bc6050c0e43cc87f90f5050e4a5c3d08fd487f317fc00880e502620fe429b43779006075c1bb453b83a60c7c19d45378bf215f42ba86050a6e18ec21282210a761d4474d83a10b1a07b229dc2210a76078c0058f168c7744c482e912f04a2088418f8463000e3a5229bd129224e14dc82d46318f9215e22bac60705c6002c798442585fe3cf21fcc01101ca17e4098860707f20a2c07984250ac73a641108e430016078a256cfe30442078c0058007084a38fa1fcc0110c0e03942fc857d026243fc21290fd050e204c2ba8562826317fc072801121b204c431890cd07f20a2c3e884ac8c63434486c86310bf2435c31d90510a760fe231dc2010bf2109474482e306f30014796413181ca43643188605219e00447e885f921ae15f4866846d07e204c448e8247088e200c1bc90d48c63181c864462b88de1c6a313c46110ee0dc41c583c917a5186e30190f48c2f180c86440c388b20dc406185cf87921ecc3e540c590ee118441c8371084e03141dd436588da16d20d4c1a906c917266f9828a8b7f44cc74a905d099a001c28945958c1215f40a48e9322420e2c0b38564884b0e841c28b0b0afa030401a80c309121092193c32721b1162e6b482211cee193482e4579851603cc74c45639d1a43dc32c81670af514de12885e48a3b1f2474d44f19fc244f41f884dd899a0f1a260c3e901bd12f63fb83c6896f0b1c3bc44ad8f423f4224cc801078d125e110832688d3091c0ad844980160cb2193c00701e60c9a197c11f05160fa497d84b707110c961fa811e81e3060446e83ab119a03c42c44303899a0d92174c3d10581092e08f8bdf04950b4626682de821307340e887970212015a015c00d00550b0e13c84bc856708840f1428987ea0884157426782b61e2212dc00b067109263a788028453088401442238442003c0f1c29105264b34960832483c345046b4906683bb2b7414341d98bce35b40e988512696) (q (ReplayFast.packedGroup 6 0x164613686208b1b180429d40e18a8e0e1c04880e100621fba06fc8030f02037a2c5c2470a470af44ad8b5689030e7c3128e3681ab0e7c2f48cf1090203520bdc1d3100618043c0841902f514561e88f748847134c1e342f585ea1112209c84701e1087e6788d1f0902101c21185fb072506e62b5842f028a148c10f91890c0e45741718ff1037241c47a5857f000a45b44138ea6837306e4008421f885e361433b85b10c0e45742ff918d0bf2058c8c5421b8a6e3a9a0b1c24f028e2d44287850b0db6087c10d83010a2a058c209457583e23a9a291c42f0a4645b42bf842f0a4645b48bc8ff107e24f2c2b1c3d11e9514de0028f4a8a4710bc8bc851d83c23fc2283c6a5002113c63b888290f4513a62389393173e21b226ac4cf0559132e15c8ced02d9132623685d8897b133c00844ad849a0a5224ec5ff23c912360f58f72890711b4237909a88cf112c0b6443f88ca0e2c21f446388de0b8221fccad26622e52217c12f002110962eb87a0881f133c200c3ef05b10fb61f786a285130fd41e1412f8c0a04ba0dcc3f50371096623287828323064427341c3868612440a841a9890a1e0a097c2e3001606a478481a905c6001c005812f1c7d053e003800b1c7d04be0e181a905c6002c007828906aa133c0978c9f1e16328c0b08259029e17fc789412f899e002c6b284470bfe10ec0978f1286ab002c0078f048513070c0d482e30016003c0a28f05099e0cdc1448f07104e3bec78584e11e210cde39683371ac9070e0d482e30016070a12cc1ff05b20a1c16d840f07da4a5c274835506fa119c9b541c38c0e3c0a0d4c2e3000e002c0e18e4f04b2070c171800b04ca100421283f1028a3e640b081a91f4210fc791842f0716113e2eb84ec887f13842fb8f9e8353093c0d493951e461dbc41c92c119163e7a212c72d0792113a202c0ef099510060058145080210141d087af053e3e647cf84e11e4510160058f8a880306547c542658016003c7bf425985c6002c0e186071edd07260ca83b510ee48fa0e1c1c3099e09720e3c50704c9070e1718607039209640e185f9038e10043b184050bfe1092215c0070016394472084e11cad1096003800b1cb11016003800b1ca21d1472b44019c6e0cdc2bb41c78ec61dca0e1c4cf000e002c0078f6b03863e1c36384010016003c0e38f8088030fac72541c3800e002c007812f080210f423284711c962c442a38f1f0182070a200c0070016003c097843d08ca0aec72542598c0e0b8c20085ff04b1071e0b081c684b3133c00584050bf23e54003812f087a10ec2328471088e096476a87451db509660058f2101820962202c00b1ed9071e16c81c70f891006003800b07ee17fc7b68e4d099e002c6b2844708763e54097c7fb0f361fcc9469395025e4dda1fbc00b001e3df20e4c60705c6001c005800f07ee1d5c7c181c9080217e472a800b074203f47938f751f4a13847d8440180163e420e4c75707ee002c7ba8fb303923e921fbc00b001e1d5c7c1857d1f210fae1d58bda87af133c18443bf87d227021bcc6f11e110d3e0a2815f0fb50cde2238736864f0f4c15c43058e5222dc562430380061fa43a942eb800a1272157c00500c60e440b280f6853b195c32a4295828e04bc36d42758b560e2c99b426587ee07045be84d5048e1dea0e6cfed001a3bfa0ded175001a3d520ddc0ed0f063a9a0d4c25508ea1fe20bcc447086a0f5a09bc7d125f6208c35e413184aa1322084c247051903ce215865081cb003c0058f80818717e492a40b3800e057c2f0876a814b002c1e3408783820292038c3910919005e2eb8416802300440988071010e02cc0798109018602ac0e980690bee039400b8155100605e413281d3100604dc32787d8826f091c0e981b70c9e068c06f82b105d60fa45ea85ad0f320f241f540e59faa440482a90f321ea1fd43d840c3802203940388087021203cc05981310c0604dc061828b0fa24acc0bf81a903760a140d5881f223106ee7ec8fe11fb61ab47dd417f84f20fcc034410981e602cc098810d087d03ce043807102620394008860301e6074c048880304ea0c7c376834303ea0b3c0d140f3826202cc07280710c06021c09b8109063e030e0dd80f31cbe0a540614109826202cc0844137a1f63f5488087f50619021e038813101ca004401b808702fe02cc2be81370bee06f40e6829d055e0fc408f8e9d092e4502157cfe71f760d3c72f429d9d26449c00382058442114423141cd90923a420ded0db219e414486684051fa104de09880b3002203942be8087006e04dc0de81a9090612a42c684f0826f436c867813720a106a6182912a82ff021c0728011006e01c409880b30c2e15f40bf80ab1d1a44048798fd5000e1fd4184417f8afa180c880905521ea43cc35690fa826f081486a40b38c0201c2043c0e5002200dc0388087016617dc01b8562818717dc7f140b3802201c427186010262030a043c131002201c427186030586180407280371d1a185c30d84f92202001c26e4071826203940088087016601c40d481cd084a08040bf81d3026e05540be880304fe0c3c18c81d70346172c2d189870c1507360d4813100e2021c05980e5002205240e682af053a03cc7f242af87422c2c1c281ed0a4e1574203429d81e60c0a0e6d0db21b2433c828865f21a906a603880b3010e) (ReplayFast.packedGroup 6 0x9f40cd40bb80860f941aa804303360f9413e819b0086121405d889b070e17d425984bb0dce1ffc3f680ae8177066c17181f1052a13bc261858d049e137c05d82d48987192c23cc24f07471b6c4b0814683e30b8c0d4c21f1d6200147ad419b808611e40cd8043090a0aec1d1419b890a06a45ca819b03e111e602183e505e60b8a0bac175001e00247504175a2b2001c75d4051994a18f2021c2e3008601440ba84790f923f0a23cc00d1df505d6021805105c639740028efa80a301443e4805102ea4aec285845902861c4c280405182ea010c171847900a2130c171859d1e06003480444c39ffe0034780447980860d5617187a51cca0014782417582ea1f241718043039b0d540e6417580860b8c0a7c14f1cc2001477f404385c605d402184791e3a00343e4908688f339f40028f1c8087010c23c817505c6014426187c90bc2426c0068f288bc3093c2f0909d20ae137e15e84d3171e2e6c26f879900b24acc5ab45e1801a3cac97182bd1e2d130e3e4867b20fd11e60ba804305c6178423c84c32576142c1e48679049e14c42ad90c488f30b8c23c85e18f5a3c7c0028e7e898739ec0028f1a82eb130c0ba804305c601442f287c90c6217847bd800d23cd18c68f2800d1ef1178609286311ed647742f086518bf6478a2f0c2551036143c14b87e308ca1c0c1c485e107d227048ef4631801a0a5c38185e11ee6178c79845e59eb200343e4919c898705d417184c31d9200147bd44c38bca05d417184c30c62194476380051ef11946325858d04aa194495d83c90ab63a32328c00525061dc495d92b30792169479844c385c605d432584c30b19192e004800d1c9117960ba804305c6087c2c684790bc918c676080051ee1179675780051eb1163675d80051ed5142e22c92bb0fae4b1c389808a89df13bc768800d1cb513be00280091f1105d60ba859d0085035606a82d59d1e0034721429585aa3b3c0068e5882eb05d43e4817500860a54171847908573ae40028f68852b010c0ba847905c60a5475b80051ecd0a5617182510c4a3a2c0028f2e82eb010c0ba8295085601448dd442b85c600340288f68852b0b8c10f8ed1000a3e2210fc009052905d602182e3043e05d402891b9001a3d9a0bac2e304a21894028842b21bd01460ba805127a24e740ab442b801a3cba10fc2e3043e10ac767811b1d6d10ae17182d5800a00247c3421f84a2189410f82e31d1e0a56006811b1c8d087e17180d5801202ee0028f3280870b8c02180bb20d6003c00390870f9239f205dc0d5017641ec83c8011057a4b8a05dc0070176087c108c24f0529035606a906920f641e416a857d20e617ec83b82930522215c405858d042241d216ad06d001a3c6210fc7c91d090356007800700163c7c3e48e408177002c0078f1e80870b8c06a80bb043e0b548b1916922ce0fd40e0804319fd0b5610f817b0c96087e256853b0eb2465a05dc0d505c602ec21584ef228a458c8b49167043e0fd42fd915f05aa45940df833289df0b8c05d864b085705ec318915882f7003c32840bb81aa0b8c0bd84ef0856465c8cd821f0bf646448cc830d01760d1a215c2e308563d5400287c91d5513be171817b09de0b8c003800b0bc913be171800b000e10ac285417b82f613bc327d1770c9b00347ab463da56e451a277c1bd0857094431e417b801e002c7c382510c990356171817b0bf60354277842b0c96459c8af916504aa143c36d846502ca2c2c750442b8bf603542d8842b0a76364c8cd919902c6464229dc24d0c7910ae2fd80d50f9210aa277c2e302f617ec06a84ef0c9614ec8a2464b8f921dca277c2e309de05ea2f2c7c91cb5142e3e48e5889df17ec06a858d0bca13bc8ab9155229a09444ae850b16a21f8c33f83c507924aea2f2c007001617943e48eb68bcb09442f28f6482f70b8c0bd864b0c9e4564328c00b1ed5193e126864f0c7a45da327c24d0c9b002c7c480110f3e03bc3d5464b82f60b8c007800d1e8a0934006800f1eae18f6008862581de188615e862482f70b8c310863702f6467231bc00f0c6300347a2462185c61884318817b82f6200c048824702b617ec31b81bd00163e1a31bc63722de187c8b946378016039430f8f848c630b8c313d14700163d6a310c2e30bf61882312c4d309bd1886006800f0c3605ec048815b1ea63d340de82510c3d186e006800f1e8507de0a081f7028518560da866700a616a40fe884080df0e843aa861500dd0ef63f784bb00a600c41de461787a23c721c9c5e7072517ae127873c8bc320ec9c945d782b61efa2dfc23d028116ee6fb8fc080eb095467f80752725035606a83928b5b134c186441b8a1e42fc20d90c2839f015c0e787788b3348c4287922e8a9b0f242ad44ef8bf6454a23cc7c908f24d2422c92bb268613bc045433382b20554123815b0c3d095e12b828a865709441994211851e2dc432c86b9042216ec232832b26f914be2a6840687474e842428b1101c2101c29783e507450926124809084cf0244133880289cb139437f45958d2a0f4c2cc442d8c6e10b227ec577072613f421483e28a070f442d244d988521be21d1cb1109b10d3e095834e860b0034182436190ee0d82155c3a30bd5048e1558122817f140c05f44b9908a1cfa179c2f30cdd0a9615284b88843108437b442f825610ba0b4c00902d1))))) (q (q (q (ReplayFast.packedGroup 6 0xa6405084388273198c99c8288824b0c7c092407b8742010c585807b0709049600e81250272069c1718297001a167478b86fb00663cfa0d3c01d002104e6092801d0022010c8828f33034e444413180530e7a091c126824f20ae443c09c80fc84c744241e9834c834f17fc23c910e80f7149c0f6855d00f5049613181a7024a010c00e90e30bfe43bc1048f2e82f30f441a64125834e098c00e90ed1e5e00341e8812502f24392092c125002105e602190e3069a43bc008804321c6137c2fc80b121d6085c29a817884c7069c00e90de846f0fd40fc4209899a0f4426192c30091073e2668498834f00742d0801082f3213c57441398062232203dc4b10aaa01ea097c139034504160bc843c81c30374568409f83a209ca03ec30b2019007618f801c80cf003404f401d881a007402191db052e10c47b740338f361b9200ec40d0066010c03380e1039e0ea403e8549074a155c00e85ff0162085c0d380b1042e17fc082812505161674208820901fa122c1de41058086473c08282bd09ee1e643a492b30c8e2d5c2e09082803b0074021828b082217fc097824d0df608260218f22825f2d4415e8fa280fb010c09785ff0162085c03e81a786aa40da03ec043034e0a2c149872125661044960807d0412070434e41a7a3920414186412f8086069c09741cf8066019c07081cf0162085c0218293028e4b0412380a904120ac41f980fe839f010c145801d08220e8c1278fa0803b010c8e3859f0039069e021828b2566069c8e4807d037300342cd41a787ea158415a8f9a825f40bc00e80f1801a3c22033c0e10066010c8d88043203a11e491380430bfe019c91482d9053e0fa42ee909481c31684019407d80863e72019c12f006610340dc4033825e00cc03e873b00860c8c8a58ff1231e0a7c83880e10df64632070c0430afe09c2054c60f0dbe420a03ec033025e1cec021807d1fe2003c02182e91e1101f60218323021a463c15e807d058615fc11b407d8086463c8c680f1023a41c48c4826302d6073c1a180a901be200c0d3807d01c1076e40181d30122091c0ad826f026502a602182bb0756233439287230302237405481da825f00cc097840d008648a48b6901d23b646c41339227053e1bec84a429f849a1892133c21104e1078e2288bd4825f00cc0218067081a04ba0d3c0df08420382097c043245240748ed82bd025e0b0c84a80ef0c4a4ca412383f51006488a097c0432452489c08e922305b20fa406f411d87ea21ca078c2510c49039616580e4806717fc01940e583a612da019c03307d600cc46683e901ca0aec24483ab05fa010c078916d025e17e431f811c825f010c20382670b1903c601983ab01ca0bf4021812f01e2104c2fc85e52342472c110863f238e159c3b28b93034e3d7a078c033119a0fa407282bb09121194021840704ce03c48e381e323921f1c80042678bf20aaa019c40d006508a614581ff0b6609ba111c00d0ce508160c8812309cd00ce11480330373010c8ae800f05d23dba019c0e50452010c0198ff1230a06e48a58263040a46240b581cf008606e48a5857f03a60b1c00e81a3036e461a102c04307ea158c15f403381ca08a42fc842f0446003c021803324de08148e64033885e010c13391c523960884060829f071617140ad84e7006612440444267801e0814131816b039e214c021926703a60b1c40342238446010c1334223801e088c02182e91f3d099e8e4900107ea19847af42298086487c2f2916d244e40748ed85f9244a0884114922310060244123815b08923dfa114c28b02260ccc39092b3037e1a72072c04301ca1c9415d8465119a0fa41d581ed0aba149c20384af0dfa078c2fc822903c60474097800f2106473436c832b2341078e5e885e481cb11042fc80e503c608a639d84cf0c6e08a484786170fe108a626784670a26483a0f1c0e50bf2010c0f191fd22ba47dc8ff800f085e000c8d0882b10b6099a0f1c04303c641c4858800f085e0884124908283c7010c0f1918b231a3fc48c2825101de0b4c2328387071615fc2b1823083c7010c007842f03c64734159926e83c70944114863d239503962fc804301ca476c8ac908723ca477480491e3085e11c4077919d08a20b4a072c4e501ca41b431890991006024411084691e3d0396267864b01ca45d48b78fed08e21842072c42f044203941cb91b91f0e002c15940e5a36603940f1464ba03e025491944e5808645b4913921f212a17949128d6904a21e4c40986ef09c918f613781d3012217860ad8132888317e402184410bc20fec191915c8bc3110439d828b008615fc1374441808617842178441081a476a220c40d008646c4913901d243e4254912833304a20a1c0df84408c6341fc217906c8bcb46c4217916c8bc345c48b687571fd916367f891890f8e461a2b4d3670cb9136e1c584da8a5f0ad48a744c3801a130a285c1650f89136e14b870304aa4e4c26d81dc86d315641b4833c8a031a84368838889bf437c00e90e689870f446a9875289670f442ad44859e5e08cc74543e5800a0b8a138c2bd04e109f613e838884e315a45c741338eca1e64099827117a90d5615e86c104110d1e2b493868087182402142d58c96163213ecb110a5e17d20f8d17100123aa20cdc0a30e6a0a5a021c605008502ee7c283471f01010e30080430176) (q (ReplayFast.packedGroup 6 0x485a099d2431dbe001c13780110d4a04cc92b4155842e05a208ac4bb077501de03b82990046007473180072032010c0e7900c80ef01dc0aa801d00860a6475f80071ede15f417483fa80ef04540aa801d00860a6475f91f700463dbc031826723b6059c8fd8149153a0244039801105861fd403b894901de422a0b3c04323ee059c2d8834b04be47e414b830b0ece0f243328be682ab0a6408a801d0ee6073a08ac299004604542be91e71ef60074764800705d104560118299240e00747648f7b02ce001c021920104ce479c880811500760b74908413383a6200c04882470bc103de225830681d3083429e40af872a45aa01dc06301ed00a61e883cf1e9d008e014803b004602bc8ad91d9001e17e48f8844b02da43ca011c0290076008c057c60523d1008e014803b00460c1a04ed0f30eae47ba011d15b2016027475e80070045027601b91eb21e61d5c8f7803d100617fc84482470bb647ca011d0f32016133c35282a70b6a47bc3888465153a074c2ff91f30a2642240578155016e056c0118f6c807700a404e803b0265010602089ca80770074021817f01d2476c1d48ebf02ea47ec04881d902b647e401d8f6e82eb010c8ed83f50cc23dba074c17f0332074c04881d900220f842528d6d003a05d400187fb10da11941c385470b020a8c9a585cb02da015c3458687088e03a42844199802200740ba85ed000611943f4838907d2133c31483c10a2a47820bfc01d008605fc8ed83a923ee3afc1338f6e82ff17fc008801d02ea077c54e81d3067606641c3817f0be9077e00e827d033311942f6409d8052027208ac167000e133c0b6826f0ea216d4309882904a50276021857d013a45747f5801d02d604548b1416b8eae0042099c04304e6403204ec01d04e617e402191fd0afa02742ff91fe813b010c8fb8ebf02ce187c1998247039602740ab40e188e20caa014c02901c1046608d82e281c3038408c860522f104660708fef02320bf48be90cd007a133c2ff906f012a460208ccfef1d4a3d2486680050d4a0c9c8be917b03b20452070c04304e60ea2061c56d204500a614c82ff005218147c580a189aa004204ec12303310186110860d001603040e184e702b605f409a832d07ce1d94123844725f64b5c5ca402980520a6420940358a9611943f740298532181400585ff006a00a490980a1243500a60149023009f1cec008402987a2002c137829b0fc61584008800b046208ac24f829b0e321cec0778def248248f41288029068e074c099809d043a0adc0968119009d00d601a901b24260044005875703b6485a01ac011006a408c26782230bf240a201ac00b006a074c0aa81df100500f60e98a9d066a05ac07287790112068c120934e806b0f44005803d006a018476c8497018501862108560806b00d491e84cf0446030a01ac0c107a2002c1fa85610ae61f7c1c58717254e00d41b38061088e0384026403d807a427a210c1030fd1077e123815b03be04ca20eced9061a399a209c3231ef910461f682e28813003c0058f88880f10047da40d981b245f21fdc12523b50fce267822287db002c0038e4c87d7002c0038e4e860f17e48f841dd88da0c1c0a3861303b90f1e3858698877b11b42378f288757049490043a9824a45721d2c4a91de50c1606585aa85fb1d5c866425f8bde07f43e041f19e320b0c7aa419d9d560b0c73c417f897602ba06ec17f0c12037207ac61b228d03b612f801081bb05fc30280d985c606748b1919702fe435407a82bd1fee0fc45ab93290fca03b40778747258241d406c84f717aa037410b82470c464b1c0f8402580c600920cec17f0c0a0b8c0ce863702fe067417183ef0c9a00341ab86011e5a21cc0de425f89a610020cec17f0c0a05fc0ce860107de45dc8ac917510e6432a0cec2c702ff06740bf860707de071e08682d882ff071c8ae8ff102fe15fc7a583d109e5071e0bf83fb002105fe0bf819da3123fdc1f890d5099e4c2c8ca85ff07e2047c8cb417f82fe067417e860722b906760ce915d038e41c48c7860300221e348c641c7a31e0dcc1058ff1038e452c12f86032319097e0868086838f0fbc8c78603231a1ae4008810d00e62b9c60d8465045a2bda0ddc3ed002106760ce8603095245a20bfc30502fe17fc7f8810d061905fe0bf83ef08121f3c9798511002105fe182817f22da41b47f680110c52133c35584650fc24a340dd91470e3a4b9c0769318837701a412f81bf01da2bd20bfc3050bfe05fc83884a920f505fe1f7817f231e00440868f4b057a2b9c1aa932908ca06ea0bfc011021a0e940bf83370952455c0e38ffa874b0fbc20e8ead06aa3d5a1cbc1f9088e08921c2c4cd06ab00141e3429d853a1862182c30522da45d41f78b5b21950c1628e82fd881e00420cec19d0952466a177c6bb0515097e23286dd22da11b48ba412184da180c0608591172a097c09042d388b2030417742c788b20dc42c9836e850b1c7c98187cd0fc20a1215dc3450fc90aae0b2882484974bec125411583a6024423981f5022a1a340d1429f857a194a028c05105c50a660928273881a0042092c2e304c6010c1008125043509c677283b31cd1098e42482970402049402182630005099e1e8830484c7002c727401d863e007409290f1024a007422b8f30834f069c092801d0b424372050c25108e2) (ReplayFast.packedGroup 6 0x6dc3ec81870f4e153c3bb892482af133421b407b85c601ec0ab83f682f7399c76c83251dbd055e0058f8b0046181c0a4c1ab055901ee03d82e304e6099203dc2e304e615f40118603007a01ec1f541478046180c2be814901cf181c01140e58996004206cc26d1005013e3018022807b008c1dc826d039602b40ab831f0af1008e06c803d009e3fac01180e522be0fc406e81d311ba005c75040e587e21752027c02301b200f47f581e122b100f60bd80d901ce3fc4027817b01b2039c7f8802301b2039c7f6814701ba2a744018247002200f47fd862b035a09647de403d8046036406e81d3094a200c01b80e50bfe00f40eb827e828f051c073814e828f036407381471fe205ee01180d901ce03744018011048e18145978ffa828f0364073802301ba004417284cf1f7a0d942718ff882370f447aa40e78302039c30081470046036406e81d30236200c27d817a828f004408d81db0046036413781030f321fa40cc81471eae03448c8419980c245da0c0c11b03b6008c06c80dd1006091c008864f07e2148a073c02301b2037408d80e7231e0fc40ef40e7809e036408d81db004603748bb916d01ce1dfc237917509c641b208dc60501b2076c08d916d0afe046c01180d903b606648b680dd02061f4c3f4837b230e179c1f884a1082e0e2c3798ea68237008c06c819901ba067417181810235067601180d903b606640ce801107e2133c985917501ba074c27188dd082a301a0cec0030fd204ce09980108333076c01180d9002206640ce873b2309067601180d903b600440cc82e30afe008c1c6801107e2133c27687cd0f9e1f8c97983c106be2a9a0ccd16d07e2133c98585ff22e905f61f8839681cb008c06c80dd0bf203920bdc02301b209bc00187990fd2051c7ab8199232505d68cd817520f1051e01180d901ba200c00882470b8d036606c814705c6002c78140d9828e0b8c0e680d9028e0b8c00585fb1e2218140ce8f1481b3051c171800b1e12036425a8f1481b3051c171800b01b200dc78480231dfa133c2008f0f0bf217fc0e980e503b1051e171814703b605ea0a3c02305c605f40ed800b001e18140a3840883bf200c2c58010828f0fc42fd8f850442044c16c85c90c02051c33e842d1f0d05f60be82e30016008c0ef83f11f46078c16c41df83be05f4171802307e2002c0f8880309c6004412384cf0a4625d479541f187e2002c4018011048e133c291930b1f71077e0be82e30046002c0ef8f9d01da3e8a0f1c4d30021077e00583f10022133c08f840682fb008c17181db0016003c132817d07e212f4985417d8bfe3e1a072c5ff0122074c072803d02fa068c1c0934f036e4d2c0a885a300620db20edc1e10045076601e8376833b0a5c110879b09ee00420ccc3f1138106060c0809082ff0f2423284bf05e905e62f384430b52248c48982f7102105d623783ca82d30fbc1aa41679f36018c77140d981b21dcc171413387e21a8a08ec3ef057d045e11084f681b30b8c00580071c7e008c17180d90022001c00581170c0a395472d83f10b16200a08bc00700160fac72a84cf07e2200c98582471cb2148c2ff8e5a81b3004417982c7081e0faa05ec00700160fac20a8e4080ef000c3f4806080d30fc400187e902da133c22383c106d61282030c3f116ad008e030807722b6008c8c190cd057a01a406c8803048e2f5429184d30f2a0fa4992811680d3018403b80bd00d23d24006916b22b6008c8c190cd057a047441c82d3052645fc8bc81ab068904768c182bd1fde41bc07784d307ea4ca2034c06100ee456c0119183219a0af405e8fef0a8241bc06080692302047406c8803153a091c3c185230e56130208bc4550d0902f603b80610046460c86684d322b60af47528fef1e920d5400283f504de03643cc81e280ef0184021807722ba008c8b484cd003a3a8424c80051e8901de00e811700ee045c030812504961e6400882bd0d322f541238159037e02f4099814f039d04ce3a58011057a049426681030c8e00140f8829f1ea102f67308ea907ea010c7538e611d523a2426882bd0e8602f40ce4117808601840118ffb231e3d5c7568133232e0014048815b002200ec9618116826700140218507231d01de0928803048e0f1c008406180ee018401181331eda002c8fa90f309a6000c3f485a50ea60f2495d91d8826701dc030802323d204cc8ec91f51eda003c2668302826712d48fa4061826601dc01180612056004415e81130bf640a2099c077004601848158133002101a60348279015904ce81184b50e76406a030c07700460184099801102ce16b40b4800b07ee3e4416988031e42091c31241698022059c2d682bd0a82044c0b485fb24a905a60e98249042e17ec04490a682cf3e5c00582b30bf6496a099c07708210186011807700c23e2c00581db247a06ac186406182ce01dc0998061001600441928f91153a200c1238625035a0964790406183b601dc0998167099a01841928f91248e00dc0c0872311ba485c0e881cb0446130c27392550716031c060866904fd018603b856b064a3e440308179242d018603b8011057a150485280c500c249520b3c02300ee3e5c005816703b6495a0b3c16b248504ce011807702660fb40d581db07da059c16f923c82cf0fb426682d100063e443fd87e906221d4c1e2844708ee))) (q (ReplayFast.packedGroup 6 0x1cc207cc293076620840ad8141027e085c0d2884281c303e40704101847e1334301803701ae04040d780570d9e172c2e885e907d2100c0fc81e919cd04060a1813f0346085c15882cf12ca1b3c22385cb0b020dba07cc0e90afa078407ac4b51da60b8c0028f8a81df47a4266853f1ed903a6396811125be081a073ce87000a3caa070c57d01bf07840a49242817f118443b873f130e090c2c180bf0c5d037602183aa81b30d5c2b440a9840202a2057c0430afd02ae02181ec812b0fac10d403b800a00ea046c61b0c4d01460958298809f090c3ba403d8046452a01bc1890b7d00a6014803d006e18147f8403d80523fec01e804f1fd6014401480371fe2010c7f78fed050e0a2c94693b3011a3fcc1c680671dfd02360118029006e3fc40218fef01ba3fa43008ff91dfe4e54046806680a300a401b8ff100863fbc95d845907920dbc1c580f8809f00a401b804e807b00a47fa80291fa2134c01e4037805201447f7829325e600dc7fc846d10da3f4201bc5ff006d014601480aa806f00a401b8ffb099a00a47f6828b25661d4c77f403d8a7e3bfa01bc029096a3fea014c029007a00dc8bc80510c0e0ea2028c037005201448b6857f05c501460148037007a45e40288ea7074204345b282d880a30b8c0148537006f00dc01180950bfa00f48a4801d00a200dc01180af007a45243039145003a3a7c0088f43000a0c9c352816d229e454422385ff019a11ec1cd9155041a14f40709068815f008c01b80af22ae00f48a484cd01b203d42da8bdf09b903668a489870f5e0f2474f83c50fd2000c0028f42806f00f413980950bf2460c2fe915b0bee00dc8c0409585c600f413980950e7245aa04ac03d04e602bc171860722b6433426785ff23023d24002853f1d4a45ec3db8091012a41ba05ecd250a7a03a41ff839d0a2d02be01e80bd01b2133406f80af22fd037e05e832f01b3193c17140cd87b6117c1b840bd805202f2049c093072502f608682ac814713f471b4093873e20bc2f385890dfa05e433581b1031d020614587d106fa0d7416b403d8052008c01e81e10102452c8b683f10bfe4634303915d049e004420290711e9615fc1e882e1003611fc232815b0ae9024601180c108fa070c1da820481030a2c959813280f71a8c0084059819e0d4402d403d80520fc40e340298c0a180401480432306008c8a491810c12456c1278b2f219900de12790cd057a148c3108059173500a60f08043005245ac02180bc805318143008609006e00a48ac917522ee093c0404029807a00a2035c47509b601aa014c28b256600a4016403d87e200f408d82be807b18241f885d50bf600dc06e8043007a02442f380930792110c2d381b700f5024e016869f0fc20e2c94681f281230fc42ea8649057d00f61f880dd007a457a040cb2f219500de011914701ba0fc401b85d5229a17ec01ec5c905b205fc15f40378a5e451a011c037004602443018080806f00dc01180a3007a013e3048ff0807b024c02780a3006e008c048917922da00f430380df219e15fc8c783e9084502f639c82e28127008c304803701ba013c05180930045028e01186030046181c01b80a31ff210cc01e8fed1fa202f47de84711ff6233c3fd84311dfd02f606c8022814710cc01e80370046028c05e90d901b241e4303919b09a206f426b40bda302181c8cd81bd039d028e21980e7007a00dc01180a301b241ec066906d04123c62051c0370022039c086803d08e203bc21e87f30e5e11440514081807a00dc0408ff101ce3fec05e8fef006e008c06c862b1f79020601e8037004602f404091790127463430380d920e2043423a8518810300dc05e8081230200f401183f10c0e03640ba4081817a00f401b80230c0e020406c80cc810300f40118607017a00dc049808109260044086807301de2a7455540cda0de1dfc83d40bd828e00f601b80dd007a3fbc7f88037015710347e8403d806e0374055803d006e008c066918922da433c2bf80bc819b00dc0b5840d21a902f61fa84230c0e463a055d179219a1d5c8be403d8046181c01b80dd021a00f4186917c807b00f4011860700e600dc08680110bfa15f42808389070e040427f8af7015603bc5598aaf017a18cc55540ab881a41c201ec03700220374232803d0afa45e43ad917c807b119401b80230c0e043406e803d0bb245e201ec0230bfa0bb430386a108ca01cc01b810d002202ac0ac85df007a02f406680ef20ea05ac83840cd956629dc31a8aae817b46540b5918c8157181c2fe824704da02ac077819a815741cc20d90788123182401140378046182401b407b8d62152c2ab840306d100de191802300f600dc05e901d012202ac13280cd01b24252066c3f9244d024603d8037017a40741b980230416180c9138607019a024484a40cd87e2488c91392290d724414017807315ce306c23280cd15ed02f601b80bd0243073417140bd809e00dc07380bd00f6002c01783f126163e1a05ec07b006e039c017801100060d943f48061246d00de03d82e3001600dc78481e100f500de05e800b004607843018023006e0dcc0118121077a0d4c78740bd87d6053c01186030046066406c80bc8333039c0038425074a3be205ec0bd0021061e1f882268303134c12e409188ea172201bc0371006024430181d30c0e09a40cf82c50346) (q (ReplayFast.packedGroup 6 0x49e481f80b31ddd01a600d802901e601a403dc4b501c901a6079857d007201462668849083900e692b902b01663b7a00dc0390052006c028846110ee17dc1c58069044a40b40b08287102615ec3ea903480d3261c1e4834d10ee0e2c2fb85fd06e616c40348161018a056427684a10f9e002c3998f411f7204c47954069a40e387493e846d027a093c09b932b02ba1e6442c87cf26ee2e3c32092f30602131c10c405180d2014400d8029051e1f8c17f80799e6e018478440698052014417f8fa280a3006c01c802900f201440348145023e18ac04883f10b36002c77d4069823e166c1f8814e80a30514034809100a201ec7bd90910016118c80c407b82c201ec17184e100163eda03dcf2b04b6430a034c07b0022025472d8e75001601a204ac007072205fc2508f1480f7481c0518eee80f3006c01c802900f206743018373028a01ec3c38247051a047c31586c507e203ba03dc4cd023e0fc4264903c80f300a400d8011099e0b8c16c800b07e23c52028c2ff1f51006e01c802900f617f42fb8051003647a436b92408037261c1e4834d0bfa47d4925925d02c2093c7cb800b0035014603d85fd007200a400e807900a217f44c383c910ee0e2c1a6801d1d9240640af803b1ef501ee04a8039005201ec18f92392486058414b82870ece204c889855b07923e2c0708ae5247606940cf4079869e051407180dd04c63afc8068d251ede01cc3fa807900c6255204ac07b01270254171407b807200a40a2807b0126007404884b523ea492c92d84e121550246048854f075e043c0fd8622823749248f582832141024e03d80390052180c18f84b5028a024a084c18d0519024e925925d24b605843538787021242aa03dc07b007200a404980cd109212d47648edf1dee3bbc05e84e11d0d028e122927a80f700e4014860300f6024c06684b51dbe3bdc7778ef9017a05843538e86812700e4014807b096a3bc4777829702c21d9c52d8e5a80f72124014403980f600e44c383c910ee0e2c2308d650aee17f42fb8029014604d404940a39da649048f4815f000e093c29c902300c63e2a03dc039130e0f24014807b026a11846b280e480f700e44c383c908c235942bb85fd0bee00a41a6925d23ea212c76f406b8ab214b420c4039807200a403d811b014601ac096872d079204d62ad8010825b49c4900862d216901ae30181e11f8e01ac81a411b81e6028e03d80390052024c05180110a9a129a051c1e1205e0de4734409383c240da03dc0390052028c03d83b50e5a35940ca81c90792111c921909f012647a4235828302761e4432b880d0dfa187434a923a8127180c0cc924124760954149869505e21b6c410812d0c3901ee0518039005201ec30580fb213e3b4c8f4846b067d01ee01c8029012648fc03d8ed28127180c04940a3807200a42be80f3247e3b4c03d824523d101ee003815f24860a5c63c828b0ece06fc9598135042e00440d5811b16ae1c3491d4039805200e430580a302ae00e40728175019a05dc2f380590d9a20f419e81bf07d21a3c3f0807a82eb133442481e1052639b47318e712582208443881751915039642481e11ce9028e01480390c1603ec07280a302af0cdc00840a38072055c0518ebd1d0214ec7334157a3ea496c85588331dbd03ee2bb845d08be08341c184870c8a120407d40e5805215f407983ed01c9028e00380e480eb03cc2be91f524b6091476f403980ea00e4301805f052621240f092f3014614ac7e740a39d0a055c74340938726028a03ac0390c060a4c9798075032a06c203ac1450c0600e44248293052e1c0c42b81b701263a0403a8edc836f212405184b51dbd06c66b2852b088e42ac9cb925c807300e4079819d909207840ce40f3876a1cb4079847c807315f4145803903320ed41f6826e804f0fb48158f971dbe018c0af802680730a449668603096a15f49298f970de2296c76f815b076a00e20d6d23d0d3e40c20cfc27506d9067626a8e5e8337078481841998c060d820c7c4b5208d01be060806e83133f3c1b1904a82ff0e44175856f07d213c20bcc21709ed05de1ec817682d7001426540df81be05aa05fc4b9017e013a0b5c16b206e3c240708fda82d712d40b54175848e0a2c97d8695076e10f4340820308ca1adc14e416b89aa3f9a0acd04f1f9e13a47f3405f850e017c14940ef8f0a3eea073d0ab0b3a47d2070c3d30ab5017e979929700bd037e01480e701c203e406f80ef03c212d423c924081df078407740f9847205040ad81230aa60b2405cc0b90429038607380e10052051407a801d028a03d4027860a81eb08e40a08123063e07da027d3230e7e013c0fa851e81cf038401480e701be17dc07a81e1096a48fa07ac58f047e03e40f080f51596052425a923c8293068402b80d70d9e172c26c87dc828f070428540e7805217dc30180e7096a051c8fe8f9f07a6167415f85c12161051e30180f9028e08fc2ce828b051e4acc40e8149073227042ca81a507d2174c56685dd215e035c2e641499e4617741f48b571e6d051e7b787f50a7d039e30180e72402206c2ce87e3216a17741df8fa281cf180c18f8147051e167415682e30fc6133c18f80e70bba0fa44e08f40828f3b241f28f7a826708fc0748037047209ac0b7815126da4d141b6411b8db60edc123863881c30384014410d800a) (ReplayFast.packedGroup 6 0x6fc190401b8036033402980ff01d615440ad81bf06360c540a586e10169006e11f80370096015c1658b0f07c620d428286910d920c742f881a30b0e1f9c0474015a576050c3eb92c6800f001c22c804306de00e495d8427002a0eec00d8348802b001c22c801506de4aec21380390bf620fc01383e30a0a022c05b846507160f243048043051e0a1c14b87e3252e1c441be8045004a00fc2d291f4808b3c1c8138fd901c240aa01fc0250b4a040c76f80051f2d00967488f35000a009201cc007002a11641b792bb084e180401c80cd0f52014a01cc459008600e4013cdfd2576109c013403983d20f8c2aa850515a21252013d2bb161e1f2a00dc043022a37f200ac0070c1200a401380070bf6116402181450036033495d83d906de0054048845307750056003845925760f240218027007217ec00a828703fe4a3425f804d088a078423291f3211247ac17d91f0802b010c02282ff0029006e0038027007217ec0a2801b012200fa00dc043050e4a3400d804d03c247cc8448df723d5013680b85bb201d006e021801b008b0a1c94681e10dae40f42518fcc807f1164021837106de109c1dd855507c500e6300800680370a4414992cd2582046c0b0801b007247b200dc2932582046c0b08291259a006c01cca5b0029009e00384591aca010c0148371079237f41c58287252e1c4401c846506fa04d4013403988b2173c1b84007828a001c01c865b017d00e6003812b01be051401c8045007e497c817828703c24a3491d80f5003a47e4771859d0a8a4a0c8569269048e03f424586b301a608b432a4045847e014c06680b1036a116c1ec81230d6208e44918615008a229406b8057032e03fc2af82e7062619d402d860b0a52195201fc00701f2001c09580df031e013401f80070256037c01c84b524ea3bc40a3927e809b00fc003812b01be063c00e80070256037c0f0924d064a494a01fc0070256037c0c78007007200fc09580df096a49d47788faf226e0594002803b190605b201fc039000e08fc09580df03422b2c0a4805701ae00fc11c82c9028208549b983190b9500fe00e803f096a494a01fc4b5241601949404039800e03a401f804d00a602c40da845b02b615f449183c90ba6179c01c80510a86408a028c5bd024e3c240b48e6880733e74772926d000a00e2026c03f000e03a4099812b01be40bc771804d24ca0fd40e0816700ba0a142be923a809b49ac7cd860b2246001407d84d3061248ea01fc007047e00dc099804b00ae03a401f804d00a6033405881b508b605dc0ad82170afa248c1e480590ba60d641b78447010a182c0348051035610ec3f9928d00de1dac0a6900b049a3f12037d11923de064c92b405180a2062431586431f7501a60838ad880a305f40288543227a3bd4002816c80a3150c7da404d807e001c07481330256037c02683c906e238dc223805124a6409c11b924c80a301440348ef1021a482a028cf0d02fa3eba026c03f000e03a4099812b01be0144037804d1de2411c93f9137000a1a92026c0e9009a069403a823300e101d63f59026809b03a40a18217027e056c0388005009a132c7ef404d800a00ec031826f0542000c1c587710f321c5c3fd836f0ed601342239209025244d2038c7eb1dad01be02880691de249fc002823a80d305f404d83851cd901467d58f731f5e3cec19484cd057a0aea01fc007047e00dc099804b00ae03a409580df01ae182c07d86cf0832172c2e8803f0bd20fa420181e90a4e0db41b8838b038a111c32a827700a2494c08091ec80a327bc27580051d05012e0d78184807f03ec7b981011f5d006e851924509c2493a00acf6d1f1a3e4c2708f20800f00a4003801b0142261c1e488770716005401f881b050e1f8c94b82890e0a408a01fc987079217f4131807c802b261c1e48877071617f48fd82630359001e014801b000e012c028806910361f8c0378015018600fc1e1816107921cb491c406f80220dfc2ad40698052006c00382ff1f390146936903707ea0ecc15f816107921cb4931404b800e024a01cd031247a01dc8924007896a001a00ac0150021001e003801b005200e440d87e304e6012c81581ab103d012e40d87e3037500e682590c104e6495c1f8804b00163ed2003c029028a001c01c805101e60242028c8491cd23afc13180688073006c0038029028a00e407980c10c0601bc146826103220d0c1078150807300e4028816104e20a5c3b3828b25660a1c409829310e205842858be1037e06940d180110562134c2ad8b57059a1a0c1e485b90b2e067c9324051807201447708e690afa01a60f08ed280a3057c028902d07664982028c15f0afa00fc076819a807f48f41d99022807349b481b80b31dd1001e00d8029028a00fc2b580390122001a01cc03f005215ac0a280390c0601bc0844039807e00a400d8007800e0a2c959884904e605ec0b881bb1cdd001e0b080071dea0ecc73a4007800e00e4038863b209500e61398038807f006c0148145007e01440488095099a01a47758e6b0da6206a034c15f000e01a481d8339201d01a60af83b324ee09149024051805203cc03d80f30afa006c014805100e900fe00d802900d2021c1b9803f0c060044267930b014a3e9a043c069003600a4043806f007e047c9254087812a133430188491dd639ac0438eec812b)))) (q (q (ReplayFast.packedGroup 6 0x9400f828b003a001c16a826e804f0b54171401f80a20094003823f004e196c02981230072007c805900f1faa4054781838d001a143200fc02500a2007c7b680f70a35007e01280510cb6012c029815b0766048c11f803301ae17fc07f8047003d012e22b8f708073056c025818b00ae0b5416580ff037e036a013c007004e00e48f6920320223dcc0f583f1279900e602c80392015016602084571ed9009e11f80370096015c01384f9056a123415f4051800e009480491d907e243c4267930b093901061f882e3057e0d6c22740398072403a019d205241a3dd41c6800d008100ae171800d0012393a012c02505c617fc100801d000e11e414a4025800e00cc012921308ae3e2a012c033004a001c015805100b2017c006805d0cb61cfc2eb90a280bf1cec79a405d801a0174029815b0f7e429c1f9905880bb1cec88b405987ba115c79a4051a126093439e8f7d00b24852015c05d00be17e40158065036a115c7c9844b0e7a029c12380511c99019622b8f8e80570f7479a83dd0056446a02fc4571f1901760038f7d000e017490a873d049e17fc90d405d800e016629f84cf2205011e165804c8067011c019800700b601640688f23049a1cf47cd85c31e11016e84a8f7f049a1cf491083d3079a0afa023c033008e016402d81b50cf2034412785ff1f41016e019805900b603447cd405b8b8603c424740598066009422b8f98808f00cc0128007243e011c0b28ecb009e4072023c007050e4a349ca85ff244d00ce2fc80250402001c0a280330bfe124c1408059008e0934237873d07c2016c5bf82e3071a0d7c27540478402011c39e824f0dc6034485d404780b6011c01c90bc80b308040a2828109060174126873d07c201645bf859907a602ec7c3405da136425c84c824f0a1d016e02d82ef05c5016e85b90b9089611341ea8375056900ce0128007028a17fc02d81b500a61cf45668143048e093c10b8051032e00cc0f78799131603fa02dc5ff004a016c02e804701a23eb401cc38d00720be202ec05b08f249cc1ee913080b7001c02c805b02e6001c810405b884a0fc40038227009e3b3a02cd22d2456093c0ee4051818202b4036404f850e4a3414587d10b9210fc276404d847e06845658056808f1bac2db403987aa10d41094025800e00dc11f8025036a014c025811102b6015c2ff82cb01fe06fc0a587710bd600ce14a826e804b17e411f8037000e17fc012804b00ae009c019847924b23e54928802b248100ce80d92152436485c7be83d3027100962ff80070036062c022802508f20a3c2ce87e3098a00b47e6402588f2426c8108f872462489c23785ae803711e414a87308033179c20c806b0ab21b24201841f0609001e0038605000e10bc0148007004a0064303801d003617fc01985f9008e47f48fb8ebf23fe059436d856504aa0e2c01c908a808f001c2ff8607003a0a1c26a928d1d1a011c06680bd21ee43fc0419282808f0a3c3f182871026001c2ff85f90c0e3cc487b90fd21fe43e42858165138206fc9d383e91681006e003860700660a1c00d928d201a47ec8fb87071d7d006e003860709aa0a1c9468fd521f643dc3838e8c8033001c01981450c0e00648f480470bfe006c00386071eda3af400284cb21e5011e04e900a804b08fc00380330c0e006401b80e9009615f402b91e920163af47b682cb000a43cc352832723de00948f6403388f200ca01cc82d017900ce01980070c0e007401c804705c613547d080051dcd011e74d83e51e7d00fe5ca83170f0500ce00c80070bf200e4303823f008e2b2c0d08057059600fc14b859d006642a2023c047052d009e16586c903aa172c01385e90806152c2908570808f00cc0018edd000a3e52022c153027d007e00f8ebf055e3dba00fc01f0f4211b43e792f310da3a3415590fc803f3de41578ec680372b2c25c8607047e068406b805705961b2401f8281003d0066003842f0052181c00c801b09722b2c11f81a100ae0b2c01f81e1201a017c7e0402581ae03fa00dc019000e181c0f080248033001c21780290c0e051411f801909722b2c0d08057059617fc01f82810036035c364801f86422a6c085401b800e10bc0148607003608fc00c84b91596068402b85ff028a0b2c01f828103ca0dcc10581e1003e01148189035015240b481983ef15c5011603284cf0802412201fc0c10dd2022427387e70345006600d8007085e00a433b8145009e00e400c85b1007e078481a902d206633e40b1403f800e10bc014806503c2007c789816b1ce500660a28007085e00a400d803f0032078481a902d055239a200cc06503c2007c7898019208900fe05880530c2a08f40cb868903de03fa01cc5ff000d00968068f031cc605ac7ea401f9fca01947ed401b800e10bc01480e9006e08fc2fc803f075a006c1b8845f019e00e421780290096015c36585ff09560eb41658571012e149401385f10b0e056c00f80248037001c2ff80370bf212ac1d883ad071608fc099804b00ae0b2c1b98885003500fe003842f005208fc01b85f90096015c16585ff06e60dbc1b6844708ba117c1e48671007e02c41ec804706c203fc04280cf02b6082c374831b063a009424987710a664acc97d84bf07824e7c1f88331154e40c201fc3e30852161201cc1b50886199a013c0d70ba100960a6814b048e) (q (ReplayFast.packedGroup 6 0x26400f81d1061e04ba004c023000b0a3c0048015001646c400b80050fc600b401940098016002401c90de801700cc0f080048013133c01f8005800a0044004840d004100260028021002a00f40058009079200cc00a8f5f0eaa3acc2be836d238a0e2c205803a8013001401080250c0e002400a855b21c5002e00a80210016005c0108005001602bc16040058042003400a800b0256001400e82571d650036010800d003b00c400e400d802a003401084b5001217e42be85ff0f6a0f9426a8e8a804300548de8f5d08ae008426a90e0802b010400a80430c0a4aec00483c90ab64382020c015008646bc22b8f5c802b005402280330082097426990de8083010401940458c0a0022010c00b235d003675983e51ebd00260068009008600548e14009a39e0034010800921dd003600682e28043005418f91c2801310ac2654005801600a40028047006606940da801d01b2121410f80d905710016014802100124c8c002844b02da00e2010c047004100e622b8f2e8043007422b8e468017002c86f80450072023401091b4808b010c02291b08017007402191b10352011486f40038016000a022c0030d3100fe12e8032807317f430491b1000a023430390df2376134434a823f0c0e163c357807307c24d9c5fd4025808604948d0401787a23d7a002c033000a472c02191bf07e2005c8db85d506460ad422791d122a6474c1c781b502223ad200bc0052396010c8df801583c200ca002c005000600548df869921d50056019800507ae43aa002c005004a46da002c015000a3ad40d391bf002e475401985ff02fa475a00bc015002e46fc00e8eb5000b00147b24017884a00ca00ad0eb007246fc00a9153002e46dc007860923960f5c01940398086472c2678017236e0f7c7b240179eca18248e5801522a6002c26540158472181c8eb8f65002e008400a860323a600fc01b803104d6472c1e9827b0091005e01f90eb1eca181c8eb91b70a061f7c95384f5002e47448e981e7006246fa019c0331ffe115c78040339fa600cc26a9000806b0004090402b807200ac00085a1200900ae01580352066008c0149005085e12d482640399e220f9473840359e2200d48218605209a03847f1403585c63c440058005005239c400081b513224012015d01f0056000480285a1023100ae015901e80673f4c01986091ff900ce3029007006617ec8024033857a134c14783b702264c9480180290ab61a0c1e48693106100367b4800d2375009e000802680570b8c0078028804f10bc0144025801a3d92010c2390161006e00080288033057c1c78155074d005e0da81a1003204440a182351246005c01c82c903aa03fa00cc22f1591005e02b80cb0305000600086090036005c0008043000e00848ec823f0032001c0008043243a0a5c2ce879b21260304881817902a1008600c8007003600848f390090f3a43c2010c0170036000400382970516167438192b300423f0c022860102b64e5481040218032001c027909d00c2415a00dc01b0002010c00c802123ea3db425990f28043006400d828b256606e47bd8f0300c23cc200dc0190002010c01080170036009c05882170b3a0092013c0170042006c00c8001008616740738f2120b203848514025852e039c03f90588043005c00085fb05164acc14b87030b3a006c0008019028a0084029815b0db64e5430090c50a6201847e6402185164acc9d982970f36167400d8019004206940a18111042e009427b84311e55009682f8f1703ce4172010c4c5005a3bec7e58fcf07323f2200dc23f009a051406080450dd205440ad818b054a1b6c123806c802f00dc000801b0086001c00b900920164d4414593b300ce3c0a00bc145003200042fd801b0086001c01081f7004a005c8ec8ebb030e477200bc0070032000400d801680430064000801b0086001c01091d923ce060487840218036006400085fb0086001c00b81b500a6050c0ad89230bce13e415f83b30a29005e021801721e647d42f191ec802f0fc415f8017056a1ff200dc021000e006a010c601000300840268001047200ca000c0070002008401391db203a0074909804f00b5009e01080010032001c01591e720120074013402b8002008400c8007003a00bc145802b05b64bec0608447087a00d41fe402b8032001c2ce90931f8605c484e4021807e0082013c17123b1008611f8019000e000401391db203a48a47658f7f220a018c00282bd054e126c388821702a2050405b8020804f001c0138007000200640178019000e0a5c14582e3074600ac16d874b25f6035410b8203020900ae14b82e30f3613bc27b80d4800300040158239009a00ce0a082c902b602e2000c001003200ac00e828b25660b8c0068fa300f23e2a015c02b000300cc0008047807e00c611c80470c0608fc0a0826b02a2032401880aa807f08e411f803704d6007a000c033000e0074000401f803e054201bc23d02460502019c033003200dc0d58228806f013414582e3001a1aec040803708ca00fa023c341018e054201cc5f31082155c0d98830806f3bec0208f208067001c000c2e300020352012c1b500a6248c0fe930e803f1c240b740198c0a181c00f8025000e476c00c801d04ae3afa00ccf6f07a2003411f91e9023a47ec80683f127960ad48fb91f9006e035c00c401f8c0e) (ReplayFast.packedGroup 3 0x5c005842f23ce018400640159d763b242598e488027182400280010022000c0058017002610bc84884d304ba3f02001c0050002004400d8005000e002c14992c1052e045c001801480370c8c0054017800a001c0058323002e010c00d8005001610bc14992c10002487408b8010802f010c002800b085e17ec000921924b6005c7c9401b8c120014005842f0002010c8fa800923b23db400bc4b30021004e00982e2802b0014005842f1f11004e005800f000a010c00484ad001a0fdc2e484750c1218048f2400d8c124022005c01b00090026003800580160024002809f00a9002e0048005002600dc11f80550b42))) (q (ReplayFast.packedGroup 2 0x340018005002e002c217800100220c8c18484d32469003e00180050016003c10886012465004e00280070006194400b800d07e2000c2fd86611eed003600185fb0055000e0098609000a000400880030016005c217828b05224acc9668007001a006400a804f203212cc781400d8c12001400080110006) (q (ReplayFast.packedGroup 1 0x1e0038009000a00d40018005004e006c017825c800f0014003800b08ae001400083231e91002e002800122d60fdc17140038c1217ec0098009001e) (ReplayFast.packedGroup 0 0xe000c002800104e5000e0018009000a0004014826505c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40638 : (runProg 6 (evenMask 217) (s40638,get4 s40638 0) p40638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h53 h57 h69 h74 h85 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s40638 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7100 u71 71),(R u1 Z6 1)⟩,⟨Z1254,Z5104,Z7717,Z1254⟩,⟨(R Z2024 u101 101),Z5812,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u121 (R u113 Z2933 113) 121),Z6630,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨(R u74 Z497 74),Z3879,Z7323,(R u74 Z497 74)⟩,⟨Z1410,Z5259,Z7848,Z1410⟩,⟨Z2226,Z5994,Z2226,Z2226⟩,⟨(R (R Z3126 u53 53) u57 57),Z6770,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z747,Z4677,(R Z7443 u77 77),Z747⟩,⟨(R u32 Z1576 32),Z5499,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R Z6150 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,(R (R Z6888 u70 70) u71 71),Z3327,Z3327⟩⟩,⟨⟨Z1025,Z4863,Z7537,Z1025⟩,⟨Z1796,Z5677,Z1796,Z1796⟩,⟨Z2673,Z6364,Z2673,Z2673⟩,⟨Z3528,(R Z6995 u70 70),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3793,(R Z7135 u71 71),Z161⟩,⟨Z1316,Z5141,Z7749,Z1316⟩,⟨(R u112 Z2061 112),Z5836,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2978 121),Z6672,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4033,Z7364,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5288,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R (R Z6030 u70 70) u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3175,Z6795,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4740,(R Z7468 u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5540,Z1624,Z1624⟩,⟨(R u112 Z2429 112),Z6254,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,(R Z6923 u70 70),Z3388,Z3388⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4909,Z7581,(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨Z2775,Z6414,Z2775,Z2775⟩,⟨Z3572,(R Z7020 u70 70),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z260,Z3828,(R Z7163 u71 71),Z260⟩,⟨(R u74 Z1352 74),Z5178,Z7780,(R u74 Z1352 74)⟩,⟨(R u121 Z2112 121),Z5867,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6715 u70 70),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4293,Z7394,(R u74 Z593 74)⟩,⟨(R Z1488 u21 21),Z5362,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u37 Z2300 37),(R Z6074 u70 70),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3234,Z6833,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4774,(R Z7487 u77 77),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5574,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),(R Z6295 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,(R (R Z6945 u70 70) u77 77),Z3439,Z3439⟩⟩,⟨⟨Z1167,Z4971,Z7603,Z1167⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5731,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2821,Z6506,Z2821,Z2821⟩,⟨Z3633,(R Z7057 u71 71),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z353,Z3860,(R Z7303 u77 77),Z353⟩,⟨Z1389,Z5227,Z7819,Z1389⟩,⟨(R u74 Z2182 74),(R Z5954 u70 70),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3067,(R Z6734 u71 71),Z3067,Z3067⟩⟩,⟨⟨Z680,Z4533,(R Z7414 u77 77),Z680⟩,⟨(R u32 Z1533 32),Z5417,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R Z6113 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6863,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z993,Z4822,Z7517,Z993⟩,⟨(R (R Z1733 u33 33) u50 50),Z5603,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6332 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3491,(R Z6965 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1210 32),Z5065,Z7693,(R u32 Z1210 32)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5785,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2864,Z6552,Z2864,Z2864⟩,⟨Z3663,(R (R Z7078 u71 71) u77 77),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7118 u71 71),(R u1 Z39 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5122,Z7723,(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2028 u71 71),Z5816,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u121 (R u113 Z2939 113) 121),Z6642,(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3883,Z7344,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5263,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u121 Z3138 121),(R Z6779 u77 77),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4697,(R Z7448 u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1580 32),Z5516,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2399,(R Z6160 u71 71),Z2399,Z2399⟩,⟨Z3335,(R (R Z6894 u70 70) u71 71),Z3335,Z3335⟩⟩,⟨⟨Z1030,Z4878,Z7548,Z1030⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5682,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6380,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3538,(R Z7000 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3799,(R Z7142 u71 71),(R Z165 u3 3)⟩,⟨(R Z1330 u10 10),Z5145,Z7753,(R Z1330 u10 10)⟩,⟨(R u112 Z2070 112),Z5852,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,Z6684,Z2985,Z2985⟩⟩,⟨⟨Z548,Z4129,Z7368,Z548⟩,⟨(R u96 Z1452 96),Z5293,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R Z6040 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,Z6802,Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4751,(R Z7472 u77 77),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1631 32),Z5554,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),Z6268,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,(R Z6930 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R Z1116 u21 21),Z4921,Z7585,(R Z1116 u21 21)⟩,⟨Z1853,Z5705,Z1853,Z1853⟩,⟨(R (R Z2782 u114 114) u117 117),Z6428,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3589,(R Z7026 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z265,Z3832,(R Z7168 u71 71),Z265⟩,⟨Z1362,Z5186,Z7784,Z1362⟩,⟨Z2142,Z5871,Z2142,Z2142⟩,⟨Z3031,(R Z6720 u70 70),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z606 74),Z4353,(R Z7400 u77 77),(R u74 Z606 74)⟩,⟨(R u85 Z1503 85),Z5386,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u37 Z2310 37),(R Z6084 u70 70),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3252,Z6838,Z3252,Z3252⟩⟩,⟨⟨(R Z958 u51 51),Z4779,Z7492,(R Z958 u51 51)⟩,⟨(R u96 Z1652 96),Z5579,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R Z6306 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3447,(R Z6950 u70 70),Z3447,Z3447⟩⟩,⟨⟨Z1173,Z5022,Z7614,Z1173⟩,⟨Z1924,Z5742,Z1924,Z1924⟩,⟨(R (R Z2834 u115 115) u117 117),Z6516,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3642,(R Z7063 u71 71),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z359,Z3864,Z7307,Z359⟩,⟨Z1397,Z5233,Z7825,Z1397⟩,⟨Z2200,Z5968,Z2200,Z2200⟩,⟨Z3080,(R Z6741 u71 71),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z716 74),Z4581,(R Z7419 u77 77),(R u74 Z716 74)⟩,⟨(R u96 Z1548 96),Z5430,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R Z6118 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6868,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1010,Z4833,Z7521,Z1010⟩,⟨Z1749,Z5644,Z1749,Z1749⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6340 u77 77),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3498,(R Z6970 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1219 32),Z5069,Z7698,(R u32 Z1219 32)⟩,⟨Z1977,Z5791,Z1977,Z1977⟩,⟨Z2872,Z6566,Z2872,Z2872⟩,⟨Z3670,(R Z7082 u71 71),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3763,(R Z7123 u71 71),Z141⟩,⟨(R u121 Z1287 121),Z5133,Z7731,(R u121 Z1287 121)⟩,⟨(R u48 Z2039 48),Z5826,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z6650,Z2959,Z2959⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3977,Z7352,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1424 32),Z5267,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨(R Z3155 u117 117),(R Z6784 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z775 u71 71),Z4717,(R Z7452 u77 77),(R Z775 u71 71)⟩,⟨(R u96 Z1601 96),Z5524,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R Z6168 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,(R (R Z6898 u70 70) u71 71),Z3352,Z3352⟩⟩,⟨⟨Z1037,Z4895,Z7556,Z1037⟩,⟨Z1828,Z5689,Z1828,Z1828⟩,⟨Z2748,Z6396,Z2748,Z2748⟩,⟨Z3553,(R Z7005 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z187,Z3816,(R Z7154 u71 71),Z187⟩,⟨(R u74 Z1336 74),Z5158,Z7761,(R u74 Z1336 74)⟩,⟨(R u112 Z2076 112),Z5859,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z6696,Z2999,Z2999⟩⟩,⟨⟨(R Z561 u73 73),Z4197,Z7380,(R Z561 u73 73)⟩,⟨Z1466,Z5305,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R Z6048 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z6808,Z3207,Z3207⟩⟩,⟨⟨(R Z905 u50 50),Z4759,(R Z7477 u77 77),(R Z905 u50 50)⟩,⟨(R u32 Z1638 32),Z5560,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2437 112),Z6280,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,(R (R Z6935 u70 70) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u85 Z1125 85),Z4929,Z7590,(R u85 Z1125 85)⟩,⟨Z1858,Z5718,Z1858,Z1858⟩,⟨Z2787,Z6440,Z2787,Z2787⟩,⟨Z3614,(R Z7031 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3850,(R Z7293 u77 77),(R Z272 u5 5)⟩,⟨Z1376,Z5197,Z7789,Z1376⟩,⟨(R Z2162 u10 10),(R Z5895 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z3041 121),(R Z6725 u70 70),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z628,Z4401,(R Z7405 u77 77),Z628⟩,⟨Z1519,Z5391,Z1519,Z1519⟩,⟨Z2314,(R Z6094 u70 70),Z2314,Z2314⟩,⟨Z3258,Z6847,Z3258,Z3258⟩⟩,⟨⟨Z967,Z4783,Z7497,Z967⟩,⟨(R u96 Z1656 96),Z5583,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R Z6314 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3454,(R Z6955 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u85 Z1185 85),Z5057,Z7620,(R u85 Z1185 85)⟩,⟨(R u37 Z1931 37),Z5746,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6526,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3649,(R (R Z7068 u71 71) u77 77),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z377,Z3870,Z7313,Z377⟩,⟨Z1402,Z5242,Z7831,Z1402⟩,⟨Z2205,(R Z5972 u77 77),Z2205,Z2205⟩,⟨Z3101,(R Z6745 u71 71),Z3101,Z3101⟩⟩,⟨⟨Z736,Z4609,(R Z7434 u77 77),Z736⟩,⟨(R u96 Z1558 96),Z5459,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z6128 u71 71),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3319,Z6877,Z3319,Z3319⟩⟩,⟨⟨Z1016,Z4844,Z7527,Z1016⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5652,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2647,(R Z6348 u77 77),Z2647,Z2647⟩,⟨Z3505,(R Z6986 u70 70),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1235 96),Z5077,Z7702,(R u96 Z1235 96)⟩,⟨(R u37 Z1990 37),Z5799,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2890,Z6576,Z2890,Z2890⟩,⟨Z3697,(R Z7088 u71 71),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3769,(R Z7127 u71 71),Z157⟩,⟨Z1309,Z5137,Z7738,Z1309⟩,⟨(R u48 Z2047 48),Z5830,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6664,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4005,Z7359,Z522⟩,⟨(R u32 Z1431 32),Z5280,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z6024,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3165,(R Z6790 u77 77),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4734,(R Z7457 u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5529,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),Z6242,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,(R Z6918 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z1041,Z4902,Z7565,Z1041⟩,⟨Z1844,Z5695,Z1844,Z1844⟩,⟨(R (R Z2755 u50 50) u53 53),Z6406,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3560,(R Z7016 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3823,(R Z7159 u71 71),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1341 74),Z5164,Z7776,(R u74 Z1341 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5863,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨(R Z586 u10 10),Z4233,Z7385,(R Z586 u10 10)⟩,⟨Z1479,Z5309,Z1479,Z1479⟩,⟨(R u112 Z2285 112),(R Z6062 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3222,Z6817,Z3222,Z3222⟩⟩,⟨⟨Z920,Z4769,(R Z7483 u77 77),Z920⟩,⟨(R u96 Z1644 96),Z5564,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),Z6288,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,(R (R Z6940 u70 70) u77 77),Z3433,Z3433⟩⟩,⟨⟨Z1134,Z4934,Z7595,Z1134⟩,⟨Z1866,Z5724,Z1866,Z1866⟩,⟨Z2807,Z6494,Z2807,Z2807⟩,⟨Z3618,(R Z7036 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z320,Z3856,(R Z7298 u77 77),Z320⟩,⟨Z1382,Z5213,Z7794,Z1382⟩,⟨(R u74 Z2171 74),Z5938,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3054,(R Z6729 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4493,(R Z7409 u77 77),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5411,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2344 u77 77),(R Z6106 u71 71),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3262,Z6852,Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4796,Z7512,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1723,Z5595,Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R Z6324 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3462,(R Z6960 u70 70),Z3462,Z3462⟩⟩,⟨⟨(R Z1199 u71 71),Z5061,Z7688,(R Z1199 u71 71)⟩,⟨Z1962,Z5758,Z1962,Z1962⟩,⟨Z2852,Z6542,Z2852,Z2852⟩,⟨Z3656,(R (R Z7073 u71 71) u77 77),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3875,Z7318,(R (R Z401 u70 70) u71 71)⟩,⟨Z1406,Z5255,Z7839,Z1406⟩,⟨Z2217,Z5980,Z2217,Z2217⟩,⟨Z3108,Z6765,Z3108,Z3108⟩⟩,⟨⟨Z740,Z4629,(R Z7439 u77 77),Z740⟩,⟨Z1570,Z5482,Z1570,Z1570⟩,⟨(R u112 Z2377 112),(R Z6141 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3323,Z6883,Z3323,Z3323⟩⟩,⟨⟨Z1021,Z4854,Z7532,Z1021⟩,⟨(R (R Z1787 u3 3) u33 33),Z5662,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6358,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3512,(R Z6990 u70 70),Z3512,Z3512⟩⟩,⟨⟨(R u96 Z1242 96),Z5091,Z7713,(R u96 Z1242 96)⟩,⟨Z1997,Z5807,Z1997,Z1997⟩,⟨(R u121 (R u113 Z2924 113) 121),Z6588,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,⟨Z3704,(R Z7093 u71 71),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3716,(R Z7102 u71 71),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1255,Z5110,Z7718,Z1255⟩,⟨(R (R Z2025 u71 71) u101 101),Z5813,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u121 (R u113 Z2934 113) 121),Z6632,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨(R u74 Z498 74),Z3880,Z7325,(R u74 Z498 74)⟩,⟨Z1411,Z5260,Z1411,Z1411⟩,⟨Z2228,Z5996,Z2228,Z2228⟩,⟨(R (R Z3130 u53 53) u57 57),Z6774,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z748,Z4685,(R Z7444 u77 77),Z748⟩,⟨(R u32 Z1577 32),Z5501,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R Z6152 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,(R (R Z6890 u70 70) u71 71),Z3328,Z3328⟩⟩,⟨⟨Z1027,Z4869,Z7538,Z1027⟩,⟨(R (R Z1812 u97 97) u115 115),Z5678,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2674,Z6366,Z2674,Z2674⟩,⟨Z3533,(R Z6997 u70 70),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3794,(R Z7138 u71 71),(R Z162 u3 3)⟩,⟨Z1325,Z5142,Z7750,Z1325⟩,⟨(R u112 Z2064 112),Z5837,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2979 121),Z6676,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4041,Z7365,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5289,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R (R Z6031 u70 70) u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3176,Z6796,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4743,(R Z7469 u77 77),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5541,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),Z6258,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R Z6925 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4910,Z7582,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1850,Z5701,Z1850,Z1850⟩,⟨Z2776,Z6416,Z2776,Z2776⟩,⟨Z3574,(R Z7021 u70 70),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z261,Z3829,(R Z7164 u71 71),Z261⟩,⟨(R u74 Z1353 74),Z5183,Z7781,(R u74 Z1353 74)⟩,⟨(R u121 Z2115 121),Z5868,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3026 121),(R (R Z6716 u70 70) u77 77),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u74 Z594 74),Z4333,Z7396,(R u74 Z594 74)⟩,⟨(R Z1490 u21 21),Z5368,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2302,(R Z6076 u70 70),Z2302,Z2302⟩,⟨Z3235,Z6834,Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4775,(R Z7488 u77 77),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2467 48),(R Z6298 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3443,(R Z6946 u70 70),Z3443,Z3443⟩⟩,⟨⟨(R Z1169 u21 21),Z4996,Z7604,(R Z1169 u21 21)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5733,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2822,Z6508,Z2822,Z2822⟩,⟨Z3635,(R Z7058 u71 71),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z354,Z3861,(R Z7304 u77 77),Z354⟩,⟨Z1394,Z5230,Z7822,Z1394⟩,⟨Z2183,(R Z5956 u70 70),Z2183,Z2183⟩,⟨Z3075,(R Z6737 u71 71),Z3075,Z3075⟩⟩,⟨⟨(R Z694 u10 10),Z4537,(R Z7416 u77 77),(R Z694 u10 10)⟩,⟨(R u32 Z1534 32),Z5423,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R Z6114 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6864,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z996,Z4823,Z7518,Z996⟩,⟨(R (R Z1735 u33 33) u50 50),Z5624,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6334 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3493,(R Z6966 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1215 32),Z5066,Z7694,(R u32 Z1215 32)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5786,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2865,Z6556,Z2865,Z2865⟩,⟨Z3665,(R (R Z7079 u71 71) u77 77),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7119 u71 71),(R u1 Z41 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5127,Z7726,(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2029 u71 71) u101 101),Z5823,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R u121 Z2942 121),Z6644,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3884,Z7346,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5264,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨(R u121 Z3143 121),(R Z6780 u77 77),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4701,(R Z7449 u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1581 32),Z5518,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R Z6162 u71 71),Z2401,Z2401⟩,⟨Z3337,(R (R Z6895 u70 70) u71 71),Z3337,Z3337⟩⟩,⟨⟨Z1031,Z4879,Z7549,Z1031⟩,⟨Z1818,Z5683,Z1818,Z1818⟩,⟨(R (R Z2678 u114 114) u115 115),Z6384,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3539,(R Z7002 u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z184,Z3800,(R Z7144 u71 71),Z184⟩,⟨(R Z1331 u10 10),Z5146,Z7756,(R Z1331 u10 10)⟩,⟨(R u112 Z2071 112),Z5854,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,Z6686,Z2988,Z2988⟩⟩,⟨⟨Z557,Z4153,Z7369,Z557⟩,⟨(R u96 Z1456 96),Z5298,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R (R Z6042 u70 70) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,Z6804,Z3182,Z3182⟩⟩,⟨⟨Z883,Z4752,(R Z7473 u77 77),Z883⟩,⟨(R u32 Z1632 32),Z5555,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),Z6272,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,(R Z6931 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R Z1117 u21 21),Z4923,Z7586,(R Z1117 u21 21)⟩,⟨Z1854,Z5706,Z1854,Z1854⟩,⟨(R (R Z2783 u114 114) u117 117),Z6432,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3591,(R Z7028 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z267,Z3842,(R Z7169 u71 71),Z267⟩,⟨Z1369,Z5189,Z7786,Z1369⟩,⟨Z2144,Z5872,Z2144,Z2144⟩,⟨Z3032,(R Z6721 u70 70),Z3032,Z3032⟩⟩,⟨⟨Z616,Z4361,(R Z7401 u77 77),Z616⟩,⟨(R u85 Z1507 85),Z5387,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,(R Z6088 u70 70),Z2311,Z2311⟩,⟨Z3253,Z6841,Z3253,Z3253⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4780,Z7494,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1653 96),Z5580,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R Z6307 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3449,(R Z6952 u70 70),Z3449,Z3449⟩⟩,⟨⟨(R u85 Z1175 85),Z5028,Z7615,(R u85 Z1175 85)⟩,⟨(R u37 Z1927 37),Z5743,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6518,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3644,(R Z7065 u71 71),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z360,Z3866,Z7309,Z360⟩,⟨Z1398,Z5236,Z7826,Z1398⟩,⟨Z2201,(R Z5969 u77 77),Z2201,Z2201⟩,⟨Z3087,(R Z6742 u71 71),Z3087,Z3087⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4589,(R Z7420 u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1549 96),Z5443,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R Z6119 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6870,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1011,Z4838,Z7522,Z1011⟩,⟨(R (R Z1760 u66 66) u97 97),Z5645,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2628,(R Z6342 u77 77),Z2628,Z2628⟩,⟨Z3500,(R Z6982 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1221 32),Z5070,Z7699,(R u32 Z1221 32)⟩,⟨(R u37 Z1981 37),Z5792,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2878,Z6568,Z2878,Z2878⟩,⟨Z3675,(R Z7084 u71 71),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3764,(R Z7124 u71 71),Z152⟩,⟨(R u121 Z1293 121),Z5134,Z7734,(R u121 Z1293 121)⟩,⟨(R u48 Z2041 48),Z5827,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z6652,Z2962,Z2962⟩⟩,⟨⟨Z512,Z3981,Z7353,Z512⟩,⟨(R u32 Z1425 32),Z5271,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨Z3158,(R Z6786 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z777,Z4721,(R Z7454 u77 77),Z777⟩,⟨(R u96 Z1602 96),Z5525,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R Z6234 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,(R (R Z6899 u70 70) u71 71),Z3357,Z3357⟩⟩,⟨⟨Z1038,Z4896,Z7560,Z1038⟩,⟨Z1834,Z5690,Z1834,Z1834⟩,⟨Z2749,Z6397,Z2749,Z2749⟩,⟨Z3555,(R Z7006 u70 70),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3820,(R Z7155 u71 71),(R (R Z188 u66 66) u67 67)⟩,⟨Z1337,Z5160,Z7766,Z1337⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨Z3005,Z6698,Z3005,Z3005⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4217,Z7381,(R (R Z562 u67 67) u73 73)⟩,⟨Z1473,Z5306,Z1473,Z1473⟩,⟨(R u112 Z2279 112),(R Z6050 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3208,Z6811,Z3208,Z3208⟩⟩,⟨⟨(R Z906 u50 50),Z4760,(R Z7478 u77 77),(R Z906 u50 50)⟩,⟨(R u32 Z1640 32),Z5561,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2453,Z6282,Z2453,Z2453⟩,⟨Z3427,(R (R Z6936 u70 70) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u85 Z1126 85),Z4931,Z7591,(R u85 Z1126 85)⟩,⟨Z1859,Z5720,Z1859,Z1859⟩,⟨Z2795,Z6444,Z2795,Z2795⟩,⟨Z3615,(R Z7032 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z308,Z3852,(R Z7294 u77 77),Z308⟩,⟨Z1378,Z5203,Z7790,Z1378⟩,⟨(R u74 Z2166 74),Z5926,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3044,(R Z6726 u70 70),Z3044,Z3044⟩⟩,⟨⟨Z634,Z4405,(R Z7406 u77 77),Z634⟩,⟨(R u32 Z1520 32),Z5403,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2315 37),(R Z6096 u70 70),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3259,Z6849,Z3259,Z3259⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4788,Z7498,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z5584,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),(R Z6316 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3455,(R Z6956 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u85 Z1187 85),Z5058,Z7624,(R u85 Z1187 85)⟩,⟨(R u37 Z1934 37),Z5749,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2840,Z6528,Z2840,Z2840⟩,⟨Z3651,(R (R Z7069 u71 71) u77 77),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z378,Z3871,Z7314,Z378⟩,⟨Z1403,Z5247,Z7835,Z1403⟩,⟨Z2208,Z5974,Z2208,Z2208⟩,⟨Z3103,(R Z6746 u71 71),Z3103,Z3103⟩⟩,⟨⟨Z737,Z4613,(R Z7435 u77 77),Z737⟩,⟨(R u96 Z1559 96),Z5473,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z6130 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,Z6879,Z3320,Z3320⟩⟩,⟨⟨Z1017,Z4846,Z7528,Z1017⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨Z2648,Z6349,Z2648,Z2648⟩,⟨Z3506,(R Z6987 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1236 96),Z5083,Z7703,(R u96 Z1236 96)⟩,⟨(R u37 Z1992 37),Z5801,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2891,Z6580,Z2891,Z2891⟩,⟨Z3699,(R Z7089 u71 71),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3771,(R Z7128 u71 71),Z158⟩,⟨Z1311,Z5138,Z7739,Z1311⟩,⟨(R u48 Z2048 48),Z5831,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6668,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4013,Z7360,Z531⟩,⟨(R u32 Z1432 32),Z5281,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6026,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3166,(R Z6791 u77 77),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4735,(R Z7458 u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5530,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6244,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3378,(R Z6919 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u85 Z1070 85),Z4903,Z7566,(R u85 Z1070 85)⟩,⟨Z1845,Z5696,Z1845,Z1845⟩,⟨(R (R Z2757 u50 50) u53 53),Z6408,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3561,(R Z7017 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3824,(R Z7160 u71 71),(R Z193 u66 66)⟩,⟨(R u74 Z1343 74),Z5167,Z7777,(R u74 Z1343 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5864,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6710,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4237,Z7386,(R Z588 u10 10)⟩,⟨Z1482,Z5310,Z1482,Z1482⟩,⟨(R u112 Z2286 112),(R Z6064 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3228,Z6829,Z3228,Z3228⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4770,(R Z7484 u77 77),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5565,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z6290,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,(R (R Z6941 u70 70) u77 77),Z3434,Z3434⟩⟩,⟨⟨Z1139,Z4935,Z7596,Z1139⟩,⟨Z1869,Z5726,Z1869,Z1869⟩,⟨(R (R Z2809 u51 51) u53 53),Z6496,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3619,(R (R Z7053 u71 71) u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3857,(R Z7300 u77 77),(R (R Z322 u3 3) u5 5)⟩,⟨Z1383,Z5217,Z7795,Z1383⟩,⟨(R u74 Z2172 74),Z5942,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3055,(R Z6730 u70 70),Z3055,Z3055⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4509,(R Z7410 u77 77),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5413,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6108 u71 71),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3264,Z6853,Z3264,Z3264⟩⟩,⟨⟨Z989,Z4798,Z7513,Z989⟩,⟨Z1725,Z5597,Z1725,Z1725⟩,⟨(R u112 Z2480 112),(R Z6326 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3465,(R Z6961 u70 70),Z3465,Z3465⟩⟩,⟨⟨Z1201,Z5062,Z7690,Z1201⟩,⟨Z1967,Z5760,Z1967,Z1967⟩,⟨Z2853,Z6544,Z2853,Z2853⟩,⟨Z3658,(R (R Z7075 u71 71) u77 77),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3876,Z7319,(R (R Z403 u70 70) u71 71)⟩,⟨Z1407,Z5256,Z7841,Z1407⟩,⟨Z2219,Z5986,Z2219,Z2219⟩,⟨Z3109,Z6766,Z3109,Z3109⟩⟩,⟨⟨Z741,Z4633,(R Z7440 u77 77),Z741⟩,⟨(R u32 Z1573 32),Z5483,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R Z6142 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R (R Z6885 u70 70) u71 71),Z3324,Z3324⟩⟩,⟨⟨Z1022,Z4857,Z7534,Z1022⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5666,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6359,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3514,(R Z6991 u70 70),Z3514,Z3514⟩⟩,⟨⟨(R u96 Z1244 96),Z5097,Z7714,(R u96 Z1244 96)⟩,⟨Z2002,Z5809,Z2002,Z2002⟩,⟨(R u121 (R u113 Z2927 113) 121),Z6592,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,⟨Z3706,(R Z7094 u71 71),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7104 u71 71),(R u1 Z36 1)⟩,⟨(R Z1275 u9 9),Z5114,Z7719,(R Z1275 u9 9)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5814,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R u121 (R u113 Z2936 113) 121),Z6636,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨(R u74 Z501 74),Z3881,Z7330,(R u74 Z501 74)⟩,⟨Z1412,Z5261,Z1412,Z1412⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R (R Z3131 u53 53) u57 57),Z6777,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z749,Z4689,(R Z7446 u77 77),Z749⟩,⟨(R u32 Z1578 32),Z5505,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z6156 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,(R (R Z6891 u70 70) u71 71),Z3331,Z3331⟩⟩,⟨⟨Z1028,Z4874,Z7546,Z1028⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5679,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6373,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3534,(R Z6998 u70 70),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3795,(R Z7139 u71 71),(R Z163 u3 3)⟩,⟨(R Z1328 u10 10),Z5143,Z7751,(R Z1328 u10 10)⟩,⟨(R u112 Z2065 112),Z5845,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2982 121),Z6678,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z544,Z4045,Z7366,Z544⟩,⟨(R u96 Z1450 96),Z5290,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R (R Z6032 u70 70) u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3179,Z6797,Z3179,Z3179⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4745,(R Z7470 u77 77),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1628 32),Z5549,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),Z6260,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,(R Z6927 u70 70),Z3393,Z3393⟩⟩,⟨⟨Z1095,Z4915,Z7583,Z1095⟩,⟨Z1851,Z5702,Z1851,Z1851⟩,⟨Z2780,Z6422,Z2780,Z2780⟩,⟨Z3575,(R Z7023 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z262,Z3830,(R Z7165 u71 71),Z262⟩,⟨Z1355,Z5184,Z7782,Z1355⟩,⟨(R (R Z2131 u73 73) u97 97),Z5869,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u121 Z3028 121),(R Z6717 u70 70),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u74 Z595 74),Z4337,Z7397,(R u74 Z595 74)⟩,⟨(R u85 Z1497 85),Z5372,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2305,(R Z6078 u70 70),Z2305,Z2305⟩,⟨Z3236,Z6835,Z3236,Z3236⟩⟩,⟨⟨Z936,Z4776,Z7490,Z936⟩,⟨(R u96 Z1650 96),Z5577,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2468 48),(R Z6300 u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3445,(R Z6948 u70 70),Z3445,Z3445⟩⟩,⟨⟨(R Z1170 u21 21),Z5001,Z7612,(R Z1170 u21 21)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5738,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2823,Z6512,Z2823,Z2823⟩,⟨Z3639,(R Z7059 u71 71),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z356,Z3862,(R Z7305 u77 77),Z356⟩,⟨Z1395,Z5231,Z7823,Z1395⟩,⟨Z2189,(R Z5958 u71 71),Z2189,Z2189⟩,⟨Z3077,(R Z6738 u71 71),Z3077,Z3077⟩⟩,⟨⟨Z695,Z4553,(R Z7417 u77 77),Z695⟩,⟨(R u32 Z1535 32),Z5427,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R Z6115 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6865,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z999,Z4824,Z7519,Z999⟩,⟨(R (R Z1736 u33 33) u50 50),Z5627,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R Z6336 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,(R Z6968 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1216 32),Z5067,Z7695,(R u32 Z1216 32)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5787,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2866,Z6560,Z2866,Z2866⟩,⟨Z3666,(R (R Z7080 u71 71) u77 77),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7121 u71 71),(R u1 Z42 1)⟩,⟨Z1281,Z5129,Z7727,Z1281⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨Z2946,Z6646,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3885,Z7348,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5265,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨(R u121 Z3144 121),(R Z6782 u77 77),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4705,(R Z7450 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1582 32),Z5520,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z6164 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,(R (R Z6896 u70 70) u71 71),Z3339,Z3339⟩⟩,⟨⟨Z1035,Z4880,Z7550,Z1035⟩,⟨Z1821,Z5684,Z1821,Z1821⟩,⟨(R Z2680 u114 114),Z6388,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3540,(R Z7003 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z185,Z3810,(R Z7152 u71 71),Z185⟩,⟨(R Z1333 u10 10),Z5147,Z7757,(R Z1333 u10 10)⟩,⟨(R u112 Z2073 112),Z5855,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,Z6688,Z2991,Z2991⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4169,Z7378,(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z5303,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R (R Z6044 u70 70) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,Z6805,Z3184,Z3184⟩⟩,⟨⟨Z894,Z4756,(R Z7475 u77 77),Z894⟩,⟨(R u32 Z1633 32),Z5557,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),Z6274,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3399,(R (R Z6932 u70 70) u77 77),Z3399,Z3399⟩⟩,⟨⟨(R Z1119 u21 21),Z4926,Z7587,(R Z1119 u21 21)⟩,⟨Z1856,Z5707,Z1856,Z1856⟩,⟨(R (R Z2785 u114 114) u117 117),Z6433,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3595,(R Z7029 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3847,(R Z7171 u71 71),(R Z269 u5 5)⟩,⟨Z1374,Z5191,Z7787,Z1374⟩,⟨(R Z2158 u10 10),(R Z5879 u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3035,(R Z6722 u70 70),Z3035,Z3035⟩⟩,⟨⟨Z621,Z4385,(R Z7402 u77 77),Z621⟩,⟨(R u85 Z1510 85),Z5388,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u37 Z2312 37),(R Z6090 u70 70),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3254,Z6843,Z3254,Z3254⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4781,Z7495,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1654 96),Z5581,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R Z6308 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3451,(R Z6953 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u85 Z1178 85),Z5053,Z7616,(R u85 Z1178 85)⟩,⟨(R u37 Z1928 37),Z5744,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6520,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3645,(R Z7066 u71 71),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z365,Z3868,Z7310,Z365⟩,⟨Z1400,Z5238,Z7829,Z1400⟩,⟨Z2203,(R Z5970 u77 77),Z2203,Z2203⟩,⟨Z3099,(R Z6743 u71 71),Z3099,Z3099⟩⟩,⟨⟨Z724,Z4601,(R Z7421 u77 77),Z724⟩,⟨(R u96 Z1556 96),Z5451,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z6120 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,Z6872,Z3317,Z3317⟩⟩,⟨⟨Z1014,Z4840,Z7524,Z1014⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5646,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2645,(R Z6344 u77 77),Z2645,Z2645⟩,⟨Z3501,(R Z6983 u70 70),Z3501,Z3501⟩⟩,⟨⟨(R u96 Z1229 96),Z5071,Z7700,(R u96 Z1229 96)⟩,⟨(R u37 Z1988 37),Z5794,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2887,Z6574,Z2887,Z2887⟩,⟨Z3680,(R Z7085 u71 71),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3765,(R Z7125 u71 71),Z154⟩,⟨(R (R Z1301 u73 73) u81 81),Z5135,Z7736,(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z5828,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z6656,Z2965,Z2965⟩⟩,⟨⟨Z518,Z3989,Z7355,Z518⟩,⟨(R u32 Z1426 32),Z5272,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨Z3163,(R Z6787 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4729,(R Z7455 u77 77),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5526,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z6238,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3359,(R (R Z6900 u70 70) u71 71),Z3359,Z3359⟩⟩,⟨⟨Z1039,Z4897,Z7562,Z1039⟩,⟨Z1839,Z5692,Z1839,Z1839⟩,⟨Z2750,Z6398,Z2750,Z2750⟩,⟨Z3557,(R Z7007 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3821,(R Z7156 u71 71),(R (R Z189 u66 66) u67 67)⟩,⟨Z1338,Z5162,Z7767,Z1338⟩,⟨Z2084,Z5861,Z2084,Z2084⟩,⟨Z3006,Z6700,Z3006,Z3006⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4221,Z7382,(R (R Z564 u67 67) u73 73)⟩,⟨Z1476,Z5307,Z1476,Z1476⟩,⟨(R u112 Z2280 112),(R Z6058 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3210,Z6815,Z3210,Z3210⟩⟩,⟨⟨(R Z907 u50 50),Z4763,(R Z7479 u77 77),(R Z907 u50 50)⟩,⟨(R u32 Z1642 32),Z5562,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),Z6284,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3430,(R (R Z6937 u70 70) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u85 Z1128 85),Z4932,Z7592,(R u85 Z1128 85)⟩,⟨Z1860,Z5722,Z1860,Z1860⟩,⟨Z2796,Z6446,Z2796,Z2796⟩,⟨Z3616,(R Z7033 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z309,Z3854,(R Z7296 u77 77),Z309⟩,⟨Z1380,Z5210,Z7791,Z1380⟩,⟨(R u74 Z2169 74),Z5930,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3050 u115 115),(R Z6727 u70 70),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4449,(R Z7407 u77 77),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5408,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2342 u101 101),(R Z6098 u70 70),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3260,Z6850,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4794,Z7499,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z5585,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R Z6321 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3456,(R Z6957 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u85 Z1189 85),Z5059,Z7630,(R u85 Z1189 85)⟩,⟨Z1943,Z5751,Z1943,Z1943⟩,⟨Z2841,Z6532,Z2841,Z2841⟩,⟨Z3653,(R (R Z7071 u71 71) u77 77),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z379,Z3873,Z7316,Z379⟩,⟨Z1404,Z5252,Z7836,Z1404⟩,⟨Z2209,Z5976,Z2209,Z2209⟩,⟨Z3104,(R Z6747 u71 71),Z3104,Z3104⟩⟩,⟨⟨Z738,Z4617,(R Z7437 u77 77),Z738⟩,⟨(R u96 Z1560 96),Z5476,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R Z6132 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3321,Z6880,Z3321,Z3321⟩⟩,⟨⟨Z1018,Z4848,Z7529,Z1018⟩,⟨Z1770,Z5658,Z1770,Z1770⟩,⟨(R (R Z2649 u50 50) u51 51),Z6351,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3508,(R Z6988 u70 70),Z3508,Z3508⟩⟩,⟨⟨(R u96 Z1238 96),Z5087,Z7704,(R u96 Z1238 96)⟩,⟨(R u37 Z1993 37),Z5805,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2892,Z6582,Z2892,Z2892⟩,⟨Z3701,(R Z7090 u71 71),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3773,(R Z7130 u71 71),Z159⟩,⟨Z1312,Z5139,Z7740,Z1312⟩,⟨(R u48 Z2050 48),Z5832,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6669,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4017,Z7361,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5283,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6028,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3167,(R Z6792 u77 77),Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4737,(R Z7459 u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5531,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),Z6250,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R Z6921 u70 70),Z3384,Z3384⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4904,Z7578,(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1846,Z5697,Z1846,Z1846⟩,⟨(R (R Z2759 u50 50) u53 53),Z6410,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3564,(R Z7018 u70 70),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z258,Z3826,(R Z7161 u71 71),Z258⟩,⟨(R u74 Z1347 74),Z5171,Z7778,(R u74 Z1347 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5865,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6712,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4277,Z7390,Z590⟩,⟨Z1485,Z5312,Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R Z6066 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3232,Z6830,Z3232,Z3232⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4772,(R Z7485 u77 77),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5569,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),Z6292,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3436,(R (R Z6943 u70 70) u77 77),Z3436,Z3436⟩⟩,⟨⟨(R Z1147 u70 70),Z4941,Z7598,(R Z1147 u70 70)⟩,⟨Z1870,Z5727,Z1870,Z1870⟩,⟨(R (R Z2810 u51 51) u53 53),Z6498,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3620,(R Z7054 u71 71),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3858,(R Z7301 u77 77),(R (R Z323 u3 3) u5 5)⟩,⟨Z1386,Z5224,Z7796,Z1386⟩,⟨(R u74 Z2177 74),Z5943,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3056,(R Z6732 u71 71),Z3056,Z3056⟩⟩,⟨⟨Z671,Z4517,(R Z7412 u77 77),Z671⟩,⟨(R u32 Z1531 32),Z5414,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6110 u71 71) u77 77),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6854,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z990,Z4818,Z7515,Z990⟩,⟨Z1727,Z5599,Z1727,Z1727⟩,⟨(R u112 Z2481 112),(R Z6328 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3488,(R Z6962 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1203 32),Z5063,Z7691,(R u32 Z1203 32)⟩,⟨(R Z1971 u101 101),Z5778,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2861,Z6548,Z2861,Z2861⟩,⟨Z3660,(R (R Z7076 u71 71) u77 77),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3877,Z7321,(R Z404 u71 71)⟩,⟨Z1408,Z5257,Z7842,Z1408⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨Z3115,Z6768,Z3115,Z3115⟩⟩,⟨⟨Z742,Z4645,(R Z7441 u77 77),Z742⟩,⟨(R u32 Z1574 32),Z5484,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R Z6144 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3325,(R (R (R Z6886 u70 70) u71 71) u77 77),Z3325,Z3325⟩⟩,⟨⟨Z1023,Z4858,Z7535,Z1023⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5671,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2671,Z6360,Z2671,Z2671⟩,⟨Z3515,(R Z6992 u70 70),Z3515,Z3515⟩⟩,⟨⟨(R u96 Z1245 96),Z5100,Z7715,(R u96 Z1245 96)⟩,⟨Z2009,Z5810,Z2009,Z2009⟩,⟨(R u121 (R u113 Z2928 113) 121),Z6596,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,⟨Z3708,(R Z7096 u71 71),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7106 u71 71),(R u1 Z38 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5116,Z7722,(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5815,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R u121 (R u113 Z2937 113) 121),Z6640,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨(R u74 Z504 74),Z3882,Z7343,(R u74 Z504 74)⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨Z2232,Z6004,Z2232,Z2232⟩,⟨(R u121 Z3132 121),Z6778,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z769,Z4693,(R Z7447 u77 77),Z769⟩,⟨(R u32 Z1579 32),Z5508,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R Z6158 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,(R (R Z6892 u70 70) u71 71),Z3333,Z3333⟩⟩,⟨⟨Z1029,Z4875,Z7547,Z1029⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5681,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6374,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3536,(R Z6999 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3797,(R Z7140 u71 71),(R Z164 u3 3)⟩,⟨Z1329,Z5144,Z7752,Z1329⟩,⟨(R u112 Z2067 112),Z5849,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,Z6680,Z2984,Z2984⟩⟩,⟨⟨Z545,Z4101,Z7367,Z545⟩,⟨(R u96 Z1451 96),Z5291,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),(R Z6038 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3180,Z6799,Z3180,Z3180⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4746,(R Z7471 u77 77),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1629 32),Z5550,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z6266,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,(R Z6928 u70 70),Z3394,Z3394⟩⟩,⟨⟨Z1114,Z4916,Z7584,Z1114⟩,⟨Z1852,Z5704,Z1852,Z1852⟩,⟨(R (R Z2781 u114 114) u117 117),Z6424,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3577,(R Z7025 u70 70),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z263,Z3831,(R Z7166 u71 71),Z263⟩,⟨Z1360,Z5185,Z7783,Z1360⟩,⟨Z2136,Z5870,Z2136,Z2136⟩,⟨(R u121 Z3029 121),(R Z6718 u70 70),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4349,(R Z7398 u77 77),(R u74 Z605 74)⟩,⟨(R u85 Z1501 85),Z5381,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u37 Z2306 37),(R Z6080 u70 70),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3248,Z6837,Z3248,Z3248⟩⟩,⟨⟨Z941,Z4778,Z7491,Z941⟩,⟨(R u96 Z1651 96),Z5578,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2469 48),(R Z6305 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3446,(R Z6949 u70 70),Z3446,Z3446⟩⟩,⟨⟨(R Z1172 u21 21),Z5007,Z7613,(R Z1172 u21 21)⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5741,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2833,Z6514,Z2833,Z2833⟩,⟨Z3641,(R Z7061 u71 71),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z357,Z3863,(R Z7306 u77 77),Z357⟩,⟨Z1396,Z5232,Z7824,Z1396⟩,⟨Z2191,Z5966,Z2191,Z2191⟩,⟨Z3078,(R Z6739 u71 71),Z3078,Z3078⟩⟩,⟨⟨(R Z697 u10 10),Z4573,(R Z7418 u77 77),(R Z697 u10 10)⟩,⟨(R u96 Z1546 96),Z5429,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R Z6116 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6867,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1005,Z4825,Z7520,Z1005⟩,⟨(R (R Z1737 u33 33) u50 50),Z5631,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R Z6338 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3496,(R Z6969 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1218 32),Z5068,Z7696,(R u32 Z1218 32)⟩,⟨(R Z1976 u70 70),Z5788,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2867,Z6564,Z2867,Z2867⟩,⟨Z3668,(R (R Z7081 u71 71) u77 77),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7122 u71 71),(R u1 Z45 1)⟩,⟨(R u121 Z1284 121),Z5132,Z7730,(R u121 Z1284 121)⟩,⟨(R u48 Z2032 48),Z5825,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z6648,Z2958,Z2958⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3886,Z7350,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5266,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨(R u121 Z3150 121),(R Z6783 u77 77),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4713,(R Z7451 u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1599 96),Z5522,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R Z6166 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,(R (R Z6897 u70 70) u71 71),Z3351,Z3351⟩⟩,⟨⟨Z1036,Z4882,Z7551,Z1036⟩,⟨Z1822,Z5686,Z1822,Z1822⟩,⟨Z2734,Z6390,Z2734,Z2734⟩,⟨Z3542,(R Z7004 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z186,Z3813,(R Z7153 u71 71),Z186⟩,⟨Z1335,Z5152,Z7760,Z1335⟩,⟨(R u112 Z2074 112),Z5856,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2998 u114 114),Z6692,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4181,Z7379,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5304,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R Z6046 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3206,Z6807,Z3206,Z3206⟩⟩,⟨⟨Z897,Z4757,(R Z7476 u77 77),Z897⟩,⟨(R u32 Z1636 32),Z5558,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),Z6276,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R (R Z6933 u70 70) u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u85 Z1122 85),Z4927,Z7588,(R u85 Z1122 85)⟩,⟨Z1857,Z5712,Z1857,Z1857⟩,⟨(R Z2786 u114 114),Z6436,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3613,(R Z7030 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3848,(R Z7172 u71 71),(R Z270 u5 5)⟩,⟨Z1375,Z5192,Z7788,Z1375⟩,⟨(R Z2159 u10 10),(R Z5883 u71 71),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z3038 121),(R Z6724 u70 70),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z622,Z4389,(R Z7404 u77 77),Z622⟩,⟨(R Z1515 u77 77),Z5389,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u37 Z2313 37),(R Z6092 u70 70),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3255,Z6846,Z3255,Z3255⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4782,Z7496,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5582,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R Z6310 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3452,(R Z6954 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z1181,Z5056,Z7617,Z1181⟩,⟨(R u37 Z1930 37),Z5745,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R Z2838 u115 115),Z6524,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3647,(R Z7067 u71 71),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z366,Z3869,Z7311,Z366⟩,⟨Z1401,Z5240,Z7830,Z1401⟩,⟨Z2204,(R Z5971 u77 77),Z2204,Z2204⟩,⟨Z3100,(R Z6744 u71 71),Z3100,Z3100⟩⟩,⟨⟨Z735,Z4605,(R Z7422 u77 77),Z735⟩,⟨(R u96 Z1557 96),Z5453,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R Z6126 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,Z6873,Z3318,Z3318⟩⟩,⟨⟨Z1015,Z4843,Z7525,Z1015⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5649,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2646,(R Z6346 u77 77),Z2646,Z2646⟩,⟨Z3503,(R Z6985 u70 70),Z3503,Z3503⟩⟩,⟨⟨(R u96 Z1232 96),Z5072,Z7701,(R u96 Z1232 96)⟩,⟨(R u37 Z1989 37),Z5797,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2888,Z6575,Z2888,Z2888⟩,⟨Z3686,(R Z7086 u71 71),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3767,(R Z7126 u71 71),Z156⟩,⟨Z1307,Z5136,Z7737,Z1307⟩,⟨(R u48 Z2045 48),Z5829,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6660,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z3993,Z7356,Z519⟩,⟨(R u32 Z1430 32),Z5278,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z3164,(R Z6789 u77 77),Z3164,Z3164⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4733,(R Z7456 u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5528,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),Z6239,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,(R (R Z6917 u70 70) u77 77),Z3372,Z3372⟩⟩,⟨⟨Z1040,Z4900,Z7563,Z1040⟩,⟨Z1843,Z5693,Z1843,Z1843⟩,⟨Z2754,Z6400,Z2754,Z2754⟩,⟨Z3559,(R Z7008 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3822,(R Z7157 u71 71),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1339 74),Z5163,Z7768,(R u74 Z1339 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5862,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,Z6704,Z3009,Z3009⟩⟩,⟨⟨Z565,Z4229,Z7383,Z565⟩,⟨Z1478,Z5308,Z1478,Z1478⟩,⟨(R u112 Z2281 112),(R Z6060 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,Z6816,Z3211,Z3211⟩⟩,⟨⟨(R Z908 u50 50),Z4768,(R Z7482 u77 77),(R Z908 u50 50)⟩,⟨(R u96 Z1643 96),Z5563,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z6286,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3432,(R (R Z6939 u70 70) u77 77),Z3432,Z3432⟩⟩,⟨⟨(R u85 Z1130 85),Z4933,Z7594,(R u85 Z1130 85)⟩,⟨Z1865,Z5723,Z1865,Z1865⟩,⟨Z2797,Z6448,Z2797,Z2797⟩,⟨Z3617,(R Z7035 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z310,Z3855,(R Z7297 u77 77),Z310⟩,⟨Z1381,Z5211,Z7793,Z1381⟩,⟨Z2170,Z5934,Z2170,Z2170⟩,⟨Z3052,(R Z6728 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4481,(R Z7408 u77 77),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5409,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6100 u70 70),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3261,Z6851,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4795,Z7500,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R Z6322 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3460,(R Z6958 u70 70),Z3460,Z3460⟩⟩,⟨⟨Z1192,Z5060,Z7631,Z1192⟩,⟨Z1950,Z5752,Z1950,Z1950⟩,⟨Z2843,Z6536,Z2843,Z2843⟩,⟨Z3654,(R (R Z7072 u71 71) u77 77),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3874,Z7317,(R (R Z400 u70 70) u71 71)⟩,⟨Z1405,Z5253,Z7837,Z1405⟩,⟨Z2214,Z5978,Z2214,Z2214⟩,⟨Z3105,(R Z6764 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z739,Z4625,(R Z7438 u77 77),Z739⟩,⟨(R u96 Z1561 96),Z5480,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R Z6136 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,Z6882,Z3322,Z3322⟩⟩,⟨⟨Z1019,Z4850,Z7530,Z1019⟩,⟨(R (R Z1786 u33 33) u51 51),Z5661,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6357,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3510,(R Z6989 u70 70),Z3510,Z3510⟩⟩,⟨⟨(R u96 Z1241 96),Z5090,Z7712,(R u96 Z1241 96)⟩,⟨Z1996,Z5806,Z1996,Z1996⟩,⟨(R u121 (R u113 Z2921 113) 121),Z6584,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,⟨Z3703,(R Z7091 u71 71),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3774,(R Z7134 u71 71),Z160⟩,⟨Z1314,Z5140,Z7748,Z1314⟩,⟨(R u112 Z2058 112),Z5833,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2976 121),Z6670,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4029,Z7363,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5287,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R (R Z6029 u70 70) u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3168,Z6793,Z3168,Z3168⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4739,(R Z7460 u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5537,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),Z6252,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,(R Z6922 u70 70),Z3385,Z3385⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4905,Z7579,(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1847,Z5699,Z1847,Z1847⟩,⟨Z2774,Z6412,Z2774,Z2774⟩,⟨Z3566,(R Z7019 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z259,Z3827,(R Z7162 u71 71),Z259⟩,⟨(R u74 Z1350 74),Z5173,Z7779,(R u74 Z1350 74)⟩,⟨Z2110,Z5866,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6713 u70 70) u71 71),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4281,Z7392,(R Z591 u10 10)⟩,⟨(R Z1487 u21 21),Z5339,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2295,(R Z6068 u70 70),Z2295,Z2295⟩,⟨Z3233,Z6832,Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4773,(R Z7486 u77 77),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5571,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z6294 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3437,(R (R Z6944 u70 70) u77 77),Z3437,Z3437⟩⟩,⟨⟨Z1148,Z4947,Z7602,Z1148⟩,⟨(R u37 Z1873 37),Z5730,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6500,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3632,(R Z7055 u71 71),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3859,(R Z7302 u77 77),(R (R Z326 u3 3) u5 5)⟩,⟨Z1388,Z5226,Z7818,Z1388⟩,⟨(R u74 Z2180 74),Z5951,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3066,(R (R Z6733 u71 71) u77 77),Z3066,Z3066⟩⟩,⟨⟨Z679,Z4521,(R Z7413 u77 77),Z679⟩,⟨(R u32 Z1532 32),Z5415,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z6112 u71 71) u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6855,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z992,Z4821,Z7516,Z992⟩,⟨Z1730,Z5600,Z1730,Z1730⟩,⟨(R u112 Z2482 112),(R Z6330 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3489,(R Z6964 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1209 32),Z5064,Z7692,(R u32 Z1209 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5784,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2862,Z6550,Z2862,Z2862⟩,⟨Z3661,(R (R Z7077 u71 71) u77 77),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3878,Z7322,(R Z405 u70 70)⟩,⟨Z1409,Z5258,Z7845,Z1409⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨Z3121,Z6769,Z3121,Z3121⟩⟩,⟨⟨Z743,Z4673,(R Z7442 u77 77),Z743⟩,⟨(R u32 Z1575 32),Z5487,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R Z6148 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,(R (R Z6887 u70 70) u71 71),Z3326,Z3326⟩⟩,⟨⟨Z1024,Z4862,Z7536,Z1024⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5674,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2672,Z6362,Z2672,Z2672⟩,⟨Z3527,(R Z6994 u70 70),Z3527,Z3527⟩⟩,⟨⟨(R u96 Z1247 96),Z5103,Z7716,(R u96 Z1247 96)⟩,⟨Z2020,Z5811,Z2020,Z2020⟩,⟨(R u121 (R u113 Z2930 113) 121),Z6600,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,⟨Z3710,(R Z7097 u71 71),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40638 ok40638)
