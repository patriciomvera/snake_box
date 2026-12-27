import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s21245 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9298113871936450363438) (lf 1106053) (lf 1106053)) (node (lf 1523894) (lf 909834881834975252) (lf 1523894) (lf 1523894)) (lf 14564384979) (lf 3473689)) (node (node (lf 25840603766799) (lf 909801896485748744) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 1044943972181000218) (lf 12684992669) (lf 12684992669)) (lf 8523604047) (lf 3490145)) (node (node (lf 990895282853224588) (lf 1098955282677137420) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57729259987013) (lf 135251339690026) (lf 57729259987013) (lf 57729259987013)) (lf 16175161549) (lf 9298059812248247402512)) (node (node (lf 1342104577880981547) (lf 90169483231246) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 114912858300615) (lf 136904835801273) (lf 7896161312436369653788))) (node (node (node (lf 11208302727) (lf 9372026953419035902006) (lf 11208302727) (lf 11208302727)) (node (lf 12416639143) (lf 1126010965704917012) (lf 12416639143) (lf 12416639143)) (lf 5973385289) (lf 3424553)) (node (node (lf 1187857) (lf 1125974681820807176) (lf 1187857) (lf 1187857)) (node (lf 12819292319) (lf 16509747226) (lf 12819292319) (lf 12819292319)) (lf 106390194915959185433296928) (lf 3506545)) (node (node (lf 160531650773029) (lf 9002758782482003574796) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107668906181) (lf 9076897070334237114436) (lf 128107668906181) (lf 128107668906181)) (lf 16174948529) (lf 6641602569237720039448)) (node (node (lf 11879686315) (lf 9002902898769591320590) (lf 11879686315) (lf 11879686315)) (lf 5436448785) (lf 14020102025499227619420) (lf 8855256897381701435422))) (node (node (node (lf 110510650499205) (lf 9372081028500401651824) (lf 110510650499205) (lf 110510650499205)) (node (lf 8120639513) (lf 891802890870751258) (lf 8120639513) (lf 8120639513)) (lf 67626072694859) (lf 3547567)) (node (node (lf 3557007381) (lf 9076680864566774104072) (lf 3557007381) (lf 3557007381)) (node (lf 1515697) (lf 115459727441956) (lf 1515697) (lf 1515697)) (lf 15638257831) (lf 3473789)) (node (node (lf 127005875364007) (lf 9076743917160580661260) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455051) (lf 9076743951245441122378) (lf 113813212455051) (lf 113813212455051)) (lf 138555110105300) (lf 7600770212876601507868)) (node (node (lf 105015105904807) (lf 137448483930126) (lf 105015105904807) (lf 105015105904807)) (lf 7718215763) (lf 140204578693311) (lf 7822239234749645635624))) (node (node (node (lf 13624500363) (lf 8559919828922833928200) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 891806189405683738) (lf 138001394393259) (lf 138001394393259)) (lf 8389369885) (lf 3293515)) (node (node (lf 84628054252200188107194376) (lf 9076897037348888281096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 918844288368394372) (lf 134151559610406) (lf 918844288368394372) (lf 918844288368394372)) (lf 136904835670185) (lf 7379400270195359711248)) (node (node (lf 97318121824393) (lf 945833992576466958) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 134155988795496) (lf 112713566560397) (lf 112713566560397)) (lf 135805189939383) (lf 8855220867485170778140)) (node (node (lf 7583703081) (lf 11006148628) (lf 7583703081) (lf 7583703081)) (lf 121510330785989) (lf 3482023) (lf 8855392010868080934952)))) (node (node (node (node (lf 1597575) (lf 9298239972726016966702) (lf 1597575) (lf 1597575)) (node (lf 16443187381) (lf 1107993268392067092) (lf 16443187381) (lf 16443187381)) (lf 14967038163) (lf 3490079)) (node (node (lf 1216014783430770703) (lf 1098953083653881864) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341791) (lf 1126008766681628698) (lf 4228341791) (lf 4228341791)) (lf 14967070927) (lf 3228003)) (node (node (lf 14966579343) (lf 882782497342177292) (lf 14966579343) (lf 14966579343)) (node (lf 57729259970569) (lf 9076689904751377694788) (lf 57729259970569) (lf 57729259970569)) (lf 16980222125) (lf 9298122862643030704144)) (node (node (lf 1342130966965370923) (lf 93468018163726) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 113813078204559) (lf 2056315) (lf 9298239962830412316700))) (node (node (node (lf 13355835527) (lf 9298113886230101524552) (lf 13355835527) (lf 13355835527)) (node (lf 12819292327) (lf 1108000964973576212) (lf 12819292327) (lf 12819292327)) (lf 14564384981) (lf 3244331)) (node (node (lf 82209907429036952849055752) (lf 8560036922513145774088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325151) (lf 1126035154961088538) (lf 17114325151) (lf 17114325151)) (lf 1810649) (lf 3211639)) (node (node (lf 99517145063557) (lf 9076563773175485513740) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443769540) (lf 9076707920249398837318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8255348851) (lf 7379517368183718068248)) (node (node (lf 11611234445) (lf 8560199055398266290190) (lf 11611234445) (lf 11611234445)) (lf 14027448525) (lf 139105067245789) (lf 8855392005370522796062))) (node (node (node (lf 110511187435657) (lf 2105364) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622839) (lf 1098968476816801818) (lf 16711622839) (lf 16711622839)) (lf 122610245066955) (lf 3293509)) (node (node (lf 46732801155093) (lf 111059801817096) (lf 46732801155093) (lf 46732801155093)) (node (lf 1663171) (lf 135250937036836) (lf 1663171) (lf 1663171)) (lf 1108013067185733798) (lf 3383707)) (node (node (lf 1035927981128999046) (lf 9076842996352382992396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634004080183119200394) (lf 135253487173706) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023543) (lf 9297870667660967264284)) (node (node (lf 7010555477762724118670) (lf 90162369609748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 981902380739748034) (lf 1153061708849987774) (lf 7600959370658021179432))) (node (node (node (lf 112711552835723) (lf 639585915622244360) (lf 112711552835723) (lf 112711552835723)) (node (lf 16845856939) (lf 1098971775351734298) (lf 16845856939) (lf 16845856939)) (lf 14832853149) (lf 3342675)) (node (node (lf 972878685320454280) (lf 7305550241306580729868) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 47834058006599) (lf 9224480013630762303526) (lf 47834058006599) (lf 47834058006599)) (lf 1117020816129196200) (lf 9297861653864642740240)) (node (node (lf 101716168319113) (lf 1107963581577723918) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432133) (lf 137455463252086) (lf 14027432133) (lf 14027432133)) (lf 1117028512710705334) (lf 8855256896282189807644)) (node (node (lf 11879702673) (lf 945847186716147732) (lf 11879702673) (lf 11879702673)) (lf 134705007206597) (lf 3211529) (lf 9298122875837170237480)))) (node (node (node (node (lf 11074084997) (lf 7822347328837284118582) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025317) (lf 1044943972181000212) (lf 134702591025317) (lf 134702591025317)) (lf 135804653068487) (lf 3227941)) (node (node (lf 113811198713999) (lf 765686706262458376) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228243487) (lf 1098993765584617498) (lf 4228243487) (lf 4228243487)) (lf 17114587351) (lf 3178857)) (node (node (lf 270365) (lf 9395453964) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 9002956971651933814852) (lf 128106595147973) (lf 128106595147973)) (lf 138554170245292) (lf 8855139800492854706200)) (node (node (lf 129205167055019) (lf 8560172033800502018062) (lf 129205167055019) (lf 129205167055019)) (lf 8191291231262545068174) (lf 140204578791643) (lf 7379454321087469649950))) (node (node (node (lf 1122313) (lf 9371909873022863589454) (lf 1122313) (lf 1122313)) (node (lf 16577388711) (lf 1126027458379579412) (lf 16577388711) (lf 16577388711)) (lf 14564368585) (lf 3424567)) (node (node (lf 7674566190327676371080) (lf 7231889363602151653384) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 401441) (lf 9076545771971115532324) (lf 401441) (lf 401441)) (lf 942187) (lf 3539321)) (node (node (lf 98967590576260) (lf 8560181039900245147660) (lf 98967590576260) (lf 98967590576260)) (node (lf 8560262142083443769480) (lf 9224317901636362715206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8255332435) (lf 9150485864056349065240)) (node (node (lf 11611185293) (lf 8560235084195285319694) (lf 11611185293) (lf 11611185293)) (lf 14027432137) (lf 16980549821) (lf 9372026940224896368670))) (node (node (node (lf 7379454317793297612932) (lf 2105370) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524441) (lf 882796790993436698) (lf 12416524441) (lf 12416524441)) (lf 999920078253867210) (lf 3227975)) (node (node (lf 100066162573446) (lf 9002956938666584981512) (lf 100066162573446) (lf 100066162573446)) (node (lf 1459212463857270853) (lf 107763280150566) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1621361843598065704) (lf 3506559)) (node (node (lf 57727112241189) (lf 9076897039547911536652) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 9003056058540317540434) (lf 44535388921925) (lf 44535388921925)) (lf 69826975031351) (lf 7600815248872875294748)) (node (node (lf 855780697969049742) (lf 115454224056340) (lf 855780697969049742) (lf 855780697969049742)) (lf 1744981) (lf 1056881) (lf 9298059825442386935848))) (node (node (node (lf 112711552966797) (lf 78074452492296) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 945863679390810138) (lf 8389107741) (lf 8389107741)) (lf 16980353229) (lf 3539285)) (node (node (lf 6107160603) (lf 76967558938636) (lf 6107160603) (lf 6107160603)) (node (lf 118211393167559) (lf 7453376411968333201450) (lf 118211393167559) (lf 118211393167559)) (lf 8255266859) (lf 7600815242275805528080)) (node (node (lf 128105521160329) (lf 891790796242763790) (lf 128105521160329) (lf 128105521160329)) (lf 14832738445) (lf 113643749955258445145505848) (lf 7896107269240841109532)) (node (node (lf 16174686381) (lf 1107976775717404692) (lf 16174686381) (lf 16174686381)) (lf 1098999269653364932) (lf 3244303) (lf 9372080988917983051816)))) (node (node (node (node (lf 13221798021) (lf 8855392018564662329398) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508519) (lf 1126008766681628692) (lf 65424767508519) (lf 65424767508519)) (lf 9076798002144061571270) (lf 3211559)) (node (node (lf 7600842263877932630150) (lf 1044909887320178696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819325103) (lf 1099005860212703258) (lf 12819325103) (lf 12819325103)) (lf 778333) (lf 3285391)) (node (node (lf 1319069) (lf 90169349013516) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 9076843027138708570180) (lf 119310502125705) (lf 119310502125705)) (lf 13577380161131920359472) (lf 7527028270378879615000)) (node (node (lf 1053944579064422538) (lf 9224254820455253835790) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 999912930287337614) (lf 1144052860663447738) (lf 8855193846986918133790))) (node (node (node (lf 40134926082057) (lf 9372026969911710318676) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655849) (lf 1108019656671526932) (lf 3825655849) (lf 3825655849)) (lf 14564270233) (lf 3375425)) (node (node (lf 221205) (lf 9076563770976462258184) (lf 221205) (lf 221205)) (node (lf 1564857) (lf 9224254832549881741348) (lf 1564857) (lf 1564857)) (lf 1925315) (lf 3375485)) (node (node (lf 161631833489447) (lf 9224263826554996965388) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486246156383649867) (lf 9076897071433748742214) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 66528305913909) (lf 8855401009271242670104)) (node (node (lf 25841409253391) (lf 9224317870850037137422) (lf 25841409253391) (lf 25841409253391)) (lf 14027399313) (lf 14093889002893577273406) (lf 7822203205952626606120))) (node (node (node (lf 11476770955) (lf 630578715964833800) (lf 11476770955) (lf 11476770955)) (node (lf 67623924883483) (lf 11140382746) (lf 67623924883483) (lf 67623924883483)) (lf 1126021967331868874) (lf 3539273)) (node (node (lf 117659959279750) (lf 9224416946743304585224) (lf 117659959279750) (lf 117659959279750)) (node (lf 117111747322053) (lf 111061815083046) (lf 117111747322053) (lf 117111747322053)) (lf 136904835915977) (lf 7379382255796850196496)) (node (node (lf 97318121824421) (lf 765690004797292558) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432139) (lf 137453047332946) (lf 14027432139) (lf 14027432139)) (lf 140204444672183) (lf 6641602571436743295004)) (node (node (lf 3288719401) (lf 137447140966420) (lf 3288719401) (lf 3288719401)) (lf 64327135043605) (lf 2105585) (lf 8855364989270316662824))) (node (node (node (lf 7527046286980976582794) (lf 738665108095533064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16980091067) (lf 1107993268392067098) (lf 16980091067) (lf 16980091067)) (lf 6376087583) (lf 3375457)) (node (node (lf 85837127663781805736230924) (lf 909804095509004300) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486430125394151096454) (lf 9224281857446180896810) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1925291) (lf 9297978747454954586128)) (node (node (lf 8560118005452542083208) (lf 1098956382188814350) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 52232104534087) (lf 136905775456473) (lf 7822347314543632957468)) (node (node (lf 12550856885) (lf 11408850964) (lf 12550856885) (lf 12550856885)) (lf 12618104422856315822162) (lf 3490065) (lf 9298059828740921819182))))) (node (node (node (node (node (lf 1138821) (lf 9371900848231422787630) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1044942872669356052) (lf 1482805) (lf 1482805)) (lf 14564384967) (lf 3522841)) (node (node (lf 43432789811215) (lf 945830694041583624) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 13288128538) (lf 16980091053) (lf 16980091053)) (lf 6375989279) (lf 3514795)) (node (node (lf 10551960982613844549658) (lf 1107962482066096140) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 40136939708425) (lf 137450362978346) (lf 40136939708425) (lf 40136939708425)) (lf 16175161517) (lf 9298086833846011674640)) (node (node (lf 10994736881380318609451) (lf 91268994875406) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 114912858300559) (lf 9445854497302812229816) (lf 8855392004271011168284))) (node (node (node (lf 13355786375) (lf 9372080996614564446262) (lf 13355786375) (lf 13355786375)) (node (lf 1515703) (lf 1044950569250865172) (lf 1515703) (lf 1515703)) (lf 8120901717) (lf 3522857)) (node (node (lf 9346855575561) (lf 90169080578056) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325175) (lf 16778215450) (lf 17114325175) (lf 17114325175)) (lf 1827037) (lf 3539313)) (node (node (lf 160532187643941) (lf 9076545758776975998988) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595131529) (lf 9224471022924181962820) (lf 128106595131529) (lf 128106595131529)) (lf 132506789224625) (lf 7822194189957278826520)) (node (node (lf 103915460059301) (lf 9076689875064563744782) (lf 103915460059301) (lf 103915460059301)) (lf 7583965257) (lf 14020102025499227422780) (lf 7600896314765679738910))) (node (node (node (lf 92919001325701) (lf 945833992576573454) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416639157) (lf 945846087204503578) (lf 12416639157) (lf 12416639157)) (lf 67626072629275) (lf 3178821)) (node (node (lf 5704687637) (lf 7748524298456525225992) (lf 5704687637) (lf 5704687637)) (node (lf 9445588753034933305504) (lf 127554355527716) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16577781959) (lf 3506557)) (node (node (lf 819750800968704134) (lf 9224317869750525509644) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416439435) (lf 9224317903835385970762) (lf 120410416439435) (lf 120410416439435)) (lf 138555110105268) (lf 7822131141761518780444)) (node (node (lf 96218744414351) (lf 9076897040647423164430) (lf 96218744414351) (lf 96218744414351)) (lf 7718264915) (lf 1153061709118619838) (lf 8855256902879259574312))) (node (node (node (lf 909820592747806859) (lf 76974940848136) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12819325099) (lf 945849385739436058) (lf 12819325099) (lf 12819325099)) (lf 14832853205) (lf 3342667)) (node (node (lf 12416393353) (lf 9224470989938833129480) (lf 12416393353) (lf 12416393353)) (node (lf 954873085387358340) (lf 137450094542886) (lf 954873085387358340) (lf 954873085387358340)) (lf 1117024664621465800) (lf 7822122127965194256400)) (node (node (lf 101716168335497) (lf 1044913185855012878) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832738507) (lf 135255500439656) (lf 14832738507) (lf 14832738507)) (lf 1144050661371723990) (lf 9297942725255005323292)) (node (node (lf 7583703057) (lf 1107975676205760532) (lf 7583703057) (lf 7583703057)) (lf 134705007206611) (lf 3514795) (lf 9298113868637915480104)))) (node (node (node (node (lf 1597579) (lf 9372026949020989390894) (lf 1597579) (lf 1597579)) (node (lf 12685058213) (lf 1126007667169984532) (lf 12685058213) (lf 12685058213)) (lf 135804116164807) (lf 3522847)) (node (node (lf 96216999387275) (lf 1107960283042840584) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228309039) (lf 13556596762) (lf 4228309039) (lf 4228309039)) (lf 17114587355) (lf 3260771)) (node (node (lf 122608365592719) (lf 891789696731136012) (lf 122608365592719) (lf 122608365592719)) (node (lf 99135754527527676485877768) (lf 9224263857341322543172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 138554573144268) (lf 9298239956233342550032)) (node (node (lf 102816082665643) (lf 9076563774274997141518) (lf 102816082665643) (lf 102816082665643)) (lf 122609439694991) (lf 114248065300118170422165562) (lf 9372026939125384740892))) (node (node (node (lf 1368199) (lf 9298239987019668127816) (lf 1368199) (lf 1368199)) (node (lf 1564855) (lf 1126015363751493652) (lf 1564855) (lf 1564855)) (lf 14564384969) (lf 3309867)) (node (node (lf 79724190736521) (lf 91268592222216) (lf 79724190736521) (lf 79724190736521)) (node (lf 516129) (lf 7231871364596804927524) (lf 516129) (lf 516129)) (lf 1810641) (lf 3252619)) (node (node (lf 98967590600869) (lf 107761535320076) (lf 98967590600869) (lf 98967590600869)) (node (lf 7969930299079227113608) (lf 9224281872839343685702) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7852679251) (lf 8855256894083166552088)) (node (node (lf 11879686309) (lf 111060204470286) (lf 11879686309) (lf 11879686309)) (lf 14027448521) (lf 16980599005) (lf 9298122870339612098590))) (node (node (node (lf 6198790635083801870468) (lf 115454224113690) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416622761) (lf 1107975676205760538) (lf 12416622761) (lf 12416622761)) (lf 138003676356819) (lf 3342661)) (node (node (lf 46732801187861) (lf 9076707886164538376200) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 137449960325156) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 3408255)) (node (node (lf 1035927981531652230) (lf 134149814779916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 137452510462026) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66528440377431) (lf 9371657643955939688476)) (node (node (lf 855780697969082534) (lf 91262015455252) (lf 855780697969082534) (lf 855780697969082534)) (lf 117661972979906) (lf 1056895) (lf 7822320299542938452008))) (node (node (node (lf 95117487743109) (lf 7231763262812585050120) (lf 95117487743109) (lf 95117487743109)) (node (lf 1126004373065261226) (lf 1107978974740693018) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 14832804045) (lf 3424597)) (node (node (lf 2080612379) (lf 7748272099076415275020) (lf 2080612379) (lf 2080612379)) (node (lf 179225630408775) (lf 7305793452179133595690) (lf 179225630408775) (lf 179225630408775)) (lf 1117024664621220008) (lf 6198817656675055681552)) (node (node (lf 128105521160357) (lf 1125977980355641358) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432077) (lf 9224480056511715786868) (lf 14027432077) (lf 14027432077)) (lf 1144050110474928310) (lf 9297978754052024352796)) (node (node (lf 16174686383) (lf 1044926379994693652) (lf 16174686383) (lf 16174686383)) (lf 990910679573217476) (lf 3293449) (lf 9371909852132142661672)))) (node (node (node (node (lf 13221568645) (lf 8855364996966898057270) (lf 13221568645) (lf 13221568645)) (node (lf 134702859460773) (lf 13288128532) (lf 134702859460773) (lf 134702859460773)) (lf 14967038151) (lf 3309861)) (node (node (lf 96217938911371) (lf 882780298318921736) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523341871) (lf 1108000964973576218) (lf 8523341871) (lf 8523341871)) (lf 14967038111) (lf 3211625)) (node (node (lf 270361) (lf 1098955282677186572) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 9076743947946906239044) (lf 110514274869385) (lf 110514274869385)) (lf 138554572898476) (lf 6420178589958019465240)) (node (node (lf 1053944579064430763) (lf 107761669537806) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 936862535504150670) (lf 140204578791611) (lf 7600815249972386922526))) (node (node (node (lf 22541666230281) (lf 9298239990318203011150) (lf 22541666230281) (lf 22541666230281)) (node (lf 2023607) (lf 16375513108) (lf 2023607) (lf 2023607)) (lf 16711885013) (lf 3522871)) (node (node (lf 7674638256168252850316) (lf 7453250292487068925960) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1056817) (lf 7231889378995314442276) (lf 1056817) (lf 1056817)) (lf 23757471850) (lf 3187075)) (node (node (lf 1368103) (lf 108861046964236) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 127556637229126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2007157) (lf 9298059816646293913624)) (node (node (lf 12684992653) (lf 115458251046926) (lf 12684992653) (lf 12684992653)) (lf 16174948557) (lf 139104664395965) (lf 9372080983420424912926))) (node (node (node (lf 7379454317793767399558) (lf 137447141023770) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16711622825) (lf 891803990382395418) (lf 16711622825) (lf 16711622825)) (lf 1126021967399051474) (lf 3293511)) (node (node (lf 117658348617862) (lf 9076743914961557405704) (lf 117658348617862) (lf 117658348617862)) (node (lf 178125984563269) (lf 9076680881059448520742) (lf 178125984563269) (lf 178125984563269)) (lf 136905372803303) (lf 3539327)) (node (node (lf 57727112241161) (lf 9224470992137856385036) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688581) (lf 9224416987425234813010) (lf 51132458688581) (lf 51132458688581)) (lf 13798705064518622036022) (lf 7822176177757792567324)) (node (node (lf 855780147877691534) (lf 127550328356884) (lf 855780147877691534) (lf 855780147877691534)) (lf 64327135158341) (lf 2105599) (lf 9371846801737359360040))) (node (node (node (lf 6346382602072256233604) (lf 9076437670186895654920) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107381) (lf 1044942872669356058) (lf 12685107381) (lf 12685107381)) (lf 14832738461) (lf 3359063)) (node (node (lf 15944730714125) (lf 747674506507747340) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 108863060230186) (lf 127007486189767) (lf 127007486189767)) (lf 7181262891) (lf 7822176171160722800656)) (node (node (lf 6789194545579406164104) (lf 945833992576516110) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8117504253868195217548) (lf 113643749955257345633878072) (lf 8855337961075482624028)) (node (node (lf 11879653521) (lf 882798990016725012) (lf 11879653521) (lf 11879653521)) (lf 1098999269854716100) (lf 3293455) (lf 7822230229749414133804)))) (node (node (node (node (lf 882795696314450053) (lf 9298113876334496874550) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1396149973103861798) (lf 945866977925742612) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5973401685) (lf 3227943)) (node (node (lf 7600842271574581174410) (lf 9127018504) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819325087) (lf 1108013059601661978) (lf 12819325087) (lf 12819325087)) (lf 778329) (lf 3375473)) (node (node (lf 1319065) (lf 9224110704167666089996) (lf 1319065) (lf 1319065)) (node (lf 128106595147913) (lf 134153572876356) (lf 128106595147913) (lf 128106595147913)) (lf 13577380161131920359472) (lf 7822176175558769311768)) (node (node (lf 1417261) (lf 7748524301755060109326) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 1135045110511911098) (lf 9297915704756752678942))) (node (node (node (lf 1188989886728896521) (lf 9372081013107238862932) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825655833) (lf 1126034055449444372) (lf 3825655833) (lf 3825655833)) (lf 16711884953) (lf 3440961)) (node (node (lf 679957) (lf 9224137723566407106568) (lf 679957) (lf 679957)) (node (lf 1564849) (lf 9076689887159191650340) (lf 1564849) (lf 1564849)) (lf 15705358530) (lf 3391869)) (node (node (lf 161631833538599) (lf 7748542315054057996300) (lf 161631833538599) (lf 161631833538599)) (node (lf 1486246157188956235) (lf 9224471024023693590598) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 13724918087124272185396) (lf 9298239960631389061144)) (node (node (lf 97318524510375) (lf 127552879132686) (lf 97318524510375) (lf 97318524510375)) (lf 16174948497) (lf 14093889002893308837950) (lf 9297942731852075089960))) (node (node (node (lf 13624254603) (lf 630578716367486984) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751533025091610) (lf 1098969576328445978) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 6241820749) (lf 3162443)) (node (node (lf 1253401) (lf 134149546344456) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 115459861659686) (lf 112713432342661) (lf 112713432342661)) (lf 136904835915945) (lf 7526956208386795044880)) (node (node (lf 101716168335525) (lf 882783596853755918) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082829) (lf 9076897078030818508882) (lf 114912724082829) (lf 114912724082829)) (lf 136905775440087) (lf 7822194192156302082076)) (node (node (lf 7583703087) (lf 747687700647411732) (lf 7583703087) (lf 7583703087)) (lf 102762974726248130400632852) (lf 3252619) (lf 9298086847040151207976))) (node (node (node (lf 7527046286980775231620) (lf 747672307484491784) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685058221) (lf 1126007667169984538) (lf 12685058221) (lf 12685058221)) (lf 6376054863) (lf 3408225)) (node (node (lf 103364831715468) (lf 945832893064839180) (lf 103364831715468) (lf 103364831715468)) (node (lf 8486466154191170060422) (lf 127554758180906) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16846250187) (lf 7822320286348798918672)) (node (node (lf 8560118009301034123400) (lf 1107963581577773070) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 43435743043599) (lf 136905775456441) (lf 7896134290838605381660)) (node (node (lf 12483739828) (lf 1098971775351734292) (lf 12483739828) (lf 12483739828)) (lf 12618104422856315822150) (lf 3522833) (lf 9298086850338686091310))))) (node (node (node (node (node (lf 1597573) (lf 9298122879135705120814) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 13153894420) (lf 64324987297813) (lf 64324987297813)) (lf 122609976631495) (lf 3490077)) (node (node (lf 43433863553039) (lf 1044909887320129544) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091037) (lf 1098987168514752538) (lf 16980091037) (lf 16980091037)) (lf 8523603999) (lf 3162467)) (node (node (lf 10551960982613844549646) (lf 1125976880844013580) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259986953) (lf 7748524331441874059332) (lf 57729259986953) (lf 57729259986953)) (lf 16980517069) (lf 8855391997673941401616)) (node (node (lf 1342130966160048171) (lf 7453250295785603809294) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 114912858267791) (lf 9445854497302006923448) (lf 9371900838335818137628))) (node (node (node (lf 1171591) (lf 9298086864632337252424) (lf 1171591) (lf 1171591)) (node (lf 16577405111) (lf 14093533204) (lf 16577405111) (lf 16577405111)) (lf 5973385241) (lf 3162411)) (node (node (lf 82209907429036952849072140) (lf 9076536749378697986056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819226783) (lf 1108019656671526938) (lf 12819226783) (lf 12819226783)) (lf 1827033) (lf 3178869)) (node (node (lf 160532187676709) (lf 9224119711366920847372) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107132035209) (lf 9224480030123436720196) (lf 128107132035209) (lf 128107132035209)) (lf 1153054011328954544) (lf 7600842268271616311320)) (node (node (lf 11611234469) (lf 9224263827654508593166) (lf 11611234469) (lf 11611234469)) (lf 5436416017) (lf 14020102025498824769596) (lf 8855337962174994251806))) (node (node (node (lf 110511187370117) (lf 945833995731091470) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416639145) (lf 1044925280483049498) (lf 12416639145) (lf 12416639145)) (lf 121510733439179) (lf 3195205)) (node (node (lf 29139004497941) (lf 108860778528776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1614019) (lf 9076843009546522525732) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 3539325)) (node (node (lf 1035927981531660455) (lf 127552744914956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8634058124478226456770) (lf 127556905664586) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 136355885252788) (lf 7895918118056491204636)) (node (node (lf 105015105904783) (lf 9224470993237368012814) (lf 105015105904783) (lf 105015105904783)) (lf 12470512453668972429395) (lf 9445881521099733975230) (lf 9297978760649094119464))) (node (node (node (lf 1155085) (lf 9076428662987640897544) (lf 1155085) (lf 1155085)) (node (lf 16845889723) (lf 1044928579017981978) (lf 16845889723) (lf 16845889723)) (lf 14832853197) (lf 3359055)) (node (node (lf 14563877001) (lf 9224479997138087886856) (lf 14563877001) (lf 14563877001)) (node (lf 954875284410613892) (lf 9076897053841562697766) (lf 954875284410613892) (lf 954875284410613892)) (lf 1117024664621465768) (lf 7895909104260166680592)) (node (node (lf 97318121808009) (lf 9529622542) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793849485) (lf 137454523727976) (lf 121509793849485) (lf 121509793849485)) (lf 1144050661371723958) (lf 7379517370382741323804)) (node (node (lf 11879702701) (lf 882796790993436692) (lf 11879702701) (lf 11879702701)) (lf 134704470319301) (lf 3547567) (lf 9371900844932887904296)))) (node (node (node (node (lf 106661890015364) (lf 9372080992216517935150) (lf 106661890015364) (lf 106661890015364)) (node (lf 16443220149) (lf 909835981346619412) (lf 16443220149) (lf 16443220149)) (lf 14430134471) (lf 3178789)) (node (node (lf 113809185431691) (lf 1125974681820758024) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228309023) (lf 1044950569250865178) (lf 4228309023) (lf 4228309023)) (lf 14967070879) (lf 3309923)) (node (node (lf 999903581619609742) (lf 945832893064888332) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455614661) (lf 111063828348996) (lf 114912455614661) (lf 114912455614661)) (lf 138554573144236) (lf 6346382606463792283672)) (node (node (lf 96218878664843) (lf 9224137726864941989902) (lf 96218878664843) (lf 96218878664843)) (lf 122609439662223) (lf 114248139087094465260372026) (lf 9372080982320913285148))) (node (node (node (lf 1630343) (lf 8855392031758801862734) (lf 1630343) (lf 1630343)) (node (lf 16577454263) (lf 15570108436) (lf 16577454263) (lf 16577454263)) (lf 16711885015) (lf 3326251)) (node (node (lf 114908697059465) (lf 9076545756577952743432) (lf 114908697059465) (lf 114908697059465)) (node (lf 466993) (lf 91270471270436) (lf 466993) (lf 466993)) (lf 1777873) (lf 3408249)) (node (node (lf 94569275629700) (lf 7453376395475658784780) (lf 94569275629700) (lf 94569275629700)) (node (lf 8560226109437932765320) (lf 115462009143366) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8255365235) (lf 7822320290746845429784)) (node (node (lf 11879686285) (lf 9076707889463073259534) (lf 11879686285) (lf 11879686285)) (lf 16174948559) (lf 16980598973) (lf 9371909846634584522782))) (node (node (node (lf 7379382255801213173892) (lf 115457378631706) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416622745) (lf 1125990074983677978) (lf 12416622745) (lf 12416622745)) (lf 138003676356811) (lf 3162439)) (node (node (lf 14429708441) (lf 9224281838754483224584) (lf 14429708441) (lf 14429708441)) (node (lf 1613893) (lf 93469628776486) (lf 1613893) (lf 1613893)) (lf 62129453998121) (lf 3441023)) (node (node (lf 1384489) (lf 135249326424076) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 9224480033421971603530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69827109511223) (lf 6715371533333206204444)) (node (node (lf 792729753094504590) (lf 93461307146260) (lf 792729753094504590) (lf 792729753094504590)) (lf 119860996235458) (lf 1056893) (lf 7896107275837910876200))) (node (node (node (lf 112711552868493) (lf 7305550239107557474312) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124077) (lf 1125993373518610458) (lf 4094124077) (lf 4094124077)) (lf 16980353237) (lf 3473749)) (node (node (lf 3959660571) (lf 8559928838321111941132) (lf 3959660571) (lf 3959660571)) (node (lf 179226167279687) (lf 107763548586026) (lf 179226167279687) (lf 179226167279687)) (lf 1925227) (lf 7379454313390888255504)) (node (node (lf 128104447385737) (lf 765690004797341710) (lf 128104447385737) (lf 128104447385737)) (lf 14832738501) (lf 2039929) (lf 9371765730346996776988)) (node (node (lf 11879686313) (lf 11140382740) (lf 11879686313) (lf 11879686313)) (lf 1098999269854716114) (lf 3326217) (lf 9298239969427482083368)))) (node (node (node (node (lf 11074117765) (lf 9298086854736732602422) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675520925860) (lf 1098987168514752532) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16577716439) (lf 3326245)) (node (node (lf 113811198828687) (lf 891787497707880456) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341855) (lf 1126015363751493658) (lf 8523341855) (lf 8523341855)) (lf 17114587343) (lf 3309929)) (node (node (lf 270353) (lf 1107962482066145292) (lf 270353) (lf 270353)) (node (lf 114912455614601) (lf 9224317900536851087428) (lf 114912455614601) (lf 114912455614601)) (lf 1974385) (lf 7600770210677578252312)) (node (node (lf 1053937981860438154) (lf 9002893891570336563214) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 999913480378728590) (lf 140204578660539) (lf 7822176178857304195102))) (node (node (node (lf 40133852274697) (lf 9372081009808703979598) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292327) (lf 16509747220) (lf 12819292327) (lf 12819292327)) (lf 14564368537) (lf 3506491)) (node (node (lf 7674638256168252850312) (lf 93467615510536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 96718788214909369626001440) (lf 93469494558756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1925351) (lf 3219847)) (node (node (lf 30239724216359) (lf 9002902897670079692812) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 135253218738246) (lf 1663051) (lf 1663051)) (lf 64329148440629) (lf 9371846792941266337816)) (node (node (lf 6936768500368374268044) (lf 9002956941965119864846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027432081) (lf 9445872513900345000124) (lf 6715398561528040243240))) (node (node (node (lf 7379454317793767399556) (lf 137447611514906) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16711622809) (lf 945847186716147738) (lf 16711622809) (lf 16711622809)) (lf 1126021967399051466) (lf 3342663)) (node (node (lf 117659959279768) (lf 9224317867551502254088) (lf 117659959279768) (lf 117659959279768)) (node (lf 178126521434181) (lf 9224254833649393369126) (lf 178126521434181) (lf 178126521434181)) (lf 132506789404873) (lf 5829855753602429288464)) (node (node (lf 57727112224777) (lf 9224479999337111142412) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 134154512400466) (lf 42336231399437) (lf 42336231399437)) (lf 140204444672231) (lf 9297915703657241051164)) (node (node (lf 1450033) (lf 213012) (lf 1450033) (lf 1450033)) (lf 46734814781461) (lf 2105597) (lf 7822347321140702724136))) (node (node (node (lf 7526974222789667537028) (lf 9224011622776840503304) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107373) (lf 13153894426) (lf 12685107373) (lf 12685107373)) (lf 16980353181) (lf 3424599)) (node (node (lf 33537051025421) (lf 882782497342128140) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466157489772093634) (lf 9076689890457726533674) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056427) (lf 8855193839290336739344)) (node (node (lf 8560118009301034123428) (lf 1044913185855062030) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1695823) (lf 136905775554793) (lf 9298059818845317169180)) (node (node (lf 16174686377) (lf 891806189405683732) (lf 16174686377) (lf 16174686377)) (lf 1761367) (lf 3440913) (lf 7822239238048180518958)))) (node (node (node (node (lf 9597689991) (lf 9371900852629469298742) (lf 9597689991) (lf 9597689991)) (node (lf 1396180759832100919) (lf 1044946171204288532) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 5973401673) (lf 3309863)) (node (node (lf 7600842271574581174406) (lf 1098953083653931016) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 17114325179) (lf 1126027458379579418) (lf 17114325179) (lf 17114325179)) (lf 778273) (lf 3408241)) (node (node (lf 1319057) (lf 8560036924712169029644) (lf 1319057) (lf 1319057)) (node (lf 128107132035269) (lf 135253084520516) (lf 128107132035269) (lf 128107132035269)) (lf 16175145169) (lf 8855193843688383250456)) (node (node (lf 24741897609229) (lf 8560181040999756775438) (lf 24741897609229) (lf 24741897609229)) (lf 5436465225) (lf 1144052309766652090) (lf 9371729702649489375262))) (node (node (node (lf 1188989886728962057) (lf 9298239994716249522262) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639543) (lf 1126035154961088532) (lf 8120639543) (lf 8120639543)) (lf 9150562459341049888920) (lf 3473729)) (node (node (lf 679963) (lf 7748515291257270468616) (lf 679963) (lf 679963)) (node (lf 1548473) (lf 9224263839749136498724) (lf 1548473) (lf 1548473)) (lf 16577798375) (lf 3416479)) (node (node (lf 100617059377319) (lf 111060070252556) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486246157188972619) (lf 9224480031222948347974) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 136905641074869) (lf 9372080980121890029592)) (node (node (lf 97318524510351) (lf 134149948997646) (lf 97318524510351) (lf 97318524510351)) (lf 1728595) (lf 140204578889951) (lf 9371729708147047514152))) (node (node (node (lf 11476787339) (lf 7305541231908302716936) (lf 11476787339) (lf 11476787339)) (node (lf 12685107371) (lf 1107976775717404698) (lf 12685107371) (lf 12685107371)) (lf 8389369941) (lf 3195211)) (node (node (lf 10330573028833030774804) (lf 135249057988616) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 117111747289221) (lf 127554489745446) (lf 117111747289221) (lf 117111747289221)) (lf 136905372803273) (lf 7600743184681767469072)) (node (node (lf 92919941079177) (lf 891790796242714638) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849541) (lf 9224471030620763357266) (lf 121509793849541) (lf 121509793849541)) (lf 136905775440055) (lf 7822203199355556839452)) (node (node (lf 3288702993) (lf 945846087204503572) (lf 3288702993) (lf 3288702993)) (lf 119311307530437) (lf 3318163) (lf 9371873823335123632168))) (node (node (node (lf 7527046286980976582788) (lf 765686706262409224) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058205) (lf 909835981346619418) (lf 12685058205) (lf 12685058205)) (lf 8523604055) (lf 3440993)) (node (node (lf 120958896832669) (lf 1044912086343385100) (lf 120958896832669) (lf 120958896832669)) (node (lf 8486466157489704943750) (lf 9003056036550084984874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846250155) (lf 8855337954478412857360)) (node (node (lf 8560118009301034107016) (lf 1125977980355690510) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12322848423588720623630) (lf 136905641238745) (lf 8855364982673246896156)) (node (node (lf 1491124) (lf 1107978974740693012) (lf 1491124) (lf 1491124)) (lf 119311441748167) (lf 3358995) (lf 9371873826633658515502))))) (node (node (node (node (node (lf 1138823) (lf 9371909855430677545006) (lf 1138823) (lf 1138823)) (node (lf 12416622757) (lf 1098986069003108372) (lf 12416622757) (lf 12416622757)) (lf 135804653068499) (lf 3359007)) (node (node (lf 43433863667727) (lf 9126969352) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 1107994367903711258) (lf 1564735) (lf 1564735)) (lf 14967070935) (lf 3195235)) (node (node (lf 12819095695) (lf 747674506507796492) (lf 12819095695) (lf 12819095695)) (node (lf 57730333745221) (lf 108864805060676) (lf 57730333745221) (lf 57730333745221)) (lf 16174915757) (lf 9298113855443775946768)) (node (node (lf 1342130966965354539) (lf 8560054940210190172174) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 122609439695047) (lf 9445854496202495295672) (lf 8855401011470265925660))) (node (node (node (lf 11208351879) (lf 8855392028460266979400) (lf 11208351879) (lf 11208351879)) (node (lf 12416639143) (lf 1098993765584617492) (lf 12416639143) (lf 12416639143)) (lf 5973286937) (lf 3195179)) (node (node (lf 82209907429036952849072136) (lf 9224110701968642834440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325167) (lf 1126034055449444378) (lf 17114325167) (lf 17114325167)) (lf 1827025) (lf 3342709)) (node (node (lf 99517413531813) (lf 9002776796880513089548) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906121) (lf 111063962566726) (lf 128107668906121) (lf 128107668906121)) (lf 7986913395) (lf 8855220865286147522584)) (node (node (lf 12684992683) (lf 7748542316153569624078) (lf 12684992683) (lf 12684992683)) (lf 7583965201) (lf 16980599029) (lf 9371873817837565493278))) (node (node (node (lf 92919001391241) (lf 1318932) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639129) (lf 11006148634) (lf 12416639129) (lf 12416639129)) (lf 138003542139091) (lf 3227973)) (node (node (lf 46731190542357) (lf 7748542312855034740744) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630403) (lf 134151425392676) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 3359103)) (node (node (lf 1035923583082487942) (lf 9003056020057410568204) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8043708269824413548682) (lf 134153975529546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 138554908508340) (lf 8855148809891132719132)) (node (node (lf 105015105872015) (lf 9224480000436622770190) (lf 105015105872015) (lf 105015105872015)) (lf 120410953392339) (lf 1153061709118423230) (lf 9371765736944066543656))) (node (node (node (lf 1207006484530167821) (lf 639585915219591176) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 138001528610987) (lf 11408850970) (lf 138001528610987) (lf 138001528610987)) (lf 16980353243) (lf 3277139)) (node (node (lf 119309428007049) (lf 639588114242846732) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630279) (lf 9224471006431507546150) (lf 1630279) (lf 1630279)) (lf 1080992019110232232) (lf 8855139796094808195088)) (node (node (lf 128104984289445) (lf 1098956382188765198) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980237) (lf 9224471042715391262824) (lf 13758980237) (lf 13758980237)) (lf 1144050661371592886) (lf 7822239228152575868956)) (node (node (lf 11879702697) (lf 891803990382395412) (lf 11879702697) (lf 11879702697)) (lf 134704738771141) (lf 3178761) (lf 8855401018067335692328)))) (node (node (node (node (lf 9463472261) (lf 9298059833138968330294) (lf 9463472261) (lf 9463472261)) (node (lf 16443154597) (lf 945864778902454292) (lf 16443154597) (lf 16443154597)) (lf 16577650899) (lf 3195173)) (node (node (lf 113809185431687) (lf 747672307484540936) (lf 113809185431687) (lf 113809185431687)) (node (lf 8523341879) (lf 14093533210) (lf 8523341879) (lf 8523341879)) (lf 14967038159) (lf 3342691)) (node (node (lf 270367) (lf 1044912086343434252) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 115461874925636) (lf 119310502125765) (lf 119310502125765)) (lf 131957100478636) (lf 7379400274593406222360)) (node (node (lf 102816082649227) (lf 7748515294555805351950) (lf 102816082649227) (lf 102816082649227)) (lf 999913480378728646) (lf 139105067032763) (lf 6420223629252828135454))) (node (node (node (lf 13356032135) (lf 9298122896727891165262) (lf 13356032135) (lf 13356032135)) (node (lf 1499303) (lf 1108013059601661972) (lf 1499303) (lf 1499303)) (lf 14564384921) (lf 3359031)) (node (node (lf 114910844559497) (lf 9224119709167897591816) (lf 114910844559497) (lf 114910844559497)) (node (lf 1056825) (lf 9002758795676143108132) (lf 1056825) (lf 1056825)) (lf 9445732885817342951584) (lf 3449251)) (node (node (lf 98967322140804) (lf 7748524300655548481548) (lf 98967322140804) (lf 98967322140804)) (node (lf 8560262138234951729288) (lf 9002956972751445442630) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7986896979) (lf 8855337958876459368472)) (node (node (lf 12684992677) (lf 9224281842053018107918) (lf 12684992677) (lf 12684992677)) (lf 14027448465) (lf 16980549853) (lf 9298239963929923944478))) (node (node (node (lf 7379454313395251101828) (lf 1318938) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16711622837) (lf 765703198936973338) (lf 16711622837) (lf 16711622837)) (lf 138003407855819) (lf 3211591)) (node (node (lf 14429905055) (lf 115457848393736) (lf 14429905055) (lf 14429905055)) (node (lf 46734412161093) (lf 9076563787469136674854) (lf 46734412161093) (lf 46734412161093)) (lf 1621357445551554600) (lf 3473791)) (node (node (lf 22542605918217) (lf 137448349712396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 127557442535506) (lf 1679437) (lf 1679437)) (lf 65428660084791) (lf 7379454319987958022172)) (node (node (lf 855780697969082510) (lf 108856348983316) (lf 855780697969082510) (lf 855780697969082510)) (lf 119861130453186) (lf 1056889) (lf 8855337967672552390696))) (node (node (node (lf 112711552835717) (lf 8559928836122088685576) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074925) (lf 891820483057057818) (lf 4094074925) (lf 4094074925)) (lf 14832803997) (lf 3490133)) (node (node (lf 3959676955) (lf 78074720927756) (lf 3959676955) (lf 3959676955)) (node (lf 179226167328839) (lf 9076680883258471776298) (lf 179226167328839) (lf 179226167328839)) (lf 8255266891) (lf 7527028265980833103888)) (node (node (lf 128104984289417) (lf 882783596853805070) (lf 128104984289417) (lf 128104984289417)) (lf 13758931085) (lf 66528440393833) (lf 7600896313666168111132)) (node (node (lf 11879686289) (lf 1098969576328445972) (lf 11879686289) (lf 11879686289)) (lf 1098997070630109380) (lf 3293453) (lf 9372026945722454507560)))) (node (node (node (node (lf 13221601413) (lf 9371873831031705026614) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1107994367903711252) (lf 1499191) (lf 1499191)) (lf 16577650887) (lf 3162407)) (node (node (lf 7600770206283894702214) (lf 945830694041632776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819325111) (lf 15570108442) (lf 12819325111) (lf 12819325111)) (lf 17114587295) (lf 3342697)) (node (node (lf 1319071) (lf 1125976880844062732) (lf 1319071) (lf 1319071)) (node (lf 128107668906183) (lf 127556503011396) (lf 128107668906183) (lf 128107668906183)) (lf 1657395039200477232) (lf 7379454317788934766616)) (node (node (lf 1053944578930204810) (lf 9076680867865308987406) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 999913480378695822) (lf 1144052860663447770) (lf 7895963155152276619294))) (node (node (node (lf 40134926016521) (lf 9298239993616737894484) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577388711) (lf 16778215444) (lf 16577388711) (lf 16577388711)) (lf 16711885001) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 9002776794681489833992) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564861) (lf 107763145932836) (lf 1564861) (lf 1564861)) (lf 1892547) (lf 3244411)) (node (node (lf 161631296618535) (lf 9076689873965052117004) (lf 161631296618535) (lf 161631296618535)) (node (lf 58829979623499) (lf 137452242026566) (lf 58829979623499) (lf 58829979623499)) (lf 68727597867093) (lf 8855364980474223640600)) (node (node (lf 1433647) (lf 9076743918260092289038) (lf 1433647) (lf 1433647)) (lf 16174948553) (lf 115457138711704186634616894) (lf 7379481348182792060968))) (node (node (node (lf 9597722763) (lf 5239505895649074839560) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 1044926379994693658) (lf 1531963) (lf 1531963)) (lf 1126020867820241098) (lf 3490121)) (node (node (lf 117659959230598) (lf 127552476479496) (lf 117659959230598) (lf 117659959230598)) (node (lf 178126521466949) (lf 108862791794726) (lf 178126521466949) (lf 178126521466949)) (lf 132506789404841) (lf 6420151563962208682000)) (node (node (lf 89464347826477860678582280) (lf 78067070566414) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082885) (lf 135254024044626) (lf 114912724082885) (lf 114912724082885)) (lf 140204444672215) (lf 9371702679952213475356)) (node (node (lf 3288719405) (lf 135247849275412) (lf 3288719405) (lf 3288719405)) (lf 48933972254741) (lf 2105593) (lf 7896134297435675148328))) (node (node (node (lf 7527046280383705464964) (lf 74768535683080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107357) (lf 1098986069003108378) (lf 12685107357) (lf 12685107357)) (lf 1826911) (lf 3318163)) (node (node (lf 33537050976269) (lf 891789696731086860) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 111062083518506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1925323) (lf 9297942718657935556624)) (node (node (lf 8560081976655523119240) (lf 9529671694) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535523106831) (lf 136905775554777) (lf 9371846795140289593372)) (node (node (lf 16174686353) (lf 1044928579017981972) (lf 16174686353) (lf 16174686353)) (lf 65426781003847) (lf 3457297) (lf 8855337970971087274030)))) (node (node (node (node (lf 1122439) (lf 9298239977124063477814) (lf 1122439) (lf 1122439)) (node (lf 11437512784544570728486) (lf 13556596756) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 8120901719) (lf 3326247)) (node (node (lf 7600842271574514024582) (lf 1107960283042889736) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292335) (lf 16375513114) (lf 12819292335) (lf 12819292335)) (lf 663585) (lf 3457393)) (node (node (lf 1351717) (lf 91268860657676) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 137452107808836) (lf 114912455598217) (lf 114912455598217)) (lf 16175145137) (lf 9297915701458217795608)) (node (node (lf 97318390292645) (lf 108861181181966) (lf 97318390292645) (lf 97318390292645)) (lf 7583965263) (lf 2072701) (lf 7822239229252087496734))) (node (node (node (lf 92918464454791) (lf 9372081014206750490710) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825639449) (lf 882795691481792538) (lf 3825639449) (lf 3825639449)) (lf 1794139) (lf 3522881)) (node (node (lf 150638596145172) (lf 107761266884616) (lf 150638596145172) (lf 150638596145172)) (node (lf 1548465) (lf 111061680865316) (lf 1548465) (lf 1548465)) (lf 15638257863) (lf 3441021)) (node (node (lf 127005875314855) (lf 115458116829196) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416455883) (lf 115462277578826) (lf 120410416455883) (lf 120410416455883)) (lf 139104664330421) (lf 6420178592157042720796)) (node (node (lf 97318524477583) (lf 135249460641806) (lf 97318524477583) (lf 97318524477583)) (lf 6107603027) (lf 140204578889919) (lf 7379517376979811090472))) (node (node (node (lf 13624270987) (lf 7748263089678137262088) (lf 13624270987) (lf 13624270987)) (node (lf 16845873339) (lf 882798990016725018) (lf 16845873339) (lf 16845873339)) (lf 6241820701) (lf 3244363)) (node (node (lf 10330573028833030774792) (lf 137448081276936) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 954875284611965122) (lf 9076843010646034153510) (lf 954875284611965122) (lf 954875284611965122)) (lf 132506789159081) (lf 7822104113566684741648)) (node (node (lf 128104447402149) (lf 909805195020632078) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980293) (lf 9224480037820018114642) (lf 13758980293) (lf 13758980293)) (lf 140204310323383) (lf 7895990175650529263644)) (node (node (lf 3288670225) (lf 1044925280483049492) (lf 3288670225) (lf 3288670225)) (lf 134704738771155) (lf 3350935) (lf 7896161319033439420456))) (node (node (node (lf 1171471) (lf 882780298318872584) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 945864778902454298) (lf 16980091061) (lf 16980091061)) (lf 6376054815) (lf 3473761)) (node (node (lf 990895282853224588) (lf 9395404812) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1646665) (lf 134151828045866) (lf 1646665) (lf 1646665)) (lf 15772246187) (lf 9150485859658302554128)) (node (node (lf 1400875) (lf 7748371179367729233934) (lf 1400875) (lf 1400875)) (lf 12322848423588720590862) (lf 136905641238713) (lf 9298086840443081441308)) (node (node (lf 1523892) (lf 891820483057057812) (lf 1523892) (lf 1523892)) (lf 135804250415315) (lf 3424537) (lf 8855392014166615818286))))))
set_option maxRecDepth 524288 in
private def p21245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182634186088bdb18dc2f645ef8cee17ba2f5c6770bd519d635786748cd71abc33546318d5e18c205fc6c9017d19fe35a86928bd31ad42f4467d8d661a9233dc6b30d2112ce34684b2894319fc250463d8cfa12822fec67b09410ad631e82b4817f17f405f462d858a18b2081c10f0205029e08a80a6820b043c08243a387462db25f0c5d3185117562ea8c1e8baf175c5f04c13823a30aa5f5c11d18452f961648c128d5b174435647c7805a2faa392c2c50e491ed621887c68bb3045c5f2411987621ed205bc11d016d02c608e80b0816b047405a40fd823203f2170c2c505c102ce08e80b281f7046407d434985920d22292c5d90a490b9616282e487970b2c1e543c985960f22626c4f306750b7e16282de85f70b1c17d42f7858e0bda17cc2c705f10f3616583cc868b0b241a2434d85920d32074c11b01d10d1e164834686970b241a545878bae161a2e4c5d30b9116162eb85848b07175c2c1410d822e04322e3c5d30b8d17162e985c48b87174c2e145b58baa16d2602c05918992f3e1628c0480e30a04038464180c22f3a310c6af0c4118e631c82b48c7f0ad4320863e98a700a417e439980ae02ac03b439382a204e20e9c399094e0e4a0e6c1cd0576074a628c64f0c1d2e1630681208d0b1a14259465980ba19622eec5dd067a10fc5c283ce989f004c1984c39805630e2626c4f90352065a5c2c3f51709312e21f83cf85960f3a624c6bd05d9311e1178c4697372e6c19e4c478386009c0a54bf997f20baa622c6bd05a5310e27f82c9097517c62f8813a8be719dc2f94c4182a604e261fc021001930f600080d88087010c06b4bed824a18362598bed0c1930ee5b8864496ff190c16b46b789de110c19e458d8b1a2dfc35b4c39845e036261bc23304012146117820090932124428468b8d1612ca61ac0130d3130ce5d5813898632eac09d468f8d1e12ca343c687096530be0078698985b0c04169405582ba04b2029c0550002014a5b6c5d116d930ae0f780b29853122c2e44c2789221062197c22b04020a6c068432d865a12b41974c258762119425745198ba21462611c3b9016530860ed8516983f14fc23685b4820304640804c1d8586081c0da4c1b81b2035400f824d01d1168e13885a29833125c15485c90b8e305e25e8bb4980b004c6024c158856123c1d584ae8cf3128433c81048bef12842fb80dc9827016c1a3461f8c3e04e232cc1c3033117ee2fd86410cb12dee35085f98d0617e206fc11301bd181625e84ba81f3118407c86050b491b0e163801306260b82302c6c30d061812199c4bf0665182e1638b7a8bcb17943054bf1858e2fc2608c259030d303e02f800c8bff1abc2ff463b8c760ad2337c5ff0d5e17d22f1c5e30cdd1ac6358821f0c671794319462f8d9218ba28dc1db0a3503e613880f88cf3181c33c45f78bfe1abc33e45e18bc217da606c69b0c0f1b243034c0b80c20032354c6b50d51302602d800c980f2fcc16a4c0586460b82601c2d718032fcc0914b8b80ba2e2a5ffc5e50bf52e0e5c184b296eb12cc5ba83388d3f178434f403f807e0032311c5e50c452ff60b6812c80d301a40064bfb85da2fe616a86bd972a1932356c1e3074e146a2b9c27108c215cc2d286ad0d771af435d4b7996f2061a5fbc2d70c9618540924bf5974e04e25f9c6130c9319dc3244bf1898e12ea301c5e50c052fbe09381748c8712cc3218bed8d661a125cbc355172d2ef601d86170bcf1acc2f3461f8c3e2ef41764beb881a0bf25f4c20502492f9e2e98495095d2f9614d810c85fb0b1c17e47c787621f1a5f1c3cb08a11c4e04280830e251f1e16c832a87230b141d584890e4a0e44257833f08620b923dac2d908d60dca392c46308ca0b9238ac71501021c921c8c3ab072212ba171c2c505c50e46187839081ff1f1c14987b480e30464239807101fd1a062f1868109411b1e36486c697c310dc2c24bdf89ea14425eec26517b708a41004bd989ea143a5ebc1ed04f6049c0da4bd589fa12ea5e9c4c109752f4613d81ed05851aae14c826a8c3312cc30c81368be3022430d86ab0be12f3e16484ff069916ee2e5847d0b752f3627e826903312b0e25f8ac285eb0b1c17a4bcb8b9616ea5e4c6ab0d6d19ce36486728ccb1a6c329c6c90cc918a633b86528bb7176c3144bc7837206225e2c1371787048c5d3cba50c2d18b602b8ba68bbf177c3164bc18bbe187a5dfc61f05de2ef62ef86549777103401680d8977300440964b87970e12ca32fc6ab0cbd18562ef8614976f0b245dac4f509752ece164801706c20b925d8c125175f2e943124699803e0032333c6990ccd2eb618884e2975712cc30cc6190d6a1a1a5d4c15102452e9e00b800c974b1acc3064ba38bba0cea5bacb750cbd2e86055801d00ae02625c3c68d0cc20cf2344c689170d2e5e19d8b9705a5198633b86608bbb198425985dd0d192e7e16584ba97272e4c1004b9d80ae00a40064b9b8c9e19725ccc33b05ae2e5e32d8b958d66190a5c9c2170275212605c88489723015c5c7c02500192e3602b8b8b803a00325c4c05700192e1e29384b2970b12cc1778b838d0e193e35a864e8c5318a40c34b7789662ddc0c44b818d5618a25bfc5db16fb1a242594b7b881a0f3a5bcc4b316ef18a45bac6ab0d112dce3138b718d6a18625b7c4c50ac92db60f084cd0a31) (ReplayFast.packedGroup 6 0x4346d5c4091b5536b615080cf021a36ae24683ce9b5312d46d3c14b029207f4100829903ce092c10682c29b4b10c421482fa835f06bc0d582c28bab09fc2ea4da389ee12ea6d0c6490d29367e02f8389069136766b585250776013a6cdc5a70b31366626284ba9b2f179c01d4d95875e364e24483969b2300541b381b100ed363e0ae80110042130464e812f00aa36360a4829f048621226c5c2a9092e0432094c0010252051a6bcc195000604b20c6c18d0376062c6bc4d89832e06640d1819f03820b0a0c6c15f0006001c096818d193935e60af8195032e358409581c1048635e26c3c1a50329361625e8d189b0707a404880b28b8b122c2ca85c49b0313fc153829d19f135fe27f829f052e33e26a5c4871a9535f61aa82d29af70694288449389260a926bcc273058535de0db81949ae7001c0008197032a04b40988d6f04e635ca6bac4ff19f606546b9c29903ce0b0a6b8c473020135be098824b025935b618482d29ad70edc2924d6984fe34e26b3c01102ba358a6b2c46b095d358e096827b025d35860af84c1025a00040a44d5f805e0bf269bc4f903460afc15b8193032e000c02e8131025a074413f815f1a6d357603083489ab709cc0984d59885a161a6abc4950b8d355618182d29aa700840b18142998f131c6634d518912123c1e74d4f889e0f3a6a6c19904ea06526a5c42b18493526232837280f306a4602807904ee03f26a3c2451a8535160cc8d43032933ee27f8cfa9a8707b413a82c29a830f6416a4d3f82be1304274411b823a046c010801102ba012a69ec50d0a1e09fc238c4710b6934ee1d681eb0a4934e625a8d378a2234d62868d3387661492698c4291a5f123c2574d2d8002193c2f48b7105da00f409c83f51a57036c10b80d69a53113c1a54cfd850203f2058c0b7016207a467e4d27885a1612692c40f0795333e1af8cce9a4710ec12a80e88d2f054c26886970271348621d842f0acd347e25b84e49a3b113c1e64c7b86de31ea68dc059032a0a640cb4cb388ca11ac1e64849909232ca64bc849192d31fe4248c7e984b21246124c1590923052341c8490d050e4642483908b9f21242e744af909212ba161c8490585346629281eb1a2f06840ca4d15869e0dd41a44d138bb60492600cc0105a934461ba82ea9a1f0e241a64d0d88822e8a685c153026d342600c812c9a0f09640c44d058a5a12ca681c4550799340627784430a522e8a1ccc00f073133fe5d2812299fb01740ca4cfb80c2065a67cc06103310156008805499ef19f43424cf582a204da679c205024533c60ce8be899df149c2594ba782a204845d381368d2f2f0434b4ced842e080c0fe4ceb8082025a674c62905d5339e29583d30789339601182fa99c713e425d4ce189f206a402c8194975f2ebc0c34cdf8d7617f2037c64305a901a6037806899bb2fd40904cdb8d0e19fc2684cd9804e18b2367c69f0d9d334e0ae8cd299af0b2c5da4cd589ee016c1b3834899a700840a34b85833a2e12622c3011889334635e82ea988b31141754ccf89ee0d22666c2490b090ab608a84a10c7a17842ff80a7055a0382665c46308a9332600c82e0998f00bc0a542a5854a04322b6c43108520bd22a9c56d0aa533161178142998710bc0744cc1845e0522648c3d1192132fe04280a6997b02e44b24cbb8172284a65cc3f5196f0f441e54cb586ea0bba659c27b03ca0b0a658c0bb11fd32be2b784d0995b082c6104cab800a12ea654c0bd185532762608c9c994f2a3c652c0b914490ce61bd833899470c0c44c4ca18176258a64fc3f705d932760af81469937083c0fe4c99817628125c4c015171131a61918c68992f10343e382fb07560bec1e7831718fd01f603e800300f132562cd859905462f824ffc0b913fd324e1248582992310fc1e646c986f61b222edc5db0c211b2636482ea991f10241e7425b8372096c5e34c8d96fa12cc32f86490676322e21f83cd07a20b5a644c31105c11c5617f871498970fd46254c8789ce138c642c2530b05320e1518200990312441e74c7f888e112c2574c7d88560f2a63dc01705c131e61f083cc98ef0f941e54c5996fa12cc32f864918b10efe1df82d698eb18a41764c73817a2a0a638c30d05f131be25f831105f131b60a7812098d3004c1714b9387520b8231ac4bf18d1096e12b8b928207096c08186090c6931ae0dc813a98d30c4417d4c6797060bb2632c42d0b05318e16284ba98c30bfc1e882e298bf2df40dc8b81030931760a7861898b70c0417649c98176272262cc2d7077e0cea62bc1b90309315618282ec985702ec4ea4c298612225229dc56f0a75308e17f82ec9843097c0ff4c1f8176274a60ec0bb13c1306618182ec8e2b1c5417c463b83b618ea5d7cbaf024116a62d4859a97db0b140064bd18ade1a1c354855296db02f44e5c0bb13951c561ba83388e27006409846c986720bfc1a782e08d27061c12b86928d6b2df45c086b3830e2fb4357c2570d4b080c0ff469383fe080c092469186f60bba346c69f09411a0e13d8c1c81f3044407c45738b9a15ca2e9c5d3183119de38987148caf174461045a38b9a168a28dc5d10a35173e1258bd08ae3173c2b845b78b9616da2dcc5cb0b7102a608a80a8814b045405240e18226038206ec11301b916962e685a48b4317342d045178ba2145a31bc6830cad)) (q (ReplayFast.packedGroup 6 0xd32752c2430492150a6a5c2e51a960f32751c489095d359617182e1085235920c0c257030102760b2809c96f705045bd468d822a1a320c8c02d0321046e010811a862f12fc18b4d2989f634a207cc5cd01f130462788c1097ab0b2c5ea4d0789e2341a72ec4fd1cb93a861cf851a9b7f13dc6df43f1897e0fc274fc00f015600740274e9d859200a46074c0b8592302a5cec2c7173938262d38596987730ec7044e9b82a23372094c12b025204b232cc4f90cb13a660b68011025d3a5e02e81969d2b00140048c9c822f017c1c48029022d314e1c48c5297bf169c5ef4d7789e62c9a6aac3011aaa18a43248d769c8f080c7234e9389ee1812748c4a91bf932762608c9c9d1f15d42a04d558c2618746aa4e8d966e13c45794e8b97823552744c5a70a153a1e2778aa2816b07cc05a4e858b4e37542cc8d391d070aec5f04e81841e068a73fc1b9136539f615485c89ceb169c73a8dd49cf7169c2a341818336060273cc15f0259383e2778a1e9a232aa42978e6a99a717242cb4bcb8922171a18bc3170afa138a08bc2f9022e0bf22b1cd110ac5046e08d8cd28bcb2f2c08285e50da5045e08b83891c1e367a73bc5750ac5363627e81989acf110c19d4cd39ace334c0ae8055029204bc0f2829f1b420b0a64ecc9d02be04bc6c6812c9ceb165c739c29d0b9139c62a385411cdf093c6934e6d85fe0bda735ca930a5a2a52734c2050a75395e1b58e568e2b0e341c284ae87af1924330871505a50c1e18383d705a935560a88d549aaf0a7c0e44d118ad20a8c6ab4b9b86f62e6c34842819a222e8213bc1511bc503ee07d82770502065a733c04b17d60142311c1570c461a8a668c30319a135de1758d15185935560908d7719e933466688d549ccb0544679453982aa14e2731c30305d539861818d409cbf18546794e5d84d2065a72dc4a309560e3a5fcc30317f13966118856888e705444dd407380e601dc23980fc9caf0dc42574e558912332a729c459099d0d6e02d835b095e0e041a44e51869a0d24243846508a5393e127858698030c246004e178c8638224c2ce17135e13c44c24c0182aa3002718c3011c61393621483f29c970d2424484529c9308c40a24e47829a048a722c4ef18cd390e4ba80b912c5371610a82691b89390614f884886cb0a5c161435b86b60d92663c2970532331a71fc58f04f216d25d1c443174534be1a68dd71a5d38f614c814a9c77128c25283f29c7312ac25683f29c6f0b34719c3cb1c660f3a71ac1e9016938ce23183f2836706cc0d682c29c630c0c4374e2f845e07f2716c23103f938ae12b81fe9c530c0c16a4e2788c611ac1a54e2589e60cf2711c0db0079388620083ca8d7b0b5435e8c9e9c3f09a40ff4e1d829e31b409b8d77833635da694c44f1a52386e698834c9c3310cc1e543f180460c6c17d43ef87e212a41f74539824614e42684e1789de13cc4c64c0584d2301270ac30100dd384e0a8830118013846181814f18010d961b284ae9c1f352c1a64e0d889e37a26fec4a508a537be0a8899c992f08940fe409d802202725bdc24516f51a362e8868c832312fc64b418d832206326bac0611ae901e602c80788a77149c29d40f984e203e26edc3a91bf911660f184589b7f0d7c6df4d85896a3612058c0b70161145e27c8dee874f0e9c28b463d897a18f20bcc4f71bb505de0bc82c102ed37061908dc09ae706946b94dbd80be36f26e1c05b1b85364602d8d909a5313ec69445a388c2168a702c4ff1c0937ce14e8df287d310cc1f4411780be045a6afc4c71abd36de25f8db69b1f046c6c745c5853a171267cc4ff19f1382e27c81a5025604c40018011032a36cc0fe4e0986120b52703c12d0006065a702c0610695380e109812a9c0336840fe4dff84e608526fec3ab05c137ee12e8dca96f712d414f81e703960744161805d04ba07fc2e7819688b30e9c0528b7b0a2d115e22c84a308ad37e611981fc9bef119c2da4df5802a06c40964df38b2a37c624585c68b4b11842d2468d874e1a343564def834a064a6f6c40f079d37ae20583ce8a2f078c28b4de989ee016c1b3834a9bcf0f941e6463d8aea138a10ec6390c5e08721fcc63d0cea0fe26f2c02b0291277605c80bd13b916a623285a888d311a407e4cfd88d233f26f1c19d024137864fb80b914c9319e1808c669bbf09346eec43501d1357627f8d5c87d3093c29e8586816f07bc05b43e787ce0fa42574ddb86be0d2a689c2fb07560bf2258c4b11a25376614181e50369375e1a583a90699375627a85a70b35374e10581fe9ba319fc3074dcf875a1492672c31319c9373610785469b9707140de82c29b93150412785469b8f07fc6e2c2430401370e1b083468667129425382fd06660bda6b9c4f91ae5351e14b81311a8e04ba698c3a919660f3c69883cc9b830f74171422d84ca08b41004b8d801e2e326dfcccf09120d2a38dc4bf0622139a379c6f3006a1c6a08ec2ff029a13a208bc11d022e36f60148389012d36ee0cd81249b732e545d282d50192048a2c9c5930b8d360e1d78d829b43092c12181489ab70c242b782d51b4213420d1c015036204c204ec4b502d20b0c0d18d5b032d026e04d8007013936de18d802305f136d60fe8273040119be33780a68103020414881049b6709140f3813d02f536c600f80d89b5b36b41008daf8536) (q (ReplayFast.packedGroup 6 0x3741d3869f0c0131261808c491859320e259830518e9313e1e78d2f079930366d68ed08c47091416145f7888e31e22f2c239026a087a089c11308be031c2fb44cd874600dc2668622890b121404385e48ccb3a84043829118190dfe1cf8ea10cca0dfa2cec265190616723f9c007000201ea213c28d0906041206fc0350476109c06f439589120e52391c50b1bb2143a1a3c34700060b92129cf07175a1c6c000825318ca18d2337c2e5189e0b7a2fac42b095d0ace14b8d42855f09e416142ad9a8e326a070c2ad055e0acc33780e0894317d42f085ff09420abc06f45a584e21692390c481073a1a02301c11108c2337c2d144df83ea137c6b545d789ba175a1c6c60301b90cce195838d0665032e246810c818b031439080c70fe5031606580c50e4519e624186789e6f11ac1d884ae9e6b0ed405b4f33887609542c1463b8ba218ea0a5c14b029236841008f3184e60a641614da7898200ac1178da91b4e12ea686c5311a193c8e2988f228723333c0bc83911e11327e1ee84ae96e714bc5c18c9e830b04ec5b981849d730f9475c4f2f875612ba606cc0d02093cb656e81551559277e1e3854693b7276c0a989de98fb054443d4c07886231f22b9cc0702490a86150810c8a6f109412085370ae53cae24483329abf131c6af8d13091212ba5c9c48908c60f7438a84af07222e4a123c0d301b210d41234f29833a04923e3c3d107ea3bca23ac4bf0f8e10340c88e5482c705840b182c281fb11d414280fc9e4f0ea4792c31d05c139561e58e55079d39ae1f28d4a9a2334442988e6a9e4711045c343c9887e0f226a5cd4b079504de5df8136998f08040fe8cc71e4309cc1614ebb82a6356a423c8471d75351e4238d469d7b211c75e4da7908e369a6a5c8471a9535964238d649dd7211c7754eb7908e3ada697c8471a5d3a9e4238ea69d73211c75c4e1b908e386a5e6c84717993ab64238eac86cb211c1b24e95908e3a5272bc8471cad32764238c9c8e2b211c38a4d29908e34a21adc84706b506ce42381b296f7211c5bd43e7908e0f9a6fdc8471bf50276423809c9b13211c6c441af908e06ba6b9c8471ae5372e4238dca9b53211c6d4418d908e0632698c8471a6135164238d449aeb211c6ba4d43908e350a424c84710910646423819098ff211c63f4c25908e309260ac8471829306e4238c1a8d07211c3414391908e0e425f3c84717cd173e42385ce895f211c25742c3908e0b0a78ec3571e3a3c7e00183489e3b0c341ab82e09e37211c1af82e505be000c188830f061a36fc0bc84af08ce142c28881f11ad502de03680b69e3306ac0fa812c9d83017c6df4c138166304c7604ea381a6091e12380e885e7211c0098313081a0bdc17d82f305c6182c65983a907ba3a8a78bc4f51b310bce17982e09e2b0d7c667800305c1378e0098c0e99d30d7c27b850a97fb00445fe45db833a176c6f14c5786f633a2626c35518992ec65d88c568ddf13dc28844b184ae12c201cc0390ddd3c4e0d2812c8db7130c671403980721b6a5dec2690401213e5de8138908f213c05c88469e23053c0914f0f89ea39d2786c4bf17693c2e3dd87db010e1e6a77fc19d09612f1e2ef825a8eb73bfc5e34759869e2e62386c7590e1a03243ad418f89fa063c64a4f0986be0b8216ec2dd07993c1e18882e29e0b0bfc30f4f0387ca34920a2c15f098205120c2c4f303091c3e2b786968dc31b8438780330e9d3c0662b8eff96e631aa715ce2b030d3bf60dc8ba68e6b00cc39a455f8abe172236fc0390dbd303e1648c0e8d6306e409b45718d6215c2607c01d181d3bee14e826a9df311ac1f64ef7840e07f2198c4ab06613bd609f81fc9de70c045fd4ef186aa2e6275fc29b1d7d39262628e489ddf017c04f4d599dde38b41f4820f1ab20f2a777c5851a4e38620a4c14903ce052a763c4f5192932062e48be1190110be217843507952dbe5b78ec7085a393a776c42f01b1049e09385469dd710a423684ae9dd30a7c773c29904010a8615080d68d9f09fc2da449f821a127601280d68617007c06842b185d20c2a155c49f05620aac24e85190d9e16e2772c4b50a153b8e0f781b49d8307a40ca4e5d87763b020cfc19f02ca04b26a3c20f1a8d39061f183cc8caf1a7c32b436584860d926d3c4b70012369a5e6c2431cba39045e64ee18b4e13d46ea85990916118c2284de5846e37925e2c4bf097505be0a78bc4815f02bc0b7832500a53b7e27f806104c607040cc4edd8056034276dce4d07993b6611481429a5f389c6974d7b89f235ea19fc465067e115276bc06109fe065276ac46508a93b4e107812a9da3349420782331bf23b3e6d88ecd9bbe0352761cec308ad3b2e110802b1d8a07f2764c4bb098234e2094c1bb02513b1e11884c50ad537f62318dfd07d93b16111824d01a13b0e22984651ab93afe15082008253056409446d3804e050a0fdc20b04ba07ea080c475020118ce31986d288df11bc07e4129833e3afc25a8128998b00ac6624ec183ee02ca75fc19f037635e275ec001041e3aee0fe8d479a8e07fa6dcc5e7029e36e401e4eb9879600046a54eb7853e07ac16145038a06358275ac0e901a13ace287850b1d630a0c757c46d0b69386e25a8e1b069534be2148d2e9d5b118c2148487095d352e6a582e29d570d5419d4ea9876e142a753cdd717ce) (ReplayFast.packedGroup 6 0x128c20c8c1a824f169c73d8541049e07dc0058267058a0b2425b84f50a1605cc09381af1bea139c1d8837308ca16a414e8e0884cf09ec27a81a10586099c2cc82a71b1905ce2d384f50a1615042be8e8f058a0b2425b81f71cf6093c0b984cd09ce0c9427081b306e6156625184651ce913862d3854109ea142c16582c71cf6093c0fb857d02e612dc26684e7064a1b54004800504f60aec0da837100da395c025855d0b8216641b28db0899b07dc2d384f50a1615042be82cb00120b1c0028e7b049e13840f68bd706e20dac0368e570daa01342ae8d051b6105ce27a850b096e133427385cf03da2f5c0b98e5718fa17042cc44cd858a0b1c1d8832a887708e409a828b04350a9e1538848855308e409a84cc83ef169c2a084f517be14341d9843b05920b2c2e486dd092e0aa40fb859b0b5212bc2bb8be083ef17245ef843b05920b2c36e82a9092e13d42d3850d0a820ecc16386d500120b140028e7b049e09cc161851f03ea07dc1948e7d009e15647a946dd9c12119424684508b93169c2a08bdf09ea14341d9843b058e0b2c36a80091cf613d42d380d91be60a8c2ac8d050b911b5621685c51c12155e2ab8c268b8b119424384ae865310dc194455d9c1237542e08f20887713d42d3850d0a8210ec2698bb488772f7c2e28e0908ca39ec2d384f50a1a0ecc2a0824f176a10ec2c284af0aba156c2468c1a8cef19dc36e86d5010e1b5a242c77f0f1a1d243b1876b051e121221dc5a70a8210b421d84a50b8a13d42cc8e7b03f209947b245c597be13d42d3850d0766150473d87bd08ca122c257857d0aee171425d47bd97be13d42d3850d0766093c6ea8273053a0b0c28f87bd1d0a39d23dec4a50f793de600380d89eef3db406a4db19a4610ec6d8848d095d3dd6161836505360352742c5550975171627a85c51d093d5e28f82c29a0b13d42d38d05091637ce0fc85989a0b07e46ea4c7598ea34121f4c233186e103c6f983e8829738b411884c502950fa60fe83cf07963d5c2b584bd07d13dce5de8bcd979a387a2c9c02d058e08cc61b84c30b2612ea7b8c209041a0b0a7b7c00f17393db6246849e9ed713ec22783449ed30d7c784843105c90e1e1c38381095e10cc68a403f80b600546fa803f1b21325e1048c969ecf099c1614f3d8c9618543228b71193b04e45f9cced024515e67308bf319e5138e0f3829f027a072a18bc02b1939094e25f831109c60c5c2bc843304a538f61888f3c997f169c28645bb800639aa1c6c14f02aa27aa10fc551051e08ec1c68633043d0e362a885ba8193032411f83db071a19c23c0c3a50bf91d9e3b387810aa21e1263ec009096e0a5c71e47bd8b7a161416085248e5b07640198cbe8df7221463e887885430a84069447d88f611f43ee4255887609542c240ff81fe0a3c14587bc8dbf1cb436f86fa8e5b00dc019872c85270a4c2424f65893e0352796cf651e5a22aa7b2c14f02a2235a2ddc28f0b753d8e015822f1e9d3d862488e089cbf305417046a7840a14ec0a88e5f0d4d3d7e27d8344870b0e14014830d05ed323e2578c7f191d3d761ab84ae9eb705445fa4f5988660fa466681fc9eaf08046f985669eab00040018489091a027a1d7c001046e0eba7a9cd2301ad18f62ba84b50c7a13a40fa81729ea314c43424e0989ea38227a7c14b03f93d3622484f7189d3c761c08f1c9e973b0402f83e70706333a7a4c3d317f52f2e227860a8acb15a42b2829d17953d1e02f8d289e8b10340168f43848e0f2a67ec40519ef0f8425740778a4e33dc29d407580ea33f403b49df8b1e277a7a0c527116d17a618085e918b53cfe1c183489e7b0bec17c8f2708d50bce01182f285bb0f9416f82dd05c53cee20080e501ad3c8e2778f229e73009431643af81ae348c2b44091875e0242783c1fd03fe095c77bc2170eb53966243845499830d9c37740fd80fa03f42884b6b876a143a5aec16702592d6e5888b5d0a5a2d6a588c5310a5e2daa2e1c5c3164614c458845c38a5214ac58a4587854e161c26285c90922125c61c45879e0e0a9c22b8cc10b8e2f2c2e184a5046239646b08c9b0b0d33060158851054e3bdc0f38cc09e0f0a9c22b81ae9def097c13482c30396115e1108ef6854b1234152845308ae017c04a846506910a9624682a49a1f017c6874ed18002344e261840b05fb0f3c1e582fd1a2612242318da5095d164e26182fd0ad6125414e85929d43102c7194d69887210d425684a905c60dca098c2c3035e35a40984d1789f2345a1b2c27306c93a5624483a9095d1b0e21b858288d7123c6b243f180260fc463486c31b6e10a4235848f1e4e12ba5e9ce9517a52f161638bc49cef12f473b441388260e1c17b4e35837e050a6ecc36f179d072615b82bf039135be1bd82ea9a8f09a4697c1ff19be080268ac3cd079611141ff84ae8123024471a4cdb9bd233542448367002e3c246ed82e508621c94257456f8a4e15bc66d4cdf848633e467d8d7f10912e8e0fc8c94897313bc5d141958972065c0ca81311ade079c7984ca3881e353a53eca7d00b6242a614cc290602328a614cc29150132de30084b28bbb0dec2ee4bf597ea048a300c6290c920bb42f4c3f5196e0b5220fc3f518910e9e1bd8c44848318a432482eb1a2a0b4a06ec155060a048c307864f0bd219fc176803d0076133c268841f0482)))) (q (q (ReplayFast.packedGroup 6 0x25a149c5a709ea142c2a080870afa049c747855701fe39ec0fb810f01be12ec26c824f09822e8c1fd8105178a132c1cd84a706b239d4242859501360a9c41e8809103e1ebc420855105250a9e0f082ab0a321a8431b82a6820b209440a87fb0e06078c4194097810e169c2a0812709ea12ec26c850b0afa3a3c2ab80ff021e037c265809710561c2c41e8837101210841ce803703be021415885fb014d025e2d38e7b09ea15040438e8f024e12ec2608ba309b22f14285857d0aae03fc08780df099607841cf81130d4218dc155810519d20b8c24280030002025c153c2a705d302144b242ab8e021c2437c86f705d204d456b410583c2044c35086370d36194c1cf8105054f200440287f9083600dc1584105873e02141be8459066a041211dc59b09161662089c39f0a31043e26d8bb481ff0ea474a8be71c11037e2d38541010e15f474784cb09ea142c0938e7b03ee09ec12785330b1203fc25d84d91746155c15385991c120fec03885c507360ed408780cd05360b0c0ea80df05561f8c3f887d10f8a1d5438f85cb084208ec3ed848102250aae24b85a50ea5037e35f86c10bfe1a7c28c87cf0e3a1bd406f87c2854f132c2c485d3054e1244257839b076a01c4087c10f09320aac34e86bb0b421f6c241879a85570aac24186f10d5a1f62155c7990a361e3a087c10f0ea21f2437887d90faa1f6c23084210d19043e155810f0fda1eec332879a85571e5415587b8821f043c24b83290d72108430387910f6e020437640ff810e049c2d3854109ea03fc26c84ba81ff169c2a080870afa3a3c27a850b024e39ec5d1855701fe0d64257844d1c120d342e98f7881ff169c73d84f50a82093c04384cb0a1607dc2998589090a15dc1cd83b501fe0a9c087837f0fae1e5c3e687df0fd2120c2d4437f86fe11ec23f879286ff11f42aa87db0fda1f443dd8f0b05d20dfa23ec7950f721f54155c6650fc1043e08781150dd503fe2bb839b010e12142d38e7b09ea15041278e8f1746132c28581f70a6616242cc83fb00e203fc155847d0ab616dc2e685bd0aa21d343df84cd0f8116f62de87e485571f5c3f587cd0fbe1fa43f382ab090216a621083288aef021c24285770b52169c27a850b1d1e155c73d8541049e15f40fb84af0916166427083728b6f1fc42a887c48aef169c73d84f50a82021c7478ba30aed16a604384850b4e13d42858e8f0aae39ec2a0824f174607dc7048dd51cea0a7425381b306e615de63485599a4603522abc4f50ab1121604385a709ea142c09385d307961b721fdc299109104160328372810f39ec2d38541049e04140438585094a39bc12a83fb053a07e47b243fb8b4e13d428581f71cf637342a080871cde093c08282a70b0a1294254827b0b360fec1b38cf91d0606d2228c733018e20a21fdc3cb08a10dde37380c70e090aa62d180c7106d099e3b285510eed041673d85a70a82093c0fb84f5010e39bc2cc8e0904aa09ec7ba82bb03f23dda043c5a709ea142c73d81f704f6150412785770aae099c16185bf1c1211940438d2508a1021e73d85a70a82093c0fb812709ea366428585770aae099c5f7827b058616fc2cc80711c12119474a829b1e620d9414385490a66162423b84870ab6170415483a508361214088845f0b5204143d9880d1082021c2e8839f0cf104162e585b70d9a1b4433a86090d020fec1bb839f020a1eba2d4c815106a1fec2db86330bc90e9620d84970d721b1c303862f0ce616dc1d285a9021e041419483fb0bca0ddc3fe45a98b9a1d2c3d885a90f4d0e962e688170eda16a441042a984f6093c16182870a660aa424b86b90d8e181c2db88310f5a201c0438104855320143d5883f052620ba0f1c1e30551029624b80f90d821dec3af86e50e8a1dc42f0808703b20e9405245c184f6093c16182870b8208e42e485b70f0a200c41d883904e2179431881110c75172636586cd0d7618c42f2875d0b4620022e0c81d0f3e1fd414988108ab7156c2de85b70d961b4435d8609092e1f143cd8f0b084e1f6a2dec7eb0fe21f743f78757083617342d4c39f0c05156e3f287950f720a4c3ea455786b20d8c257844d0b7a3822133c5a70a8215dc27a850b1cf6099c1b68369095e16f42cc8e090b8a12340fc8c1a81e725dc07988ee871b1bec1c689da8aab106c1944267824e2ed42d3854109ea142c2ad8266899b1084301449788ba1682194c5cd08ba1332133c1f7035a049c2d3854109ea0f2c25d85a90aaa3822093c1f70b4e150427a82c9058e0b1416581270652099c27a859b0b32122c22884ab08ca142c216c1f10a490ca619483b11d51099e2d38e7b0a82093c0fb800b04ce0b2c00482c7000a0b2413d84f50b820a6c0d785cf03660b0c77181f103f2013c2858d230dba125c24f842d0aad170609385a71cf6150412781f70016099c004800509ea13845eb85c10a1607c41b285c91b3a348a2e4c00901a117062d3824f0016099c2708bd7059600241628005059209ec2d48e09053a06bc0fc8ee3009e348c06845a988ca1144253837289c309940d944cd8bfa1aec2d041279cf6169c2a0857d1d1e0b2c16384f5024e166c2cc8c950916309c73e8c1a82e7045420e8780824f07dc09385a71cf609ec2a0824f03e20b0c2be8e8f05960b2414e829b06ca38240b98451090e306a0b9c2cb058e) (q (ReplayFast.packedGroup 6 0x22e7b882e88097001c00180510096022c0f48bea85470f3c25e82a282c305840ea43bb8a5a13c419943378c9619a4673852b077e0cdc34743b5817623f21d2c1a103250e8e11e8570873f053c1be439d833a1a4a1cdc6130c3a38721bfc00f06510df65e0861519390abe14c82ae808f011c1854377849a03a21b9c24506df092c0fe433f9e6a026a199cbab18d50ca61648c08829300bc0a48e01198d0ba661081fd04420b0a16ccdd706960d8c25742b3871612ba03dc36700f50ac630a8e8a855736042e342a993262bb40dc8ad0854f111425742a38aea39dc2b482a31be10a562a1854708663332149c14f17e90a46475819d12fd099e0f281e900e5042e08582d90f6a00a413341e388c636940f1428d99ca0c4c143846b05f10a1e6ed8c7084e305540914267894e0cca11ccee1003903de07b81fc843f149c5e8421b823e3cb2064c42501910316062870c83ef13bc68641ef84622dba07cc0f90e250656005819483c700bc6af41e188ae356201fc2c9007d077e00f8f3a83b314ac58841d5804e38d20d6c02d0825067e6b98c0a82e713dc78d415780323c62093c489067d046e008819e822b09746e941138022046a087c2450565042e2188f36820b119c71f40ff98f60dbc0d88df50346137c5ec80f881fb35cc00640f99a1200641728cc90baa137c28940f7803e00941e58dad1d9903ce015822f01ad03862ce8cd281bf12fc71e40cd839a07a468d81d0816f23cc05c890681530eec5b540a783e60b0a052c30102a213cc2b74087857e072a040c1b301f901c663f83ce80db2eac1c9401d8b4e39ec2a0824f03ee09ec093801d03e20b0c13284f50b4e16642df806d09a612ea036c525095a161200ece7b0b4e13d40438e8f174608042d38e7b09ea15040438e8f024e2e8c2be80b7003a174c60d401d816e39ec2d38541049e07dc04084f50a1609ec043857d024e3a3c2ab80ff07f6007425d8ba309b2043c06f84cb0a6638240668071073612bc03680d480e3162412783fb00e202a40f080a700fe02cc27080a4815302a40ef81d906ee1b5a066cd23003e013c0018099183602ce24685d88153033405480f30ec102a611c813501521e1c3c5821f0e2102a605486bf0c42055c36f80c70e721cec39b847b016503363958819018e1da205bce7b0b4e150412781f70102138427a850b00e209ec043857d024e3a3c2ab80ff07f6007425d8ba309b22f1408780df099614cc2c480971c121714243839b0832099416181d5014a03346d7807f014e02dc05486b90c5e03cc070872b018e2062070c23901c204d410d40f38ffe031c39340e185160a3c40540b78efa1e243c587730dce1e0c3b0871108ba12042108115006e128439640a98552169439d40a78ba2029c07c81110d421a7435d85a5020a099c2288287018e117c390873c814b026c05b8111014a031c22f810b020a03cc0b986770ba2044c691869b0d421a8c018862f0bf206b407082390222086c09a863f0dee03dc05441ad901e208c2108720821704442e682710b461ae436086c50d8e1a7c07c810b0c7e08e441081ad1025042e0708821052a1e82070c28b051a0a3c3ce40a584ce168c35c86c10c0e1a7c07c80a4816f02dc08587750dd21e243b181e30ed5025e2488e728103021c2d38e8f09ea025c0408e09092239d2040c0970b4e150473d824f03ee09ec27a850b010e15f40938e8f0aae03fc1fd801d09762e8c26c8bc5021e037c26585330b121714243859500e20e6c20c83bd01c20204082826708be07bc066828707b619c43368bff0d3e03e438588090e5a1cea143c42508421cca0f7c09b03dd099e414883710361c1c0f1880083df0444299845f02e6078408986a10bc60f6c21087f905d21c020b9c7af10561c2c40488410522020c21085cb0cf1020623085a30d721afc36086070c5e19ac34f817301f202941ed849b08421bf43fb80810f49029641687a9103202943824173819a0a6c16181d50a3205cc3ff843b103105ce1ed842508421cba070c53302e6033414d8daf058601fc0ea80a70efa1e243c587730dce1e0c3888481084200dc22e80e0814f146434d86a10d3a1b1c2fc86bb014e125c0f78104814f1b8c36f80a683df1e343b5828f035b12042dc41738a66026c05b810b020a1ba417487628217168424b84990f061de43ae86650e8502de35c86c10c0e1a7c05b80f983c2146205bc77d0ed21d1c37380a58106109a04bc5a709ea142c04381271d1e155c04b8359094e2f8c73a40978b4e150473d824f03ee09ec27a850b010e15f40938e8f0aae03fc1fd801d012e12ec5d184d9021e037c2998589095e11dc03680b709161134038810b18d20dcc03281b3035a0a1c07c85c1074a029207cc0f90b9a1d9c24b845d014a1b0435d82670d3e0e8c0b986e68217169c27a850b024e021c74785570a8215f42578e7b00da2e8c2ac40b78b4e13d42858541010e15f40938e8f0aae39ec12781f7095e01b425d8ba309b215740d680b706e630f417140b79c12169c27a850b0a82021c2be8e8f0aae39ec5d18f791d4d02ce08885cd0c06155420e882680db174c2468e08803b0ed40f780b700da02cc25782c318d20dcc085801d1ddd025e73d85a70a82093c0fb83fb09ea021c747812709762e8c26c850b0afa155c07f810f01be041414984af08ee) (ReplayFast.packedGroup 6 0x295452d8a4f14ae149c27986850966087c184866107ea223c1e783cb087e0f447128e1500de0dd452982ff0a35029627a80a509750a562938c328473054422840a5858e0b2c5468a6314fe0294548411d8b4e2ed414a82cb03f208e2087c009092604745288a79042e2a2c27a810f14ee0cdc279800b14bd0cde29786870d522f1453783f70aa6182208ec4771516043c0058417139614bc10b85a909e61a1c354811d09ea14bc54283d316fe0d3c1aa822b0446242c0d985110a1e16b47ab411d87ee154c08e400b976a002c5e6410f89ea335c00e85a704720a5c752825f0586147c65f850b021e06cc08c84e680132a8420b800919ae272c52a40099516124c00480510a5e0cdc5398a6f02a20fdc5de81fd0402297c101825709e62ddc2138b85084a1a1c0db896f1212224c3278cb517410cde2978bbd03fa080c19b83f7084218bc2798c67183d10860fe8203003a0f447098c1e866f2a045308ba909e61832028c52f147e291452083f70bd9002624989c914ea13d42978a8b177a07f41008bb51956080c12b8265001214f454183f70c0e0144279868716ee2de432781b703720674177891106ea226c5d0897680a30fdc534889108420cdc17f8615024605342748f3300a114f627a801d04123dc429e851f197e347c0d98bd68c87054479e8c2c8c5f29945308a6902a20c04317459399ae290a258c1fd0402080c258449399ae2a3a20bc2c7176910460a78c32868f034424980d685c700ac171408b97ba022a17dc4c51bc90a1e00984c30626008c143417580260d1c0728174850f0bec14384111ac9066620b859281bf00b406f40b18162066220ecdfb04c6107231fc011055918ee0a786870d0a2dc45d28591827215ae6768f10891713141658d25046e0f3c2b584bb09161644665463788ae08bc717863587f608022d8c20f193607fc14a82970b1e16c4705826a8c67190c730463185960a8c30285911ced18be6578dd102450fee0ae802100aa0fec0a14145828a0fec6b0462189823d8a08ec64f023918262938cef0d0e18a408ecb7105da047409c460798323144788460380ba3dca2e2c2df06d21712057c0af058517fe61d8c408bfb103417ec02d05f917ee71d8cca8bf30f946f38c770a8e121c4ef846708a917d61178c9a8be30b2474945ed8602319c5fd8f4909de0f44524801d149917961e787c70799178e2238e4087d30fa41e745e19392290a2ecce1f04d22ef427e853f192910d62068c768097009c316816102c6004c61f82c30da60934025404d886a10c402645d393762d141bd8b328b9b121c2fa45cb894a03a22e4cbbf0271171e52c85c1817a2b6a2dfc401095d16f611884c500563d3a24ace09092a3c3a2dcca7b0172282a2dbc399114116a605d89cc880b069407c430d805a103417b860b061a123467b83ca850b10146444101850a04022d2c3ad1ab90b8618683810ad20b822d1cd1508920f32043c299010e09aa03ac05b00e916861d683b71e2916561f28c77182a0b7a141c4f719d205e4141850e8a33016c2ca851900ea0ee4170459587c20f3c72f8dc28aef13dc75942b387060aca2b8c50f0a160a0e1418df68ad300040018349096a0be22b1cdcf1e29157620480250212091a2adc44518f115661f082a7095e123c1e74557805a091c246860a85eb33f40388e5505e90c3e1ee830f05bd12862508d9e8aab3a8c06c4395872a182a29cc02905ed146e01182f68a330f7415344e39a1e128625a8c52870f130c1c38562880b000431a43fd80262fb21a3c01f00a10d161a283fd070233f415383cc868b10141fe835d068a12d41a3830d094231c21a3c40507fa0d7467e82a7068d0d1678e82a70689138600a832889a7134c69744df895e389c68a44d386e609741318d431ae91336233854089430004170449b9ce2119c6f3449986ba0f847b58f2f05c1125e18882dc86bb0d747ae449188fa13dc16c834907020a9a178c4f702e60d7c78e8ead02f20d1400182f11e11123e243848f0689122602f8f3e87570b7c17283ab1e3d0c7e1b4831f00260b82232cd9f08ca343a242c3e50039120e6e08c8f08f30da479242899b8a2ef4136c27f1745061629386850cfa14ec1e88d4a820713cc0dc818518d61d6c2f8826d0c3a0a243308e2508f2040a017c4c7079600bc1e7448197822f1a23fc53114790a9e22482a688fb0d8c1ac84ae88f7225c05c888288ef02ec4eb446b941202e453c446182a6133a22fcb5d05850fb60ac815b05850b8e1178da8848b017c1af8f6902f20b943928f4b07d9079e16b8bf70c8e080c5c08e2a82eb0b8c77c82e0813b09146d981e7053e138c0ba81d100ba02720e2c263058506f62938b5a816306f40e288491e623a5a020c041016109ee12e827b03251176294852d12a1078e0dd825d058500be01781e288b32fcc1c943098cf62e9418481550a72356a228c6850d1e2e945e08c9c889b14b4277868e887711242228c9f0795109e0a881b90c3110961388c5118a910861e986bc883b097402e8d170585106e0308c4e882714a427886848743085c66e42b5885e38ca11fc5291c89077618481550c321a3c34384b30bda18545e0867f0c9200ec01e8c6d1882133c6b681dd074208fc137865705160ad21edc3d117f50efe0a883011e7a0b521bec15106fa3cf40f4c6550bd1))) (q (ReplayFast.packedGroup 6 0x323a028c5b70012130452c8a47001211dc02884bd15422a2c25f84cd08422a0c74384b7066e12cc31d86290cc2226c0098b8b0d9225da266c4bd15422a2c74384b714ea2a8c296863b043e226c02c8910894f0824241c22303f902c602e841d016207fa23bc009097a014425a8e1f06670ccc2d38288866709a47638bbc80a316dc00484bd154200242608a59151600240288333148e2a2c1298a67154627542108a9f082611345d2848119e225dc79c891088430f940938de718ee0c7426c84cd0b990cce25e8aa10666149c2428a9e8667291c12985a9002617dc24140519516002425f84bd094e01446888a7506662a3c23b842115450cce5438a890a1629fa028ca4714ea12f455084c114b2094c5338333042e0142303c29b04d5129e25385b798562a3a253ca8b0012129c53a8253097a13040708a5914ce2a844bb8a9f0902149c347455d89021a3a253ca8b001215742538a75096e2e3412984bd15422a7c4888527043d129e53a8a8b0012094c070c5e3097a12d400e85a707a20f7c64784a70a3a0384772843f0eb115765458009148e16dc25e855d0bdb2a842938a9e8bd329ac2938a688abb2a2c00485e304a612f425a801d0b4e0f441ef855d191e038428e843f1dca0d3c5cc8a748b6f094c2d4c4c114b218ec44d45938a522aa22c1c1c103c608022b5c5831926093c0fe45538c521984364448b84622ef20ddc40f0915063e48a8b8d12f5051e27a8f7304d2387c5de8bdd000e36840c781470b9e064a0c7c1bb031e16b416140099ec600221feceb90b760ff2280cc4b0d21125e00b8b9c88df14c42958aa687f301745c743c592fa0f1445043f78aca08021f4c32f04d50c3e1878898878b2e3448b4135826a048a1c9c3031b710de661b82330ac90c8e1bc83f8861f2e344ba42f5954614a454f42dd951214a4542428d952a14a4548425389e6299a004cc2b151e002410cc40f07d1077623783cc82eb002c5de40bf881e18c41e7400994b22a845238253151600240ee80bf1d0e0a3410c8493088205d4009852f0d16199c16e83f718ea31841e242dd84722a02146ce87051a08640ba4253801202fc52381dd15163a1c10c8493017607dc43b834f179d0866297863a82eb02ec43b40bf948e00240ee80bf02ea2a2c10c8a95151a2a442268151061d086619b82c515163a1c343868f0c762dc430a85fd03ae004c10c839304a509be4e78cf31509094e009868f0c2a0b1454089d31532094c2ee897484a72e345c5890f19e2299210cc21703fa08046da821505720b041b9824d04d6007c5c580591ccd075e44c889d1cca21da0bac00903ba291c05f82c5097613b424d8d1104722a32093c3e505ba31dc16f84871da902fe5458aa309de14b4093825305ea29fc2268615152212cc33086870c9e0b1405f889700260c8c6ec86c902ea24344b9814d170a125a05fc84d1096053c62e841118da33cc091828b0432075c13780bf0c710bd663182f51136004c1918bcf1b8214046434253824e2a8c1298a8e892f2e2c53142f58a5a13bc31d42538a5a2a2c27783e51bce31dc634848707ea115465982df05fe18ec63a8894824f2a8c2968a8b09de0fc4093825305ea225c548814f089a0c3e30a8cf313a10bd663183110a02147418782f505bd049e1f881270c76225a093c3111d720f9424b8c6f024e0b7a129c71b175a094c642449b87ca31dc6f3849b1cb114f610b84b0851b004c011828c87a70f4c5de43a1874212c2274c14f17090776004810f858a2ed2004ca75021e11dc08789cb0012043c1de8d111516077427484928a170ef468884e98176273c210c4ef0d16199c22083f716e60f1416781f683bb1084004810f077a344454584e903ba13bc05d82c70c7621dc671844d0bbe2f0429e42f98a160be229ec4ef088212cc3308eab0472146e532890f04b63dbc4ba41dd95163a1c54e82c70d1e12cc30a802d03ba29b431d88a100b2245c13bc35507ad07760a8812103362ea442a8853084e09dc1eb897d122e07741a785b689d32a2c24983bd1a2213a2285c3751e4513a627780bb1ea22e9479183751b6e21dc2b58410892702ec4ec44219392043e550810f052a2a3a20bc151121d016602c8c2e852b0b2c671410f9516002414a8a59151e085c184810f148d0cce08e82cb0666087c31d80a4852b0a5452c439983fa0804139826b0572085219bc5270a5a2a9a14aca8b052a0c2627784f314d90a565238a8f00a2043e087811d8a5a2a8a087c2cb043e18ec5338333014b226c4888b8d12ed01460fe82010406095c028844d1545014674386150bbe048c09a818914cd00260048217021e014453c8a73147e29440528a710a5e0e6451f8a7302a2085c545833714bd02960288a51021e00245ea8a3f14e6054453c82171516297c279811d052a29da028c10f001202940288a4b14ba2a6c1e98a9b02a2085c5458a6b09e60474552852b18650146052810f00122a2c028800b06110f4e10b839984d207fc1018f5a86132a2c08e89cb042e0c240a8852f0b520cde2798c32861314bc10b8a65153213cc19983d312ea2dfc1a78355121e08ac11181b30732104444c4051882e0142052c10f0012085c0528a4b14ba2a4c54d81510272187431486490bd217f454340a58012043c545811d0016029210fc355191902962c98217014a) (q (ReplayFast.packedGroup 6 0xc7e05e819284cf2e9c4d84083810604dc0c942479baa025c70441c98176287a0bbc013063d04061df8cb918b5020e0418cbc819700b4305840d08960f2c15082471bba0ae406540e181c2335a075c3030c01036e08080ea810b149c31d408388b2199c0998333010602e41c6808506f6022406a80db060a18c206dcde11b5a3dcc5de8007042e17241fa8f4281ab22141e9887c810b02e4042850b07a617ca042c50b1421020e09b866708b20ccc2f0813302ee02e4440838d143a36b4078830504de18a42f582eb007a00ec1fa80db0106021405180d501a61e3c19e88f9000e00040e482671aad178605c8a0d0a1736b47a243338cce178428580b906f6022466b84bd066627e222cc4590cf2199a075c0eb0e8203b43d1467b8172287233cc219066518c662b80f088b31164285837b0112176605c89f88a1704dc33b445988b2142c33382899c3e13f410c840d07961764144450b88b2178470f8bbd0406085c7ad850a88b318c405c81370cce19dc011860b081a10fc223844b080612bc18a82f706ea116233bc0b9143d18c605c81370bc212542f9ca1113ea13cc24c45e181721782199ce1f09fa0cca2f0c1370cce11d450944958172283222cc18513f10cf660288f8830b061424a40f182a2184c30e845881d703bc075876e811306e4279825b0be6198404480f1067912660dc81511e0e33d41018bc2892b13cc12d4429817a178209bc429026e291a214c137082f02e44f04137826e3d1c20b4137826e383420bc6310d162a3a09bc4950c621a2c24c8a8f12ee113c27d8335037219dc48483cf079a34a41af83f5068a10a40018a7d1ed615641ba8f27082e04da33bc44f09f615bc1e783cd1a5210a40018a7506be3dac2ac8f27152d126624a86310d1619ec22783cf079a34a433b84010812000c24c44958c621a2c33c82e7059a2a3c22783cf079a1024207844f0d1a0e5c24a8e388cf7351c53146798c621a2c33d8679089e182c54146798cf225ca346cd4f1ed61004204847c8cf30b2453f8679121919ee33d8d471796298a345c0bb0c622752340cd970c9919ee6a38a608bcf179c0b746798ade3c3454b46779a8e297a230c30508c119d618c8c2484830c0c120425b8c3a18ac12d46738a3a0e5a338c6130c3a1642336c0b9140519ae101816e8cd302e45024667817202f4512466581722562027c04f1cba13aa318c0bd0c61100e01184030caf039415046538b4e0852323c4a5054118c63188ca48c7302e45114631976e113c1e783cd085213ec2ce8bcb0c6212f4640859708da38241f9848f889e0f3c1e6842909f6313c001835f091e1262318c1331e8e303426445e784063c1a1bfc01f06fd178605c8a0e8b6f067466e45a9817227d22b7c19d1df9142e05c8a1084df0544182842519da187a0c9c0a50b6d06163308e24823b29642638a8282071784052c2191542040c08e8a8b02063a1c55081930a16291c081805100122a2c3428b7d0d0e2e9433e8b810cbe193c0528a75093618c4137856f0d0e193c5be865f0d0a19f45d284b70c7206140098b851a961b242d483d11716179a31cc87719e622722b7c3050ade2a7a318c10300a2126c523850b00122a2c0aa84b71136004c6a583d10c62061436485e717160e742d44631939e2a1410280768c5f06dc66246099c5e391c66240a5814a2a0a0c9c1930c120022306c60d19e5064e5508103148e142c0a8811d15163a1c22841038012014408185e90326131452c41938c12132425a8269177a387c5ee81410442064c13d81a1058518262638a588bd3142c0818e1f04062ef410b8f5b148d146e13488508a17014454b41d7805a182c206843f07962e1c1e8818f86ea39b403741038432075c523805100122a2c081850b0a3617b40c7431f863e352a0c7c5a909e615cc34284b316fa19f43148661170229d40c2819d0d65061625b81850026352c36483d1031e179c5c688f11cd2244a2f3c9571cd225e20c2c89d113e21dc42d8205002e06122d4ca6b14be29a42f489cd040a094c3428077174a0f441388d4b002622422b9c4f3096618a4342867b0bce0554182803b170a35bc729450b953629cc53284f313a6121454c85a919de1a143148661174a33c448780171e721b244ba410383ae01440048a8b02062a5c53384f30bda029223bca5d0a4e296a052c301096e12cc10f8e150c520f446b783cb07ea31540524103948e075c0288009096a2a2c08183010bc6169c00e83d11eb20f7c2a182030ae6066c5ef8cbf07660c3e63f84af1ec201c2081c5891536299427984770b4e00741e88f5907be150c101820903ce243c0818a5717ba32040d98e0917be112c72b4103896e3844081830e83cf13cc0ce835503cd040e279837b09021954081854f05dd075e00481d709862a0a0ebca830012131c52c8a8b148e01440eb850b0a3617b22d4ca9b0a4e2a6228dc48514e9142e5458051148e075c28585271541142e0048051148e2a7c54b8151099b12d42d3801d07a23d642a182031746300c100834f04ca2f7c77281f11ee1075e12984cd0a1618ec3428ba5090a0bcc0eb44cd84a61332285ca5f14e6054431d8427170a224c4b78f6f1211133610f863b16fa1a1c5c08b710472146c44c44778d0a2e942d3801d07a23d645bf8543069e080c6dd8bde863f17dc18f842187ba) (ReplayFast.packedGroup 6 0x126460684f115362eec12c8ef686b70ca40788c0d14ba0d0e05c89f08653133415483150a5a13c42ae82a9062a13c4296805901e21a3c2ef8a59182200b41ad819d0652247a18ac38105522d9418a838100b215bc4a7802d06b60ca218ac0f107022b8a154c0f105522b3457d8dad00b21034016860b06b62eec06983cb07a6085c21783d1068617fc15382f7062a22d2154c0f107020aa426682e7163e15642788c0d09c915662e48aee89cb2b4c24c8b18855303c41c082a9099b0164016835b18150aa61548b1f0a5a2bb4278868f16ee120412c8a5087032f2c02cc0590cee02921adc0030bfa12d470d8449088a000420682a1085e0a9c1ad801b0702196a21ac02d1815105e36184e487e7105c523439589e22bda144c3cf0bf60f2a059c0b30511040608089c70a52270a186c42f07e5016602c830d01670ab4107801103fe182c0598f44861b016404483350511020627c80808513103401683cb1c6638e4218839505ed063e59085291649032e29384cc811300b4206801905e60f3c1868d4a810306946bc4059810201640418981010201640418dad01960cd42f48083081a17f40168bbb01a60f2c5618217085e0f442ff807111460a2418a8ab505ee0dd404440cb81962ada02ccc0d00b226fc02c8679031e14b44e0418f881a0f2c1e8860b087e31dc016826d031e264a080c5270ab1016602c80810cf2040419a840d005a0f2c63b83d11b5a029472a8bbb05ee085c17f84350c6202e44f1463182a204e430e864905aa2c7221ac0b9145d016633c81010102016421a868b0c621034016860b079610fc1e8869d159518c6345840d005a182c1e5843f07a21a4c5b28499160501660808679066a126c0808081066a0b1c6d680a50d3618c4206802d0c163d141e5843f00b20f4434e8ab91de2246a34ec52d031e2ada34dc40d005a182c1e5843f07a21a4c34bc0b9146d1a4e277852d031e11440a88b168cf319e419a83568d1713cc2778b028cf336b4338c40d005a0ad615a80d28ccf14a451e463189de2b2a136c4ef1381020607880808443088411482e904da0b0a2cdcdf50346082c1f64573825204541614563817225a22acc52d138913362968a3a8103303404084cd0196155e528854b81722792266c08d066a1034016860b099a16c40528519817227b2266cdad01a610bc71b4081981a023419a80810a960cd4206802d0c160f2c21f83d103ce0d5c2664081866a103401685fd0c160f2c25a843f07a2079c2ab8b991de20d3c28c8dad1caa2eec0698f4505ee08ac11180490101155e0f381d686af10341e5860b19960bcc1ab418f831e2e1a2a5c54f0936152a2a7c54f15ca14b4573454f8a52149c574454b95aa14b45694519924614b4492430d97260f741868554899b1a145c38b9506ea0bdc17f82d515a112c627988ba87930f441e440cb85e6032a237c3dd0ab1051e24581468807129420143b9802e14621d5c35f0aed0d5e206855685070d7c14140e189460382146c46f051904f61ab83aa813b04f404e41e38382078a020c3b9008111d66b5856285b313dc16c42e997ba0ba2085c431021511662438f2a884312f414a441b86be1bba0dec54903790f4e165800c875f13fc20d433389ea32fa17ec2c70db506562778d66800b00140ca42e186ae0b82041c11f010509be1628ec8843713141d741e789de2b8a080c33508e903c62638f6281c3119c77583cc811b103425f82fc809b013404682f681bb3dc40fe40d5842e3c12042c8fd171a2212041c1370666064c04181e707a60df406a80b901ba038404180f11e7213cc09b819307a602e410c890302ee2164137808507ea31dc48040f1826e064c1e980b906fa0864165808311ea28245c6887f04de15cc182854f0a961a5a070c631140103761be8151033a086c74d84f3042e07f410180dd0b36280206ac1e706660f4c09b8219010600940c9860301c202e40788629020217ac4f989fd090a27ec210817701a910860a8826f060a1c3c1fa8d2b00790f4e09b819301c20e8605c8a2c843706741d085e083cf116419983d3026e064c0708083033217f420683cb07a20e1421081e70cd204dc0c980e10332182c2fe84b5010610341e583850842054410d84f3005212c4266840d07960f44305843f1e8a3afc719842f180e3db417b821706ea17fc5c388dd0a4e236a258c151081a0f2c1e885fd01c206640418f6f129a13344a586a711fd086e279833d033a2e1458e84b1175e149c115825716362f846cd41e789e604cc5b18b1703ce25147b7821b11ae13340428b608843180c2ec43858c16111c20683850841196e18a82f68c633ce447c45f389e62bea2f0cb7d0d0a2e045d2839c8b930664575444b82a22e121e1c3c107862e62070c0830c06038419981370326020c33b85d909e602e479c88ff033a05dc22588868b3705dc44045978a4e285a070c0e10a7b04dc33481928897053c22540e18106180c09b819308b20ccc04180b90a7a27e427982cb09ea18144438a3501c20214519453d81720b2c5c689f9067a23fa075c0eb0a17053c3384459826e19dc0c94135842e08040fe8257040604d45bb444b99ba14f431d4333826e064c1998ca487a704dc65d8192812f165c04b859a867b079c648833c877f13cc10f433d89e63aac32d8663174a177c1ce4333826e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c10086150c61199e27f86668c6318c43044667805608bc6978e2f0c62199c125814287730ee41004667845e00ac0308edf0c6235140a1457d8a6215f232ec4f31191196e46a852911a11966296857a8c6308bc01581e3049a0d1a263c4f109e62882258c4c709de12c2263c8cd09e222ca0a4c4c7029118be05d8a0a8c1702ec48245ff94ea02f4587442d99d2168421641e98c9607a22fec44f048d09b613689aa8bf7262427889c08be712941cb45e989e2237a2f0c4f105f5173e339850e87b734741ed8d4e8b930dec35b45bf802e39aa0ddc4c1173d010e01380430ab206ea2d5c3cf07b60f322cec887171a23fa17bc4f700be0b2c17b84ba877338bc12b82030d1e1854091814d077110b620d842d19d1165605c8a8e8afb14bc592457b89e21782154c68b05510db61b682de8ae732a4653456f86ea02622b6c0bb1431139e05e89d4894710a453f448b91aa14b446941bd837a2d6c2948b5e88ff14bc23f4417882e139a21cc52f0a622da2199c9410a5a250a109c2130a8d09fe25184a9083215520bec24b02fa173c10a81f50665011621c804501d109ee30184fd056e0afc13d827f03a2122c5d140db8432036c5d145658a520bea2b1ce2f045e08046da8daf18723b2c76e8401042a0ff407445598596081209ec4ff027914f60eb84e285ef386c222844908b2035a0d4c06109f2075c0bc8dbf06be0bdc22280d707ba0c8416f413d87ca379c63b855b027a11242df40cd89fe06a41b38ce1019a01e2280cec30c81139632c81c3188e1074662824b1de9138e6678dbf099b0a0c2d08396897313fc03082b7057e07446a644a1800e052a21ec4f305f5103e24081850caa140217dc303196d08de60383df01ca100410dc57d0879010e207823705f6010c10d445987be3882194c4c119ad091e27a83cf079a091c1944447804e052a1edc3f507b510ee015822f1b5a30e4765840d81a21004074421b881e086a205c2c91b45101e1fe82c51c5e08bc6da821505720b046a9804b039d0ee63178b768763101c257438789822ed21c2c4bd040215d42b24379897a0de46fc8c370af615d46ff41f188ea07c415f8df708350d86117839883af0d7c2dd855b03ad0d5e1ee807086330d9c0d4851085ef018414185a11a310bce0828510840b017c5c741d78b2a333a084c3010212319a0e5c2c900c230d20c8c0610d31061e0f2811d9dd2074208cc36107722eca085c0b910f1042665c806e81af13dc02f82b308fa0d22059c35518b101660178a8e80130474004404d833a061a017c059005210341e5802f07121284059810b05ed00be017840d07960f3c026805900520642017c5fd096a10341e783cb005e013402c802905e63dbc1c38e5519960bdc08481190ce22eec069863f0456012406b40b3881a0164014838909c602cc250419186ae116466540d78136072c0f58722809b01643018059179600a468980d716920164206819117960f2c1e883b101ae0e1458681d71516020c55f804d168e19ec75d88c883af10345e580d7005e2b6206bc3b100b200a4163831901ae2e2410284f3081a0f2c1e883cf087e01640148d131de2252c0eb85271299081620680590052035c1d8804d06320f2c1e8802f0322344c56682050be62c0457f8ebb116908161d880d700b210341e5831900520b1c5c483d1079e10fc6898ef103ae24a4293892681af0c641d8840b040a10ec0c8808309e6103402c83cb070a0f440148d131c6610bc0eb80d7042e2b1c2938ac50bfe229221dc083081a0f2c1e883cf087e01647b784f31de22462102c4f3081a01641e583d1005e06440148d130876075c223852715be2ac44568c01040a27c2223cbcb081a029401780b913dd10ee02c840d079600bc27983d1079e10fc0148d131ede10ec0eb8ef10a4e248a21dcaaf067a2482205c40b01062ad2205c40d005e2b3218cc3b100b210341e58385079e10fc01781910052344c18c840b087613cc0268e33180e10bc17b80d706ea085c712865d0cbe2dc458d8689088d12463368a72888f2c6462088c08877103402c83cb070a2bb2205c40d00b200bc1e5838515a10c6629e8ad0809b016420683cb070a00a41638011001a38cc18c804c876317f425a840d079e111c1e583df191e0164014871505ee0edc1d88e8887c7199c51c43d38582072a1ddcc7f0b390e5622b82290ae50e1e02c802900ba0f4c30183cf0796118c72a845505ee36ac6758458870314b4591435b87c608342a34345817202920f3c1e715b10ca672685ab012d0c360b28bb8822f11c4286408d89ee045a044c3550971016602c8089065236b41a2840d005a023430580d3079616c4222830c868b0d14044832900b2130c2058ed11bd60f2c1568445070e15b4750434597960222059c2f7089219d2044c059011202cc02c42a9872a2d2a02cc2a900b20ca61a282e10876182a154c05905520e04194835b0986102c6898deb0796001c2228449070e15b4248435b8ac625ea194c2a913020164154832906b613342968977131213c431d868f10e2177c1bf8c11033a23ba1adc2a907022702194c2a901e2260a154c32905523034564432986b60ca41548dad099a2eec55a821707750d6e1548059065204dc5654329855203c455642a9811a0aa218ac4f717890aa62668329062a0d6c6d682a909e2) (q (ReplayFast.packedGroup 6 0x2a0c13a80a7008e00bc53a836b02ce30a40b4820f1bf20a5a0b4c9131532179422781691515059e6568167153d0dae053827514ea011c44d830306d60fd460c864d172a398416a82d311e20f441aa8d1d15150dae1e78d4f087e2a2c2798b97122109d613a81f2866f086450b4279805e284a13ac0a704ea19a405c8279145a28cc2f282190b610a5e2d885aa84f302e46568a3302cf1a2c25382c302ce06ac7694275814e19a410980b90606086451a83db0a4e10f450f42138172221a0b4c4f309c1029e0538a670bb2029e01780a702d22a0a0bdc02f150505a605381f282cb00bc4ff40a7814e04cc0b2846d02d20cdc5538c9b041e07fc14b826b057e0af413a82791c06150c0bd84db173e13b41094337814e0594236816909e2084e000889b0606000c10c83371936083c10b822b03fe095c135827504f2380c109814d07be04e4696861f109e187431383f5014218a40c485551cc606dc2b78dac866f2a9419b82fa85bb08641b5416991362a8c278856482cb11b40b280b9079208640b48c9b041e085c11581ff04d609d413c8e031b9a05341e881390c3a1924714888682d3222406582fa82cb14cc05c8165111a0864065816882cb14a40b240a788860ab4023802f08da029c0f98a8905ba13c42ae8b7d0d0a25c432f8b95040a16d21b8c0b9142907ce0178cba814f11b410c82ad03e6029c44e8aa7154a0c0c2788337196d029e1b580a706e213c455143718c66226a1b5c3370b2507ce2368219055a02e406580b902ca22340b4c3c905f5059627882fb110d029e43b85e113b101f658f8529163501ce53d852914ed011e07f802f011e011c03e8cad002a0ab41658df503620dcc5c8868b1b5a0b0c0fa81f317b201cc1b8836b000e1a4c63f84011e8501f600a82ad051210242008df5034606c472b8373041603a40ee87f300fa0cbc0534047802a0ab46fa81a3036205940b4820b0586077434582cb171a36b41448409080208ac0238e5700f9165e2cb8a148d3b25ac4b18967047e257a34dc95b017225ba234c88d0a5222220eec46903b91a66293818e8d273b6c1e7469181720b72345c2650ce91a2603b89a28d03238c29688e08cf7149c29488e48cf3149c2948b3c8ceb08ac1004577805e15da339cc0f12ed19c605f8aa08ccf0e5c7af4631803239aa304c0031a510f262788a3685a30d5475583c905a117ee05e89d88bb726642948994828f051c4d245b5805e298454580fd121516ce7438a8a8b430dec58345839a7a149469984ab0d9e35ea2bbc21916110f1e1e38d0a89fb3d0445c44e186aa0c046248c4b172d0ec61d88070811f13f42708cd5011e36422b1c1b9137915261e38c4081fb0d546458c4c800b0694789800501f914f60d7812c89fb33546c88d951bd1028e0a983050145117e0d7845e89f724e4294893489432cc42948b2e88eb14c42958b668147028c3408d6e88df10b46b582bf0b69103e298852b16750f8e5a8852916a50d6e4da852913710c6605e897c8197032c1f142f1814a2a3a0ecc5b306b506f60ec81bc840b0b2410242c589ee0c62070c4ab01c103c608f80f080970b14025428582e60bc41af83ab050a11d421682bf1d5d06162208184880f14a408443c7978207a21dcc4ef0bb90e96279837b081d09b607883f2828f14a44d040f18ae630340784141805e267a078c0f10ae60e94136814702fe26146d6822f1d9608046da81410c122e9430a86850772270422689be8743268c29689a4828f051c136c57301e20e946d683c704da08bc61c8ecb1dba08046da8401028233143048ba50d0a0e84131816301d10f1e6d6822f0cce3b2c1008db50bf60e840a084a10d090e962b983a51b5a08bc7178c391d9611bc6da83c7003a08521dcc9ad0a5a26ba1d0c98b0a5a26320f1c3f5084903c62b98c0d01e1050614c81e304d503c62b98dad01e20e840c98141077205fc2b98dad0c4208bc717885118723b2c76e84011b6a101c23783c70b1e39c410a446f9ec612d42ed8c388877149c2ee43a18772051e0bf857301e210ec310822f028e08046da826b0532182430a846d03d20e8454b446d8cd229d21dcc5731b5a03c4236819308de050661c83f50ac60ee461c83f5045e36d410086210282183c30a864f03d21a445a243b9961a2c7c27783b882830504355860889432e94304446f8a361762203c40701d111b633384438bb2299a21dc44f1a3a13ec6a7848f09f90ee62218b9a836700bc0eb84f70a7a0d7c00182e50aee168423740f18ae600bc07884a0828308bc76585830c1103c60a080f10ae600bc0d9868b166e2bcc117852d077106ce0a080f10ae600bc59b822f1c5e13bc2968630828310ec2b980f11b5a0504606802f166905065ee82cd005e15240a08af31ec6214461c8ecb067a12d42008409126606cc72b85110b1e11b41e645db89fa0f32250cc0d166910ee2b9802f0ac62c1a1d2c5630ae503c62b9802f01e22c9c01786671d1a0e94015822f08760dfc1008db504ae09ac14c8ed9029a176c49943a58cce00bc2d48a6081e30e942b9867301e234a425086708ce700bc2a48b270ce30b342278d1d09f6353c27ec09708db11b4717853f1c990e962b9802f164e15cc0178667160e15cc0a3c407087505065de814704d213f41108141074919b60cc8b4081e303c42de8b288c63) (ReplayFast.packedGroup 6 0x2c085813701120b7403e82dd001604dc15640898216086416e800b026e378c0bf8399042e0464044863b051902261728089029e16da085c2cb02160b74041818f00fb2e3403e418f85ba020c15640a3831e028c1c0410b84320b2c0858b8d02ee002c05282dd06d60e9e05c88ff0af628da1b5c0b901950c2633c8b3b0a5a2ce2085c21902160a5e005815381060fca085c00b014a05fc1cc821702163ce416e8411052e022604481528217002c05282e51e72042c146c28d10c5042e005810a85cb19ec34042dd80160fca168c233073103561fa80d480fb01f458f857b12550ab603e863b117d0a865198529146d0a5e0ce8cdd029e02e4234428d8c7615ec46f428b8016006a144ce0f146d09d60828d3884a3094409540058022001211fc0bb0aba259211ecd7f0c4507de5c6895e82d706644974111840e044469e4115822a069476b8dcb040e04ac0b58e0a81532a2c054835510b502d66ed838e81532a2c0fb88a0811f377c0748d6905c900fe00a803f011e36446fa81b109ee2e7405480b4845b14ac2988a3a843b14c4297821c81f30d7c21682e51d6203e210ec1991479076e05c8a8a833f02f44e74195945614a4513419181720a32005cca9001628940058594830302e4486417b817a124a0b4c55304b5059647580bb11cd054e22e89528237081c24140a38a661a6204ec56b18ca3862044c5290a4e2552023c93100ee24da005c0890016011c05180898112011c00c82ad153e054c0448047003202742478a8b04a6046a0a9c04701f6027602380191a960ab407a809d0112011c00c82ad15160c2454f8089008e006408dc8470406352c1e88a9700ee08645504089808e02240178133021e03ec2648019108e081c1058d4b07ba0f8411682c3035e055c5ec8369076103ee27a8019108e081c1058d4b07ba11e41dd845e8113011c00c8d4b055a022407ac019059613dc1d58f090976055c26a8d6a8113011c04480a38032211c15682cb034a13e467184051e2634f40ab84d71a6502260238019055a05a434b80470172287c2778088813b011c00c8847040e082c6a583dd07c211e422f84af1d7e19d40fc84091d9d0226294868f1a02177c1a780f9033602e460889f8808f011c04e817a80e70f642948b7e808f0224005809d0112011c16580a300222e2c31f80f500e6064408d8a8b01f60c0454e89750a520ee2039ca7b12de01cc1dc819f1515046e545891305122a641aa841e81f72a2c299828907ea0bb43268b951a8235f447840a3813a02240a980a31516134c07d8a9e8147054c044811b008e02747438a9f0146187431486490cc2226c1818c1907ea0b4448841538112046c04e8153151634bc1d784d30892226c0d28d73025607e44ea830307b239845fc864506ea193c6ae82ed08fa0fd4217849d0541054e2998e8705ea0bec44d411b94ea027604e81f2822307ac798409d8112002c044809d01722814088811b09a603ec519411b9466028c30e8661143e0d540ca8a368223011c47f40fb834a3b4a051cc9b042e04e409d814d036e020204ec0890596028c00880f501f609a45de8ce31e26027428b40fb8112028c16580110322011c04480a3002203ec1658b8b0a6603d408880b9047d0446299833505120fd405c81650d3a0d541bd8d01188a28c207dc08901460b2c0088b8b0172282c4ad85290772067c50040f59d32046c1058207014f0b0c13186748147022402380a70146060407a8d47177a085c05c8a1d0a92220207ac0470112029c0518181005e0cb429980b911fe08fc03084d309fe03ec443830304821a5451683c702a61524230828b0e9e32bc26885d103b6044407a823d043908fe0448a1d051217941fa8487189211541a780e11af506060c08bbd0c06085c05c823f06aa09d42a48cd106f6258a13ac355110a0e9c433423f90b2152447e4181866a14cc05c828907ea05941aa8d01189228c20b2c8fd047e2412051c0a7008e14cc04480a30172280403083af09fe113c08a8df7034a35ec07ec50d06b23462051c0fd0c0602e443f88f51406028c4ad40fd866a14cc14483f5017221fc5018a0b18aa14a42778b82814f011c044800b0cd2029c05c85330016287c69783af09a613fc08a82631bee0694095850d040e3d5a053c0b911fe0d546808a3680173dcc1348bbd0016000c28b8b7b1e2502260448a670bb20226053863f01122a7c04480a70c7e00bc53a80fd02ca09d4545416593aa0f6427980470c7e24441aa8b7f043217b207ec0a7011229d431f804701fa2a2c0088aa309e214a42ae867281fb24444ea835509e60f6416e8b7e8113029c31f802f01fa0dc401780fd014e18fc0b280890172060450682759e8e113c68e86931c7238ec6598666830300bc02388f70c7e13cc10c802f0b2e087a044c0a701fa0594023802f002202e447b8a1909e214a40448a0d181e15744ae40fd814e03f431f8169817228ca07ec0a701fa059e65680110d16211c10382c3035e0c3207ec0a70c7e0044023866902ce05a405c80fd09e2131c5188c0f03d225ac5e085df03721ac4635814d042e2ee40c0820081fb03f45188301196e086406540fd8a52104c2598cb70aba2e54330830112c603f46078a1c82d302e448288fd09e2101a0b3cbfd03361a5c27882590a522de2053c0a714ce1764053c02f04ea))) (q (ReplayFast.packedGroup 6 0x13dc120407f8a62223203dc00b026e065403d800b026e06f405d835b06fe37e40dc866b04cd01ee0058137032a002c09b82c9171a099c0a783930af2185c09c821703fa080c70883d516a900f601e80eb00fe002c09b8c0d010a3c1c101820d176207740cd807b017203b4296837f111903b61bf80ec80f7016c077852d00f62282077c05b01da01ee007807a810b0dfc43380b910d101fe03282c9171a03ac1be800b026e01fc16480850be203b429683c501722232076c89f0172222a042c0850172226201ec03d04b6187400581370502002c09b82c902fe2e341cc82170272053c0a3403d801604dc164803d1b5a002c0bf81370732085c09981cd03020a040dc8f070eb6080c121816f042a09f40e480ed01de1cfa0e4c37f11410606005817f0732085c294852d0ac604ec30d8b811a0e303455240c981722a6201ec00b02fe0e6410b86490bd60ef45c6800b028e053c1818e29007a0a4c169845b0a6a03220a3c2d105c9014602482dd00a2019a081c439066502fe3158613073901460a3800b026e01441be8103146e28b429680bf1469040e05c8a97154614b43384051801604dc0c0819d0206002c05d8b590a5a2d5c14d8c3704ae01420c0c18111f614c44824181817624fa0a3c00b026e0a8405c82f4826b006c102406780ce0724033804905ba051c0ed868501062d0c50d857b12760e4c463855d134e04d40c041db85960bec2ae822d03b607da116c083127a15ec5a541f783ee22020a3c06705ba2cfc10c8083169214b45a540c386aa0f0a033c04905ba051c061868f090204d40338a25017a02cc4b2863b11e2060443b40678d0a2e943478481096617bc0a380bb00ce26cc49f81350c7608b209ac685174a04d2061c04905ba051c04180c3020728942988a368187012416e80bb028e0a44061800b0205030e04184990c860c040a8835106a63cf418382d50176030c4dc884510862ea4296860f0c9e316c19182ea852302ec0a3808305222d642968b570106002c14dc379169d0a46041817f0602054479e82d501862ea47ad860f042e193c62d83f503e1051e075833d074a051a060c68f090226ca033c19d06aa019c0608124845b06044674195845a0652133c65b0a6214ac4714147828e067e03e8964828f0b2c2ce807d80160d12024c049028e01f42ae899280fb012403e8147033e264a125c57d162614b458a419f80160fcc041819f0be211ac29685b8833f12642484185974a01b20a3c07d0092051c0c2855d00160fcc783820319b60b64298829a830b002c1f98f070ab6020c0bf800b03ae1b3c1cc82171e02066c20d4169981a0e820a3c147049606140b4800b07e615ec31d8cdb06be2f3c42b418582d2002c1f986850af62e940368cdb11d901b60a88bf300d905a600583f301060ab400583f30a6214b44db8e7f19b617c41488266828f002c1f98083036501f6024807d161a002c1f98993028e05a4582814701062c2c29884410b422e1a0b4c00b07e6264c2408083028e2c2c2268576828f020c1d281470c5e2c520a3c3a5030a2c3a03ec04900fa051c0b4819f141d05a605d84a2828f051c2ae800b07e6020c783820302d216fc1b58b3b181a19e21b5c52d0a52303459c4169837205bc0418bb1033a21741fe84fa828f051c0b488e90b7e268400583f312ba1a3c31d861510da33cc6ec8dee82d3002c1f980830af626920a3c00b07e6020c0a38f03074101f6024807d02d1092e00583f301060ab20b4c1690aba092a0c2c37b0309092e1258961017a255a125c0b9017625ca0b4c00b07e6020c12582d9002e0ab41b580bb02d22d0a1b5c16914410b6600583f301060ab47838203176206743058942855b0c644dc424b8a620ab400b824b05b202e40b48a8a85b305a450d42ad8a62002c1f9824b1e0e080c14dcbb1051b067449f424b8a6226ca03ec07d049615742df800b07e618ec347861500160fcc4de896510e233cc6ec8472849701f4146855d04950a3603e855d00fa002c1f9857b068a239a140cc0d020101f600583f3010601f412583a51695092e00583f30106270203ec00b07e614b4294807d074a3c1c0dc820302de2d1c1fe8f03119501f603e8f03137d01f660689c2809301f402485fe83e300946da820101b2041c13541818d0e30cc3278b71029a04ec74f81b705fe0a02028c151175d012603e804905ba3ce402881811bc6063c65880bb09d2221a0c7c083087106060418b59030215ec49f4181810604665ab852d16b1014608c818111fe020c23f844b001602f402889d2830302ec08cca250106002c08c81810896040e05c8102823302e4688410380a22a3205acd1106660674056cbaf0172096451540498092378c056817f001604dc6fc8233186e00941068efb04d60cbc6908376815b002c09b817f05a1026e0bc82830be207c2024c10305ba020c64b817f1bf208cc61b8025041a3bec1358ee9065e0a6c6908c1b01d210540098049016a026a024c013015a01246b2410380fa05fc005810301060b42081c00b0206002c4ee409f849613aa03ec07d0432027c23640cf80be035c22282d8813f0b740eb808302fe31dc6f384870b763ae41f283fd08aa049c25481d91966396c23384a70a8203a42eb832f04d60b0c1008513019e079404f410b927214b449b4089957614b455e407d8596) (q (ReplayFast.packedGroup 6 0x1046de40df81be001414440df800a037a081c01100ba3d3407680cf01df088c0ef40ed81da10740d38dcb19f103b676b8dfb19f5037e05c85b281b700440e58a7481a7001446484ef11bd03360058136800b00446a380cd0022036c0698005001622ac0d28517061a074414f8bbc81b709a400840d3819a0044276812901b6037c0698d8881bf115c06640db8022033400180db02b63c4a06dc011019a04a40698517002204a40e08d370585034e1308f66800b033400884ed00ba00140e18d86800b004402e80cd0016004400288aa819b00440a98603019a09b456c40cd8c0609b40c980cd005e1702066c26903fe0804602898309da074c56b837b017a2b6c6d680da8187007c20080d2818302e443d40ad98fe0f32008c011052e0086010844281530b2c3024021879213c405c8aa28023008405480110ae609b47a38021015200442b9826d00be13b40618c4f088a112406b822f03bd00460548457015a03340618011018204bc1148634819b02b4054815d018717a445a40ad80420b240548457070e2edc0568bdd017f05640d783ed0b5a34e205ac68b10a238bc13983ec815b13b40548021015a2fc422b868b005608bc4288e2f198a06bc79881eb025a0754286850f00060d1c2c7835901d217cc1a640ad97ba0302010c0a9015a02d401080bf02ba03041148ee71db102fe27784f3160609b422380be816b13cc45a40b3846a06ba056c0a9015a02d405940c188ae06bc02a40bf82ce1a2c7b1822f10a215cc13684b7098205846da80dd02ee2e340da8275048d02d605a815d1bea01540d58011025e0aa45ee8682816b0aa4276857304da0b2c1948bdd171a12ec117816103fa08046da8683009634e42c78246815b131405681130167197445940ad888e09b2055c357079502a656685c709e62b6416484f115c600bc247844f15ae2b441e783cd07ea0f447798add182e091a050c4e504d9023645784b1011902460a8814f11b1023600b88ba810f02e4529408594aa02e44f4407f81762d4203cc34b1b260d2203ace4b0695019e0308ccf1b7e123c0eb81a9099901664f3824110f5014667082c506ce37a466a846700f20334055809080770b841428dbf07ce05ca014c5a307be137a00bc03b001e005c0148085047d00a600b800f005e030401d807f001d005e01d800f002e00a4042863b058e2e3403a4029801e005c01d8f6f00fe00bc31d88ce802f003c01d801700a2019c02c802901760e246db88ff089628b2014c059005202ec0598a1e8053014402c868f0c2a00a4041806d128a12fc18d893d05f2253a02cc08300b1019e01d801700ce1a3c2ef8615073a003c017893e80cf003c01d8067010e0232033c00f005200ec041802f05ce019c05f808704ee2d0c296866c810f020c01784c302310146166800b00a2006c74e40518106014402c80bd0c7602a202cc3c10a6214bc02c80bf0186192416b808705aa0d3c1c48e9d05fe15a2043c19916990166017819902050146041802f00b218ec02840598052020c017808709160164261840a810f020c0a7802f033202d202cc02f10be122c4638355017e130c1eb40178076003c02c80a11932021c24b8085002e02ec056800b0266037c1c640ad817618640dc89648143003c01d8059014202b4077819d0d6a020c01780ec81df028449580ad81de0fc4056819d0276112c62f8ca08277020c1438438815b03bc1f88083005e02b41da842702c903be6f1800b063d02b601782870205028603a814f010a2e1465840858332063a02cc00f0076021402c802f161e021e1898c7a80b300bc587802f07e2016405080870c710286017828c810f054404180ac810b003c01d802f014239fc0428087117a179c4c74087805e39fc043802f169e0c4463d4087805e020c67a861b1702126404340a1801e00bc0508b0e81db066412540a1801e00a401d862d010b00bc042814f00fe2e1449f4085805e233a03fc083005e066408c406782d6040a01dc03b00163072024c00b159500ee005800f005e2b02007c03b18e6012416e8067007618ec03f80a11186003c31d855d1186303c4cd407f810624cc2bd8b36809300ec639803b00ce0b7402480a116590126024803b00ce0b74042808301da01fc49640ed926602cc2bd8b30810b0214050c2cb0c7615744cf8b8d118902160418933043e01fe2bd8b2a80cf00ec03382dd010601fc2b68b3080ff14c4596407b881e1282033c03b05ba020c10c8b350a5a2cda028c85f0af6235201dc03b05ba019c028800b026e01ec2ae89c10af623ba028c04905ba00ec0338051059218ec03f8b8d00ea0b245c688ce80ff002c09b807f0af605ec5ac407f996224fa028c2c905f601440058137074e24442bd8aa280f718ec2ae808480eb02ec4434051971a00f6109889a8077012416e800b00ce04dc028803d007601fc03a853104b60c6203ac07b00fe01d2043c9731a0e26e203ac61d04b601d203fc00b026e01fc298817a80ff016c1bf80ed08f501d60058137137214b44db8e7f027633d410b8385136100ee024806705ba014401e803b0c261874077807e8077016c005813702fe04cc31485eb0c9201fc0a783031cc600ec169837501420d3c5f28075000202640db80870d4a05ba03fc00b026e0b245c6807f017611ea077c14f0b2101fe03f888281db) (ReplayFast.packedGroup 6 0x1b4059806f0202260c00b80e50cca25b2072c2cb09ee12ec69783af01ca041428e83591dc904066c7826c81eb0b0c75280dc816701b408c813b00de13e40598d2f09a612e402880e5064a14741ac84eb0a1e15fc0c580c2816701bc31f8cbd014901be059806f130503ae1f28c771bce0c742a080e10b9902ce036802f04da115c09d84c102be2f4c20b809d1a7e301c1db832b0a0602cc684406f800202d40378101001603ac1f9406f8002002c1f9806f01d718ec438406f805e046400583f3016a0e84037814f01d603644cb852d1331036663b813d07ea036410181230c1e193c611812681b317e40ff406f90ea14b4439406d816a01bc06c898301ea3034036810902560402084c00100160fcc31d8685030a21ba036c0010212303406c898300160fcc03780b507fa04340808685174a33cc0368962821303644c1800b08e60fca07ac00101b2260c00583f3002e02d408c8987131a256408681510a52183206cc0b504da078406c84c504620fda06cc26d00de006442382031a960f4409d810d005e03d411780d881eb0004344899c81b30004136806f0032211c6a5820108ae0fec6ef83d1040600bc09d810d016a040434280f501b20bfc6648f09069e26a42e98b7481eb0004136806f0032211c6a58ddf07a2080c017813b021a02d408086850d0e193c06c80f50ba60baa06cc0010cfa14ec4398c8307ea03ca037c0b5026e260c1368457027604340a0814503fa08046da83fb021238c406c810100020bec03783d910cd036606c81ef053a0fb2084c13713060514100826d08ae07f41fd8141027604244354145826e08bc4c1413b84da04641ca8c9a826f000405a802f00160fcc09b899d02a205a422841378d36002c1f9837d1c8504ae0178c771bce04f4243849b07fe115419881268233000408a8983002e262208ac5f504d9044e1d68078821b259c05c89788213000405a85db1322320c1fa8dad187102fe651844f059a091a031c2cb0032003407f8062816b02d41368dad017d036622b814b046238b47248ebd0402161c0a281ee817f2f7465683ed08ae00ac7178851045e331442483fb01b102d614b8982810b0004084403d88ae0e1c05f853c800b282c0758a1880030214000812b023200f401582a9000a00c4117845701a632b405a868b01b20b0c0a181d5068e172c0864085800204ac08c803d055204540028573157e00bc1948085022638bc5a283cb0406078a08cc12b000213b408c81e7027604ac08c8001026e079a08cc51b0002046208ac00109de045434b85b2822b13cc00081150326176408a84ed027709a45de8e1f186e088c5d1827b0ca504562798115026f13b40d2817504d22ef47038b7b0a2d04ae14b812b0002002c2778697032504ae00086771515047e6478401015504662d980b9051104562ec8252822700040028031023e03c40508b45045e38bc1018ddf093a0fd421280859aee2bc2010c5fb145500060008085004102f6190846e800302140308001017a0e440d48244817b02140898115017202f2061c06119f2345c0e240bd8186018400284ed13da281405e82411425044e21a8001810a030c0288061000a00c4000802f0076006c00585c6800302140618051000a00c40008113022a02e41458085018627b205ec00509da02f208ac0c300c200142768a59023202f6005839b07e50006000808501860184002803109da03b415c8223094e04541f980bd14b2053c1cd85eb02320d7c0bc8dbf0136019c03a8dfd095209fc1b6841905fe388c24f40bd817202f404280050062045406180510036019c5124119800a13b4541824114e9044e1af806109da01e403384ab00e9030e27680c281b3034406c8cc3049a0942042c085091e15ca042cca9010a044c547844f1a621a32089c085069e044c002811906ea0d04694822f029217fc6688428810b021408cc68d0ae502160898085023218242b94119823215cc2ac826c823304b418b8bd902b2373a089c0cd14b204641ba812b017a2b6c0178d1d07a2044a095c0cd091e170208cc0cd14b21a342e04111800e3bb40684085819a0214017848f1a3a1a341e883750222044e0028ad117f22b5a088c11100be044a042c11100be0214089c0d304d902160668085019a2db2088cd290ae5036e08989ec81a71a2c08d81ae8103089c059405588620faa01ecacd09e62b62008c6df0de61f2a002c03d00220204002800b03cd004604080110142069402a80d28187028409481a51dae33ec0c680c3055e056c09582110b05030e0d28d351af502060618005002213b469784d301b602040d2812b1da60442072c061189e304c07282a682073b5c69d850c81cb134c603842f00a5037e1af83dd05bd030e005803c815f004c6e0835d179d007e00f84010cad00f606182130186039401e81f3194900f606180e5194a030c05c82e709da004401e83f301be028425c80db039601845028d55145a34bc6278f4d1b5a098c05740e5817a030a06dc01101421464061c89b0206004406f8061007a13b405084b907e6036c4ea80bb151e00bc6978c4f1e9a36b4541837d04c62a5c057c0e50616030c11180af054d040e00880a114b1039607180e5058611f40d085cf1ab900f601e80df020615ca089c0b914b1017605d85948083017423283891a1e39442298539091a)))) (q (q (ReplayFast.packedGroup 6 0x1294053832b019207f42b5809e808b028409984b909fe03340c581d102f207ac08b402d89fe0284066822301860b0c75b81e5005900ee050813300a2018427f80cd0016134c1d780670432310c00d84c9181606541538c0708020f2c07b8433044613ac75b80c28047028409984b909fe033406a8ed719f6098c0e881eb004600b608b81788047018405080cd007604cc028800b01960284099805100c2033401d80d519f63b5c13181d105820bf40f584ff0a1a16bc016850f0046302c0118347080601140d6847c805b13fc5e2802f0142002c0fc802d181604f400d854508060faa06ac061014203340178133097213fc009819b0342035406182b901ae089418a80c901ea16bc2848074819306f40a28ba517d204840a880c881af028409984b901aa030c15c81a103360334017801301ba07f410181250c2a06440a340d583420284099811c8197006c21a40af8b0213aa054c42f0446100424e40a7894a37e41198379082a393c60d8d8b0acd01ce05080cd072e1402018c0a100160fe401280d101c6006a010c0a1026633ec0c38cf88027139c5128005800a008451684211469001601880050026029c296802f142628140398886814f028400589e1010628da018c031000a0284010800b13c2020c27f83af0152029c518888d147634bc131825d094e08dc16182a70a460d640d0850e815300c405480a10016278404183af000a02bc1bc8a38815f13fc16586051116129c697825d04c613fc22482c3046e0a9c29180c3031602bc1d4850e815f11f46ae40a98042086451740a7875e0084516803104f228cc21f80a10a5a05045e48d2f04ae098c12e813b02be167c07a82c1014e04340db80c2814f0014443806f0c9e1544177823706ea0a9c1ac8d5c806300bc509801300622812039c073143d00c60188533000a0084516888700e6287c1d78d2f088a112408282c501ca03b407780d680e7060c0bb8965021223fa018c5330142008400589e1010614a406583791461001600980a1005e002c4f08083006202bc2948004806300c4050800b02de2782018c0a10026002c4f0802f010600c450c8073141500c6050800b13c2020c053852d0142002c4f0814f0062004c0108083026604a45018a071412325c0548575054612f431e80d507ed04a6050800b13c201ce18180a10c02142a009c0a100162784041800f146e28cc2948145174a004c443814f17e605ca009c0a1001627840418a37001e28cc294802f0282197c5098021145a0b2c0098bcf17160d3c4b2816b00e6287a057c16f014101ce03980ae814f029c0178a190a5a0cda053c0a71456087450c40a78a6214b45148199141d0086050800b13c2054404180a702522fd410181fd02720084298852d046628a209cc0a70142002c4f0815102522fd4101808302722f040fe802f031228642968233142d062610180a1010607f40f48189001e282c29682331411062610181fd0142020c11980ca8253029c050800b13c205440418ced0246185451b85310a522894519802f001e284c0f48a04814f0284005818913c1028606d80a1025208bc0fd80a68143028406d418d831a2fa20cec0170aad04066978263020207f20cbc4ff0ae238120cac3590a3a15c46eb417982f2381207ec06109fe065c70d8179020a03f20bcc06109fe0bcc0cb40738892354432040598a5201cc02c80b2816301847b984ff00760d7c0bc80750956118c2d780791b9202c20b4c3550cc6192c6458168820713fc08140f9803203e20c7c18f1ab9007e252801e80cf00bc033419388ea0f8a09ec2550b0a349c32340a78236029a075c8b7001e22c206cccff0289025627f8095054a1902052c36519bd02662ea8df707990246013826c811b144428683b31a91022605c847680931624296808902163bfc57a400f83ae003c3188344801f00bc50983e5001e16246928049001e0f941e683cb090e3ae420083fd094e03a419783f50c6216fc73585bb005e075c04682ff05b603ac26e831d09b2173407081d9014a151c2898295071e3b8c42482ed01321944036865f0b92287a046c3e5079a17141e5400f801e12141f28d251b4e01260eb849a801f12145718485001600bc0078a1903ae0d12007c1d70092003c1f28c6911bd0126024800f02660ff404880d901190126007800b07fa229a007c049029e0f941e583f50326195417682ff05be0d3c0eb81930cc60f941e6843f005e003c06c813d15f1064e1fe8049073e237a0c7c33f1dad06365d28144802f123c05e40018002005a0c4c0010471003e000800e808f00040234073800201ca0c2c0010875060e00085dc8303000470b404d800201320bfc001196d05ee0008ef082ef000410f4175800218ca0b9c001082105be000863a80ef000403b416b80020ce20b4c0011d5505960008b7682bf00042c6415380022e6a0a5c001173105260008b7e828f0004347414580021a120a0c00116f904f6000833a827700042c541378002060a06fc001031102f60d981d709ee0d7c2ad805f09123b0414184af017a037a095c9eb0172295a093c00105f504260848b8c82330ae41e9410d800230c2084c2cb0ae5040611282c281670004259406f80021a1a036cc0d00da02cc19a806f0202067c4c140b3935602cc4d5800100da01bc0808983002e01444c440b38002) (q (ReplayFast.packedGroup 6 0x50a016c035005a002c00683f3021e003c345801d0022090c1018dc7058213d400281cf023233640258329036a34cc6b5826f05be04141e883cf07ea378403b8425117100d6016800b001a0fcc041810f001e1a2c00e8011048609341018dc704ae0dcc166800515c20ca413680910286336402581b701e60fd401a80eb084a2bf201ac025129500b6005802f001a0fcc087800f0d16007400882430406371c12b837305820ef424782f100820ca41368091028634cc6b58cd9036e0b7c1e88371000a00bc02385a9004b3bfc0b2401d89ea097c2d68db50476157c2cc40118016003c006868b021e085416181ff03fa00742b08e2f00210076005810f001e0f3c055810506d2148477240118016003c34582c30bee13d404e811f06d2148428781ed00220c7427540118022002a006c00d01f6002a006c21900160034008c10f005e1322006c4f517a6002c1658019091e00140158063001a00b4012400b89ea0b2c0088cad00163c5c2fa845717ba091c0d782c3089e004c0828850801708640054013811a14340fa8df480170044009801d001600dc032803b15c200d401e8355008500f657083d90112052201dc01109ea169c10785fd193607fc1238ea504ca06bc04640378022002c01b8ae11d0202da01bc01d0022004c005802f006a021c008800b0026007401a85330112004c008800b003a00d409380b9111d00d601789e710f600ec4f8401d82ce0042009c011002617d427a801100260b2c78b801d0c120054123885101a60414046401d802613d400882cb09762f7401e40138022002c2ab401187e600d40418013002200746928ded19460f4421f817b15b1007601a8083002200740088013006a020c01b8177008717f456c403781062b840028527159e0cf405f8ad8806b004404185568027004c0418011006e152c01a4013806e00440028012806f0fcc0088083006a086400e8ae1006e353c56c80410686020c2938185024e260c05c80b7021221ea020c083007300bc56b40378022020c01b8ad91c1a247a01bc011010600d420080370432007448f83f501060044570802f007204241a18527016618a456b8c19018100e61fa8083002200bc05a8e39079a10fc0a98ad6806f086427a8c7f00e202b42048eeb012d007600e85e307be0c3c2fe8ad9003a0f442d382cb176a00bc26482470a3a10fc772834f029500d61de82f11c1a241a008c26d00862f746408bdd06523d8c00882bf006a3bd40b1817c806b09b40088033837e3312008cf6317ba09b40488329026613d4002802f0596022c1748221040636d410082c304ae0dcc126824f0da60fcc12381dd036e041469c819b036a042402b8069065a0034772812500d61454292860f0c222e9471c867f1702051409b84fd002200cc0208039006e00d438c40338dc2011402880330e2e1cc439481550a9a108c14783a2806700cc06384cf13ed014639a87d2808b1bb438086d90dfe055429b4041859e2bb201dc527024d008e01184011e8e00140f8822f0063036c002800114ce001400085d8804b00940968d63025e02040a1802901263b12016c15d02b2056c00c802519ae352c6ee813f0262041c0684029837e071c1614027898a102a011c449019d00860138b8880272aac0008ab2800b004c002807d0141006e084806c8027028400583f30042018407680131e9a02a406740138076008407682bd05820ae405080230052018427f80cd059204cc0098ce30412037407a801b099209242d7854500ea0fac02a8505015d006e15e82c1047a0dba009c03b004203b415e80a1002600a4099805100c213fc066801b069619041b184711ae20acc01680e70062066c76b81031b060c9c0b88052806306f40c680e707de051c30a81250242080c0a68151018a141c03f8327015d00b6050800b0269006e01080a1019a0b24018801b1d863d542468b8b031d006e05080cd1d2200ec01080ed057a0ae4011802902660144164800b071610641fc801b01c600b424e40318076008407682bd057202840998051019a0b2404a802d006100ee050801300520334033835f016206f40bc819b031a02e405d8a908053008401180a100c2033401d8dbf055600a404d403b804200ec64b80ec807700842f880230082017402081470c2a018427f80a1019a03b4112803b03fa34641018125033634f2020c0a100c213fc06682c9189e112415580cf095a0ffc2d18ce3086603f42b381a1034e0294080402980c2333c1c1835f09fe0b2467185f11e96361416f866f0a1e10ac21b81a10a8a02942b34023814204cc02884ff019a00bc0208e9c804300840118029008900ee255835900e900a669782c919c600ec05081330972018427f8f4d0052132425380c30316143c23e842f180e10041ef821a805334bc03084ff192e00a406183590316143a010c0a10266008c028806109fe033400984e30042011407280730d22028403d837d0432028a03dc0b9153214a454e40738142051c05c82b1152d017603084ff0142033403d81bd0b8617c46aa8192808b0174009403b80760d642d2403b80c213fc050813300f23464283851f1dae33ec13181d08043008c03084ff0042098c0228ed70076141c0898d5c8077008413180451dae066c05081330972030c016802300760184066801300160a0c0cb835900e6) (ReplayFast.packedGroup 5 0x1bc32780030016004417582ed06ea0fd400d8007017a36b415a401b999e11b2001c009010a006c001862100260004004800b15c62b6409383b9077e01b448f81091155000e00980010012002c16584f709761304571812702822e0400e80270af60fcc0088dad02fe0bfc08d809d003e000c00388470416117c115832f022203a40b6804e803f004c00082cb09ee12ec2608ae100162b8c0178c4f032a0a9c03c801f069e016200ec00b0026000416584f709761304571802f00b637a41b38195088a007403c8cc10212066c608888e804f004c000891e8037006c0138029128a00fc0114029804e006c009800100122474093837f1151009e009800102560024093801b09ee002c01388d90c6e00341364027802615ec1f9863711ad006e5a28013000200240058177004e2b8c48e81270772006c454402782ee009c0118944804f002c013859b0362068c15b82bb013234e47b140278012251c47e863702ea2182012c1090016001431b822f1ec638bc6da816103e206d42048d39004a14fc0708d0280270014221400980120004017800515e5002601c80090026008e13681090029007600586cf020a07fa00ac0910016001411780270731004e0098009007e008a009c0390012002c19a801d0bea166c00a81b103460adc73c80990025007601c800904da042400e8091004f002c0028e2f045e1164253820d0402181c75a401d8072003e005800506c1002601c8e2f0072188401c8009045e36d2004c2030072007419a85bd001600140178027001e17d400483f30052053409180d90c2a042c0b48b0b15d609640244029822a08240148cc4804f00140138bd7005a09b401981b4805b00145eb8457035e2f6c14c8cc4804f002c04c801d066a0094009cf63096a34e4288850d1966055c0098692804b3d8c00580991a720b0410a4023805e2c9a00ec00b000a00bc00e8a6115122a2c485802304da29042238659150d008e27b800b005e009c2fa863717a6273c05e8309150a22545408a6f07b2060200ec02f092a007400883f31b5a115c31b822f0056103461c401d81e2004627b800d80be008c627400b8432002c345810f003a0044241800d004a002c087868b003a004412783730bee00bc26484eb063a047a006c0250016043c006868b003a004412183730bee13d4002826d006e33643918369023d0096005810f001a1a2c00e80110486080c6e3825706e60fcc01a802d00760ca4136803719b2012c0db80df02ca00943128527174a219413889488077002c08785f7005e00ea016c00b005e0034087868b003a004412183730bee00b401b803b8992147408f40378122))) (q (ReplayFast.packedGroup 3 0x4007854e8007003400480110c6e0fcc0038003028a051c5d285df1256004c79486af009900460018013000e0004568400d8006001c00980010aae00167178005085e0dda002c00b000a08bc0158db507d20802003c009000e002c0028031045e00ac7178db50402003410383fb04d60064047832e801b002c00283988013001c00980010012003407f801115b2060c79c806c80233364136400d8006004c0008ad10006001c006806d05960084011400d8012060c5864007800e005c0018011003613dc1368bd30921001e27b800d0012001c18284cb0006002c00d826d01f218dc45f401b802600040ce40078012) (q (ReplayFast.packedGroup 1 0xc400082e3000200c42fa8015000200c40dd8003004a0452001c00100620bdc08a40018432002c00180130002153c00386370009001e001800b0026) (ReplayFast.packedGroup 0 0xae6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21245 : (runProg 6 (evenMask 217) (s21245,get4 s21245 0) p21245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h74 h75 h77 h89 h114 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s21245 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7249 u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u75 Z2219 75),Z3436⟩,⟨⟨Z308,(R Z6756 u74 74),Z308,Z308⟩,⟨(R u96 Z1559 96),(R Z7455 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2409 48),Z3762⟩,⟨⟨(R Z723 u74 74),(R Z6914 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1821,(R (R Z7683 u55 55) u119 119),Z1821,Z1821⟩,(R u118 Z2763 118),Z4866⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z7091 u55 55) u119 119),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,Z2004,Z3098,Z5172⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u89 Z1388 89),(R Z7271 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2253 48),Z3510⟩,⟨⟨Z353,(R Z6792 u77 77),Z353,Z353⟩,⟨(R u96 Z1604 96),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2471 48),Z3831⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6968,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1858,Z7766,Z1858,Z1858⟩,(R u118 Z2882 118),Z4953⟩,⟨⟨(R u118 Z1125 118),Z7142,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u48 Z2045 48),(R Z3179 u54 54),Z5254⟩⟩,⟨⟨⟨Z180,Z5871,Z180,Z180⟩,⟨(R u32 Z1432 32),(R Z7402 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2312,Z3620⟩,⟨⟨(R u9 Z465 9),Z6846,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1652 96),(R (R Z7548 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2605 113),Z3877⟩,⟨⟨Z980,Z7020,Z980,Z980⟩,⟨Z1901,Z7801,Z1901,Z1901⟩,(R (R Z2993 u114 114) u121 121),Z5065⟩,⟨⟨Z1185,(R (R Z7169 u55 55) u119 119),Z1185,Z1185⟩,(R u9 Z2093 9),Z3253,Z5356⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6725,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1501,(R Z7425 u77 77),Z1501,Z1501⟩,(R u48 Z2364 48),Z3668⟩,⟨⟨Z591,Z6881,Z591,Z591⟩,⟨(R Z1761 u114 114),(R (R Z7627 u55 55) u119 119),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2674,Z4758⟩,⟨⟨Z1021,(R Z7046 u74 74),Z1021,Z1021⟩,⟨Z1957,(R (R Z7837 u55 55) u119 119),Z1957,Z1957⟩,Z3045,Z5111⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7211 u55 55) u74 74) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2167,Z3335,Z5399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u89 Z1337 89),(R Z7255 u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u75 Z2228 75),Z3465⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6761 u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1575 32),(R Z7460 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2429 112),Z3769⟩,⟨⟨(R u75 Z768 75),(R Z6936 u77 77),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1834,Z7739,Z1834,Z1834⟩,(R u118 Z2780 118),Z4892⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7114 u55 55) u119 119),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2016,Z3105,Z5188⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5772,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u89 Z1397 89),(R Z7276 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2269 112),Z3521⟩,⟨⟨Z379,Z6812,Z379,Z379⟩,⟨(R u96 Z1608 96),(R Z7488 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2477 112),Z3852⟩,⟨⟨Z923,Z6980,Z923,Z923⟩,⟨Z1865,Z7774,Z1865,Z1865⟩,(R u49 Z2898 49),Z4992⟩,⟨⟨(R u118 Z1131 118),Z7146,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u112 Z2058 112),Z3190,Z5294⟩⟩,⟨⟨⟨Z185,(R (R (R Z6220 u55 55) u74 74) u119 119),Z185,Z185⟩,⟨(R u96 Z1446 96),(R Z7408 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2332,Z3639⟩,⟨⟨Z475,(R (R Z6859 u55 55) u119 119),Z475,Z475⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7562 u55 55) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2626 u119 119),Z3881⟩,⟨⟨(R Z986 u81 81),Z7025,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1920,(R (R Z7813 u55 55) u119 119),Z1920,Z1920⟩,Z2999,Z5071⟩,⟨⟨Z1195,(R (R Z7188 u74 74) u77 77),Z1195,Z1195⟩,(R Z2130 u121 121),(R Z3262 u119 119),Z5374⟩⟩,⟨⟨⟨Z283,(R Z6733 u77 77),Z283,Z283⟩,⟨(R u89 Z1510 89),(R Z7431 u77 77),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2378 112),Z3706⟩,⟨⟨(R Z617 u74 74),Z6892,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1770,Z7632,Z1770,Z1770⟩,(R Z2678 u114 114),Z4766⟩,⟨⟨Z1029,(R Z7051 u74 74),Z1029,Z1029⟩,⟨(R u118 Z1962 118),(R (R Z7851 u55 55) u119 119),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z3049 u121 121),Z5134⟩,⟨⟨(R u96 Z1235 96),(R Z7220 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2179,Z3352,Z5406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1348,(R Z7259 u74 74),Z1348,Z1348⟩,Z2232,Z3491⟩,⟨⟨Z336,(R Z6781 u77 77),Z336,Z336⟩,⟨(R u32 Z1580 32),(R Z7471 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2433 112),Z3793⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,Z7751,Z1847,Z1847⟩,(R u118 (R Z2785 u114 114) 118),Z4917⟩,⟨⟨Z1083,Z7131,Z1083,Z1083⟩,Z2025,Z3145,Z5198⟩⟩,⟨⟨⟨Z141,Z5827,Z141,Z141⟩,⟨(R u89 Z1401 89),(R Z7282 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2279 112),Z3575⟩,⟨⟨Z401,Z6819,Z401,Z401⟩,⟨(R u32 Z1639 32),Z7499,(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u49 Z2499 49),Z3864⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7003,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1869,Z7781,Z1869,Z1869⟩,(R u49 Z2910 49),Z5018⟩,⟨⟨(R u118 Z1140 118),Z7152,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u112 Z2067 112),(R u118 Z3202 118),Z5309⟩⟩,⟨⟨⟨Z191,(R (R (R Z6336 u55 55) u77 77) u119 119),Z191,Z191⟩,⟨(R u96 Z1456 96),(R Z7413 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2343 u77 77),Z3645⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z6866,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7593 u55 55) u119 119),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R Z2652 u50 50) u51 51),Z3885⟩,⟨⟨Z993,Z7034,Z993,Z993⟩,⟨Z1925,Z7820,Z1925,Z1925⟩,Z3018,Z5080⟩,⟨⟨(R Z1199 u119 119),(R (R Z7195 u74 74) u77 77),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2136,(R u48 (R u32 Z3284 32) 48),Z5380⟩⟩,⟨⟨⟨Z293,(R (R Z6744 u55 55) u119 119),Z293,Z293⟩,⟨(R u32 Z1535 32),(R Z7446 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2388 112),Z3715⟩,⟨⟨(R u9 Z631 9),(R (R Z6902 u74 74) u77 77),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1796,Z7652,Z1796,Z1796⟩,(R u49 Z2699 49),Z4791⟩,⟨⟨Z1035,(R Z7073 u77 77),Z1035,Z1035⟩,(R u118 Z1970 118),Z3077,Z5151⟩,⟨⟨(R u96 Z1242 96),(R Z7225 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2187 u74 74),Z3385,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,(R Z7264 u74 74),Z1369,Z1369⟩,Z2236,Z3500⟩,⟨⟨Z349,(R Z6787 u77 77),Z349,Z349⟩,⟨(R u96 Z1600 96),(R Z7476 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2456 48),Z3823⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6955 u55 55) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1853,Z7757,Z1853,Z1853⟩,(R Z2865 u55 55),Z4943⟩,⟨⟨(R Z1094 u81 81),Z7136,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z2029 u119 119),(R Z3153 u121 121),Z5204⟩⟩,⟨⟨⟨Z161,Z5849,Z161,Z161⟩,⟨(R u32 Z1418 32),(R Z7290 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2286 112),Z3614⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6827,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1644 96),Z7530,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2516 113),Z3873⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7008,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7794,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2962,Z5043⟩,⟨⟨Z1160,Z7157,Z1160,Z1160⟩,(R u112 Z2074 112),(R Z3235 u55 55),Z5333⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6714 u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1486,(R (R (R Z7419 u55 55) u77 77) u119 119),Z1486,Z1486⟩,(R Z2347 u77 77),Z3660⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z6873,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1749,(R (R Z7608 u55 55) u119 119),Z1749,Z1749⟩,Z2662,Z4741⟩,⟨⟨Z1016,(R Z7041 u74 74),Z1016,Z1016⟩,⟨(R u118 Z1953 118),(R (R Z7829 u55 55) u119 119),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3032,Z5089⟩,⟨⟨(R u32 Z1206 32),(R (R Z7201 u74 74) u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2156,(R u112 (R u96 Z3310 96) 112),Z5393⟩⟩,⟨⟨⟨Z297,(R Z6750 u74 74),Z297,Z297⟩,⟨(R u96 Z1549 96),(R Z7451 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2405 48),Z3758⟩,⟨⟨Z697,(R Z6909 u74 74),Z697,Z697⟩,⟨Z1814,Z7666,Z1814,Z1814⟩,(R u118 (R u113 Z2714 113) 118),Z4847⟩,⟨⟨Z1039,(R Z7079 u77 77),Z1039,Z1039⟩,Z1988,Z3086,Z5165⟩,⟨⟨(R u89 Z1281 89),(R (R (R Z7234 u55 55) u74 74) u119 119),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R Z2212 u11 11),Z3397,Z5549⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5571,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z7251 u74 74),Z1307,Z1307⟩,(R u75 Z2224 75),Z3439⟩,⟨⟨Z309,(R Z6757 u74 74),Z309,Z309⟩,⟨(R u96 Z1560 96),(R (R (R Z7457 u55 55) u77 77) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2410 48),Z3763⟩,⟨⟨(R Z747 u11 11),(R Z6915 u74 74),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1822,(R (R Z7684 u55 55) u119 119),Z1822,Z1822⟩,(R u118 Z2764 118),Z4881⟩,⟨⟨(R Z1064 u17 17),(R (R Z7103 u55 55) u119 119),(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z2007,Z3101,Z5174⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z7272 u74 74),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,(R u48 Z2254 48),Z3515⟩,⟨⟨Z354,(R (R Z6802 u55 55) u119 119),Z354,Z354⟩,⟨(R u96 Z1605 96),(R (R (R Z7485 u55 55) u77 77) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2472 112),Z3832⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6969,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1860,Z7767,Z1860,Z1860⟩,Z2885,Z4959⟩,⟨⟨Z1126,Z7143,Z1126,Z1126⟩,(R u48 Z2047 48),(R Z3182 u54 54),Z5260⟩⟩,⟨⟨⟨Z181,Z6141,Z181,Z181⟩,⟨(R u96 Z1440 96),(R Z7404 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2315,Z3632⟩,⟨⟨(R u9 Z469 9),Z6849,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1658 96),(R (R Z7553 u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2615 113),Z3878⟩,⟨⟨(R Z983 u81 81),Z7021,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1912,Z7802,Z1912,Z1912⟩,(R (R Z2994 u114 114) u121 121),Z5066⟩,⟨⟨Z1186,Z7170,Z1186,Z1186⟩,(R u9 Z2102 9),(R Z3259 u119 119),Z5359⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z6727 u55 55) u119 119),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u89 Z1503 89),(R Z7427 u77 77),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2375 112),Z3670⟩,⟨⟨(R u75 Z599 75),Z6882,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R Z1762 u114 114),(R (R Z7629 u55 55) u119 119),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R Z2675 u114 114),Z4761⟩,⟨⟨Z1023,(R Z7047 u74 74),Z1023,Z1023⟩,⟨(R u118 Z1958 118),(R (R Z7838 u55 55) u119 119),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z3046 u121 121),Z5113⟩,⟨⟨(R u32 Z1221 32),(R Z7213 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2168,Z3337,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5583,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 Z1338 89),(R Z7256 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,Z2229,Z3467⟩,⟨⟨Z329,(R Z6762 u74 74),Z329,Z329⟩,⟨(R u32 Z1577 32),(R (R (R Z7464 u55 55) u77 77) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2430 112),Z3771⟩,⟨⟨Z770,(R Z6937 u77 77),Z770,Z770⟩,⟨Z1843,Z7740,Z1843,Z1843⟩,(R u118 (R Z2781 u114 114) 118),Z4899⟩,⟨⟨Z1070,Z7116,Z1070,Z1070⟩,Z2018,Z3130,Z5189⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5784,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u89 (R u75 Z1398 75) 89),(R Z7277 u74 74),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u112 Z2273 112),Z3524⟩,⟨⟨Z380,(R (R Z6814 u55 55) u119 119),Z380,Z380⟩,⟨(R u32 Z1630 32),Z7491,(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2478 112),Z3854⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6997 u55 55) u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1866,Z7775,Z1866,Z1866⟩,(R u49 Z2901 49),Z4998⟩,⟨⟨(R u118 Z1134 118),(R (R Z7148 u55 55) u119 119),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u112 Z2061 112),(R u118 Z3192 118),Z5301⟩⟩,⟨⟨⟨Z188,(R Z6321 u77 77),Z188,Z188⟩,⟨(R u96 Z1450 96),(R Z7409 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2333,Z3641⟩,⟨⟨Z478,Z6861,Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7563 u55 55) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,Z3882⟩,⟨⟨(R Z988 u81 81),(R (R Z7031 u55 55) u119 119),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1922,(R (R Z7814 u55 55) u119 119),Z1922,Z1922⟩,Z3002,Z5072⟩,⟨⟨(R Z1196 u119 119),(R (R Z7189 u74 74) u77 77),(R Z1196 u119 119),(R Z1196 u119 119)⟩,(R (R Z2133 u73 73) u121 121),(R u48 (R u32 Z3274 32) 48),Z5375⟩⟩,⟨⟨⟨Z285,Z6738,Z285,Z285⟩,⟨(R Z1516 u77 77),(R Z7432 u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u112 Z2385 112),Z3710⟩,⟨⟨(R u9 Z619 9),Z6894,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7643,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2680 u114 114),Z4768⟩,⟨⟨Z1030,(R Z7052 u74 74),Z1030,Z1030⟩,⟨(R u118 Z1966 118),Z7852,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z3051 u121 121),Z5136⟩,⟨⟨(R u96 Z1236 96),(R Z7221 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2184 u74 74),Z3357,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1351,(R (R (R Z7261 u55 55) u74 74) u119 119),Z1351,Z1351⟩,(R u75 Z2233 75),Z3495⟩,⟨⟨Z340,(R Z6783 u77 77),Z340,Z340⟩,⟨(R u32 Z1581 32),(R Z7472 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2434 112),Z3794⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6943 u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,Z7752,Z1848,Z1848⟩,(R u118 (R Z2786 u114 114) 118),Z4923⟩,⟨⟨(R Z1090 u81 81),(R (R Z7133 u55 55) u119 119),(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R Z2026 u119 119),Z3146,Z5200⟩⟩,⟨⟨⟨Z158,Z5833,Z158,Z158⟩,⟨(R u89 (R u75 Z1402 75) 89),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,(R u112 Z2280 112),Z3579⟩,⟨⟨Z403,Z6821,Z403,Z403⟩,⟨(R u32 Z1640 32),Z7502,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3866⟩,⟨⟨Z936,(R (R Z7005 u55 55) u119 119),Z936,Z936⟩,⟨Z1870,(R (R Z7783 u55 55) u119 119),Z1870,Z1870⟩,Z2946,Z5019⟩,⟨⟨(R u118 Z1141 118),(R (R Z7154 u55 55) u119 119),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2070 112),Z3203,Z5312⟩⟩,⟨⟨⟨Z192,(R Z6345 u77 77),Z192,Z192⟩,⟨(R u96 Z1457 96),(R Z7414 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2344 u77 77),Z3649⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z6867,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7595,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2659,Z3886⟩,⟨⟨Z999,Z7035,Z999,Z999⟩,⟨Z1929,Z7822,Z1929,Z1929⟩,(R Z3023 u51 51),Z5081⟩,⟨⟨(R Z1200 u119 119),(R (R Z7196 u74 74) u77 77),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2144,(R u112 (R u96 Z3300 96) 112),Z5381⟩⟩,⟨⟨⟨Z294,Z6746,Z294,Z294⟩,⟨(R u96 Z1546 96),(R Z7447 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2389 112),Z3716⟩,⟨⟨Z676,(R Z6904 u74 74),Z676,Z676⟩,⟨Z1797,(R (R Z7656 u55 55) u119 119),Z1797,Z1797⟩,(R u49 Z2700 49),Z4792⟩,⟨⟨Z1036,(R Z7075 u77 77),Z1036,Z1036⟩,Z1972,Z3078,Z5153⟩,⟨⟨(R u96 Z1244 96),(R Z7228 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2188 u74 74),Z3388,Z5436⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5691,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1381 u11 11) u25 25),(R Z7265 u74 74),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,(R u48 Z2243 48),Z3501⟩,⟨⟨Z350,(R (R (R Z6789 u55 55) u77 77) u119 119),Z350,Z350⟩,⟨(R u96 Z1601 96),(R Z7477 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2457 48),Z3826⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6958,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1854,(R (R Z7763 u55 55) u119 119),Z1854,Z1854⟩,(R Z2866 u54 54),Z4945⟩,⟨⟨Z1095,Z7138,Z1095,Z1095⟩,Z2030,(R Z3156 u121 121),Z5206⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5852,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1419 32),(R Z7291 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2287 112),Z3616⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6828,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1645 96),Z7537,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z3874⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7009,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7795,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z2970 u50 50),Z5052⟩,⟨⟨Z1175,(R (R Z7159 u55 55) u119 119),Z1175,Z1175⟩,(R u112 Z2076 112),(R Z3236 u55 55),Z5338⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6716 u77 77),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1489 u25 25),(R Z7420 u77 77),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u48 Z2359 48),Z3661⟩,⟨⟨Z565,(R (R Z6878 u55 55) u119 119),Z565,Z565⟩,⟨Z1751,(R (R Z7614 u55 55) u119 119),Z1751,Z1751⟩,Z2663,Z4742⟩,⟨⟨Z1017,(R Z7043 u74 74),Z1017,Z1017⟩,⟨Z1954,Z7830,Z1954,Z1954⟩,Z3033,Z5095⟩,⟨⟨(R u32 Z1210 32),(R Z7202 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2159,Z3322,Z5395⟩⟩,⟨⟨⟨Z298,(R Z6751 u74 74),Z298,Z298⟩,⟨(R u96 Z1556 96),(R Z7452 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2406 48),Z3759⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R Z6910 u74 74),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1815,(R (R Z7674 u55 55) u119 119),Z1815,Z1815⟩,(R u113 Z2724 113),Z4861⟩,⟨⟨Z1040,(R Z7080 u77 77),Z1040,Z1040⟩,Z1990,Z3087,Z5166⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7235 u74 74),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R Z2214 u11 11),Z3399,Z5564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,(R (R (R Z7253 u55 55) u74 74) u119 119),Z1327,Z1327⟩,Z2226,Z3456⟩,⟨⟨Z310,(R Z6758 u74 74),Z310,Z310⟩,⟨(R u96 Z1561 96),(R Z7458 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2411 48),Z3765⟩,⟨⟨(R Z749 u11 11),(R Z6916 u74 74),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1828,Z7734,Z1828,Z1828⟩,(R u118 Z2774 118),Z4885⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z7110,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2010,Z3103,Z5177⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5766,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u89 Z1390 89),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u48 Z2255 48),Z3517⟩,⟨⟨Z377,Z6804,Z377,Z377⟩,⟨(R u96 Z1606 96),(R Z7486 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2473 112),Z3842⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6970,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1863,Z7768,Z1863,Z1863⟩,(R Z2891 u119 119),Z4971⟩,⟨⟨(R u118 Z1128 118),Z7144,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u48 Z2048 48),(R Z3184 u54 54),Z5273⟩⟩,⟨⟨⟨Z182,Z6143,Z182,Z182⟩,⟨(R u96 Z1444 96),(R Z7405 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2326,Z3633⟩,⟨⟨Z471,(R (R Z6852 u55 55) u119 119),Z471,Z471⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7555,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2616 113),Z3879⟩,⟨⟨(R Z984 u81 81),(R (R Z7023 u55 55) u119 119),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1918,(R (R Z7804 u55 55) u119 119),Z1918,Z1918⟩,(R (R Z2996 u114 114) u121 121),Z5067⟩,⟨⟨Z1188,Z7171,Z1188,Z1188⟩,(R Z2104 u33 33),Z3260,Z5361⟩⟩,⟨⟨⟨Z247,Z6729,Z247,Z247⟩,⟨(R u89 Z1505 89),(R Z7428 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2376 112),Z3680⟩,⟨⟨(R u75 Z600 75),Z6883,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R Z1763 u114 114),Z7630,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2676 u114 114),Z4762⟩,⟨⟨Z1027,(R (R (R Z7049 u55 55) u74 74) u119 119),Z1027,Z1027⟩,⟨Z1959,(R (R Z7839 u55 55) u119 119),Z1959,Z1959⟩,(R Z3047 u121 121),Z5128⟩,⟨⟨(R u96 Z1229 96),(R Z7217 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2170,Z3339,Z5402⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5586,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u89 Z1340 89),(R Z7257 u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u75 Z2230 75),Z3488⟩,⟨⟨Z330,(R Z6763 u74 74),Z330,Z330⟩,⟨(R u32 Z1578 32),(R Z7468 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2431 112),Z3773⟩,⟨⟨(R Z774 u77 77),(R Z6939 u77 77),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1845,(R (R Z7744 u55 55) u119 119),Z1845,Z1845⟩,(R u118 (R Z2782 u114 114) 118),Z4906⟩,⟨⟨Z1071,Z7117,Z1071,Z1071⟩,Z2021,Z3131,Z5192⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5819,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u89 Z1399 89),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2274 112),Z3525⟩,⟨⟨Z386,Z6816,Z386,Z386⟩,⟨(R u32 Z1636 32),(R (R Z7497 u55 55) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2481 112),Z3859⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7001,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1867,(R (R Z7778 u55 55) u119 119),Z1867,Z1867⟩,(R u49 Z2904 49),Z5014⟩,⟨⟨(R u118 Z1137 118),Z7150,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2064 112),(R u118 Z3193 118),Z5302⟩⟩,⟨⟨⟨Z189,(R Z6323 u77 77),Z189,Z189⟩,⟨(R u96 Z1451 96),(R Z7410 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2335,Z3642⟩,⟨⟨(R u75 Z545 75),Z6862,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1712,(R (R Z7574 u55 55) u119 119),Z1712,Z1712⟩,Z2647,Z3883⟩,⟨⟨Z989,(R (R Z7032 u55 55) u119 119),Z989,Z989⟩,⟨Z1923,Z7817,Z1923,Z1923⟩,Z3006,Z5076⟩,⟨⟨(R Z1197 u119 119),(R (R Z7190 u74 74) u77 77),(R Z1197 u119 119),(R Z1197 u119 119)⟩,(R (R Z2134 u73 73) u121 121),(R u48 (R u32 Z3280 32) 48),Z5376⟩⟩,⟨⟨⟨Z289,Z6739,Z289,Z289⟩,⟨(R u32 Z1521 32),(R Z7433 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2386 112),Z3712⟩,⟨⟨(R u9 Z624 9),Z6895,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7648 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2681,Z4789⟩,⟨⟨Z1031,(R Z7070 u77 77),Z1031,Z1031⟩,(R u118 Z1967 118),Z3052,Z5137⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7223 u55 55) u74 74) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2185 u74 74),Z3359,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5685,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1359 u74 74),(R Z7262 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u75 Z2234 75),Z3496⟩,⟨⟨Z346,(R Z6784 u77 77),Z346,Z346⟩,⟨(R u32 Z1582 32),(R Z7473 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2435 112),Z3799⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6944 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1851,Z7753,Z1851,Z1851⟩,Z2840,Z4929⟩,⟨⟨(R Z1091 u81 81),Z7134,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z2027 u119 119),Z3147,Z5201⟩⟩,⟨⟨⟨Z159,Z5837,Z159,Z159⟩,⟨(R u75 Z1403 75),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2281 112),Z3595⟩,⟨⟨Z404,(R (R Z6825 u55 55) u119 119),Z404,Z404⟩,⟨(R u32 Z1642 32),(R (R Z7508 u55 55) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2511 113),Z3868⟩,⟨⟨Z941,Z7006,Z941,Z941⟩,⟨Z1871,(R (R Z7792 u55 55) u119 119),Z1871,Z1871⟩,Z2956,Z5020⟩,⟨⟨Z1142,Z7155,Z1142,Z1142⟩,(R u112 Z2071 112),Z3207,Z5328⟩⟩,⟨⟨⟨Z193,(R Z6347 u77 77),Z193,Z193⟩,⟨(R u96 Z1458 96),(R Z7416 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2345 u77 77),Z3651⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z6868,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7596,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2660,Z4734⟩,⟨⟨Z1005,Z7036,Z1005,Z1005⟩,⟨Z1931,(R (R Z7827 u55 55) u119 119),Z1931,Z1931⟩,Z3030,Z5086⟩,⟨⟨Z1201,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),Z1201,Z1201⟩,Z2145,(R u112 (R u96 Z3306 96) 112),Z5390⟩⟩,⟨⟨⟨Z295,Z6747,Z295,Z295⟩,⟨(R u96 Z1547 96),(R (R (R Z7449 u55 55) u77 77) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2390 112),Z3719⟩,⟨⟨Z679,(R Z6907 u74 74),Z679,Z679⟩,⟨Z1812,Z7658,Z1812,Z1812⟩,(R u118 (R u113 Z2712 113) 118),Z4795⟩,⟨⟨Z1037,(R Z7076 u77 77),Z1037,Z1037⟩,Z1977,Z3080,Z5155⟩,⟨⟨(R u96 Z1245 96),(R Z7229 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2189,Z3394,Z5525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5692,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z7266 u74 74),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,(R u48 Z2247 48),Z3505⟩,⟨⟨Z351,(R Z6790 u77 77),Z351,Z351⟩,⟨(R u96 Z1602 96),(R Z7478 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2460 48),Z3827⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6965,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1856,(R (R Z7764 u55 55) u119 119),Z1856,Z1856⟩,(R u118 Z2878 118),Z4948⟩,⟨⟨Z1101,Z7139,Z1101,Z1101⟩,(R u48 Z2035 48),(R Z3157 u121 121),Z5234⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5858,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1420 32),(R Z7292 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2292,Z3617⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6841,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1648 96),Z7538,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨Z967,(R (R Z7012 u55 55) u119 119),Z967,Z967⟩,⟨(R (R Z1897 u5 5) u33 33),Z7796,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2988,Z5056⟩,⟨⟨Z1177,(R (R Z7167 u55 55) u119 119),Z1177,Z1177⟩,Z2083,Z3249,Z5339⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1497 89),(R Z7421 u77 77),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u48 Z2360 48),Z3663⟩,⟨⟨(R Z588 u11 11),(R (R Z6879 u55 55) u119 119),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1756,(R (R Z7619 u55 55) u119 119),Z1756,Z1756⟩,Z2671,Z4743⟩,⟨⟨Z1018,(R Z7044 u74 74),Z1018,Z1018⟩,⟨Z1955,Z7831,Z1955,Z1955⟩,Z3034,Z5108⟩,⟨⟨(R u32 Z1215 32),(R Z7208 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2164,Z3326,Z5396⟩⟩,⟨⟨⟨Z299,(R Z6752 u74 74),Z299,Z299⟩,⟨(R u96 Z1557 96),(R Z7453 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2407 48),Z3760⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6911 u74 74),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1817,Z7675,Z1817,Z1817⟩,(R u113 Z2725 113),Z4864⟩,⟨⟨Z1041,(R Z7081 u77 77),Z1041,Z1041⟩,(R Z2001 u55 55),Z3092,Z5168⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7236 u74 74),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2217,Z3401,Z5565⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5576,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u89 Z1335 89),(R Z7254 u74 74),(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2227,Z3460⟩,⟨⟨Z320,(R (R (R Z6760 u55 55) u74 74) u119 119),Z320,Z320⟩,⟨Z1572,(R Z7459 u77 77),Z1572,Z1572⟩,(R u112 Z2428 112),Z3767⟩,⟨⟨(R u75 Z767 75),(R Z6933 u77 77),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1832,(R (R Z7737 u55 55) u119 119),Z1832,Z1832⟩,(R u118 Z2776 118),Z4887⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z7112,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2014,Z3104,Z5179⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5770,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u75 Z1394 75),(R Z7275 u74 74),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u48 Z2260 48),Z3519⟩,⟨⟨Z378,Z6805,Z378,Z378⟩,⟨(R u96 Z1607 96),(R Z7487 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2474 112),Z3849⟩,⟨⟨Z920,Z6979,Z920,Z920⟩,⟨Z1864,(R (R Z7772 u55 55) u119 119),Z1864,Z1864⟩,(R u49 Z2895 49),Z4975⟩,⟨⟨(R u118 Z1130 118),Z7145,(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R u48 Z2050 48),(R u118 Z3189 118),Z5291⟩⟩,⟨⟨⟨Z184,(R (R (R Z6218 u55 55) u74 74) u119 119),Z184,Z184⟩,⟨(R u96 Z1445 96),(R (R (R Z7407 u55 55) u77 77) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2327,Z3635⟩,⟨⟨Z472,Z6856,Z472,Z472⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7561 u55 55) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2617 113),Z3880⟩,⟨⟨(R Z985 u81 81),Z7024,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1919,(R (R Z7812 u55 55) u119 119),Z1919,Z1919⟩,(R (R Z2997 u114 114) u121 121),Z5069⟩,⟨⟨Z1191,Z7172,Z1191,Z1191⟩,Z2110,(R Z3261 u119 119),Z5362⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6731 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1507,(R (R (R Z7430 u55 55) u77 77) u119 119),Z1507,Z1507⟩,(R u112 Z2377 112),Z3703⟩,⟨⟨Z611,(R Z6884 u74 74),Z611,Z611⟩,⟨Z1765,Z7631,Z1765,Z1765⟩,(R Z2677 u114 114),Z4764⟩,⟨⟨Z1028,(R Z7050 u74 74),Z1028,Z1028⟩,⟨(R u118 Z1960 118),Z7841,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z3048 u121 121),Z5131⟩,⟨⟨(R u96 Z1232 96),(R Z7218 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2176,Z3351,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u89 Z1342 89),(R Z7258 u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u75 Z2231 75),Z3489⟩,⟨⟨Z333,(R Z6780 u77 77),Z333,Z333⟩,⟨(R u32 Z1579 32),(R (R (R Z7470 u55 55) u77 77) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2432 112),Z3774⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6940 u77 77),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,(R (R Z7750 u55 55) u119 119),Z1846,Z1846⟩,(R u118 (R Z2783 u114 114) 118),Z4911⟩,⟨⟨Z1082,Z7130,Z1082,Z1082⟩,(R Z2024 u119 119),Z3141,Z5194⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z7281 u74 74),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,(R u112 Z2275 112),Z3572⟩,⟨⟨Z398,Z6817,Z398,Z398⟩,⟨(R u32 Z1638 32),Z7498,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2487 112),Z3861⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z7002,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1868,Z7779,Z1868,Z1868⟩,(R u49 Z2907 49),Z5017⟩,⟨⟨(R u118 Z1139 118),Z7151,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u112 Z2065 112),(R u118 Z3201 118),Z5308⟩⟩,⟨⟨⟨Z190,(R (R (R Z6334 u55 55) u77 77) u119 119),Z190,Z190⟩,⟨(R u96 Z1452 96),(R Z7411 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2338,Z3644⟩,⟨⟨(R u75 Z557 75),(R (R Z6865 u55 55) u119 119),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1723,Z7576,Z1723,Z1723⟩,(R (R Z2651 u50 50) u51 51),Z3884⟩,⟨⟨Z992,(R (R Z7033 u55 55) u119 119),Z992,Z992⟩,⟨Z1924,(R (R Z7819 u55 55) u119 119),Z1924,Z1924⟩,Z3015,Z5078⟩,⟨⟨(R Z1198 u119 119),(R (R Z7193 u74 74) u77 77),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R (R Z2135 u73 73) u121 121),(R u48 (R u32 Z3283 32) 48),Z5378⟩⟩,⟨⟨⟨Z292,Z6742,Z292,Z292⟩,⟨(R u32 Z1530 32),(R Z7444 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2387 112),Z3713⟩,⟨⟨(R u9 Z630 9),(R (R Z6897 u55 55) u119 119),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7650,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u49 Z2698 49),Z4790⟩,⟨⟨Z1034,(R Z7072 u77 77),Z1034,Z1034⟩,(R u118 Z1969 118),Z3054,Z5140⟩,⟨⟨(R u96 Z1241 96),(R Z7224 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2186 u74 74),Z3378,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R Z7263 u74 74),Z1360,Z1360⟩,(R u75 Z2235 75),Z3498⟩,⟨⟨Z348,(R Z6786 u77 77),Z348,Z348⟩,⟨(R u96 Z1599 96),(R (R (R Z7475 u55 55) u77 77) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2437 112),Z3800⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6945 u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1852,(R (R Z7755 u55 55) u119 119),Z1852,Z1852⟩,(R (R Z2864 u54 54) u55 55),Z4942⟩,⟨⟨(R Z1093 u81 81),Z7135,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z2028 u119 119),(R Z3152 u121 121),Z5202⟩⟩,⟨⟨⟨Z160,Z5848,Z160,Z160⟩,⟨(R u75 Z1406 75),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u112 Z2285 112),Z3613⟩,⟨⟨Z405,Z6826,Z405,Z405⟩,⟨(R u96 Z1643 96),(R (R Z7527 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2513 113),Z3869⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7007,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1879,(R (R Z7793 u55 55) u119 119),Z1879,Z1879⟩,Z2958,Z5032⟩,⟨⟨Z1148,Z7156,Z1148,Z1148⟩,(R u112 Z2073 112),Z3234,Z5330⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6713,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1466,(R Z7417 u77 77),Z1466,Z1466⟩,(R Z2346 u77 77),Z3658⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R (R Z6870 u55 55) u119 119),(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7601 u55 55) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2661,Z4737⟩,⟨⟨Z1014,(R (R Z7038 u74 74) u77 77),Z1014,Z1014⟩,⟨Z1951,(R (R Z7828 u55 55) u119 119),Z1951,Z1951⟩,Z3031,Z5087⟩,⟨⟨(R u32 Z1203 32),(R (R Z7200 u74 74) u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2151,(R u112 (R u96 Z3309 96) 112),Z5391⟩⟩,⟨⟨⟨Z296,(R (R Z6749 u74 74) u77 77),Z296,Z296⟩,⟨(R u96 Z1548 96),(R Z7450 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2401,Z3756⟩,⟨⟨Z688,(R Z6908 u74 74),Z688,Z688⟩,⟨Z1813,(R (R Z7663 u55 55) u119 119),Z1813,Z1813⟩,(R u118 (R u113 Z2713 113) 118),Z4824⟩,⟨⟨Z1038,(R (R (R Z7078 u55 55) u77 77) u119 119),Z1038,Z1038⟩,Z1984,Z3081,Z5156⟩,⟨⟨(R u96 Z1247 96),(R Z7232 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2203,Z3395,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5703,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1385 u11 11),(R (R (R Z7268 u55 55) u74 74) u119 119),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u48 Z2248 48),Z3506⟩,⟨⟨Z352,(R Z6791 u77 77),Z352,Z352⟩,⟨(R u96 Z1603 96),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2469 48),Z3829⟩,⟨⟨Z883,(R (R Z6967 u55 55) u119 119),Z883,Z883⟩,⟨Z1857,(R (R Z7765 u55 55) u119 119),Z1857,Z1857⟩,(R u118 Z2879 118),Z4950⟩,⟨⟨Z1122,(R (R Z7141 u55 55) u119 119),Z1122,Z1122⟩,(R u48 Z2038 48),Z3158,Z5251⟩⟩,⟨⟨⟨Z173,Z5862,Z173,Z173⟩,⟨(R u32 Z1425 32),(R Z7401 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2295,Z3619⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),(R (R Z6844 u55 55) u119 119),(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u96 Z1649 96),(R (R Z7542 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2604 113),Z3876⟩,⟨⟨Z971,(R (R Z7018 u55 55) u119 119),Z971,Z971⟩,⟨Z1899,(R (R Z7799 u55 55) u119 119),Z1899,Z1899⟩,Z2991,Z5059⟩,⟨⟨Z1180,(R (R Z7168 u55 55) u119 119),Z1180,Z1180⟩,(R u9 Z2090 9),Z3250,Z5353⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1499 89),(R Z7424 u77 77),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2361 48),Z3665⟩,⟨⟨(R Z590 u11 11),(R (R Z6880 u55 55) u119 119),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R Z1759 u114 114),Z7621,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2673,Z4744⟩,⟨⟨Z1019,(R Z7045 u74 74),Z1019,Z1019⟩,⟨(R u118 Z1956 118),Z7832,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3043,Z5109⟩,⟨⟨(R u32 Z1218 32),(R Z7209 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2165,Z3328,Z5397⟩⟩,⟨⟨⟨Z300,(R Z6754 u74 74),Z300,Z300⟩,⟨(R u96 Z1558 96),(R Z7454 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2408 48),Z3761⟩,⟨⟨(R Z721 u77 77),(R (R (R Z6913 u55 55) u74 74) u119 119),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1818,(R (R Z7682 u55 55) u119 119),Z1818,Z1818⟩,(R u113 Z2726 113),Z4865⟩,⟨⟨Z1042,Z7088,Z1042,Z1042⟩,(R Z2002 u55 55),Z3093,Z5170⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7248 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2218,Z3434,Z5568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21245 ok21245)
