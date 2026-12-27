import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20571 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 7822104113566684741648) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 7822239234749645635624) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 7305550241306580729868) (lf 1744981) (lf 1744981)) (lf 1144050110474928310)) (node (node (lf 82209907429036952849072140) (lf 6420178589958019465240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 8043744288718243676218) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 7453160227091591118868) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 990895282853224588) (lf 8855148809891132719132) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 747678910661312532) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 9224480004834669281302) (lf 778329) (lf 778329)) (lf 3522881)) (node (node (lf 828759099802173576) (lf 9298140883638609985564) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 100344827939109294114947084) (lf 1107996569813041226) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 8781596026274342125606) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 7822131135164449013776) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 9298113868637915480104) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269653364884) (lf 9076707888363561631756) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1702429936633724986)) (node (node (lf 116558702772373) (lf 7527046284777389129752) (lf 116558702772373) (lf 116558702772373)) (node (lf 67623924883483) (lf 8855419056655101018196) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356811) (lf 7748524305053594992660) (lf 138003676356811) (lf 138003676356811)) (lf 3457297)) (node (node (lf 999887088878010510) (lf 8043555121041219354652) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1515697) (lf 1098966829831716886) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 7748380198661611896868) (lf 1712289) (lf 1712289)) (lf 3490133)) (node (node (lf 59926403964965) (lf 7822203200455068467230) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 6124985639985762959368) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773452463) (lf 1107978974741200938) (lf 140203773452463) (lf 140203773452463)) (lf 981891931620196380))) (node (node (node (lf 909820592747806859) (lf 9297978747454954586128) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12148056213) (lf 8043618181331607306286) (lf 12148056213) (lf 12148056213)) (node (lf 122609976631447) (lf 675618016410648590) (lf 122609976631447) (lf 122609976631447)) (lf 68727329366109)) (node (node (lf 963870386419859607) (lf 7527172385566955733016) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 747672307484598280) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 7453223278585886048278) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 11544101029) (lf 7896026204447548293148) (lf 11544101029) (lf 11544101029)) (node (lf 8486466157489772093634) (lf 891803996489564198) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 7748524313849688014884) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 130304812884109) (lf 7896044219945569435678) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 7453232278088559411208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597390000) (lf 129756465823826) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1135014320159031342))) (node (node (node (lf 43432789811215) (lf 9372080975723843518480) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 9372080992216517935150) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 91268994875406) (lf 5973401625) (lf 5973401625)) (lf 69827243663455)) (node (node (lf 50031738724379) (lf 9298122867041077215256) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 88520215707662) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 111060741341206) (lf 6376054863) (lf 6376054863)) (lf 3457325)) (node (node (lf 22542605918217) (lf 7896107269240841109532) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1125993376136511530) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 108862791794726) (lf 16846250187) (lf 16846250187)) (lf 3187075)) (node (node (lf 96218744414351) (lf 9298113863140357341214) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 9076707886164538376200) (lf 14027432137) (lf 14027432137)) (node (lf 1684412239320891446) (lf 8781560015069509140550) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1135020368882270286)))) (node (node (node (node (lf 319497) (lf 6198808649475800924176) (lf 319497) (lf 319497)) (node (lf 3288702993) (lf 8043618178033072422952) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 9076464693983683182604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955257345633878072)) (node (node (lf 97316511015053) (lf 7822131139562495524888) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 9371927876426256826426) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 738671705165348884) (lf 52232909840411) (lf 52232909840411)) (lf 1056881)) (node (node (lf 34636696870935) (lf 6346436651858344083484) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 1071945231933227028) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 1125990074983677978) (lf 1056857) (lf 1056857)) (lf 3244363)) (node (node (lf 163831125213227) (lf 6715371534432717832222) (lf 163831125213227) (lf 163831125213227)) (node (lf 121509793849485) (lf 1108015261510713452) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 9076870032243798425638) (lf 69826572574767) (lf 69826572574767)) (lf 878285499884830736))) (node (node (node (lf 110512261177481) (lf 7600815242275805528080) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483739828) (lf 9371909852132142661672) (lf 12483739828) (lf 12483739828)) (node (lf 65426781003847) (lf 9003083041655174840332) (lf 65426781003847) (lf 65426781003847)) (lf 140204578791611)) (node (node (lf 1237015) (lf 7600842268271616311320) (lf 1237015) (lf 1237015)) (node (lf 16845873339) (lf 9372026973210245202010) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051474) (lf 9224281845351552991252) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375385)) (node (node (lf 1318945) (lf 7379481341585722294300) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 93469293232154) (lf 2105521) (lf 2105521)) (node (lf 1925315) (lf 7453250307880231714852) (lf 1925315) (lf 1925315)) (lf 3539287)) (node (node (lf 97318390292645) (lf 6862999530218191224862) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 82472499068936) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762365821102) (lf 129755660517446) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 963877533244899358))) (node (node (node (lf 42334217707533) (lf 7822320286348798918672) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025317) (lf 7822347324439237607470) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 738668406630465550) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792889672121417788)) (node (node (lf 31337759301641) (lf 8043681219631762702360) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107381) (lf 891801246032773128) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 9076536757075279380502) (lf 14832853149) (lf 14832853149)) (lf 3440927)) (node (node (lf 30239724216359) (lf 7379535384781250838556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 91270270484518) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 9002902910864219226148) (lf 7584161833) (lf 7584161833)) (lf 3506545)) (node (node (lf 8707709976289488437388) (lf 9297996769550045495326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 93467615510536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028053) (lf 15838576744) (lf 139104933028053) (lf 139104933028053)) (lf 954870335869190202))) (node (node (node (lf 113810124972175) (lf 6715317487938654404632) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388711) (lf 7822347328837284118582) (lf 16577388711) (lf 16577388711)) (node (lf 5973286937) (lf 8781397854696597929998) (lf 5973286937) (lf 5973286937)) (lf 115457138711704186097745982)) (node (node (lf 1270064576834289691) (lf 9372080980121890029592) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341879) (lf 17248141326) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 130851950936086) (lf 6375989279) (lf 6375989279)) (lf 3391797)) (node (node (lf 89462576903014139050622984) (lf 8043699236229295472668) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416455883) (lf 1319016) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 130853024677926) (lf 1941613) (lf 1941613)) (lf 3309947)) (node (node (lf 131403384971407) (lf 8855419026968287068190) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027399313) (lf 9076743914961557405704) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 945866979402203210) (lf 140204444672183) (lf 140204444672183)) (lf 1117009268907638868)))) (node (node (node (node (lf 581647) (lf 7379400270195359711248) (lf 581647) (lf 581647)) (node (lf 11879702701) (lf 8043681228427855724584) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206611) (lf 111060070252556) (lf 134705007206611) (lf 134705007206611)) (lf 1153058410315055288)) (node (node (lf 1220629) (lf 9297870665461944008728) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 9298122893429356281928) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 91269397528596) (lf 67626072694811) (lf 67626072694811)) (lf 2105585)) (node (node (lf 52231030431771) (lf 7822176177757792567324) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 765700457405693974) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 1125991174495322138) (lf 1827033) (lf 1827033)) (lf 3391821)) (node (node (lf 1053944579064430763) (lf 8043537107742221467678) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1062970472298815690) (lf 1108019659557224564) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203907735783) (lf 11409358890) (lf 140203907735783) (lf 140203907735783)) (lf 878297595049787416))) (node (node (node (lf 109962438312073) (lf 6420241635954756255760) (lf 109962438312073) (lf 109962438312073)) (node (lf 1482805) (lf 7527055302971760164908) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7453151216593801478158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144052860663447738)) (node (node (lf 47832447000599) (lf 7379517368183718068248) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856939) (lf 90170759061540) (lf 16845856939) (lf 16845856939)) (node (lf 6241869909) (lf 1125981278891212820) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 270353) (lf 7895990175650529263644) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 11007172644) (lf 1728707) (lf 1728707)) (node (lf 860197) (lf 115459727441956) (lf 860197) (lf 860197)) (lf 3408225)) (node (node (lf 130303739125925) (lf 7600878300367170224158) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609439695047) (lf 747672307484540936) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 115462277578826) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1135014319756378152))) (node (node (node (lf 112711552966797) (lf 9298059812248247402512) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 9371873826633658515502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1071934784021938190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067180221)) (node (node (lf 84122774184073) (lf 8855364980474223640600) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 725160913262510092) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 7748380190965030502422) (lf 16980353229) (lf 16980353229)) (lf 3424553)) (node (node (lf 127005338443943) (lf 7896044218846057807900) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125705) (lf 1107976778603741222) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 9224281854147646013476) (lf 62129453998121) (lf 62129453998121)) (lf 3277175)) (node (node (lf 61026049810471) (lf 7600977379558972555294) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 9127657480) (lf 5436448785) (lf 5436448785)) (node (lf 138555110105300) (lf 16778215528) (lf 138555110105300) (lf 138555110105300)) (lf 963880284506996808))) (node (node (node (lf 927837190414786698) (lf 7600761203478323494936) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135801968320663) (lf 9298113876334496874550) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 9530310670) (lf 16711885015) (lf 16711885015)) (lf 140204578889919)) (node (node (lf 51129237069845) (lf 6641539521041959993372) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325111) (lf 88520216346638) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 909809595080851478) (lf 17114587355) (lf 17114587355)) (lf 3522871)) (node (node (lf 101716168335525) (lf 7896161312436369653788) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314768011) (lf 17248977012) (lf 129207314768011) (lf 129207314768011)) (node (lf 68726792233005) (lf 7748524314949199642662) (lf 68726792233005) (lf 68726792233005)) (lf 3416479)) (node (node (lf 131404458745999) (lf 9298239963929923944478) (lf 131404458745999) (lf 131404458745999)) (node (lf 185823237144659) (lf 9003074032256896827400) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310323415) (lf 9076897073632771997770) (lf 140204310323415) (lf 140204310323415)) (lf 5829855753602429288464)))) (node (node (node (node (lf 1122313) (lf 9371648630159615164432) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 8855364989270316662824) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 134149814779916) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979451)) (node (node (lf 46732801187861) (lf 7895963151853741735960) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 9372081009808703979598) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 765693307493105684) (lf 138003542139091) (lf 138003542139091)) (lf 3514795)) (node (node (lf 122606218043535) (lf 9371702679952213475356) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548473) (lf 88520753217558) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 16375513114) (lf 1810641) (lf 1810641)) (lf 3342675)) (node (node (lf 1417261) (lf 8043555122140730982430) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 6124958618387998687240) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 135251339690026) (lf 132507191861423) (lf 132507191861423)) (lf 954870333587488792))) (node (node (node (lf 13624254603) (lf 8043564121643404345360) (lf 13624254603) (lf 13624254603)) (node (lf 12416622741) (lf 9298122878036193493036) (lf 12416622741) (lf 12416622741)) (node (lf 119311441748119) (lf 82472901722126) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 118208171548823) (lf 9297978751853001097240) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 725160912994074632) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 1098960780235325462) (lf 8389369941) (lf 8389369941)) (lf 3277083)) (node (node (lf 1319057) (lf 6862999529118679597084) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 1157562554194542628) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577847527) (lf 134151425392676) (lf 16577847527) (lf 16577847527)) (lf 3514795)) (node (node (lf 130304007577741) (lf 9371765731446508404766) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 90169080578056) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107185) (lf 134153975529546) (lf 132507192107185) (lf 132507192107185)) (lf 927848737299611694))) (node (node (node (lf 918828892453707914) (lf 7896161305839299887120) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407757334) (lf 8043744282121173909550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 7453223274187839537166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872510601273245884)) (node (node (lf 7969822190145161576584) (lf 8855392002071987912728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 10805673996) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 93468555034646) (lf 6376087639) (lf 6376087639)) (lf 3244331)) (node (node (lf 126455515512999) (lf 9297996768450533867548) (lf 126455515512999) (lf 126455515512999)) (node (lf 118760746303624) (lf 93469293740074) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726059) (lf 1062939679261524004) (lf 15906726059) (lf 15906726059)) (lf 3449251)) (node (node (lf 97318524510351) (lf 9371873817837565493278) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 891787499989942280) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 135256305746036) (lf 2023543) (lf 2023543)) (lf 954876383787122766))) (node (node (node (lf 44531361898505) (lf 8855139800492854706200) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655833) (lf 8855337977568157040698) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 6051207677487115059220) (lf 14564368537) (lf 14564368537)) (lf 140204310257855)) (node (node (lf 85837127663781805736280084) (lf 7600770212876601507868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 1107974028549603342) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 8781596017478249103382) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 97318121808009) (lf 9298122869240100470812) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 1062958374515998790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127393965) (lf 7748542329347709157414) (lf 139104127393965) (lf 139104127393965)) (lf 3539325)) (node (node (lf 8781505959783715651726) (lf 8043555127638289121320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 981902380739748034) (lf 9076897037348888281096) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144050661371723990) (lf 1126030756914511976) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 6715299469142098378768))))) (node (node (node (node (node (lf 1589386) (lf 7895891089861657165840) (lf 1589386) (lf 1589386)) (node (lf 3288719401) (lf 7896026211044618059816) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369429) (lf 7453124193896525578252) (lf 48933972369429) (lf 48933972369429)) (lf 2039929)) (node (node (lf 82209907429036952849072136) (lf 6862900447727854010392) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 8855419042361449857082) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 7748308132271480815636) (lf 51133398212635) (lf 51133398212635)) (lf 1056895)) (node (node (lf 8117414157133615890572) (lf 9150296715071022415900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 765700457271476244) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 11006148634) (lf 778321) (lf 778321)) (lf 3547567)) (node (node (lf 828759099802157192) (lf 9371927859933582409756) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 130306155323595) (lf 130852689133672) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399170220) (lf 9076743931454231822374) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3473791))) (node (node (node (lf 40134926082057) (lf 8043492064049366286352) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 9371900844932887904296) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716052) (lf 8781596011980690964492) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 140204713140459)) (node (node (lf 116560313385109) (lf 7895981166252251250712) (lf 116560313385109) (lf 116560313385109)) (node (lf 11585104751533025091626) (lf 9372026969911710318676) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 138003407855819) (lf 7748542319452104507412) (lf 138003407855819) (lf 138003407855819)) (lf 3490065)) (node (node (lf 999903581619609750) (lf 9297933718055750565916) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1515681) (lf 1107974029086474262) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 8781397866791225835556) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539285)) (node (node (lf 59926403964941) (lf 8043564129339985739806) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 666607518621007880) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762366017742) (lf 111063962566726) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 878297595452440606))) (node (node (node (lf 1155085) (lf 8043618164838932889616) (lf 1155085) (lf 1155085)) (node (lf 16443154597) (lf 9297996778346138517550) (lf 16443154597) (lf 16443154597)) (node (lf 135804116164807) (lf 8781325797102559870990) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419804)) (node (node (lf 117659959230615) (lf 7600959361861928157208) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094009373) (lf 747686057956655112) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 7748371183765775745046) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 12080971941) (lf 8043600157037493141532) (lf 12080971941) (lf 12080971941)) (node (lf 963883583378350274) (lf 909818394999078950) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15503777959) (lf 891802893152731172) (lf 15503777959) (lf 15503777959)) (lf 3375473)) (node (node (lf 6936768500368374268044) (lf 8043618172535514284062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 7748380183268449107976) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 130855977467986) (lf 2007157) (lf 2007157)) (lf 963877534721294388))) (node (node (node (lf 43433863553039) (lf 5829873772398985314328) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292311) (lf 8043618184630142189620) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 7305658328797149446158) (lf 5973385289) (lf 5973385289)) (lf 69827243663423)) (node (node (lf 50031738740763) (lf 9371909843336049639448) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 747686058359308302) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 115458787917846) (lf 8523604055) (lf 8523604055)) (lf 3359023)) (node (node (lf 57727112241189) (lf 8043681221830785957916) (lf 57727112241189) (lf 57727112241189)) (node (lf 181424653697099) (lf 13288874054) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846250155) (lf 111061815083046) (lf 16846250155) (lf 16846250155)) (lf 3219847)) (node (node (lf 131403384971431) (lf 8043744273325080887326) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948557) (lf 9224281838754483224584) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537855774774) (lf 9002920943954426413126) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1144027568137027662)))) (node (node (node (node (lf 581641) (lf 6346382602065745772560) (lf 581641) (lf 581641)) (node (lf 3288670225) (lf 7527172394363048755240) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262711230484) (lf 82472767504396) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 136905775554777)) (node (node (lf 114908697043081) (lf 7895918115857467949080) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622839) (lf 7896161336625625464904) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 6125057704176870785044) (lf 67626341195803) (lf 67626341195803)) (lf 2105599)) (node (node (lf 52228882915351) (lf 6862945485923151052828) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056831) (lf 1125988427461771284) (lf 1056831) (lf 1056831)) (node (lf 729121) (lf 11140382746) (lf 729121) (lf 729121)) (lf 3260747)) (node (node (lf 163831125229611) (lf 7379454321087469649950) (lf 163831125229611) (lf 163831125229611)) (node (lf 130305886871693) (lf 1126029660020228204) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 108863060230186) (lf 62129856700463) (lf 62129856700463)) (lf 900827137522073616))) (node (node (node (lf 92369178460297) (lf 7822176171160722800656) (lf 92369178460297) (lf 92369178460297)) (node (lf 1491124) (lf 9298239969427482083368) (lf 1491124) (lf 1491124)) (node (lf 47834326425623) (lf 9076870017950147264524) (lf 47834326425623) (lf 47834326425623)) (lf 140204578660539)) (node (node (lf 2080579607) (lf 7822203197156533583896) (lf 2080579607) (lf 2080579607)) (node (lf 12819325099) (lf 9372081028500401651824) (lf 12819325099) (lf 12819325099)) (node (lf 1126021967399051466) (lf 945837292588253204) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3408153)) (node (node (lf 270367) (lf 7527055294175667142684) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 1318938) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15705358530) (lf 8781415881189735350308) (lf 15705358530) (lf 15705358530)) (lf 3539291)) (node (node (lf 130304007577771) (lf 8043591150937750011934) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300559) (lf 7748308125674411048968) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762097385646) (lf 130855172161606) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 981891931754414110))) (node (node (node (lf 42334217805837) (lf 7896107262643771342864) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 8043708253324154880046) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 891790796242763790) (lf 135804653068439) (lf 135804653068439)) (lf 114852675792886373586534460)) (node (node (lf 84628054252200188107210772) (lf 8855337958876459368472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 74773770280968) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 9224110709665224228886) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 3154452519) (lf 7527109337371195686940) (lf 3154452519) (lf 3154452519)) (node (lf 57729259986953) (lf 1062940782329954342) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 7748542328248197529636) (lf 8121032777) (lf 8121032777)) (lf 3539313)) (node (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 9002776794681489833992) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 15972810856) (lf 139104933028021) (lf 139104933028021)) (lf 981891933633462330))) (node (node (node (lf 113811198828687) (lf 6862891440528599253016) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388695) (lf 9298086854736732602422) (lf 16577388695) (lf 16577388695)) (node (lf 8120901657) (lf 93468018163726) (lf 8120901657) (lf 8120901657)) (lf 115457138711701987074490430)) (node (node (lf 1286173) (lf 6198817663272125448220) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 891801246435426318) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 134150485868566) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 89464347826477860678582280) (lf 7896134290838605381660) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129206509478091) (lf 2105448) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389533805) (lf 134151559610406) (lf 8389533805) (lf 8389533805)) (lf 3342715)) (node (node (lf 105015105872015) (lf 9150566932148176764958) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 9224317867551502254088) (lf 16174948497) (lf 16174948497)) (node (lf 136905775440087) (lf 1062960569982451786) (lf 136905775440087) (lf 136905775440087)) (lf 981902379597906006)))) (node (node (node (node (lf 319511) (lf 7600761199080276983824) (lf 319511) (lf 319511)) (node (lf 11879702697) (lf 8855337967672552390696) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319253) (lf 115458116829196) (lf 134704470319253) (lf 134704470319253)) (lf 1153058410180837560)) (node (node (lf 29139004497941) (lf 9371657641756916432920) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 7896161339924160348238) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 7748380189865518874644) (lf 67626072629275) (lf 67626072629275)) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 7895963154052764991516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 10805755926) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 13556596762) (lf 1827025) (lf 1827025)) (lf 3195219)) (node (node (lf 1053937981860438154) (lf 9297915704756752678942) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990906280989769868) (lf 76974940848136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192058063) (lf 129753781469226) (lf 132507192058063) (lf 132507192058063)) (lf 878300893584719896))) (node (node (node (lf 900812294652559497) (lf 7600833256674315042832) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363716799950966136852) (lf 9297978762848117375020) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 103367511432038939215052822) (lf 6051207674188580175886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1144052860663316666)) (node (node (lf 5838725143) (lf 7600878297068635340824) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261226) (lf 137449759055994) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8389369947) (lf 9076870022348193775636) (lf 8389369947) (lf 8389369947)) (lf 3522841)) (node (node (lf 1319071) (lf 8043564128240474112028) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 17248321572) (lf 1630279) (lf 1630279)) (node (lf 958573) (lf 11006705700) (lf 958573) (lf 958573)) (lf 3440993)) (node (node (lf 130303739125901) (lf 7822239229252087496734) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717255) (lf 9127018504) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 13556842570) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 954870334929666092))) (node (node (node (lf 774704907479523466) (lf 7600977371862391160848) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 7896161322331974303790) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1098956382188814350) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664527037)) (node (node (lf 119307280507017) (lf 9298086838244058185752) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 725162012774154252) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 747680008495218710) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 127005875314855) (lf 8043618171436002656284) (lf 127005875314855) (lf 127005875314855)) (node (lf 118761216090310) (lf 11409825834) (lf 118761216090310) (lf 118761216090310)) (node (lf 16040960235) (lf 945846088681275428) (lf 16040960235) (lf 16040960235)) (lf 3375481)) (node (node (lf 61026049810447) (lf 8043699237328807100446) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965257) (lf 130851011411976) (lf 7583965257) (lf 7583965257)) (node (lf 138555110105268) (lf 134156257230956) (lf 138555110105268) (lf 138555110105268)) (lf 981894683016511560))) (node (node (node (lf 927837191354318991) (lf 7822122132363240767512) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651826838) (lf 9371900852629469298742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 130851414065166) (lf 14564384921) (lf 14564384921)) (lf 140204578824415)) (node (node (lf 33537051025421) (lf 6715326497336932417564) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 1062938032275816462) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 8707773012386257649686) (lf 14967070879) (lf 14967070879)) (lf 3359035)) (node (node (lf 92919941079177) (lf 8043735265026314502172) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226456770) (lf 16778535034) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091597) (lf 891803992664358950) (lf 139104396091597) (lf 139104396091597)) (lf 3441021)) (node (node (lf 7010555477762724118670) (lf 9372026940224896368670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 185823505580115) (lf 9076861008551869251592) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310323383) (lf 9224480033421971603530) (lf 140204310323383) (lf 140204310323383)) (lf 6198790635077291409424)))) (node (node (node (node (lf 1677860873) (lf 6346391609265000529936) (lf 1677860873) (lf 1677860873)) (node (lf 11879686289) (lf 9298086847040151207976) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217428) (lf 135249326424076) (lf 990910679573217428) (lf 990910679573217428)) (lf 68727731871803)) (node (node (lf 1243039680132513813) (lf 8855193843688383250456) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 33539064422427) (lf 8855401042256591503444) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003542139083) (lf 115458653700116) (lf 138003542139083) (lf 138003542139083)) (lf 3547567)) (node (node (lf 122608365592727) (lf 6420241642551826022428) (lf 122608365592727) (lf 122608365592727)) (node (lf 1548465) (lf 141297311350806) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 16778215450) (lf 1810593) (lf 1810593)) (lf 3375445)) (node (node (lf 26941055131685) (lf 9297933719155262193694) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806795) (lf 78074452492296) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485263) (lf 137450362978346) (lf 140203773485263) (lf 140203773485263)) (lf 981891931351760920))) (node (node (node (lf 11476787339) (lf 8855220860888101011472) (lf 11476787339) (lf 11476787339)) (node (lf 16443187381) (lf 7600878309163263246382) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415303) (lf 7305586271203111387150) (lf 135804250415303) (lf 135804250415303)) (lf 68727732084845)) (node (node (lf 118209782210711) (lf 9371765728147973521432) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 725162012505718792) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 6272631657866327261206) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 1351717) (lf 8043591149838238384156) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 765703206922960934) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 135250937036836) (lf 16040911047) (lf 16040911047)) (lf 3539297)) (node (node (lf 103915460010125) (lf 7527109338470707314718) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 7748371176069194350600) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057660081) (lf 135253487173706) (lf 132507057660081) (lf 132507057660081)) (lf 954870335063883822))) (node (node (node (lf 918828892453732493) (lf 9298113855443775946768) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639143) (lf 9298122879135705120814) (lf 12416639143) (lf 12416639143)) (node (lf 1777753) (lf 9076536752677232869390) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 7969822190145161560200) (lf 9371900836136794882072) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 1125988426924900364) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 7748398205363540017174) (lf 6376087631) (lf 6376087631)) (lf 3260715)) (node (node (lf 126456052383911) (lf 9371783744745506291740) (lf 126456052383911) (lf 126456052383911)) (node (lf 972891882211819656) (lf 1062942981353209898) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846282987) (lf 9224443983734231646244) (lf 16846282987) (lf 16846282987)) (lf 3473785)) (node (node (lf 97318524477583) (lf 7896161313535881281566) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 9002902895471056437256) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 137455329034356) (lf 69827109511255) (lf 69827109511255)) (lf 963883583041880142))) (node (node (node (lf 44531361882121) (lf 9297861658262689251352) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639449) (lf 8043699252721969889338) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 6124994653782087483412) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106334)) (node (node (lf 85837127663781805736230924) (lf 7822131141761518780444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 738678859507204116) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 1107967979624923158) (lf 17114587343) (lf 17114587343)) (lf 3440961)) (node (node (lf 101716168319113) (lf 9371909845535072895004) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1107994370789785670) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416012) (lf 8781559997477323096102) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359103)) (node (node (lf 8781505959783715618958) (lf 7822203205952626606120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 117661972979906) (lf 9224470989938833129480) (lf 117661972979906) (lf 117661972979906)) (node (lf 1144050661371723958) (lf 1108019656671527016) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 7379382255796850196496))))) (node (node (node (node (node (lf 122889) (lf 9297843639466133225488) (lf 122889) (lf 122889)) (node (lf 3288719377) (lf 9297978760649094119464) (lf 3288719377) (lf 3288719377)) (node (lf 51132995624981) (lf 8781289767206029213708) (lf 51132995624981) (lf 51132995624981)) (lf 113643749955258445950812216)) (node (node (lf 82209907429036952849055752) (lf 7379409281792660979736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 8781325800401094754324) (lf 67626206978075) (lf 67626206978075)) (lf 1056893)) (node (node (lf 1302559) (lf 9297870667660967264284) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 891801246838079508) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761945) (lf 909817289648668698) (lf 761945) (lf 761945)) (lf 3490121)) (node (node (lf 1400875) (lf 9372080982320913285148) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 135250735710312) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 9224317884044176670758) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 6346436645261274316816) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550856885) (lf 8855401018067335692328) (lf 12550856885) (lf 12550856885)) (node (lf 1761367) (lf 9076743917160580661260) (lf 1761367) (lf 1761367)) (lf 139105067163835)) (node (node (lf 116560313417877) (lf 6715398552731947221016) (lf 116560313417877) (lf 116560313417877)) (node (lf 11585104751533025091610) (lf 9372081013107238862932) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675210) (lf 8781559987581718446100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522833)) (node (node (lf 999903581619609742) (lf 6715398554930970476572) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105529) (lf 1125988427595989014) (lf 2105529) (lf 2105529)) (node (lf 1925351) (lf 93469494558756) (lf 1925351) (lf 1925351)) (lf 3359063)) (node (node (lf 90673421238059478307651596) (lf 8855220868584682405918) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197556239) (lf 6051207670890045292552) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762366017710) (lf 115462009143366) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 878300893987373086))) (node (node (node (lf 24740957921293) (lf 7527172381168909221904) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154581) (lf 9371783754641110941742) (lf 16443154581) (lf 16443154581)) (node (lf 118211661586583) (lf 9002686725987477143566) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419772)) (node (node (lf 117659959279767) (lf 7822320290746845429784) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389107757) (lf 765700456466169864) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 738672809240461334) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 12081004709) (lf 9297978754052024352796) (lf 12081004709) (lf 12081004709)) (node (lf 1035941177416278210) (lf 945847192018108454) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8121098345) (lf 8707755005684329529380) (lf 8121098345) (lf 8121098345)) (lf 3457393)) (node (node (lf 8707709976289488486564) (lf 8855274911780210950174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 747672311913824264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 134154512400466) (lf 68727597867093) (lf 68727597867093)) (lf 927848737836482614))) (node (node (node (lf 43433863667727) (lf 6346382606463792283672) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577454263) (lf 8043618185729653817398) (lf 16577454263) (lf 16577454263)) (node (lf 8120901717) (lf 7453232281387094294542) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634747966)) (node (node (lf 1270064574955225115) (lf 9298239960631389061144) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228309039) (lf 765700456868823054) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 10067181590) (lf 6376054815) (lf 6376054815)) (lf 3408175)) (node (node (lf 57727112241161) (lf 8855337961075482624028) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459003467) (lf 13557309514) (lf 181425459003467) (lf 181425459003467)) (node (lf 15772246187) (lf 115459861659686) (lf 15772246187) (lf 15772246187)) (lf 3244411)) (node (node (lf 105015105904783) (lf 9298122870339612098590) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 945830695518486536) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672231) (lf 9076707920249398837318) (lf 140204444672231) (lf 140204444672231)) (lf 963886881576763476)))) (node (node (node (node (lf 188431) (lf 6420169578360718196752) (lf 188431) (lf 188431)) (node (lf 7583703081) (lf 7600959370658021179432) (lf 7583703081) (lf 7583703081)) (node (lf 134704738771155) (lf 9076473701182937939980) (lf 134704738771155) (lf 134704738771155)) (lf 1153058410315284664)) (node (node (lf 7674638256168252850316) (lf 8043492068447412797464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 8855392028460266979400) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 738671709728833556) (lf 67626072694859) (lf 67626072694859)) (lf 2105597)) (node (node (lf 34636696870927) (lf 7379454319987958022172) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 738678859641421846) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 909818389160312858) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293515)) (node (node (lf 102815948431499) (lf 7822176178857304195102) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323533) (lf 1108016361022341230) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 111062083518506) (lf 69826438094895) (lf 69826438094895)) (lf 963877532305375248))) (node (node (node (lf 109961364504713) (lf 7895963147455695224848) (lf 109961364504713) (lf 109961364504713)) (node (lf 1523892) (lf 9372026945722454507560) (lf 1523892) (lf 1523892)) (node (lf 65426781003799) (lf 6051198666989325418510) (lf 65426781003799) (lf 65426781003799)) (lf 138004481663163)) (node (node (lf 30238650343447) (lf 7895990173451506008088) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 88520216551438) (lf 16845889723) (lf 16845889723)) (node (lf 1126020867820241098) (lf 8781596016378737475604) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3424537)) (node (node (lf 270365) (lf 7600842270470639566876) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 111061479538714) (lf 1630403) (lf 1630403)) (node (lf 893033) (lf 108862657576996) (lf 893033) (lf 893033)) (lf 3318163)) (node (node (lf 103915460059301) (lf 6863008537417445982238) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967751) (lf 675614717875765256) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372022478413690945710) (lf 134153707094086) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 954870334661230632))) (node (node (node (lf 112711552835723) (lf 8043681215233716191248) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 9150512897748741242926) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 909805195020681230) (lf 135804116066455) (lf 135804116066455)) (lf 139105067245805)) (node (node (lf 84628054252200188107210760) (lf 9298059816646293913624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 88519813693448) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 91269531746326) (lf 16980353237) (lf 16980353237)) (lf 3522847)) (node (node (lf 1324087980348211239) (lf 7600896313666168111132) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12101532535098593320968) (lf 1071947981584711718) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528037642313) (lf 8781559996377811468324) (lf 66528037642313) (lf 66528037642313)) (lf 3211639)) (node (node (lf 26941189349391) (lf 7896107270340352737310) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965263) (lf 108860778528776) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 16375513192) (lf 136905641074869) (lf 136905641074869)) (lf 927851487487967304))) (node (node (node (lf 783713206245908618) (lf 7379400274593406222360) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015642742935) (lf 9371873831031705026614) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 111060204470286) (lf 14564384981) (lf 14564384981)) (lf 140204578889967)) (node (node (lf 15944730714125) (lf 6346391615862070296604) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 909815644944941070) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 135249997512726) (lf 14967070935) (lf 14967070935)) (lf 3359031)) (node (node (lf 89464347826477860678565896) (lf 8043708243428550230044) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410282221707) (lf 16375881844) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930637) (lf 135251071254566) (lf 68727060930637) (lf 68727060930637)) (lf 3375485)) (node (node (lf 131404458746023) (lf 9298140884738121613342) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 1071931485487693832) (lf 1728595) (lf 1728595)) (node (lf 136905775440055) (lf 1071967769371410506) (lf 136905775440055) (lf 136905775440055)) (lf 1135039060579942512)))) (node (node (node (node (lf 581655) (lf 7822122127965194256400) (lf 581655) (lf 581655)) (node (lf 11879702673) (lf 9298059825442386935848) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771093) (lf 9396092940) (lf 134704738771093) (lf 134704738771093)) (lf 2056315)) (node (node (lf 46731190542357) (lf 6715371531134182948888) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 9298122896727891165262) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 747678908983590932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 8043537106642709839900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 891801246972297238) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 14093533210) (lf 1826977) (lf 1826977)) (lf 3227987)) (node (node (lf 1053944578930204810) (lf 6862963501421172195358) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8707854109071898132620) (lf 630578721601978376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735759) (lf 130853293113386) (lf 140203907735759) (lf 140203907735759)) (lf 900827138058944536))) (node (node (node (lf 9597722763) (lf 7527055287578597376016) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 8043618180232095678508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 6124994650483552600078) (lf 119311441748167) (lf 119311441748167)) (lf 1135045110511911098)) (node (node (lf 47832447049751) (lf 7822239225953552613400) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 725156514947497992) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 10066542614) (lf 6241869853) (lf 6241869853)) (lf 3162395)) (node (node (lf 1319069) (lf 9297942725255005323292) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 90170758856740) (lf 47834058006599) (lf 47834058006599)) (node (lf 892965) (lf 129753378816036) (lf 892965) (lf 892965)) (lf 3473761)) (node (node (lf 97318390243469) (lf 8043600158137004769310) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 74773770223624) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 129755928952906) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 878301994572759086))) (node (node (node (lf 918820095555379338) (lf 7822347307946563190800) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633159703) (lf 9298113871936450363438) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 6272631653468280750094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345000124)) (node (node (lf 6789122479188201341064) (lf 9371873814539030609944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091061) (lf 747686058225090572) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 9002758787979561713686) (lf 16980353181) (lf 16980353181)) (lf 3506473)) (node (node (lf 127005875364007) (lf 8855274910680699322396) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819656) (lf 909820594022334506) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846266603) (lf 9002956954059747770404) (lf 16846266603) (lf 16846266603)) (lf 3408249)) (node (node (lf 61026049777679) (lf 7822347315643144585246) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 134149546344456) (lf 5436416017) (lf 5436416017)) (node (lf 136355885252788) (lf 134156391448686) (lf 136355885252788) (lf 136355885252788)) (lf 1080973874818842696))) (node (node (node (lf 927837191354310794) (lf 7895909108658213191704) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515577) (lf 9372026953419035902006) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 134149948997646) (lf 14564368585) (lf 14564368585)) (lf 140204578824383)) (node (node (lf 51129237069837) (lf 6862900449926877265948) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 1071945231530573838) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 9076707893861119770646) (lf 14967038159) (lf 14967038159)) (lf 3350935)) (node (node (lf 97318121824393) (lf 9371900838335818137628) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 909835987185123398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091565) (lf 8781541983078813581350) (lf 139104396091565) (lf 139104396091565)) (lf 3473789)) (node (node (lf 8781505959783715651750) (lf 9372080983420424912926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 185823505596499) (lf 9003083039456151584776) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 1071972167417921618) (lf 140204310192311) (lf 140204310192311)) (lf 6346364587667236257808)))) (node (node (node (node (lf 22541666230281) (lf 6862900443329807499280) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 9371873823335123632168) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 137448349712396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69827243499579)) (node (node (lf 99516339658901) (lf 9297915701458217795608) (lf 99516339658901) (lf 99516339658901)) (node (lf 67624059232283) (lf 9298122900026426048596) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245066955) (lf 9932963860) (lf 122610245066955) (lf 122610245066955)) (lf 3375377)) (node (node (lf 122608365592719) (lf 6862963500321660567580) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548449) (lf 1062938032812687382) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 91270471270436) (lf 1777873) (lf 1777873)) (lf 3391829)) (node (node (lf 33538124898341) (lf 6862972508620426952734) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523106831) (lf 639585920856735752) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773485231) (lf 891806191687614506) (lf 140203773485231) (lf 140203773485231)) (lf 878288799225069596))) (node (node (node (lf 13624270987) (lf 7379517363785671557136) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 7822239238048180518958) (lf 12685058213) (lf 12685058213)) (node (lf 119311441649815) (lf 7453160223793056235534) (lf 119311441649815) (lf 119311441649815)) (lf 68727732084797)) (node (node (lf 100066162573463) (lf 7379535382582227583000) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107771) (lf 88519813054472) (lf 8389107771) (lf 8389107771)) (node (lf 8389369933) (lf 90170020102166) (lf 8389369933) (lf 8389369933)) (lf 3326235)) (node (node (lf 99517413531813) (lf 6863008536317934354460) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1157518573862993958) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 137449960325156) (lf 16040911015) (lf 16040911015)) (lf 3211631)) (node (node (lf 130304812884133) (lf 7600896314765679738910) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 9076536749378697986056) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107209818288) (lf 137452510462026) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 963877534318641198))) (node (node (node (lf 1171471) (lf 9371900831738748370960) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 9371909855430677545006) (lf 12416639127) (lf 12416639127)) (node (lf 5973401685) (lf 9224110705267177717774) (lf 5973401685) (lf 5973401685)) (lf 69827243729007)) (node (node (lf 32437673631771) (lf 8043744270026546003992) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 725160913396727822) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 9224137731262988501014) (lf 8523604059) (lf 8523604059)) (lf 3309867)) (node (node (lf 126456052433063) (lf 7600959364060951412764) (lf 126456052433063) (lf 126456052433063)) (node (lf 118761216090248) (lf 1071950180607967274) (lf 118761216090248) (lf 118761216090248)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819)) (lf 3506553)) (node (node (lf 131403519221927) (lf 8043735266125826129950) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948559) (lf 8781559980984648679432) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 137455463252086) (lf 69827109511223) (lf 69827109511223)) (lf 981897981551394894))) (node (node (node (lf 44533509398537) (lf 9371648634557661675544) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 8043708259921224646714) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 6272568606372032331796) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 103914386137229) (lf 7895918118056491204636) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 1157515274120101908) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 9003074039953478221846) (lf 14966972575) (lf 14966972575)) (lf 3473729)) (node (node (lf 6789194545579406164104) (lf 8855419025868775440412) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710733) (lf 945866983227408458) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399415980) (lf 9224281855247157641254) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3383707)) (node (node (lf 8781505959233624260750) (lf 9297942731852075089960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119860996235458) (lf 9224479997138087886856) (lf 119860996235458) (lf 119860996235458)) (node (lf 1144050661371592886) (lf 1126035154961088616) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7526956208386795044880))))) (node (node (node (node (node (lf 188425) (lf 5829873768000938803216) (lf 188425) (lf 188425)) (node (lf 7583703087) (lf 7822257249148155150376) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 8781316788803793485836) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445145505848)) (node (node (lf 79724190736521) (lf 7600770210677578252312) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 9298140900131284402234) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 9076473705580984451092) (lf 52232909905947) (lf 52232909905947)) (lf 1056889)) (node (node (lf 17044242358287) (lf 9371657643955939688476) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 909815645347594260) (lf 516153) (lf 516153)) (node (lf 729169) (lf 945846087204503578) (lf 729169) (lf 729169)) (lf 3195211)) (node (node (lf 163830319906859) (lf 6346436652957855711262) (lf 163830319906859) (lf 163830319906859)) (node (lf 130306960629963) (lf 137449758998632) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574799) (lf 1071947978162110502) (lf 69826572574799) (lf 69826572574799)) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 7379454313390888255504) (lf 110511187435657) (lf 110511187435657)) (node (lf 12483739828) (lf 9298122875837170237480) (lf 12483739828) (lf 12483739828)) (node (lf 48934106587159) (lf 1071933684510949388) (lf 48934106587159) (lf 48934106587159)) (lf 139105067032763)) (node (node (lf 954862087519273109) (lf 7379481339386699038744) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107371) (lf 9372081014206750490710) (lf 12685107371) (lf 12685107371)) (node (lf 999920078253867210) (lf 9076707892761608142868) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178773)) (node (node (lf 8191210140627843072142) (lf 6862972507520915324956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 91270269943834) (lf 1450145) (lf 1450145)) (node (lf 1892547) (lf 7305676355290286866468) (lf 1892547) (lf 1892547)) (lf 3424599)) (node (node (lf 90673421238059478307602444) (lf 9371729702649489375262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197523471) (lf 6124994647185017716744) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855513644349823500462) (lf 13288407110) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878304192522305566))) (node (node (node (lf 42333143965709) (lf 7600959357463881646096) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973625493) (lf 8855337970971087274030) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 9076473702282449567758) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658288700)) (node (node (lf 13745439023113) (lf 7896107267041817853976) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 10805641224) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 8707601875600417259542) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 1368103) (lf 9371765730346996776988) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 91266444738593) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161865) (lf 8781541981979301953572) (lf 7584161865) (lf 7584161865)) (lf 3482023)) (node (node (lf 8707709976289488486540) (lf 9150422816960100646942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 8781397851398063046664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 137453047332946) (lf 68727597867061) (lf 68727597867061)) (lf 963877534855512118))) (node (node (node (lf 113809185431691) (lf 6420169582758764707864) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282290327) (lf 7896107283534492270646) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 7748380186566983991310) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186634616894)) (node (node (lf 1270064576834273307) (lf 9372026936926361485336) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309023) (lf 10805690382) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 129752439291926) (lf 8523604047) (lf 8523604047)) (lf 3522863)) (node (node (lf 57727112224777) (lf 9298059818845317169180) (lf 57727112224777) (lf 57727112224777)) (node (lf 181425459019851) (lf 14094180434) (lf 181425459019851) (lf 181425459019851)) (node (lf 9224444023324234301610) (lf 11140923430) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277179)) (node (node (lf 131404458746027) (lf 9371909846634584522782) (lf 131404458746027) (lf 131404458746027)) (node (lf 16174948553) (lf 9002956938666584981512) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672215) (lf 945864780378947654) (lf 140204444672215) (lf 140204444672215)) (lf 981901280086278228)))) (node (node (node (node (lf 319503) (lf 6862891436130552741904) (lf 319503) (lf 319503)) (node (lf 7583703057) (lf 7896107275837910876200) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530389) (lf 8781388846397831544844) (lf 119311307530389) (lf 119311307530389)) (lf 9445854497302812229816)) (node (node (lf 7674638256168252833928) (lf 8855148807692109463576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 9298113886230101524552) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 8781388850795878055956) (lf 50033349713947) (lf 50033349713947)) (lf 2105593)) (node (node (lf 52228882915343) (lf 7600815248872875294748) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 747686058896179222) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 945847186716147738) (lf 1827037) (lf 1827037)) (lf 3342667)) (node (node (lf 837765199746654346) (lf 7895963155152276619294) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306960629901) (lf 1126030759531855982) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740299874350) (lf 115460130095146) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 981891930814890000))) (node (node (node (lf 109962438246537) (lf 9297915697060171284496) (lf 109962438246537) (lf 109962438246537)) (node (lf 1523894) (lf 9372080988917983051816) (lf 1523894) (lf 1523894)) (node (lf 65426780905495) (lf 6272559595874242691086) (lf 65426780905495) (lf 65426780905495)) (lf 1144052860663447770)) (node (node (lf 47830836387863) (lf 8855220865286147522584) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610987) (lf 88520619204628) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021967331868874) (lf 9076743921558627172372) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3473689)) (node (node (lf 270361) (lf 7822203199355556839452) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 747687708901818404) (lf 1663171) (lf 1663171)) (node (lf 958569) (lf 111061680865316) (lf 958569) (lf 958569)) (lf 3375457)) (node (node (lf 95119232770189) (lf 7379517371482252951582) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 9076473698983914684424) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 137452242026566) (lf 62129856946281) (lf 62129856946281)) (lf 963877533915988008))) (node (node (node (lf 112711552868493) (lf 8855337954478412857360) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 9298086850338686091310) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 78072305106958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067245789)) (node (node (lf 84628054252200188107194376) (lf 7896134288639582126104) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 1071945231127920648) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 7305658333195195957270) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 100617059377319) (lf 7822257242551085383708) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 1098969579348983846) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 9076707901557701165092) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)) (node (node (lf 25841409253391) (lf 8043681222930297585694) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 111059801817096) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 16509747304) (lf 139104664330421) (lf 139104664330421)) (lf 954873085252239432))) (node (node (node (lf 927828394321764490) (lf 7526974227183351070744) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322647) (lf 7896161326730020814902) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384969) (lf 115458251046926) (lf 14564384969) (lf 14564384969)) (lf 140204578889951)) (node (node (lf 33537051025429) (lf 6420178592157042720796) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341855) (lf 945844441963970574) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 137449020801046) (lf 14967070927) (lf 14967070927)) (lf 3424567)) (node (node (lf 97318121824421) (lf 9298086840443081441308) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416439435) (lf 16375619700) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 7453376409769309945894) (lf 68727060930605) (lf 68727060930605)) (lf 3391869)) (node (node (lf 131403384938639) (lf 9371927861033094037534) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618231379) (lf 1107960283043528712) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 9003083075740035301450) (lf 136905775308983) (lf 136905775308983)) (lf 5756068777307456864272)))) (node (node (node (node (lf 581671) (lf 8043483056850111528976) (lf 581671) (lf 581671)) (node (lf 16174686383) (lf 7822347321140702724136) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206549) (lf 130851279847436) (lf 134705007206549) (lf 134705007206549)) (lf 69827377979483)) (node (node (lf 46732801155093) (lf 7379454317788934766616) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 9371909873022863589454) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 7748398204264028389396) (lf 121510733439179) (lf 121510733439179)) (lf 3482023)) (node (node (lf 105014031999119) (lf 9297915703657241051164) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105535) (lf 909815645481811990) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 851994) (lf 1810649) (lf 1810649)) (lf 3293523)) (node (node (lf 1053944579064422538) (lf 7527046288075924013086) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1062970472298815628) (lf 6051171642093026263048) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203907735727) (lf 134151828045866) (lf 140203907735727) (lf 140203907735727)) (lf 927848735823216664))) (node (node (node (lf 11476770955) (lf 7822203192758487072784) (lf 11476770955) (lf 11476770955)) (node (lf 12416622757) (lf 7896161321232462676012) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415315) (lf 6272568603073497448462) (lf 135804250415315) (lf 135804250415315)) (lf 1144052309766652090)) (node (node (lf 100615985504407) (lf 7896026202248525037592) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 725157614459142152) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 82470351618070) (lf 6241820749) (lf 6241820749)) (lf 3244315)) (node (node (lf 1319065) (lf 9371729701549977747484) (lf 1319065) (lf 1319065)) (node (lf 5839118407) (lf 1125990077601628196) (lf 5839118407) (lf 5839118407)) (node (lf 958501) (lf 130852890460196) (lf 958501) (lf 958501)) (lf 3490145)) (node (node (lf 130304007577765) (lf 9297978755151535980574) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439694991) (lf 1098953083653931016) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107217) (lf 130855440597066) (lf 132507192107217) (lf 132507192107217)) (lf 900827139535339566))) (node (node (node (lf 918828891648401546) (lf 8043708236831480463376) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512784544570728470) (lf 9371900848231422787630) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9076798002144061472918) (lf 90169483231246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513899808129212)) (node (node (lf 7969822190145161576596) (lf 7896161310237346398232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12684992669) (lf 765700456734605324) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 9076545764274534137878) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 100067236446375) (lf 9150422815860589019164) (lf 100067236446375) (lf 100067236446375)) (node (lf 114362699792520) (lf 945849391041364010) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726091) (lf 9224317882944665042980) (lf 15906726091) (lf 15906726091)) (lf 3424633)) (node (node (lf 91277957943850287122137102) (lf 8043708244528061857822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 137448081276936) (lf 7583965201) (lf 7583965201)) (node (lf 138554908508340) (lf 137454926381166) (lf 138554908508340) (lf 138554908508340)) (lf 981896882039767116))) (node (node (node (lf 9346855575561) (lf 8043483061248158040088) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 8043681238323460374586) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 9003074035555431710734) (lf 16711885013) (lf 16711885013)) (lf 140204310388927)) (node (node (lf 51131384569883) (lf 7526983236581629083676) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325179) (lf 1098966829294845966) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 945838392099880982) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 101716168335497) (lf 8043744272225569259548) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058123378647646346) (lf 945864784204152902) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057627309) (lf 9076689888258703278118) (lf 132507057627309) (lf 132507057627309)) (lf 3506557)) (node (node (lf 8781442908838841073806) (lf 7379472340983537303592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120410953392339) (lf 9224443968341068857352) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805189939383) (lf 1099009158747635816) (lf 135805189939383) (lf 135805189939383)) (lf 6420151563962208682000)))) (node (node (node (node (lf 40133852274697) (lf 7526983229984559317008) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 7896161319033439420456) (lf 11879653521) (lf 11879653521)) (node (lf 1098997070630109332) (lf 8781559983183671934988) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1702428837122097210)) (node (node (lf 98966516727957) (lf 9371702677753190219800) (lf 98966516727957) (lf 98966516727957)) (node (lf 67624193450011) (lf 9371909876321398472788) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356819) (lf 134150351650836) (lf 138003676356819) (lf 138003676356819)) (lf 3440913)) (node (node (lf 855771900802154638) (lf 7895981168451274506268) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2105533) (lf 1071945232067444758) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 7305658340891777351716) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 24741897609229) (lf 7600842271570151194654) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534087) (lf 6051198663690790535176) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773452495) (lf 1071950177185366058) (lf 140203773452495) (lf 140203773452495)) (lf 878304192388087836))) (node (node (node (lf 13624500363) (lf 7822239221555506102288) (lf 13624500363) (lf 13624500363)) (node (lf 16443220149) (lf 9371765740242601426990) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631495) (lf 7748308128972945932302) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019261)) (node (node (lf 117658348617879) (lf 8043618169236979400728) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094074909) (lf 738678858701897736) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 7305649325995941199894) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 98967590600869) (lf 7822239228152575868956) (lf 98967590600869) (lf 98967590600869)) (node (lf 127008023109831) (lf 11141390374) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 7453376408669798318116) (lf 16577781959) (lf 16577781959)) (lf 3260783)) (node (node (lf 130303739076749) (lf 7822257243650597011486) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 91268592222216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731607728) (lf 14093713490) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 981891932828155950))) (node (node (node (lf 25840603766799) (lf 9298122862643030704144) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577405111) (lf 9372026949020989390894) (lf 16577405111) (lf 16577405111)) (node (lf 5973401673) (lf 6272640660667535507470) (lf 5973401673) (lf 5973401673)) (lf 69827243728959)) (node (node (lf 50029859676187) (lf 8855401009271242670104) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 725162012908371982) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 108861718052886) (lf 6376087583) (lf 6376087583)) (lf 3326251)) (node (node (lf 1384489) (lf 7822320292945868685340) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1107978977626996778) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 7748398214159633039398) (lf 16040943787) (lf 16040943787)) (lf 3539321)) (node (node (lf 105015105904807) (lf 8855392005370522796062) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448465) (lf 9002920909869565952008) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 909835983359918150) (lf 69826975031351) (lf 69826975031351)) (lf 1117005970372755534))) (node (node (node (lf 82208726765350394861289480) (lf 6198817661073102192664) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 8043735281518988918842) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 7305586274501646270484) (lf 16711884953) (lf 16711884953)) (lf 9445881521099197104318)) (node (node (lf 990895282853224596) (lf 8043492070646436053020) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819226783) (lf 747686058761961492) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 9076870023447705403414) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 828759099802173604) (lf 9150566931048665137180) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12249124504285802504266) (lf 111061479784522) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080994218401956012) (lf 945847188192903206) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3408255)) (node (node (lf 1450033) (lf 7379517376979811090472) (lf 1450033) (lf 1450033)) (node (lf 119861130453186) (lf 6272532573176966791180) (lf 119861130453186) (lf 119861130453186)) (lf 1117028512710705334) (lf 7600743184681767469072))))))
set_option maxRecDepth 524288 in
private def p20571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e609680f88e6339ac734472d825a38b2395c4671d411c16342872a8e070a3472146098d0e1822303c6870c0d03ee09680fa8ccf1a0c33346698d0619a2332c6830cc901fe098807e8c0b1a1c30246458d0a1912042c1310109033e09780ce819704bc06540cd825e0332323c6850c8d192e342864a8c871a1432146498d0a19222d8c6890b611b9e38186e68d8b1c0c36246f58e721c12365c7390d951af637a86bc8d771cb435d46e18e8e1b82393c7590e4d1c7e3ac871e8ddf1d6437747118ee21c4235cc7410d71143639a850c8e5f1ccc28646ff8e62143237ec72f0a190c3637f830c8b6b1bf418640838262020a08ac12b02290f4e1e985b48d171a2c74f468d8d1a3a22347c68f1cb5023609c808c810304c40404afd8d123a0a39dc3e115f91a463468b3c811f04e40474101826a04021bac32f06e9049e0998126824704cc09145bf8d2216fa2dec6910b790fee19883fa87f30cc41fc4347865a0d1a1a1c32d06850d16196834487fb0cc41fe43ff86620ffa1b9c32f06e50de6197837881b704dc06d40d7826e035a1bbc32f06ed196634686588c271a3c30946818d161a02308c68f0c21183e347860e8c1b1a3c30641258266049233fc68b0cfd19f6345867c8cf71a2c33d46578d1a195a32ac68d0ca91bee16b8e6282d705ac18686fb0da31d643684701861a143439d87008def1bdc1864eb9861a1c0c3804eb78a760ef41a44eb5806a021c02b477d88520f2624683671c660fd21e1c5310a5a34d20fec3c90a260f0a0fbc1f7062607f2371c77d0dc50a0601d82809c630cc4295470d8c4238c43864eb383c20572758c03b03293abe24883f29d5b12441fa47518e821d423b3c7410ecd3aae32e86209d53124c1b34ea7833e0622752c26701891dae3108e1707e91b7e36f86210dea1daa2c7c65d0b1d1d8e383858f0e7b1d8c39e49a587320d9a41dc587107601844d2437d86fa068c4294e1382e60502429ce13031120d641a885300ca207a41ccea31046019441c4ea380c2018c4d14ea1825a025413f80ce8b6b1a2410685510b69023610d808c9d3f13c43404e9d89ee113a1acc263045e0bd405e435786ae14741ac4e9b87c2131429145b38d1216ca744c5cf099a1952081c13502051cae16386488d9b154c2d644958a1a3a2408a4113825a137c06f80b50226125439586cc9d1704b4161804501f51a8628686a101950a060f0819682db0a040b646a38e721a8a040c20f07ae0202361c4c11d161b0c3254a89888a02fa07cc4c1058e192c07c86c38eee1ce436149838a5615842aa839492b72a244c1895b01c6241a544ce9b1396037c544469b8d361b3270dce1b0b693a6e07080dd13dd3a6615081889d2f14ec2d146958d2a1c7c2054e95807e000a369c7470da51aae09786aa9d270c3406686fb0d5b1d643564e918df60c32747c12f019e0214390c6ad0eb21a7a34cc6990e411bc634d86f08ddb1df437646b18e721ac2746c03d00053a2e16380fa9d131b1c39746a18d5a1d6439946978d2e1a82395c69b0e551b1e3be86c69cff39fc38f46ab819e1aac07d474d8ec61d32743c17302853a1606880c28d7f091405246a58d361a92355c6bf0ee21aaa3a2c6970e89013602680029d07083c1eb85b49d030b1c26086090c961d543b7c7710edd39fe3ac87728d671a6c35945ab827a05fa2d4c5ab0a4a16a273ec03b000539ee29d83489cf31b6438a49238432392248ec91d057a0ae4491491d923a0b144ac4349865a0d2273bc28f045539d628686670ef61cba739c33108a139c6109814f030139be16680ff826a03fa736c135059a0bc41954e6b80c601844404e578d22395a57ec4cb0725170634885c095f72bf457d832a9cd3221c02f88a88df31be41864e67816a22ca732c1bb0289397e72f830c824304cc090473b8d361cea3abc6950ead398e09a84d300a2040238ec7710e391cde34c87370a19398628883c09cbf1bdc3bdc77d0ef539761b484a69aaf355c2478d508dd31dc43744e5b88f6184272cc0e90e9f1c5435bc74f0d6d2cce5998b310655395e1f385c09cab15542c04e53855a3946130822e9c9f08f40a24e4d8aaa15fa725c21905a204f40e14b39859608b259bcb3716720caa724c13d03051bae3ac86ea9c8f158c2954e458a8614aa721c2d104320caa06ac13701a9047e099811e9c8315542954e3f89e6129a59ec4d10cb12cee59d8b3d065538f61238171028538e604f8e39014938ee35c87410db538461298e109c7311e406c4e378482027a1b1c3631c0e062206cc13701b138d609982f5023d38ce35a87149c631cb43b44e2f8a7614aa2afc55f0a5538b61638e209c57156c29c852a9c5319b429c86009c47158c7114e27865a110c1ff4e258aba14aa379c77d0de5388e158819686830cb41a0466b8d0619aa710c68509820c3407d86f91c3f1dc435f4e1d8d1216cc70dc30d0e8a1d1c37e4e19837e051270bc7150ecb1d3c3b24e15806e06bc02947258efa1c92709ce0706c9384614c822e8d271a4c36f476186ce381c0c54709888a031235ac74f0e111a9e35a87610d4d383e07680e68e2f1cb438b409b81da026a0d9c1b307253836043803500e1382e347868d0486174a704ce0506cd381e36e8e058e5a1c32701c03500051b663a786d88d9f1d8c3674e0183a2062a6ffc33906a5) (ReplayFast.packedGroup 6 0x9c458e4b91826604dc5c88af7020e2c84138c44d04e203027dec133026a187430c8f088c2f04cc09a8617148b29144e4403f8a2a148401d803f07893eee14282729ee70c042d081fb0a821a0263cc4c50c9d30b66168c789eb70a9c1164b479f6a3dca565c4ed08a1039635b80e495832d1c565816315812d1e0b08167168d17160f0815888cb11942e28604820715947ad405180a2040a7dcc2910b9a184a047c21b011d3ede73d8f431da13ed61a383db06913ece16c82110385396675684911cb13ec61bb83d906f13ebe2aa864d0c69164e2c983dd0b7d3eb612185d69f5707940ec832a9f5308b4142822e9f4f1444289835d06853e962b08eba9e830bc40a28f4102853c861ec8ed307fe3c841fe4e1787e6385c30f4fa383ea01b27d0c42d1c15262e09c813300dd225e44b80af13153e7e28f8f9d8a4204dc1a9802c9f3704e409b802a9f3304e40998f97876a01ba7cac139026a014a574c51f0a2a148428d8ae8951304cc09b8a889f271ab47484f91858e191a4ffc165166920f609c813713fe22c400e883c8c5318a433f4f8f8512056a7c6c28d050a056a644c02b00620fa40464c2d985a041c64442559686095458b4f8b8002087c10980709f13083c1eb85b28e430cb4197859507ba0efa22cc28308d60334390808288ab116428884549f0f0cc4196832f09ea0f0428e844e9f0b017c1758114896f0f4425b872e9ce30a1c7384e3585061812093c4ff024d02ee05d822f1c6a0bd409284411f0902ee17d80bb024a3e1627983fe9f0714947c0c15d02b608ac11782f304260a3411f832a9eff11d42368346837706f40db832a836b06d40dd832a9efb0b543464f7b807a0ed41ba4f158692169c2d4855b1e293b0e7b08ec30b7d395e72b8ec30b813de62a18f2b069211bc1ae483b8a7a20ea7bbc5410a5509b6136815c9eeb086c0a04f7386ba0d1a7b8c30309fe0492786c4c70cad0ca617e867e835f06bc0c981951e1a0ca27b7c4f10c5619f27b5c56505f20bc45994f4389da3d0a7b2c1b10b010ca60d783291eca3dac0a24f6d9dd6191a7b5c2c904260caa081c4d302053da60bd81409ecf05ec0a14f65835e0ca414681449ec711b422b4f6187ce16fa7aec1731eb93d7e29e81ef02b93d760a082d102853c9e2ac81ad0636051416a8f269eb700fc1ba4f59859205127abc48d07e93d561ec83c49ea717ec3008f5188e2184a7a7c4fb0cfd3d360bb81569e97150c0ae4f49885238b27a3c4a307fd3d160cb82cb03253d0e2378e9a8ea30e941b3473f8ea21cfa7a0c2871e753cfe0cb8f3b032502ee17d80bb09f2049a79ec2fb09fa07f41e281270a860f6c05d834696d715945b54f3b84320b2c1954f398926188279bc33907812aee5868abb1e6b04e409b8f3495ff2c9c0768afe9de704cc09b8ef29e6b05cc0154e37826a04dc71b4f3383c201b2787c53f1e1d3cc612a88949e5f04e40998137119e200c030888a89a315f42bf82d509a21952796c3dd0b32085c2df4f2b8a860d12794c5251e4f16042be8f2587c616fa791c4f902413c8623684f50a453c7e25183768453090c1144f1d806a021c75a805505ae03fa76cc4710c212ce61688b388a171414284850b0c320b8c76c4f1b888e0fea78cc2950c2509f613e85c70c093c5627b8f149e2f01cc27c80bb05f6048a78ac2fd0bea19f2789c47f052e036a788c47f01ad3c3e22683489e1b00dc0c982f303293b4e26284cb07f90c5e18b8ed29cd70c5c7354e9f862e3a7a74dc3171d351c0e18b87029cdb0c5c7364523862e148a195c31706553c2e0d581929e133be44f64a4581be2562521ca43148a185c5204f07876a0de273ac4eb05de39d2782c2ef0cd13c0e27582ef0e01266647e80ad10e921a647980af10d12656476899901c22652780c08700591b0634b86c09dff10b471645718eca1b640c485710c3d3bf6150818a9df70af43804ef9950e03744c04ef7888a0ffa77ac49305421d82779c26701793bc63ab872e9c1719743b54b71938226b405888829397185c4e54b6b807e0652599c03f032d0ca60d78140864b04f40e24317862e2daa18fc5530a550c5e2978329064a0c7c18b853116e2382c59946df8dbe062a777c7670db53bb62ac852a9dd71dbc37f4e099c121b72774c32d00053b9e02783928f071d143c14ee582e60562771c28b0c213b8626184aa9dbf07dc0fc821302b53b7617f81249db711d4236834095d32b9c574852296372c6c58c832a9db3191c76bc76f0df13b56120822c9da70b44108832a9da314ec1a24ecf8a6614b46e64ecd847a39a2765c47901ad3b2612181429d8f1d5c3044ec58a5a36fa761c3dd0689397e72f86689d830a340c04ebf848608aa75ec6350c620bf43454ebb8c6e18bc16786589d4305fc0154e9f8932127c2914e898c6a19641878680967b2cf41fa4e339c660fca716c48f1c593a0e2968d329d031b2c1864e2f8ab60cb47174e6b9d0e05cc126815902b60be41954e69855208b2731c24b0289077629e81dd1cb705bc0ac4e438a5a390a65fc429085a32fa721c5351a6538b61b38e330eb138862478759167b38cc1b24207840e3a4241dc1ef02b1193e32786348143034405047718e6e1e123acc48f07e91d1e2d887418e8a143239cc58d1075044e25a81128d8704b436147358d0a3a02399c12d1c41)) (q (ReplayFast.packedGroup 6 0x4cc0948135063a146c193813711fe205c170807d130219642e1830b0b96172449d80a712e60adc13d809708ce2abc20c8915010625f41078e910d5a1bac0678235003204ec0c14419803a082c7c980ce8617146c18e813500fa260432b86590b8604cc47f82e10272205c3d082710a420c9c4bf828308d617044be820f07ae1064311830b05720adc490893b0a56119448a801d0a9e18243ad82430d2e0724021808488cb0c8c18e8327027a07140e4817f006e05440cb430b826a04e440b820f08d60a0c34385c302520c2a218c5a10a55106609a8139102e0c9c290807d130209c44bf828308d617044be820f0d0e146c18e86570cb2170c09988ff05c204a431b85630ab6095c14d830b9d721d7c14fc5450c11095e5ae8b590b5e2d6a03ec133026a23fc1708271057a01f44bf8639050611ac12b86330d0a04d409c88170a2a04a42908327062a17044be820f07ae3ae43af829f0c0e38742ec85850d010a7e09a83270a4217042a2897c84af1a1409a8139102e04cc47f803f0a2a04a42908327062a2e2c12b867d12b613ac14f85c112fa083c2d78e5e853f04cc09a88ff09d61a1409c881702520a7c4be820f07ae3ae4380875f0c82182214fc133026a23fc27586850272205c0948521064e16f42c286690f021e143c387571d721824102864112661cdc2cc83cf12d9095e2ec803f17161a1409a8139102e147c09981290a42146c19385c1170e25f42d7820f1d721e1c3af86650c0a11944ad85c312e6106411785f507fd01f615e86850c7204cc09a88ff05c204e440b8271007e147c19181290a420c9c03e863312b62e2c2e086110c262e1c4be85d90b8616bc10786650efe1e1c3b78eb90c8e09ec25c893b0b9a25ca03ec6390a2a0c5403e86810cfa156c31a407d857a1a14099813511fe0b8409c881704e200fc0948521064e04dc2ec85e90bce250c06080ad04f22c9433685bd12fa083c37b86ed04ad00fe28a8133026a0c5409b8615007e19f433f8539053e17a42f380c100fa0c2c15082710abe03743d08977128602d4218455f826604dc06087ab136a278c05884318abe2c42185c133026e146c18e86150cae04e409481350a420c9c4e18843150e254c45f8a8114ca1a1426082c708c2139413c82e70b822a0c10783d70e0101f630a8515062a19f42ec867f0a360c7432b8133025204dc242849109160c2c35288830d0a01f406f874b16e22704230872f0e4e10c203ec685026604dc0608139025204d447a880f127a2544056827905ce11842188b1d0e521c9431f86b30dee1bf403e80cc861704cc09a863c853f00fc28d831d0c2a195c0998135053e0c2c31ec0e301c2186c482430b8c2a145418a867d0bb219fc09c813512ae0c2c31e874b01be203c1eb83cf12aa16544a6463d8d4a11ac141851b063a185432b88830d0a122c2428139025204d429083270e6e1d742e086050c7a1c0443580df101e083c4aa486b827204cc40e820f13890c2e28d831d0c2a195c44186a50a2a0c5433f85850cfa1764435830a92af04cc09a89c701be255a441c133026a2912435c139026a1d2c06f82eb101e249c1eb859712a91d2e09c8133103a0f5c1e789c50b2a26f2352c133026a04dc43580df11050c2e18483070616122c2428133025204d4290832708d61cdc3ae87490b82181431d85b1138a037c4aa429f8c2a145418a803f0cfe161433e85d90a360c7432b8139026604a42908327026e1704521829f1386210c54388bf150a2a0c34282c7050611ac10783d70e961a943598eb9021a0424446c08101da032a14fc139026604a414e829f04e203744f589ed104622344f44a43827204a409a813712a626044bf881710ee25f414e829f111b1a14141846b041e0f5c75c874b8ebe1d2c302863b0b611dc64bf80dd13d511a606e84c113d909c60998135026e223406e887681931a1c141846b1de2181a01fc51b063a185432b8139026604d4290832712b63ef430b8843007e032410783c6819304d44a9851b063a185432b8a8709820b1c09989c309d60bbc34181290a420c9c0648eb90f0e19ac2ec8271078f17045414271825204dc45f81391086147c19183d70e0211ac3088a84819304cc4e184eb05de04dc45f813910861a0c28f8323025209e4141827b14ca2a14531808315060f5c3088fb90bb217bc53f866b150211743b840838a420c9c2e0403f8a360c7430a8657026604d44ad8fbd0c2e254c54384c1058e270c27582ef026e22fc09c88430d0614540948521064e16142de8a830b12083c1eb8587148629f4138803f077e0f1402e83c70a1a1bf438086970d8e020c0648114878f11842348a81067229da138c137117e04e44218133138604a4193831503ea07e402e8af314ca053c504801d04fe05ae04186970b6900fe28d831d0c2a195c7de86170a420c9c2c285bd1506161c09c8843041e197409989c3026a254c54384c1058e0bbc09b88bf0d0604a418a82710b8600fc0fd814702d628240a78a65015a09e437b86ed04b105ae107801d04fe3ae40b587790b5e192a01fca7d0b0a00fc29083270b7a2a0c7cc8b4a84e3146c18e86150cae3ef430b8a7d0a420c9c2de8a830266270c543851504e20f1c5a5c1e10ad62de400b8b4a95e702b413c8e81022909c60998327062a04dc1da81fb172218ec5c48af3020e) (ReplayFast.packedGroup 6 0x4d400d88f5096a1a9401f851f064601f42e1861280fb04cc09a88f5063a146c7c889c90cb217244df80950815006e00f86a5027204cc0948135063a146c09b80df09be203c03e895b0d06020c4aa83d70036195c32c86370b86158408689570b92172c4a78939014e12c423380970dfe2c1c38e848f0811043609a801f01be020c4aa84df026601f44ad86830272203c1eb851b063a006c32c85c30cae18dc2b086a5050611ac2a2812916fe18242418ef08037006c09a801f01be020c4aa807d007e18cc084cb8b171e16bc5c3401b827204d400f80df101e020c4aa83d7026601f44ad86830036137c352803f0a3e0c8c094831d0a36161433487850216195c44184b30e6e11ac4ab81090c25042e2ad86368213170c3bf876f0f0a04a409a84b30c8e1cdc1608467127217344a7407d826a007c06f8521064e01f42e0895480fb04d400f80df0d4a00fc28f8323026604dc084810b00fa255c218816d127a03040568b250cda184203ec139026a037c407892700be0f5c34484df0d4a04a4235807d0dfa1b1c0558f8480fb04d428f813902660c74290851b0966256432b862300fa14ec2cf807315e215341a989488217007c06f81350212249c09c880f09be1a9428a831d0a360c54340867f021617644ab846b021a12cc4ac86590c46170c03e8e350be217cc3a98951127a1b1c05a8f848213006c00f84df01be1a9428a8135063a146c193831502121a0433f85d90216255c235810d0966256432c86230b8601f471a85f11ee617cc3a9895100ba24f436380b50229043600f86a508d60a0c09c813501be203c1eb820f0d12006c26f8129063a146c19380c90e021cdc2a7875d121618142e18659110618d448e82c10ac60c9449c410b862a04d406f86a5064604cc18e8327026e10c40b6893d018202b458e8b1f0b5e2c6a084c0df0b3a168403ec1350f3e14aa00dc139026a007c06f880f0d4a04cc18482ef021a042417582e712b6249c49e829f086225544ab83d70036116200fc01f0a420c9c03e83c681e713ac782407d826e007c45f807d150a11ac141820b026a254c09c88430266270c1918129064e083c1eb810b01ea0afc16180ef01e6298c51a8e8f003200747248a08821704dc45f8139108604cc4e1810d02120bac17384591482299400c801d1ce2282207ac10b07ae083c380830d01e203d435186b10102041c065410b841e0444087810b061a1a8c358888c80fb082c00f8137117e04d409c88430266270c01f851f046a01f413f827904f628245328a63010610c4541895b07ae13ac78c8137117e04d44a98133138604a42e185cd0b9629fc77c84bb08ce3db2105c01f0f9604cc4e1803f026a148419386890d061a145598a8312b63be431185bd03931644295407d803e0a8c11a807d026e22fc09a89530272210c09989c3007e147c1918129061a1be4358876f0416282400e872b14fe0724309420b803e0a8c11a807d0272210c01f808304160f5c54142a38266270c09a82ef05ce256c2188a64846b04d400f89530266270c18e851b057e0b1c53185991df1082e09b88bf026a254c09989c30a3e04a418686f90d621dbc78c81c914fe12ec23380950e02042c06541c98b86172477c84c10c8d01f609c8843041e020c541401f807e04e40998129026a09c403e80dd0576208c00f85010a121414233846108d627744f189eb02d605b44ad81c9041608d475c420b8a3e04cc13f827b132226ac2e68f188393147c19181330f0e1de433385d90c1e170c2e482a282db147c19185e70c2105ae099813505ba0b8c4da843112b5007e099807d01ba04e441182bb04e200fc1918129026a0c7400f8991003a082c13f830712b605ac4f4868907ae0c2c16e89b5086227ac2a781c91d1e021404880930d3e26ac3ab86d10c1205b42e1813b04a1072613f820b003a04cc09a831d064e010c02280ed132a033c0e486af02761b4c0b6430b84fe082c00e830d08321a8c232416b827204cc41181290a420c9c2de8595053e275c03989a3079e3a8c16f8aad02d50c1e138827f027204cc06e88230416007415d81290a420c9c34182e308323ae418680ed0f0e1a8c042850307ae19a44f485850b79007e099807d01ba04e44118271007e04a409a831d0a360c2c00f830704f20a0c13d89b513d626ac04189e907ae10c44ad855f0bb217bc4f184e30cce1e1439b84690b33172c32c455f8a3e0c8c30844318a3e0c8c2f48610803f01f406e81330f5600fc09a801f05be0b7417189a3136a256c0a7829f13d210c44f6855f0b3a166428a83150c6a19f22ccc66d0ad715ac5c5455f8a2a0c9c18a855e8863145418e851b062a195c31184310d02165e2f9852a8abf19fc0fa85630c690a7e29083270b2e16f200fc07d01ba04e40998823003e08d61078234803f01f406e830b02660aec01f851f02523ae43bc801f13560a7c4f58f190b86172c23482a38c8e27b214fc07d01ba04cc094830b0576020c4f486f70de63ae43bc875f063a146c15186590b860a7a00fc12900fa037418582bb1d221ab41388093003e033a151c07d0576037401f8133026a0c74193846913da1c1432385c70ade26ac4ca813d038a0614151446581da0212185c1330d1208d604189e8803f01f409980dd04e204e4411801f139e006428f852106b901f613883230272))) (q (q (ReplayFast.packedGroup 6 0x26454181c50abd026628f83230c2204e442183d7013204cc4e181351656006c0b68faf0f96095c4ad84eb054615a42ec810d032215242a38a0914ee09f429285570ab2053c33587830215053e09981351656256c28a8521064e0c542c48587148229f40fa83bf029e0ce4300427d94ee1f2c28f85210a5614fc1a941918f962cac00d8327062a2e0c2c48a41053e14ac2a0819103e9026609981351656006c0b68faf0f96095c4ad80990a62157c13e81c5021a14ac541829f8aae156414f41c58a420c9c08685be813304cc09a8b2b003605b47d787cb04ae256c04c81c4853f2e1c5c18b7f16b216242c38ef484fb0c9c290801b0f9604342df8a83026e22fc09989c3064615042f585ed02fe2a040608a09015e152458c42578a2a0c5433f867d0bca0c7a04cc13512a60c8c18e8327062a04dc2e485cb014e29fc531809915f50716191851f03f618440b685c3026a254c260801b0ad20b1c325876d0ef61de409989c309d62ac459582a30272210c09b88bf064604a429083270bb219ac59a85850b7e2a0c10785490b123ae45048a4104f205fc0a781c483f32cac0fc8a8483f72cac09981351e1106460d88327062a06540c8803b03f508d60d8819083f304cc09a8770838b2cac099813514ca26b406f893c82db2db42978b68822300e41bb410f827204cc4eb885700be292a086c539063d042e10785b08213083c1eb8746819319742f140838aae020601c838b06ed01f6116868d07f900fe3608084803f007c30d861913dd007e4e589c280372cac28f8323027204cc0948135063a146c09b803f003e006c07180e110c6201c04189010d120f5c03e80810b0a03244ad810b05c6195c33489050efe1dec25982bd0ede1bf4323846b0b86184c48140c98102161403e8135003e006c071813902660384403808312020f5c344879d02520c7428d810f021204347c487490e6e12cc48280c90cad043600f801b01c60384087808100fa04d409c8133100e020c48083d7041e1a2409b8863007e147c1918129063a146c193810d0bb219b432b8b8b120a12cc15e856f0dfe1cbc39b89950ede1d5c32385c30c26240c141854f04fa0c3447588f105ba04f4479826902fd043609a81330a3e0c8c30885451205042609a81390266201c29d853d0b42167c477807311f2018c575801715c502060998135003e006c07180e10106240409b88630a2a0c5404081090d0217c42f980c111fa23cc0588b1f163a16bc58c41098102149409a801f0036038c09980e10106240401f86370211020609a801f0036038c09980e1010624043ce803f063a148428d80810cb22414086895b0c662e2c5c7856d0b0e23dc47c839106d614aa086c135003e006c071813301c20434478851b063a196448282bd096601f409c8807010624041eb820f0d1204dc431803f0a2a04a42908327062a19fc08786350dfe14342b085630ede1a5c324856d0ade23dc4ca8395038a010c09e8085003a23aa086c01b0266007c07180e1026a146c18e8659120a0af4259807d0272201c041890107ae083c344813710c61454094831504f6043434085d9021e1cbc380875705ba09f447984311205043e09a8133026e218c230846b11fa05b4481410d803e006c0718133026a038428d831d0cb224140418901007e18cc2b5408180fa04d400f801b01c604e409980e1100e020c48083d7041e1a2409b8863007e04a42e18081120a12cc15e86470eee1cdc233846108d623ec47e89030b9a05b4478895b04f6142a040c07d026a007c00d80e3027204cc0708807010624041eb820f0d121e7409b886302520c7428d86570102172c2e7890311f614ac723828308d612c4311873712b60b8c186829b04ad020628d831d0cae01f409a801f0036038c09c813301c2201c0418901041e1a2409b8863007e04a42908327062a23c415b827b021a256c31b82e30ac2158c1868eb90d461e1c334858911de07e402e808100860e540e388f700922652086c1350266146c18e86570f3a0326311852a80fb007c00d80e3026a04cc070879d0a2a0c5426c84dd0912121c26d88fd12b623e4088801b003e038c0708133026a13744ad84db11f2167c2cd879d0a55006e09c81330a420c9c00d881d021e020c00f86a500fa255c2358129026604d400d88f5096a0434064895b09ba1cdc3a4875d050604e440e89c5046a18242998afc846b04cc00d801f00fa255c2a289c48193007c352807d12ae04cc09a801b11ea12d428a81290a420c9c18a8235053e16f434089c50bb21514064429f8a420c9c2e0813300361614086801f0d4a01f44ab846b026a23d425a8129046a1cdc3a489c510d615142d94235803e04cc00d87a709b2122424384db138226f411a859b0b3e14aa11ac1330f4e145418a81118d0219fc2f881110417158429541118a2a14841df844316f901f608681330036007c09a8111041601f426c84dd138205b44ad410d8266006c29083270d120432105c133003604d447a801f0d4a147c191846708c226fc4e0816d12b6020c435820b0c22184c7dc85ef0b9226a44d688830582024c13d82e90e65082e0998139103a04d447a85210a36010c0238397137504460998139103a1484193810f87ae043203ec01f026604d400d88f5096a04a439b86ff0eee1c7403e410d8b82271203ec01f0266) (ReplayFast.packedGroup 6 0x14ec78a411385ce044a13dc2c70d8503e634280f8846b156411a410b87ae042a138c03d1f2d095e2b08f1e846700ec79941fb89821c1203ec2f700f9014616b805083f311dc7dc41c5807a3e620d3c5430691069627d8720824f0c0c0934191852e3c420b6c2f71edd05ae2b28b32829f06c40a2412985b203de266865681eb0cb472240ef854e3eaa071c4af0a1e12b2070c2cb06260aac0e140dd898e1952067c21103e5029e097827b0df102660df8140812f0524040c0cd04b21bb4354407d8c5613c433f407b88d60a0c749401f8982192a00dcb2b003604e40998129026a04dc0b685c31f5e01ec00f81f90d0e01f404b87cb138622fc421808108d6256c275809905860afc07b80ef058e28d45318a870b9e15e453f8a7b0d2a12da04cc01f0266025c4e181351656006c0b68faf0f9602044ad82ef00f607e409b88bf050611ac09c884300fa1a1c2e185690252026451a8209008a3a442da87570dc2182429881a68133007c04b8129165604cc4e18139108601f409b88bf00f607e43438283026a006c0b68faf0f9602044ad82ef08d603d454184eb0b8615a42ba857703f629ec260864b07a23baa04bc07d00f6007c0fc8687003605b47d785c3165615a409c8133025204d4290832704e2037415d828310461eac040895b05c6025c0a7809903f63ef42348f910eda1de42df877b1d72161410286691346139c79689d681332cac00f8129003615a403d81f900fa0aec1388283027204cc06e8823026a05b47d787ab0102256c1718097029e1a1c2b9857513a6265402d804704122b6c2da82a10dc2069204bc6870a8a083c1eb8e1a80fb01ec00f81f90d0e006c0b68faf0b862cac09c8133025204d409b87a112a6205c43b88ff08d60a0c040895b09d601f415c82bd056e24844c0893b0af215d42e78969029e25cc25b85451d8d01f603e8133026a007c47f8b2b003605b47d787a10102256c275895305c201ec0fc813710ee0a0c2358139102e1a1c2e1856902520264104820f012e24840a781fb0aee19144b4876f07a212f437f40998d0e04a429083271d221bdc3ab877b0c1219a42a28585013101f609981351656006c0b68faf003e1e84040895b12a623fc170807b03f204dc43b828308d61a1c2e181290a420c9c14e8fbd00fa025c74887570c12151404cc5bf029d025e09a8139102e254c595801b0412083c4908575029d01f600d8553003e04d43d0807b03f2147c290852b021a14ec03e854b06a6258a03ecb2b003e04d44a98133003605b47d787a10102256c7de807b03f2147c28a831d170a01f42ed844f12ed020628a8315012d007e00d816d1f5e2cac28a8133026a0c5400f80e101c61e74040861d12b6025e33f810d0cf9007e00d816d1f5e2dcc0998135003e23d426f8139101e2cac352807b12ae11ac343801b0ad204a42498485012e252c1e886ff0e220dfa04bcb2b090a04cc09a801f11ea137c09c880f0d4a01ec4ab846b0d0e05b42e1801b0ad204a404b87550eba1dbc39b83d712aa15cc2bb8883123a192a04bc01f16561a9403d8957050611ac00d816d1f5e170c28a8133026a0c5430286090bb2151433e895512b615cc30b401f96561a9403d895708d61a1c00d8569027204cc09480df096a207400f88830102124c2458097137615cc4e2854507ae1d0457e409787a2011c37f87110701020600d816d1f5e2dca00fc13302722cac06f881d096a1a9403d8957050611ac343801b02da3ebc2e185690a2a04a409a8521064e0c54163864b0e6a1db43b987770a8a1dec3ab89c50c0a16fc2ec85850cfa256c00f84dd0cd21cdc17683cf133a3cb44de407b803605b47d78b2b026604d404c816b0102037c3d3825712b601ec30b8b7280f704cc09a8b2b00363ebc0b5808101be1e9c12b895b09ba1a0c09c881d096a1a942e18129026e17242e580a7137e26a4233809504f601ea040cb2b02d61a9400d8faf0b8615a409c8133025204d409b879f101e23d412b84df12b61a0c0c885c90b96029c4a789390962119c13d809700f72c2c2498491160e10242ab80810e461c7456886b30dfe01ec0674191826604d447a82ef09be147c19188830c2e12cc0c8864282d7006c7d785c3165615a428f8323026604d407080e30f3a095c4ad861d09ba0b8c0b58905057a19140c8c76d0ef6199c2ec861082d704cc09b813510c617242e580a711f623c404b8b0a8133147c1918611165602640c8814f0d1209c400d816d1f5e170c09c8133025204d411980dd0576208c3d5816b041e095c4ad827d1f7a17242e589dd1356025413d81c484fb04cc09a8b2b00363ebc06e87ab04ae256c0b582bb0bb209c42e18569025209f40fd84690c961db43bc877b1d72199c13c84e3136a17bc4f1427d826604d409b85c90b96029c4ee8095161508ce0b685d9165602640c8814f0d1209c400d8faf0ad20c8c09c8133026a0c7419383150f42205c47f8257041e0b844ad84eb04662e1c33385310efe1e1c59b876f04fa0ae414d892103622d8213ec5c3025204d43228eb9130209ec2e5893a846704cc09a8b2b00363ebc3d0825712b623fc17082710b8604a414e8fbd0b92172c4b9893b04f6025c0e2c6f90dd208ca0c8c09900362cac09a855f032203743d081c4832304cc3d581c4829f04cc09a897d01ba27a204cc01b0f96)) (q (ReplayFast.packedGroup 6 0xc5428a85850d021ce4290805d078a0c9c0fa85b50a3e0c8c099813704e60954454899f14a228ec0568b230bba293475f860e8e730c8c18e8327062a205a19ec133026e0cf405f425586460c54139813902660e9439c8b8104aa28fa40ec51f0a420d6a40bc1d303aa2cea407c51f0a4203d41ad410f827204cc41c810e8f4f38240c3479f8a2a146c25587568b6b2cc42988b68831b145428d818d0b690e46191832702fe3e6a0d9c5210a3606cc1c8479d82ce05945974787804620023c1c005001e2b0a3b8c32f0a551d76351853f0a551d6e1dc81f48eaf006c18e831505651d5628a813902661484036806f03de0efa3a7c21903011d2e0b8823702851d1e0a9822a8e8308bc18982f306b21a1c06881828e7b090c2ea469185ea1a4239ac72101ad11b61ff83fd08da13d422b47338e660c940fc82431ea20fea399c6111db211dc1fd472f82b6084c0ae472982ea076c0ac472188e611e41fd471d88de37fa38ccc6518d20e846314711827a175a086c5bf021a1702387c46d099a148a383c03909551c1617c865585e608ba090c2fb0186048216ac2d50ca91c0606181228dfb14942bd46f987ca0e4a37bc21b03851bc61978002835306a40bcc1790281039607287148dd7150c2b246e98072000a1c2c2850709133e2938f8088b3076c72d425f850a065422c8e22847319342aa8faf0c6213c426184a683db097c11c822a820307b4136409f813e028c26781008dcf1b9c374848f092236f2374cdc7092636c2373cd1b1a2a123468946e38dc63424683848d1a091b8e6ab84930922352a370c1fd1e7a13f476e8f4a8da7098413381228da309840ab46a7844205022bbc5771b0a343c2498d788aef15dc248848d1a1915de2bb8d108137383c353809a8d8715647b246c1898a0da4255413f848604fa359c44d0a7e09ac30046af888e09ac06246a584d2150430046a3845e3eec116469f8e0e1a6e39e858e8d2b35946b5840719211a4617d822e8cd705bc335450380da140c03843eb87d616fa26ac4d502011a3637887868d0f099c0ab467f813a03fa335c1a902811996121822b1e8208b2325c5d70ba211ec14886108c93036c05e43ad8ab60eb2323c3e70af51906142828b0ba50a5e23f82970c2118fe6ca81d51ab918f60e781d31b01120e29d848282131a24084429b8d060a6a12bc56104ad09ee342827a896314f425841958ac6065231dc087005d18ce1978e9484fb0cb4701420b865e082a014c54304fa20ec01482211cad188e2aa80f485b3086416c81c68c3b1444253461b8c9a18ba0d7c3b31cf500de01b81ae81b3036428b8100854700f41da82a28c330cbc7464617876a0d22303c64d1ca915d62b085748c0b19342be424984923d9a2fac3a11e9117ce2148e0a8be3192c0eb86e70ef117be24584ac84cb19342bd422984ca08a22edc48f06cd0e0627b867a80530ef475b8f5f03de00a41a2846f07020d722e6c64d1f5e18c479483130d15172e32e86de8b93072c77e45758c9a175c2e982e30ae9171e0e98efc8b7b1d3c707454d8c9a15347d745b78c9a175a2dac4a7003516ce0d881408b43041c0744329891e38cc194459d83a6062a2ccc1bf1d691656267841a8b0f1a4c1bb4577891e35f22bac477083515ce77185d485470d1415183488a9315242fc456f8ac20de22b2cf350ac915b633581150d361e1a151c1c5076a0a8c7bd456b8ac6065a094c5d50252174a2b2cf5d1dca05cc709815b0286084417c8f8d0655157e7c683168a9f001c0098bc08a9b18bc2a5c2f70d0109f61de81ef04fa3d7a126c24d0289134e2eb85d109370a4476c42b78ac20ada186c55d06190e3e7098ee5042239aa03dc68700f50e361c6838e87f3148c74f841107f10ebe1dd83af0a450dde24787190e1e1d6421289a506910ade1bb84a109360ada241ceb7077a07bc7af883b0052134c78b40299d6e0ef40f78f5f10763c5c014834486ef0de424183768a9317fc17e8f4e8a8f101c1f945458516184a299c2f5024514361bd8eb48a170e6403a450988561d62282c6e303ad0cde19b87588a0713f409145018cda18da271c00b002a2ea226fc40d07f113760ae828702b1134e10f84d289b7021c01544d9810e014a0afc15f0055134e0ac815d050e060a0cac2b1032912f62878519077d12be257802a896f002c00a8baa896b1a4431a44b385fe048a258c1e302b912be06a80d708fa00ba256c46d0835122e287851708a11226029805709a603fa1c7c38f0a45121e2778ee0890b10940d342b780720adc29183a906e9120e1d882b681d703ac073429d82560a72234c63b0c3d119617c822e88b30be418b4431860217ea1c2c2f106550ade1c282b688430ec421f8fa6883f0bc41798f4a88330bcc0ae43d18a1e144421143c78a32147421143ad8cda18ba1cacc4d18a20e8462543898512035a16bc05505ae015a1b5c3fb06d60ffa1c0c3ad0b6e09f21bfc137026a027a1b5c4c3084507060e081b906550ca62478364864b09a4115430d87660de47db83748617099c115430985423802183c3290bfd0b8e26184cb06ed0b8621c83fa85bb0ac411642578946095c7908378858312041ff42b98842145c20f42b78712148a151cf4306f10a7e01c84a304ae020c1c48fa4853b1a0c781407b825e01ea084c13102110a6e0958e7484fb) (q (ReplayFast.packedGroup 6 0x4cc09b8ee9017e000c198844e818f002455a40779de601dc09b833d064604e41938ea080ef04cc09b80bd04a60cf40af801b053201dc0e580c7027a2b0c55f818b0dae1b3c0a68163159904f60048b3e818f0c9c18a8323063a04f203bc133026e071c03b80bd067a026c0af801b06460c741938315044a0dfc063813d9676002456240c7827204cc0398399064e0c8c0be80c7165e002455f40c7826a067c063813d15862af455c80ed0296246a09ec139026a04dc0b08aff1016007443240c780360a6409c8133026a27e44c38909104a011c06f8363165901de19e81c701360c9c18a8ef303e6031c573813916a62cfc5638b31039e01da063cae9026e04cc0e380bf064e0c5477981f30a36148402183930136145406383c1067204f219ec1c7013605140af801b026604dc11280bc846308c43ce8b48838f3bcc0e3836102be006c18a831d0566158419e8373026604dc05f851f0a4237fc09e433d82be006c18a831d0de20acc01c832f0a3e14841b7813d06a6148428d833d13050dc64fe8a1b00ca264a1b7cef3038e0d863c18ae8846305844ff41c7827204cc1938315007a01b403783b91de607d20afc13902660c9c18a8ef306c2057c01e806d0eb601ba0afcef302be2a240ad801702be3bcc544815b00222b8a0adc15b15d5057e09b81330462057a03bc077033e20c20afc133026e057c12980bc82bf044c1b0832f0dd20c9c7798361063a057c0e3855706de2b8c0048017156e2bac3b8833d02790dbe1b0831d064e071c2ab8ef30a3e14540998137017e113c3b8833d027a1e0a0afc327062a3bcc0f98361065e057c5718ad506e20dbc0014371865e031c1b6c36d0005057e1f881370a3e14540998327062a3bcc0f98361065e120405f8003089e0dc41b7800f15de2b941fa87130d9e1d342f1865b02be074457a853b0b59057e09c8137029a00240af40c7827204cc09a80c7106a107451880451255107602f806313a10fc67798b51001e2be21b0c5150a36129c1b08a890c1e005c1b043bd806a3e521b0c1330d5e3bcc5448b41026e02fc1fb851f064604e4193800b158600ac3088b4902fe1cf42978b4e8463109405f415b801e2d0209ec139026e00b2089c133026e1a8a063c1390266031c089813d0096206c0328830827b04e40998135101a01944034113826604d40248061008e23b2063c0c7008e08c2063c139026a20cc02588128137026c06385410b6a09a40ad813d0455031e3cf81130136031c2da851f0a2a38dc77983bd08ae0ffc1f8836a82ab04cc09b81511162221405a88c682a3054453380af135d054605880ad1399044e28a851b094e026c063879f077a031c3cf809b1de616d471b86151e6a147c28a813902660c74290851b064e0c543aa8001006a071c39c8e410aaa0efc340880f0c5e15340398579083a05540a88113162e00545ba41138a9e145428f8453158e04e40998135026e20f43ab875d06c20074462888510da232446383ef02250d86423836110991d76506836114211d5e09c81371416230400e8844877b0c74193832d0a86380c40b40c78136031c2a1832d0b6a3cd428a852100060ef41e28f788b1f0e940e9858e818f026c77985b50276031c55d800b1629031e2da8e3701363bcc3ab851f0a2a115c29083c11e6a00545648aeb16f62c145bb80c7085a3cba3abc5b51c6e147c28d809b1de6145422b83fb07fe108c1f8c331013616d47648243045a1d1c1f8852a8a9f153c5b147398a7a0c7a1dec00107791c1e0098b40877b0ef429546a384d602f2316c37b10a5183e30180091591180e28f81391f39153e5b4834b158d0fc6316879e877b000428a831d0a360c9c18f855b038e1c1c3ab409b81362cfa12ac3150d45026e04d801716c508c60998135125a017c47c410f9686003c576409b827204cc18e8327062a08c40e3809b006a043c7d1409b8f3e026c7178af5001e2d32118c5b50f3e026c1968323027204cc1938315026e38dc720853f0a762e0c0fa8b4d16122e340078af500e60cec19f802d017e2b3c0c08273163e031c0b28f30821f04e409983bd00dd026e1968515063a146c19383151dd2043c01a81c7013614ac2aa82b31045026e1f885b5033238dc774810f027204cc19383150b0a07d4039831d006a071c12a832d064604dc292853f06760cfc2c9875d04e600b41ff83fb05320acc313822b090210042bd823106f6026c429854f162d026e5818b2901362b5a1f8c1991dd2043c09c8133064e0c542c281f500e60c7401a81c704aa0e6419685150a36129c00d82b30aaa14ac29f854d07e22d545af8b1116ae3bfc59443f18a2a146c253801b0532062436e8e0507e2004c5a1873906cd0fc6191831d064e0c5458d852f16410956196851502660c7428d8315026e2a2405f84a7067e006c72082b2821f066408785b51c6e161428a81330a4204dc1e28ae515c62b740e88013030e2b7c36b86dd15123c3c05f80bd0e9a1c5c5778af9084a094c1f885e10802101c301873d15ed057e0af8ab6821f0c9c18a858503ea1454290805d078a095441c860f021e2cac5b2848f16cd20e629f84430691205e72081c684ab14842c28327102e16fc12a48238956006a40bc5150a42161402e83c5064e0c540fa8a890c1e043c007873996862d142478b268c1f145428d84a684ab) (ReplayFast.packedGroup 6 0x369c2988d2c8ea3008c5dc873d86c22f42397c70f0f0e2122387c021003a2312383c85d1042200441f82ed015a13a2381c16117910dfe381837f178d1c0e0b0816317d9032e04a80ca8de3189c78642ef85de199a374cd930a6a349236fc2670d4d1b3e289851d08a11abe2b083728bfb11dc0fc8ee3045501f611785ff0bfa14e403e461b8aaa186a353c15d0455082675f8ee30e79063601e818c80b7016c1fd403f841200fa1adc52b0a7e0d6a351c0d10179089e71e82670482089a072c12d0256123c07287588d430914115469f848219f6116814d045509b60f5826c84e709cc0b780aa83030c4c13081808ccb08dc09a46598ec61d4231ec51d1cc118a601e8f068c4314fc221860f87fe180e1fd83491f6a13bc2618f7f018d166e29f83490c0213ec17b859b0c5117de221836a8b6b147428b8392819709e405880ca8b5f15647854195807206520e2c2c90389165e27783d9018d0ca6200837b065115fe0ed815683e70c3c18d81f28a2b14e428a4579865e1ba22b6c2b1045a15b4117443787fa0fec24b8437018d135626a80a4830f07440c3456d850a05ac5b58f6b0269157e1128ebc806300c401583e906a5153e2d384e71d2d148e25183fc8a43099c7a543f986060fe226ac2cf09a9147e1108287015500fe7458045007d146e110810c8a2b19b42ad85a484b309dc0a4825889d704bc25d80950d4113a627580650b1a15b2173c2e709d20452280c4ef0789139e180867c899f15ec7d9857e897f104c1fd401f858e007a243c4e707961cda229c12d09823bac0fd43bb84423d821a6c55106990d561aa83bb1f4d1076274849487f313fc09143f589960fc61f080c6811f0f9404743bd877a0fc444c80b511290fc605680af14050ef64c7887f01622622103c689040d0ee61748666875f319c31e8d5e82bb05743978f8d045e0e4616482f30155089e0a28143044e1d1c20c8136871f0e840e88760871b18840c5865b03961b321c2c6370aed0dfe6c381671a450dbe5d68ba502c62e9a1b1cc8b02ca32321b0c163177d0d2e0b18ba0867b13e422742bf999e335c2148cd081f7359c053c5311a39024e15f8093097e03ec5808e1f014d0cee2988da080af0f6402b41218242049219cc6dd0d76039a195c2190af902160108084864f08740e1432389de3e9a18ec543034e3ed427780c680b702fc062847900b50c5e27984f907fd0c561d2869f06cd0c3632e82a103a21b7a15bc0d1017d097e15086de82ef05d40bb80aa84af156c280425587f6121c1ff401b80361992119c01b099d08c600d855e83d3006c38741c78036097a0e2c01b0709070600d838c8377006c1c74037803600da0dac01b07f106ce00d83ae832b006c15b418d8036095a0c2c01b061905f600d81c081df006c077415f803606d20adc01b0375055600d8f42829b006c7a0414b80363e0a09cc01b1e7d04de00d8f3a826b006c18b413380363a7a089c01b1d35043e00d8702818f006c29140ab80360caa04dc26b045d023e027808e80ef06dc353405b8512036a024c9991281011e1d08ea88037006c0248ad902aa2b9c0a680470779012628d85210092006a025c413048a175a024c043029a0e4a023c1b30135006e03b814b0226031c03b8139026a04dc0aa8ae70036026c02d810f15b202ac0998049008e012c3fa4049827204d409b813310ca01243f7410f827204d402d810f15b105560068076821f043c0aa4133826a04dc4378139026e228402287fc821f04e40998135021e23dc022881e821f04e409981350096012440340c782b62d4c03b81390266031c119810e82b706140a6879e82ab04e40998135132e23b4023881a829b01dc089814b801a2b9a089c077038a00545b1410f80262cfa03bc0771625006e01d801a818f01dc573800d1625006e09c81370036262c063810f067600b2087c1391f3e006a063c10f0416031a087c32d1c8d006e08781c5027204cc11980770a3e145428d82b104aa006c29f84a708862d1a087cac7027204cc1198077064604d418e8521064e0c54089814b103a05340878b0f03022c6c715834b02ca2c7c2df8827121a284c2d78b1d02aa2c3470a81b115a601144fb4155864e0c541918077063a043c2988b1a829b0cbc063410f8a9e158c0a5881d158e04e4099823306460c7428d8327030205340aa82b1032a006c087815b02be08c40d88ec90cb2165c318415f826604dc44b415b827204dc42588c7003a283a0a6c0770a3e14542288331027a17dc723414b827204cc1198323062a01dc139813d856208ba089c077162a04e409982330e0d031e28a81390266148403780c700d9043e28a851b065e0cc4253407782260014087813d00ee2d8a09ec1131de600245714077865a39f403b4113821e044c3018ac8822704dc09980bd15120cb403b85150a3618cc00184a7031a006c112813d028a044a09ec077065a000c01d8ef31586003c55b41139de60e42087cef3002e2cfa063c1e9077d01de0e38ef3022601dc01a810f027204d40e3809b00ee016c1bd8113006a04cc09b80bf084a3bcc0638b2715c600445a08a891c422d12063c139026a071c04d807700b60dec0898035026604dc05f84251de6031c544801702b5031e0078ae11c422bba03bc0771de62b5409b832706460cf409c8ea1018d044e089851f0a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc32685d10522181c2aa857d007e01d4024802a80eb0cc42aa864d02da0cd43188487000201d4037821507210cd619784c5066213c4253416d8002186c7d781a505920bdc03a806f042a02aa024c331065a11542388acb0bce186a015c03f065a0cbc30385550c9a15f41f18049078200aa079c47b06a500ae01f8331065a000419786070aaa19342be83e30b6e174411f82451f5a08bc156823303221a6c110821704461224015839306ae131403c8085075e03cc0a4810d866a04343ee41498f7a1f1c0a487ae821b0cb419a83ef0fb103ce3e887cf07de1f4a042c32d00560d5c1de873d02a21e5203cc32d00560d5c66683bd00f21cf43ca4079865a0d5c0a8802302ca0d845e24049807e149c30385550c9a15f41f185d10b6e0a4428880f30c02184201fc60702da186c26284810b6e19342aa863105920a64042857d07c6174414885690b861854720836d0c22165c06385d91eee38ac086851b0a7e17b42f584d709e612840ff8217044601cc1228fad056239bc20480c5007e012405882c3084e04bc2018405012a0ba434286430eda1dcc3bb877b0d5a1cdc03c880705de206203cc079079e033413f890e884f0c9421389d500be2922213c06100c62682192c8550e0e20da161c7310ffe1fc403287f6816330f46218c3518760e3c61b4049886e100c2028045012a02c447188e1119e200c341804881631e1c34180b1016a0a6c3fc83cf116502c63f88891110e01261e78452808b012443480b50162218a01fc07307c6031c26b82910c22176430a840b086e00fc0248427064900fe1f1861509760b0c283845d08c6119c01f88a31006011413d44378cfe1d8c44480b511690b0e1de8353072600cc1618043069609ec0b08c2d13c9102e6428c7d18f631fc1c78c80877312e42058e7f0c850ba64b78985120a24d44a282e909d10c961dc8325097612e448280b512890ee6205871b0e461a643bd86c50eee190c21b84e50a9a3a2c4c283b91289153643083b91081139651980b5133510de51c885f1d1625e21b6c5110c0e05b430d84c5010a0fb40e4c36d094d05b630385550c9a15f41f185d10b6e072426284f1018e182c0b6852a8393181c2aa864d0afa0f8c1488faf05920bdc05585b901e616442a640858aaa021429540f38a2219ca042c5550c9a174404286350c6217940b640858b6e09142db82c9053219342e885550afa0214212860707c60a442b486150b9a13143158e6f07f608947d682b1055a02ac2dc8221042e088c20484370182121c03980f303920ebe661853119ed072621283bd09ca02d4058861111023ddc0e440f3884a10dc1fd84810c9a17442db82910aaa15a430a83af10d21394063861109ae12847bb853f01e6164c3c388b50ff222cc45c8683079e11742294593812a1d8a272c45b08f60b0a243c4c509de3972204c47f0322031427980c6875f0fec21b8073018230fc6418cf919b6074c4528a3d012a2492161c2c3016a02c4443888510c60a7444842c390d20b0c27280af0f0e22c445988b90d060b161e58452858726c44d789b7053b13841e5868508a5021630385550c9a15f41f185d10b6e0a442b484470b9a120426280850b2e04cc06384f109e613b425086311cde390430885d91eee38ac086851b0a7e17b40ff8217044601cc14c86150562031406b867f01e60a7404a897b126225ac4a088fd05da2664274429d915a22dc44c81c982920eba079cc93192e32b4650838f1945021630385550c9a15f41f185b7010a0c6c16485bf039218c2042c5b70c9a17442aa857d088e1734295864d0ba2182c238847b08fe116c30384c50aaa15f41f185b7052215a42e1861502da18c473780850156164c0e283910b7e0bd42c280f3153a2a7c51b8a531516235c4b88a9314de276c163820109820a72079c32501e60b0c4bc897b12c221d448f893112d6250447e82c504020a761e5827905390b0e0968095118e238c47088cf0d06190c2438776810b07fc1108217044619fc1928085152228e44708a2710be25e413f8023008a0b0c04a86aa810b1a1432187730eea1de438f86970812021443a891f122624c409782c504fe3ae4176897a810b025446388a31006226402283d5010919fe54e875d153e28dc50f8a5311ae25c434282c504fe0bb476b81fa8b9b0a442aa861b1f5e0bdc16480ab0b7214ac2f286110a2215322c8c5e50a5500fe1488a9114722384347835b0cfe009c00c8979007e217a223c2450b6d0d0613b8756864b12ec25c897881e7102438d86990ef61ddc32189e501e62a9a0b6c5550c9a15f40b685910b9909ae29f8443068101f6135844700f90b7619282690a82057203ec22b07fe0fec0fc807c838f13b422b8517095504f609e81c705b9166e196826b013614fc2cd852a8d3708ec11f80aa886f13cc38043a987620ea40638477086d061601e81848b3b16740e9869b0dad16f624885bd1d5d0ce674c82a106711e2601a80870a0512ce2a1815882cf01bc259807082c305840b38c948f0f22ec05a88928f070f5437f4763815e02c44d94335866a337a254c4a906e51d76098812d102901a6196832f00d20f0220cc52705e2106239ec1650e7a008401187888ce719bc3398611064216fa1bfc37f02c91d6e17584e882cb2ee469981651a390d2e5d1834b173d1d5e3418e5e8eab) (ReplayFast.packedGroup 6 0x18d41b483fb00f1013e026864d0ba216dc14880490c22144401782f70d02167c18f404d8b6e19342e882910aaa15ec024849b0c22145c288861b005e0fec0e440498c9a15542bd837b005e16dc01582d10ba20a442ec8f770c16018c02480ab0ce218c430d8299055e07141c882f5090213142cb86fb0a2a013425381130382031c78d826b0386205c1f2824f0bd6064402f80b1001a102a026c5b70c9a1744148802b005e15547bb857b0c16018c02485ab05a202ac33886310df6186c262859705ea0e440e282af05b617642b485c30c2a135c2768075012e013c048808f00ca02a4026406588ba0ba409684bb016a032c4fa8a611556019434483cd0839032e34186670f021e1439386cb0e6e10cc1ce83cd022a27c205aca6b1532293c333868d04b1023e22e810d0eda1dec36386ed0e4a199c065808f025602d408a8085086609641ce8a50811f1a1448389f3011e2762065c68514da251c0478a7481230b4414880ab05b6170c04880a9019604343b6877b0d8e199c54b89e714ba019408a40cb94b62794553875b15290246168804d8322093c02681c2809f0b4414880ab05b6170c048804f13b62a7454d8a6f12e204ac342801f041a09dc1638ed68123024413b80cb0cce25d452b8aa515460b1c12c86ef025a081a065c77f0f021dbc3778259125e07ec52a409194e626cc51e875b14d1013e168829101560b6c2e180a90322024412781c30086013c065893f04f629c2065c0b504ee208447d89e113be083c39640978196287c500898d016a025a065c0cb0cce1dfc3c2876f0d9604345138a0513260dc450d80b505cd032e5148a2f143a28b448c845d0d0a023e1e6845280eb16dc32685d100560b4414885550af6182c0318049015619c430d863109da135c289802f1eee16ac37d84c50b2e0bd41c881c505b617642b485c30c2a01d404780970196199c514889f145e28745168461025e0542065c77f0f021dbc356810d144e0ba444e80cb1409025e511898d13f61d6c50b408f8bb21854079812f012e0064011801d06b6023c425884710a2213c0b08324812f09fc0b6817f019a1aa43bd86671372025c4d3417f88c2119c4ed416d84fe05b40bf82ef0f021ab4066846108ce2a4a0bfc27f152e29445368461012d05b613f816d02fe019408a86c90d5a1bbc066825908c2119c537417f926e298452b8a5f0d0a119c1e684ea82db0bbc3ad87810d5a0334230846714a503ce079886310ce21c43ad887c81e7069407988ab11b61d6c44440f3825a12ec079817f02da1174471875b1159069609688d311aa22a445988d1058e1624101834082ff0f34473875b115d05b6042829b11d103ce0b6888a80eb16dc32685d100560b4414885550af6182c0318049015619c430d849f0c6213b4079853f0a260e4428a84c5005e3ddc2ec8ee700e905b6448888f110e05861e6812482a30f340424075805616dc168864d0ba20a4405585550c620bd40e2861b098a165c1c8816d058601d43888099072501d60bf83bd00ea00cc0a8816500460d840b0416d8b6e19342e882910aaa18c41c8802b05a202ac17a80730df6186c24081c5055e0a641bd81990162093c0bf83bd00ea00cc636885318aa1c0c62f40b180e6030414c819906fe017c6188853185d018e1c18387018e1284337861a80bf01cc0b680b10586109c02f809500c606920b6c073008a06ac0b683950e3203b46028c0318020e3c5ff41ab8356233c73388868357164c04a8a9280bf0b0c213809511f2204c02f892c834b23bc030880c82db0b0c04a842680c70b0c213806500c602544034161802a2f620a4c34b02c20d8a092c45d0109012632685d10aaa15ec09285eb009104960178e40821b12e432140858d0a12e41b64049805606e4017864d0ba215541fd852b079e179430d402f8b6e00ac168864d0ba20a442aa85690a4e0cbc000832d066201d403c8049084a03cc189821d037206dc1088219043615ec0ac802f044a09141e78f130c36030c1fc85030b6a18441d681fd010a04941d7810d034903ce14880ab038a0bdc30d86010c22145c30e40798aaa18d431884f1094e145c28c84c50c2215ec336821d0b7d01d607983e10c8d012632685b70ba20a44015800103560cc4196832f05a2155402482f502b6043c0be80ab0dee08741128245005e15ec789807509fe1c04238816c809319342db85d1052200ac1688555088e01242bd821d055a02aa024c64d052200040d5837f1c960cc4197852705a20f3c30d833505ee05640ad82250dee00bc78980bd0092052403c43cf898a129c289839286ff0ab40be436d8dfe1dbc32143578262117c3c140cb88ba032a0d5c2d10aaa06ac05582af0c6215ac19ac301026906963e887cf0f9a1edc3c587d509c2117425c858b0211049629381590fda1f843e087b10b160dfa01fc6310cea19c42df851d0c2100ae32685550c0e00fc1978331005601d427f81250c6a31e425341258056181c01f832f066201d418184ff0aaa19342be81a50ba200042db8291059202ac10b822300e2049203ac61b098a38fa015c64d0ba2181c2aa857d07c600fc196833100ea16dc19a802b044a18d431884f105fa17a434085b90d350cd62aa864d018a02fc23f8335044a18c219ac5e91dc501d623880750c3605b62f38e9c80eb131427680c68057)) (q (ReplayFast.packedGroup 6 0x37e26983fd003a037a15ec1731c2600840ab42bb9d9a02aa13fc27f06890abe22286031ded0a961e88ee081bf131c25540c184863afc08a80c104ce037c167822c853b11e423a802c853734bc14bc5311b6509fe21a81b284f713ec33d427987ba1692090c121017d0576134854102ba0c2a13bc34f018d09ce2fc85450c0109ae232866481ef0b3c07b41638756058a12cc47508de0fea11cc2391ef501d603a85011ded093e31482398a4a185a076c0ed067108c629f83a90a91088e1f08352809f00f40b3804f0689085675d80231d1103ae07580a483ff02840ff420f85423bf471d85a0840f0e2473b80d683ff110c01141fb9ef613143144133818e04cc22083fe83470a840d141d9824e01e2084c54307f604241ff41af8a82389c221810907f5068e248876a830b12441508ead0ed61c5432d86d90b9216b20aac22f059208aa081c55d0a761dc2050c0a103fe0ecc0818ed10a2607ec1d9853b0aba0f9c2d38e9707f6110c273410387fa127424b8214814305540fd83b30a7615740c2810306ea0dcc01c8481068a06bc23784ed0952146426484c303460d746718dc71826363c68a82a10142326c1118e0e83470ecc2ae818506e607ec1ba81af09da12a426184c9090200e40818dc11b8e304c6c78d1503460a840c486dd0db61aec3b38e0f08d2326c35f8dc4830b06147628dc0830b05541d9853b070e338c1a4843d03b105560c28155041e081a111c6b90d761b6c3b4838c841f07ec1d9853b0aba0d140d7846f088610fc1068373092e083c063420d870e083210ac0c7086a0fea106c383018d07fe1d9853b0aba0d140d7843f07ee023c1b94155841a07ec1d9853b0aba05541ba83730072127424b8345035e11bc22181ff041f0f9c2a74155835e0ecc768843f02aa023c1fe420d830a081e0068c6e83ff031c1cb84ed06e507ee29d820a83cb37242978dd283bf08c406741d9868a0d2422483f082e305bc0b880aa8297099c0a541cf848a08b20e4c52f1a2d071667281c18a5e33aa0dcc1d903ca04d41c88eb0816f02dc03641b7854e02aa0d5c3d907250696153803b0b5e02aa0ccc2fd0bf1059634d816482eb05d42bf413982720aac1404191865a39ca0c0c02501790546189815082ff05dc0ac40b1816208aa0b6c05300aa0664316416b874a074c3b041659cd208ac12d80aa82c70edc06341618aae14aa0a6c2a10b3903560a680d482a3087c281414d85263e3a0a4c5871df904c62c38e98825f077c055412d85ea01b2026c12d009a3182096c63f039e074c6b441258a760cb418f41158ba6175c23b8ee2821b13d479b410b8422085424441018202023a084c4c31efe0c72080c51306a903e611c801c810309e404040f384c61d0206fc28704e5032e1d2865881830c440c040b58e961cca058c28d124501a627e8068812f093c0a6409587b61c72048c2cf0de1023e23a83f4810b14f408040798c0217ec24586cf09f211c406340758a760d1a032c4ef0d81018e27a84f70b59017e1ee85ac80a313d4063843b077d01360268c72809f11bc1f480c6809b0744635404984460faa022c5371bf500fe10981f4805f0afc0178d770856360a017c42d085e35c2015c5371be1007632685b70ba20a4401582d1003a087405582ad0aaa193401f402389ee152a010c2f30269007602785b70c9a1744148802b009a0cd4024861108b61444325849b052e15542bd802f05a215a42e1861507f609147d6852b00a2017c17b862b044a0ac41bf810f0d021c0437b85850a7a14ec01980630292008400e886d102225944ae896112ce257c09783d709c20492010c0c10042008c032804506dd0196011809500ea15440328a9b177a32fc5dd4075972a03b45da40658aa2058c55089df01be2ec2010c07300ca0b0c0108b99173a058c5cb405f8c9a15542bd802b0b6e0914028802f0a563eb42e880490936013c148804d066a184422d85110a2e192c14b82d10ad2170c30a863501620e2c0b581c31c961bdc18981ff00661a2c2c2853d00be018c0a4807502ca01e40768b9300460084032407995821d44032887110ea21cc1ea84e1024a21ea03ac01d10da20444b2895d12c2259c4af8929129204bc13f868907ae138425c82df1df5007603a8685003e007403c87fa80eb233404a8a8e803b1dcc3ba86ad0e8a042c4658a8d003a1caa031c08500c6209c50a8a0f14262834260807480c7018c04883d50d0a007c22987750e8a042c51284e11431018e4168829053a20ba02fc03300be018c04b808e80c7052405a809500c6019205ac72f1765017e019808500be02d4322810d057a253a05ac87b0ea2259a02fc76d0eea1bcc3a2805f02160f4c408405f90f21d4402f4085921e243440489111226245c27083cb02620212058c3fb094d025e04880f9058e007c3b687750de61d1404b810b012a226a04bca0713f60b7c15240919442289c50d8a2b097601d2047c8090fe620ac4178095077101e604a885910aa216c42484e10589017e53c8a4700be2592031c0630e1e008446688c71196230c25c807589c20422032c8030fde1ffc3fd829d1009018e03188df11ca21e446c88d111961a1425c81fb09c21dbc1ab406387ae16c43a187490de61bd41a688bd114e21b402fc2df05760a92027c64d009216dc2e8849b052215542bd802b009e) (q (ReplayFast.packedGroup 6 0xce1f2800f079600cc6b18033035e36ea0eec74b03b90f2e1e580331ac600cc1db83ea879700cc1f78d63006617641e785430d4e09841f481bb8e960f2c71881bb0ace030409f43ef87de00cc6b143ef80660cb42a18e4107d736cc2968db4879f03e400783eb1a3a0f3c1f583d787ae0d6a1f5c3eb0a62003c6b343eb879e0f5c14f43e99b6614bc6dc43cf80660f3c69743e5806631b21ebc55701e90f4e2988dd0879f00cc14b43c78ac203d2183c30719390f0e25583fc877b08ac0aa825106220aca1d5c52f1ba90a961ff82a507f50de61de8d668577373c2978dd884132edc2978bb480eb0edc1ad403385760d7c34f8033003601d2019c209057600cc00d837886e314bc6274033802600ca1abcc750a5e31c21a8c72108450d3e0a1874f028901d622283fb06d60f1c23a80750685079676781e4862b365c160c52f1b21091e12381428577082407c42b7865a14ec18f817c808b34ec29880448413003c0194207888a3bdc05f83fb0e423b841b582b7064505f6721829f06a103e61388c5681bf0d5c020c53701f100ce18a8543035e0424353843504c2096c7718041006638c41218209037608b42e980c10c4a04fc07b4033862a01041e9835f05760f0c08484350a860abc0d783d7040e1a9c12d8261087e0cb4776817d01be1044063834f1e563d541ef83dd0b0600cc329817685770c542a181af07a60abc19683c30c463bb415d8c3919da33641ce82c119dd0aee18a83c30c460eac19685431dda0f4c1e78543055e06bc15d853106e10aee157839d07ca0b0415d43e5800e2f221eac00717e50aee0038bd680830c542a186a704c20d7c19682bb07aa3bb41f1804107650f8e04c8e19047a05c21eac3150a860abc1d583cf001a07021e5c66b015608f47ad42bb862a0eac29683ca83bb077415d43d3824a0c542a186a704b609841e181dd015608f459c814487870f0c1d543cb8a860abc1e9800d07a90c1e2978c9e84e70f2c66941ed87f607b425f840f0c260c1c13943d7882612fc21a86a1048a15ca18acd670a5e0c5400d8d6a87ab14bc67e43d38a5e31da1e7c53118ad0f362978dda875f0ebc69e43cb8a5e33521dec52f1ad50e5e0d8814f0b663b042ac822109a10c5668e853107550b061cb81d3084a0b0418a41118206044203ac44500e908c6081823087730cb4295415184260542085c31b021503ce11380f283d3143c0f4426b84d608b2080c47502010c8e276832280730fb401c43b786621ce21d9c33100050ec62aa8604821b0f6c086406987be01a20c5c13b031504ae0958494875f14dc6ed43ab9ace150c36f8ce5001a31c21cbc3a5072e38442ce417f82fa3b4c0f4858282fb2ce40be81c3042205fa0f4c4c703d20ff21d4cc39000e2e6a1cecbd3000e33a21cbc0c90e7e163a1b8ccc9000e2ef21aacce5000e2f4214ecbaf000a311a041c29d057e0dc4196818b007e390c13e8d3501060d521bfc53b06ed0a7600b837e80cf0a74033834286ff062c6964371831634c2194c27d1811062e00980170652062c18e8371063a0abc298853b1b95062e194818b06fd0ca6298832902ce04f46c883971b4e33940b3839d1dee1264240844503a2067c3d3839906860964099834f03f50e7613e8c14872f062c6df439580763ba20c5c013002e062c09e816683170e5401f8335052e0c7429883971c8614dc6e48dcd0aaa38bc00e864d1b9610042fe81d107e6174c38a855f0db2062c1174397891e0afa1cac31d034a0d1a1c7cde104fa307a1c6cde504fa30821c5c5371851008e31780230c6904f601d813c870f14c46cf43839f5e008c30d437f8a62379c7178df486f331042978c4486e714dc6dc43719c5e33a202fc55b0cda14e402f851486df369c2978dac856f111415b419189ea06421b6c53119e10da61378e2886c70f741e043618a622fba194c03f052d0c9e12286a10c9a0452158c5371bdd020e00e832901050aa62988dec836b14c46ef40f98a623732050c5311bd1020e07c8e410c9a181c15882a9064e1bf201cc20b0072028419281b501050d762988d9c86a30f0c6ac411386a2044a1adce831a690d2e1a58d4286b3331c2968cc4807f186401f43579a660d562978d38807f00fc1a6c00f18ad0d2e2978d48868f14c467240eb88020fbc07542ad855a08ba1a2c53119550d062988c98867314c46e7403f802e00fa19ac5311b210c9629f820a807f15b401f429f8a6214d46e442718a6231c210ac5311b9500fe01f853103f700245e8403f863a040c0a3856102ce00f47bd83b503f618a4250803f018e0d441a1843d032f14c40098ce482cf14c40078c7080e314d46d4403f876a0d3c1f2834304e2059c03880b9022e00fc01941958a6236fa088cf47032e10fc21a820c8107128c2b08195053e020c0888511042906d625183250ac20de47d8833f076206d2192c43509bd0c762988da6842b1a0418782f7096907fe29b8dac832f148c7a384a30ac2389c21f8215099a18d40ff862e81df00ec077819704590bbe65b852f19710ba60dc8f5685cf1c341b342c789e209ca162c35905650b0e1d0877c83170a640c5427f84fe0d1a15fcd170a62340a09fc74b02b604fa0b2ce5302c906e61cc8484834b11342cd41978372065a077c0ef05560692048c2431d7e08b408a82f10122189c329814f0565) (ReplayFast.packedGroup 6 0x6946f98ca7092203b429b8015184237c467a8e0304ce08ca0d2cdbd09220a842f982a8833b069415f805d028e06740058360833b123c2148f490eb20e8438a86b70db21d9429b8535034e0a840d18efd1d32187c073865f033a066c26085f0834f002c5fb41a59a2636ec0cb8491054217cc0058bdc832f002c5f1418382663d7c133819682d70c7c29a8cf282c313142524113865e0582076c19f01d9032660d8ddd033e3a62041c28d0306043c1288221076100fe01f80030b0a09fa01fcd31007e020c064813d069903262c2827f010600fc68e856301e9020e2c28083028e05ac12e40838b0a05ac13f81a51a3a150c1af82bf0b0a315c1d28e2d084a069c7da86e1078a3a9427d8cbd0d4a10b469d403f81920d340648585022600fc69780831a65032668e858504fe0324089403f8b0a044c01f8d1d0b0a09fc1e38112834b044c3198d2e82d7044c1ca827e822734c4692816b034a34f413f8d1d001e0744624849104be196c08986b3002630ca0d2c16b04fe0694692835f0dc60afc69e82070a7e0ddc34983091a39081e1348d1c834b05ac69281a5002634720d2c27f040e14fc0d2820f1981081e68e8d3d040e340c134c30d1a75083e105835882d705ac692835f0dc60afc13f8543041e0b3469d82691a7a3d2c0e58148859b34f4157c2a11f41083e15f82dd041e332c66482a10211083e2a186de82d709fc0b582af18b2354469482bf0dc6074c150825f041e172c32d8cc10d66353a157c3d704fd0a8e2a182670a421c1476f416b84fe04ae16e86191aa234a46a782bf0dc60a8432e825f1f42072c2908cc081e312340e882a10612097c77a816b0dba198c330839b0d761c5c07380e91d5e03c4201801302550a760018d2c84ff01f4696425d869a347203ec20d00fa00ec1d9813284ab0c4412a4259866239f212ac32104ba085a103c4911a0501f669b807d1a49057620682e080fb08340cb815d074204cc03e8d3b040e0afc00b81c11a3a34f41338175049f059406f41c18cba124c0e0423987fa3d8c1ff41b3859a0aca0aecd2f02ba34bc65e800d03650576099807d1a7605740c6820d8022315a0aecd031a7a05340d941339a6e065c698820d02660e840ae82bf1e9234ea106c20d1a5d085e34d822a841b00440d9420780162ee20fdc299039d07166aa852f1aa5070615082e682c700f40b1856e83770ef4117414d874e05320dcc2a10b7906ce1978e8d18ad065e00a8cbc82ff34b4099c0171a3904662ab803d02c608341ba411398ba197462d4109891a197470581b905cd040e14f8623020504060018194817f14c46bf40298a5e3712013c003004736fc2988d308007008c014844507f6000c1da8239022604041a14003804e00a422283fb07fe000c0bf402780520abc292844507fe0fec08481330006008c75b827d032e0954770834302321cec1038709017e006c131802700e607d410b84cf07d5044e014844500460ed41278113047104ce01482af0a4a11141fd83ff06be04cc0a3800300463adc12a8ee1032e0d0c08c8323040e1c2405f827d0036098c013873b00e607d410b84cf02f905fe1918ee082670d7c00180290c421114099869f02fd04ce0148445021203ea048c52f17bd000e04880df0266000c027c04f0a5e07ea027c00917a9000e0118029088a0fec19680030d3e013a099c029088a04241bc8091805211141ff81330c420242099c023005211141ff849907f610340d9813306860f84157852507ce09940be40298c4200a20d7cbe1000e33d20bfc3ff01220a92014c02902fe006c092c0130389019e1e68dd0809f0dac12c8066805305fc0118029024a0b640278ce1000e2f3a092c6eb0c32358a014c023072a09fc0d7817f04fe0a741af8029024a0a8c6728ccd0a861a9c13081bb03810a8e0bf827f053a00a409282a302fe0d7c2a186a704c20d5429781bb000e2f52014c023065a380c0148cef19b2339c605849305420df2014c02305de00a415142ef86be159c07a82a2853b008c14e82d9999a0a8e0038bbe853b3b343a58e530156150c22c427f82fe1bac13dc01b06f107b624982a11c1d05fe0bf8197872a008a0bfc19702fe2ee40038cbc832f05fc2988354809f008c21083b50a8604247bc8519009d05fe0bf8197002632f20bfc17d01f6008c2a181090d4e120c3948ec303da10fc12d82610a3205fa13bc38104f60d22085c10b03e909ce32e8f3884630eac6e541ed83da183a105c557054507b621f8435004609dc13f410387a634f2064c62302f900ce19a8d2480470f3c01980bb0046040c06481ed04160dc4629420b83da032400682ee83db006c1e741af996a001c5d940c9804600cc05d83cf0192040e2228ef7017e0fec34f8091092e0d42064c0330192040c6398033020603240d7800f1ad106be064803302060f3c375839c8047008c0198103079e14fc2218e2707f6006c24b849d046207b476d85f681930f3c064811f80360d5a064c00d079e032400d800f04e500e600d81e4804700cc2b6820b064a008c01c40c9879e1bac1d483cf0066150c3198109035e1bac1e386a704a610940068cef19b2171c36b874d01920a72089c343093a044a088cf71023e0bec300403989460fb47a38111067e1aba011c033094600e42b08103079e3d1c29183830046173c0a182d90289)))) (q (q (ReplayFast.packedGroup 6 0x60e1d183a51b55036615581b6813f036404f416d8b7e3c9428c82d50d8505ae28884ed058d05961258e6481b3036471c416382be05020a4c15b028100a60148dbe827307c408b806c826714bc5f341318a5e2fe2095c52f17b504666f1852f1bbd04462468364818305cc0604109800608e2082c55504c903ce18880f28207000c23640eb8a3207a2073cd21003f007c01f40c9841a34b4015853b065a0c7c1ad40b19e46044203ac00302fd00fe01f80c300ea0a746984075818600fc03a8d30807f030c62b801101d602c401f853d01860afc00680e71a7a32f46978d2d1a4a03240a440eb807e030c2ad853d077234b2073c0e7197902c6058803f818634dc061803e81d3000c0da40c384e2004413880c30639039e13384b081870cb4061853d01ab0c7c14f40c381860c72064c1cb0a41030e06182a3001a0d1a061c543065a3bb414f407580ea01f2059ce050e2e0cdc2ed40b1865e14f471240a1891a381438b82e906cd01160758eac80830c74064403b80060c7200fc01f0082155407a803a80830d6c01d801f0c2a040a01ec1ff069500ee01e80e70076007c41d80a1032a071201ec0b10077035418e801f00760354020883b01420a7a01dc0d5003e039c01d82dd007a011401e84290a6e14c41b98df7074238b415f403d8aaa0b747298165003a1934059831b0bfa174c2af8175010615fa01dc01f008200f42aa82dd02ca0074326803b05c6106c2ba84ad08f2157c06181510afd039e14f80d5803e060c7218d45019220ec050834a819300fc6a340b385ba0c9a050c55b02ca19342dc832a8077007420a8417023212840b1402b807e34da013ceaf1cf23a6200fc01f032a34c400fc01f05ba00ec015827d0a86120c30c82bf004e1b9c05080b306ee1a4c19a82a1019204247538c16816736346dd8db718220a8408240a18a8636f46cd8c1d06ee067c349818903f60eba013c02b0c32038c01d82bf05ba150c2418277014234ec6928d3d004e34da050c02b0c32120c01d812b1a9900ae00f861901ce0afc0158f5f04ce0282015c0e305ba1b9c06a831d00760b7405980e91c0600aa074c0e91b1902ce29386df08aa02cc21587ea80570b7401586a104ce005405940d59b5e36f46eb85f51bb900ae16e802b01aa04c41038c2a826303540cb838a80570a8401584910be60ac2073c61900760b743718d3d057e039c0f7853d1ebe099c6978d3b1a5a349465e84290efa0a8428481a3167a0e6438a865b0ae21b3469a41059d4e3bbc75540e99b2a0b0c6cc40d585423a9c06a86dc81cf04cc69640b399c233a41618cec816306540998d4081430c7400a8346803f007c01dc03b03c2028405985250502064c7a282ab0a06086c055825b1e9a02c40ab40b3814200ec0f08eb30b8a1374130815101560a9c11682d1031d028601d81e104ce1a1c75987470a4a0a3409c402789260a8432e81c10b960e642c581cb1e562aa41dd84b2803f028401380a1090605ac30c82bf003e0d0416e85430166123c07382a102620ddc0cf86bd0d2603a477e8105039614841948109190a301c21680350a1638b2073c531196102ce6538ca519521974248825f055e072c2908c80803f028430c816b066a051c15f82dd0906150c02e816d091e040c150813106ee06840cd86bd0d2603a40738efd03960bac2908537033a075c372876f003e187c3b4871719d202cc3ac419d8a860ddc3498efd0542042467680b303461634716416d85ba0ccc6de849101da05b41b6838d055e0e3a0b6c2a109220b742a1852104ce09b40e581db042e3bf436d85370ece37c47558dee82d702842418543007e34ac6ad8c8f0c32353424682bf05420ddc35e8e0f04fa303a072c35d1a4d02863aa82dd014103567028717066e3aa2050c0d51b1e186406a82bf01c60394050816b033a371c150849302da0d1424980ed182506767af8267096d05ae0b58dc70542124c0b6819d032e32bc0768c24833b32b40768c2282db380c01a80870f9605b420c81b282d705ac0ce800b17d106766e18197874207020b5c00b17d503960998f5f04ce005466140d58c32035407282bf02d607bc7af8d8d0676094c29e84290eb2099c389874d0bc6196c0cb877d07321b343744197802a33720b5cd8d06763d241d0838681cb03540998f5f04ce005465d40d58c32038c0c1819d03de14f47af82bf04ce098422a80d50f1205ac0728197034a005464341a5891e03b400a8c0c832f005468040e59ebe0984133883b03de3d2407283990712009428886d300e505ae6de849102d6329c0768c2082d7124421487eb0a6a14c418f8dea81ab3d7c13384551076098429e81ef01aa05ac22a80e5032e0694215800b175d0696150848f1c5a38843ac8a59034639641cc87150cb61d6c2b886cd07a9065e5fe80071a01039624782530b0a10a47a480e50eb2296446e8399073e1c4c38a874d0db2178c2f085370a62196c34182ed08d60a0c2d486090a3e1d4c3af82b50ef63ae433482011d3105ae0d7853d0852065c24880150fd605aa0cec619030606740d282bf091e069c0e88207196603b400a8c2b19fe380c13385270d4d081e150848f0742011c00a83c90a621c2c21286b901d233ec0828ea483a314c46fe41a788523d243ac839907421c5436c85311bf23bf474c81cb033e383461341a59a26) (ReplayFast.packedGroup 6 0xb404380510272015e010815f032a068c0a24051805a021c010800100be0144036810b022e0162028c32f065a00b402f84bd010e14a401080370662062402b8061034a0314351810100a101862948021006e0cc40c4806680bf021c2948021006e0004706806f01da0bfc02cc165032900b62948021006e002419881890146017c010833100020cbc2938061011604440af8195028a0b4c016816b02c20162045c32d0a520cbc293826f0cee18042d685a500c60d8a03fc02102be3d640ca402d80c2017c010800906620624197802d0222057c0ca8145049601fa016c5290a4e09bc33b8601005a16b2030c05f00420024198818918c214a401b832f0a4e07cc0ca831306020bfc1378601013600b42bb85a30fba1eac030878f0116060404c85c081370cc419780e280bf017c067809a80bf03443368021065a14a41978527013a017c2d68257075a0f04167806306d20652068c02100120cc40c48529006e028a067c529004200dc198818903e6066a04ec32d0a520cbc293866d00be16b427783c080ff15dc04e406b85fa01ac06280d31d3901ae18182fd017901561968001065e0f04090851907be0f6402a402d865a0004197844b021a0f0428c83df07b200b402ac05505ae034407f406986620cb422a802f0f1a1f1c102807f05ca141434e4057865a000419782ff00d201ac27e80cf00ae0f02085c32d065e07f404384bd000201b427e812481db0cc40c48001010e383403782ff021502fe043833103120cb40008529065e383403684bd09fa114403c83f90a66129c01786370aee1faa05bc0b71ade0e946ba40b7874e0e8c6bd40a383ee0cb419781fd18c2358c02681830f710276198869505721f9a04ac331065a000403780c509ea113a047c7c30f4a02bc3c9407986620cb40008527010e1e2403681a507f201e2010c021065a04a2027c0270669008601083310312318419680111ac1008605f832d025a0c4c0108225009e136c31d80b708fa08441118eb4809f0c841898087000203b40a88213026e3e2c068806d1d6a13f4780808f0145008605f812d06360c4c04380010456008408780ed02a23e2c0278e85012a3c02010c32106360cb400084db0c76013c23e80211c1a0f6c1a9404f810e013c04e8488816f021c00080b70f1104b6096822b026a0a2414384da826b0bc473680ab0596013a096c08700020b2409a8391025a02aa09ac28f051a136a05fc331026a02fc07341a385a6013a05fc331031202fa09ac33103120cb40d181350089069600081a4826b0cc40c48135034f005466641a38662062468e4135857e068c19881891a3a0cc40c4832d008a08bc131809b045a0a1419881891ada3d241cc83a318c2383409a84290a1a38820d2c2f905f601b20d1c33103120cbc6b141898a4e0622009c00d002631820c7c74b04c23dd4055413f8e96099c18582bd045d030675f80c104c204fa0b7ce3d02b6063c0a040f98156190410b40f781f2047c63040b5807e3afc12180b504c208b42e985d50566194c07b408d8cfa1d2c0468e1302e61a1c010826a811b1d2c0b98e871c260904046411f823e00fa0a4c00903160322097c74b02de052206cc74b025e19ac06c4143828605140de8170825f19ac0d182351e4e04ba0d1c1e30469068629e86de833b0a3c14981428327007c12c803e81e3186401f408d895e3224078808c82df05bc0ad81710ca23ca20c8ce5303b9063e0b8815b1cc506262b2801e830f1d2c0ad8e1282ff0024696818b1b5d059e0b380090a76005c3aa416782ce14f40bcc01b01f5059e29e80df00120de2092c3bf02030f6478e40fd8a4e0c4417c82ff060204940378f530c02182c0c840ed8636086424440458a6235ca015c1a5004f04a4015802704fa059a013c02b02ce04a401580fd0a6230541968e8d033e14c400480d51b96061c36e87170d76062c6e880df01da073c12282bf0532011401340ed8a6236cc004818b1ba2327407682be81ab0cb429d80d481fb04a4080802b81fa002401540fd8252002415b40a5814a03f4159404b839e0914025841309a903e600480f882db055411780c5022e0aca094c129002e0c72076c49301d9053e00480de825300240a3817e824b0be421841118492057c126819480cf057c0bc81f4809f00d426c400f8aaa38c2004c01b009e002401c81250382067476681a680130024088800f0486053c0d481c1028a06b409480ab00ce0aac1148610801f04441218009029e051c0074111801207940888559036206a40e08145047a13440d3816d0556079c11a411183ca00240a3839681e3147406b400f836a3b22004c01b00121864007835680cf145c23b86571f5900260d7801b07d203c40d081a303260024007827d18e900260338189001214bc38a800f022103c61f481a103461a7c078818f193d03c60e58c191bb62dbc68c81ed01e21af41bf8dd48397019c0c4852f0e2a1adc60a81ed1a2d044635a811106f60794638859917a1071600b8da2838308dc7b341a3834600a20dbc52f0a5a2fc20dac14502520a541a741b380360dba0d7c01b0629069e055815b02f1063e34f818e834b005c6c541a38036000c0d0c01706dd067613182ac83370bcc0ca41098212000c0e382a482130ff41e88108832b02ac0af817883271a7c183418f8a5e32720c4c48d0a8d)) (q (ReplayFast.packedGroup 6 0x1ce41188dd11b9e053468b40418aae00b4013800d001e0cc4297852b06f214f46ea86190576376c68c814d01ed00fe016802706f10006000802f001e00ec001822b02aa05d435381c31e523df4078805c807b0004007803b027e099c36f830b02aa05d40b681c308823ca401a85cf01d60f0a016c02d007600f41db8d5c807b00f401d82c0807b00f401d802d1ab900f6006803d00d201f201ec2dd007603046cb402f830e02340b981eb0da100b60168009028e00ec2988066805b00ec6c8400d801a0024031401d801e00ec0e782450d42104c17880a4801b011c006801d004a00fa00cc03f001e00ec133801903750076016800d008e0b740608579003900b6023800d076e0b74007835f005e1a7c06083e3037e3864187802d00d6012436f401985ba003c01d80030616099c027816d02ba095411f822f00321a44159402f808e00fc00680258662380a006c047004a00bc00680510006016c1a5400d801a0d7c115822d001e00ec13082b3059e0c2c16e811500d500be116800f007608ac13082b305960512012c003004a08fc11e803c804b011c16e8003005e03040128040805f0b74007803b005a01d47258077007e1bdc0e1802f03b60c4c10e868700c21bf40398065020501de01d8e4b0e96056c72882f30da101d6007802d001a0d7c19880350e7201240a0817104c21a9a035c00f021101262928f2900ee15f201ac0490a7a00d2024c03f001e00b436f86a71f1a00bc130806d0a3e02ac0308583043e01cc76981aa806b003c01685251e5213442c085bb1da60e4a017c03f02b23e34036401d80060462006c00d00060b740748d3f01820462006c003003a186406480bb0e961a7c035808d001a099c0278ea508720062006c11f001a000c66f401d8c32030a007c5550662003c295801d0e7200d200ec5550662003c2958009003a0de43268243005e3afa00ec00f0012007201ace53025d00761bc801d0c9a090c2fe85d2801f00d40c5800f01f500d603a800f8aaa0cc47bb8e53007e003c29e824f0636012401a874702ee020c12280de80930634024821b0112393476986f8806b394c01f824f03b61a1c030800f0a7a06340018503006a01cc08184bd09de0efc1ee81ab020a037a03cc21500f901be0b8816280db076c0f580aa80d71504089405b800607fa012c01b0049013e18b844100b5009601281a101f600940d0803b009e019a034c03b0669009600d802480cf34740138d2480c30c5c0914025804a0edc0be402580c2018c00183ed0049018e01d8003004e0392030c017034d00ee01d825901ed00ee008803a80bf005c02b403b8076015c004829c80b3053c02bc0570036016202ec3fb038e0ff202cc05700a603640f240578326014a02ac55901de0c4419083191f5208ec10b80f905320a2c31c85d50802385a012c0450049014e0bc837880a3073c3508097003e0cc40258e03007d013600f8d1e808f000c6b04043872a032201bc011000a2f32017c5ed0ba500b67be80dd07f9009607380031a3d00860ad81710281006632484568027011c7038e988003380c00c85270a520cc40c480210276002401b8001062209d40bd819d048e3da41248f6709b60ae434a829103be1eec3cc87ad0fd2080c23581690daa1ac400980cc80030084004833103120cb4294832f0a4e0094016804d08aa00bc0008c610086049c17f805103fa13f402b4051865a14a419785270fb616b405b4043866206240108009004a33340008c61065a013422a802f0f52041c6854001810e00b40d28655010e00b40d2805d065a0094198818900420024026802f08aa000419780430032383403687bd023a01a42c280bf0a3a0efa026c025009a01e40268087005a009400080fc809b00b402680cf08c90136010869f00420024198818918c200b40128ccd065a0cbc026805100aa19dc0fe805280ab31841968529065e149c02a81fd00af09e41e04055865a14a419785270b5a014e05b87b880a30cc41968529065e144433c80d70f22014402982fb0f4602bc3de8acb070a1efa029c331065a149c0ec830480a30bd417887a3015a1ed2026c32d0662062401080090a5200dc0128c611aba00b429381d3009a0bc417b85fb0c0211c422880631ad101360108009066206246308529006e00946668d5d039a00b40218051009a006c34a405185b60cc4294832f0a4e3b2c15c805100a6182c2ca841b0986193c26580b103f215dc04787a10f36024c3eb40538a4e06642ff405186620cb42f7404d8662062401080090a5200dc0128ccd005a3594197832d066214a42938d61009a10ac33b85ad0b4a1f9431e84f507ba122c063402d8042057c7278194804b14a4010803700120cc40c48001003202a401680510222058c0af819500fe015c0a282b5049607cc169860d05721a5402987bb0f921ecc3f4802505be080403d879880a300b42948021006e00241988189065a0cbc293801905b60144630805902360bfc17d830300be01542d680b70f721f8c3e287db1aba177c0e98d8880bf31840548331065a14a419785271f0e02e419e85ad08b611c405b87df0fc61f143cb85dd010101660168331065a01ac02c802100120cc40c4802d00a214a401b852704c608bc06785ad0145016601680511f0e098c0624051810e045c0d280c5012a11cc05e402d8002) (q (ReplayFast.packedGroup 5 0x5a003c019001e001c00c800f000600145e78619006e047a002c5430dd600140898bce800b150c00d83e90416001408f40038032000c000801b0051000e00c800f05ba000c71e816f061e003412082271c32027a001c01b0022376468c80131bb600740018bd5000f05cc04c80148007000c1508007004633ac3b4808504e608c200ec74b028608f401040138e96394c76680208023004c00e80010006004c0e482b906be1b9c071852f1ba232741f182a1080e004420f8a7e8027004c00183070a5e101c68b8dd103723052009c55501ea004600b8011023e002c00940238166028400b400f801e00660008009003e3472004c0270007006402b8009004a000c1ca80d50191000e000801900ae002401180190c66006402b80090536006402b8009004a010c016800300560f4c2468055053d00b6012832d003200b429f801900ae002406483390032015c0018009019214c410a82711a2e374432e81d50922032c3198296805b015c0048eed02f900ae02c8018804b005c02f8019835e00ca00bc017000206cc00c801f0089005600a808c803b1d2c7298ecd00dd0066000804c802f00243aa40138032005c0098001003e029a00bc01304f6006400b8015003604aa00bc0190c32005c00a801b0121005e00c8015002e006c09840178026015c00b8019002a10a400e85f51e920e64297801b036e2f2c5fa81910aa6059c0c28bfa803b005400d820880332f4400a80131acd005e0008013002e2f0c5f28001003e006c0008132802f00046b280158002007c0e08173001a04fc7ae84af00da063c0ab40138026000400b8da4802718640e2801700560024696817f091a01c429b80551b59003e004827a801b000400f82411d0d000e09e81488003000c0008038800705f4000c03505ba00bc0608041057e00fc012802d001a003c0008c11183a065c60d4001806a0b7401780c100820afc01f83b7001a01f4016800f033e00040a5801519de004c6704001805e007401a800d05ba0304000801909c500060178e31003a00d4020800f007602d41db82dd0006012401e80010e6a01740a9840d0061010601a802f001e00ec30c80b4807f00bc01a83b7001a0b740608078803b00bc00e804a806b00bc00d802d004e03ea017c02f05ba00fa017c025006a00fc01780de806b0094020802d004e0de4023806b006a3b5406f4035806a0c3c0b780de806b003c01d82b304c208ac12080e100690126188831905663ea2023c00f0076099c185804702aa08bc390828f056603cc06d4047801e00ec1338155058a08ba012c025001a004407b404180821864198802d004e003400780f71ace) (ReplayFast.packedGroup 0 0x480530006000400f40038276006401c8019001e000c00380050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20571 : (runProg 6 (evenMask 217) (s20571,get4 s20571 0) p20571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h34 h50 h66 h73 h77 h89 h98 h116 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s20571 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z4744,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1203 32),Z5356,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,(R Z3051 u121 121)⟩,⟨⟨Z377,Z4923,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5738,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z7180,Z2295,Z2295⟩,Z3262⟩,⟨⟨(R Z721 u77 77),Z5069,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1607 96),Z6183,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),Z7397,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3619⟩,⟨⟨(R Z1040 u116 116),Z5185,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1948,Z6622,Z1948,Z1948⟩,⟨(R Z2785 u114 114),Z7614,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3883⟩⟩,⟨⟨⟨Z160,Z4777,Z160,Z160⟩,⟨(R u96 Z1245 96),Z5401,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2187 u98 98),Z7014,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4957,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1486,Z5843,Z1486,Z1486⟩,⟨Z2335,Z7258,Z2335,Z2335⟩,Z3395⟩,⟨⟨(R Z772 u77 77),Z5097,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1652 96),Z6282,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),Z7494,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3713⟩,⟨⟨Z1102,Z5228,Z1102,Z1102⟩,⟨Z1989,Z6751,Z1989,Z1989⟩,⟨Z2831,(R Z7676 u116 116),Z2831,Z2831⟩,Z4172⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4847,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u89 Z1341 89),Z5537,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2228,(R Z7062 u116 116),Z2228,Z2228⟩,Z3175⟩,⟨⟨(R Z561 u73 73),Z5012,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1532 32),Z5977,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),Z7312,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5132,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1812,Z6414,Z1812,Z1812⟩,⟨(R u113 Z2616 113),Z7532,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩,⟨⟨Z1141,Z5262,Z1141,Z1141⟩,⟨Z2025,Z6810,Z2025,Z2025⟩,⟨(R Z2892 u116 116),(R (R Z7749 u34 34) u98 98),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4416⟩⟩,⟨⟨⟨Z309,Z4903,Z309,Z309⟩,⟨(R u89 Z1397 89),Z5586,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2249 48),(R (R Z7097 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3225⟩,⟨⟨Z628,Z5045,Z628,Z628⟩,⟨(R u32 Z1575 32),(R Z6110 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2406 48),(R (R Z7354 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3531⟩,⟨⟨Z992,Z5151,Z992,Z992⟩,⟨Z1873,Z6490,Z1873,Z1873⟩,⟨(R u113 Z2724 113),(R (R Z7588 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3866⟩,⟨⟨Z1186,Z5296,Z1186,Z1186⟩,⟨(R u112 Z2067 112),Z6861,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7772,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4752,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1215 32),Z5368,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2159,Z6915,Z2159,Z2159⟩,Z3078⟩,⟨⟨Z382,Z4930,Z382,Z382⟩,⟨(R u96 Z1445 96),Z5746,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,(R Z7188 u77 77),Z2310,Z2310⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z736,Z5073,Z736,Z736⟩,⟨(R u32 Z1629 32),Z6218,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),(R Z7410 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3665⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5196,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1959,Z6682,Z1959,Z1959⟩,⟨Z2796,Z7628,Z2796,Z2796⟩,Z3976⟩⟩,⟨⟨⟨Z186,Z4791,Z186,Z186⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5407,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2203,Z7031,Z2203,Z2203⟩,Z3146⟩,⟨⟨Z512,Z4971,Z512,Z512⟩,⟨(R u89 Z1499 89),Z5865,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2344 u77 77),Z7271,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3432⟩,⟨⟨Z777,Z5105,Z777,Z777⟩,⟨(R u96 Z1656 96),(R Z6302 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2516 113),Z7504,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3724⟩,⟨⟨Z1122,Z5236,Z1122,Z1122⟩,⟨Z2004,(R (R Z6769 u34 34) u98 98),Z2004,Z2004⟩,⟨Z2837,(R (R Z7736 u34 34) u98 98),Z2837,Z2837⟩,Z4232⟩⟩,⟨⟨⟨Z263,Z4861,Z263,Z263⟩,⟨Z1348,Z5559,Z1348,Z1348⟩,⟨Z2233,(R Z7068 u77 77),Z2233,Z2233⟩,Z3182⟩,⟨⟨Z573,Z5016,Z573,Z573⟩,⟨(R u96 Z1546 96),Z5994,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),Z7318,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3463⟩,⟨⟨Z941,Z5138,Z941,Z941⟩,⟨(R Z1817 u67 67),(R Z6426 u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u50 Z2641 50),Z7536,(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3831⟩,⟨⟨Z1147,Z5266,Z1147,Z1147⟩,⟨Z2029,(R (R Z6819 u34 34) u98 98),Z2029,Z2029⟩,⟨Z2984,(R (R (R Z7754 u34 34) u98 98) u116 116),Z2984,Z2984⟩,Z4528⟩⟩,⟨⟨⟨Z335,Z4909,Z335,Z335⟩,⟨(R u89 Z1401 89),Z5680,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2260 48),Z7103,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3235⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5056,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z6132 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2410 48),(R (R Z7358 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3564⟩,⟨⟨Z1010,Z5160,Z1010,Z1010⟩,⟨Z1899,(R (R (R Z6546 u34 34) u98 98) u116 116),Z1899,Z1899⟩,⟨Z2734,(R (R Z7593 u34 34) u98 98),Z2734,Z2734⟩,Z3871⟩,⟨⟨Z1190,Z5303,Z1190,Z1190⟩,⟨(R u112 Z2074 112),Z6867,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,(R Z7797 u116 116),Z3032,Z3032⟩,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4758,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1229 96),Z5377,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2168,(R (R Z6993 u34 34) u98 98),Z2168,Z2168⟩,(R Z3103 u116 116)⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨(R u96 Z1452 96),Z5777,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R (R Z7217 u34 34) u98 98),Z2314,Z2314⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z740,Z5081,Z740,Z740⟩,⟨(R u96 Z1644 96),Z6246,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z7422 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3672⟩,⟨⟨(R Z1090 u81 81),Z5203,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1971 u98 98),Z6702,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2818,(R (R (R Z7646 u34 34) u98 98) u116 116),Z2818,Z2818⟩,Z4068⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4799,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1307,Z5422,Z1307,Z1307⟩,⟨Z2212,Z7045,Z2212,Z2212⟩,(R Z3153 u121 121)⟩,⟨⟨Z522,Z4992,Z522,Z522⟩,⟨(R u89 Z1510 89),Z5899,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2349 48),(R Z7282 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5109,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6362 u34 34) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R Z7524 u34 34) u98 98),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3759⟩,⟨⟨Z1128,Z5250,Z1128,Z1128⟩,⟨Z2014,(R Z6780 u77 77),Z2014,Z2014⟩,⟨Z2864,(R (R Z7741 u34 34) u98 98),Z2864,Z2864⟩,Z4308⟩⟩,⟨⟨⟨Z293,Z4866,Z293,Z293⟩,⟨Z1359,Z5565,Z1359,Z1359⟩,⟨Z2237,(R Z7078 u77 77),Z2237,Z2237⟩,Z3193⟩,⟨⟨Z593,Z5032,Z593,Z593⟩,⟨(R u96 Z1556 96),Z6034,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),Z7325,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3510⟩,⟨⟨Z969,Z5142,Z969,Z969⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨Z2647,Z7545,Z2647,Z2647⟩,Z3855⟩,⟨⟨Z1161,Z5277,Z1161,Z1161⟩,⟨(R u48 Z2045 48),(R (R (R Z6842 u34 34) u98 98) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R (R Z7758 u34 34) u98 98) u116 116),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4568⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4913,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1406,Z5691,Z1406,Z1406⟩,⟨(R u112 Z2274 112),(R (R (R Z7131 u34 34) u98 98) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3250⟩,⟨⟨Z678,Z5060,Z678,Z678⟩,⟨(R u96 Z1599 96),(R Z6146 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R Z7371 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3579⟩,⟨⟨Z1017,Z5172,Z1017,Z1017⟩,⟨Z1917,(R (R Z6560 u34 34) u98 98),Z1917,Z1917⟩,⟨Z2754,Z7598,Z2754,Z2754⟩,Z3875⟩,⟨⟨Z1194,Z5308,Z1194,Z1194⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6875,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3042,Z7815,Z3042,Z3042⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨Z141,Z4767,Z141,Z141⟩,⟨(R u96 Z1238 96),Z5393,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2183 u98 98),(R (R Z6998 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3109⟩,⟨⟨Z478,Z4946,Z478,Z478⟩,⟨Z1466,Z5837,Z1466,Z1466⟩,⟨Z2327,(R Z7232 u116 116),Z2327,Z2327⟩,Z3337⟩,⟨⟨Z768,Z5087,Z768,Z768⟩,⟨(R u96 Z1648 96),(R Z6270 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7450 u34 34) u77 77) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3706⟩,⟨⟨Z1095,Z5217,Z1095,Z1095⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨Z2823,(R (R Z7650 u34 34) u98 98),Z2823,Z2823⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1336 89),Z5497,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2219,(R (R Z7058 u34 34) u98 98),Z2219,Z2219⟩,Z3158⟩,⟨⟨Z545,Z5000,Z545,Z545⟩,⟨(R u32 Z1521 32),Z5962,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),(R Z7304 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3446⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5116,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z6400,Z1796,Z1796⟩,⟨(R u113 Z2612 113),(R (R Z7528 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩,⟨⟨Z1137,Z5257,Z1137,Z1137⟩,⟨Z2019,(R (R Z6796 u34 34) u98 98),Z2019,Z2019⟩,⟨Z2870,(R (R Z7745 u34 34) u98 98),Z2870,Z2870⟩,Z4392⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4883,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1385,Z5572,Z1385,Z1385⟩,⟨Z2241,Z7087,Z2241,Z2241⟩,Z3210⟩,⟨⟨Z616,Z5038,Z616,Z616⟩,⟨(R u96 Z1560 96),(R (R Z6062 u34 34) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R (R Z7333 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3521⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5146,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6470 u116 116),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2714 113),(R Z7552 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩,⟨⟨Z1177,Z5291,Z1177,Z1177⟩,⟨(R u112 Z2058 112),(R Z6850 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,(R (R Z7766 u34 34) u98 98),Z2999,Z2999⟩,Z4624⟩⟩,⟨⟨⟨Z360,Z4917,Z360,Z360⟩,⟨(R u32 Z1419 32),Z5713,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),Z7174,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3256⟩,⟨⟨Z694,Z5065,Z694,Z694⟩,⟨(R u96 Z1603 96),Z6162,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),Z7379,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3615⟩,⟨⟨Z1027,Z5181,Z1027,Z1027⟩,⟨Z1923,Z6582,Z1923,Z1923⟩,⟨Z2780,Z7605,Z2780,Z2780⟩,Z3879⟩,⟨⟨Z1198,Z5322,Z1198,Z1198⟩,⟨(R Z2130 u121 121),Z6881,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3046 u121 121),(R Z7839 u116 116),(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4745,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1206 32),Z5357,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2140,Z6893,Z2140,Z2140⟩,Z3052⟩,⟨⟨Z378,Z4926,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5743,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2304,Z7181,Z2304,Z2304⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z723,Z5070,Z723,Z723⟩,⟨(R u96 Z1608 96),Z6186,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7401 u34 34) u77 77) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3620⟩,⟨⟨(R Z1041 u116 116),Z5186,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1953,(R Z6658 u116 116),Z1953,Z1953⟩,⟨(R Z2786 u114 114),Z7616,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3884⟩⟩,⟨⟨⟨Z161,Z4779,Z161,Z161⟩,⟨(R u96 Z1247 96),Z5402,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2188 u98 98),Z7018,(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3133⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4960,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1488 u25 25),Z5849,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2338,Z7265,Z2338,Z2338⟩,Z3397⟩,⟨⟨(R Z773 u77 77),Z5100,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1653 96),Z6286,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),Z7497,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3715⟩,⟨⟨Z1105,Z5230,Z1105,Z1105⟩,⟨Z1990,(R Z6758 u116 116),Z1990,Z1990⟩,⟨Z2834,(R (R Z7733 u34 34) u98 98),Z2834,Z2834⟩,Z4200⟩⟩,⟨⟨⟨Z247,Z4854,Z247,Z247⟩,⟨(R u89 Z1342 89),Z5540,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2229,Z7064,Z2229,Z2229⟩,Z3179⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5013,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z5978,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),Z7313,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5133,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1813 u67 67),Z6418,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2617 113),(R Z7533 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3826⟩,⟨⟨Z1142,Z5263,Z1142,Z1142⟩,⟨Z2026,Z6811,Z2026,Z2026⟩,⟨Z2946,(R (R Z7750 u34 34) u98 98),Z2946,Z2946⟩,Z4448⟩⟩,⟨⟨⟨Z310,Z4904,Z310,Z310⟩,⟨(R u89 Z1398 89),Z5603,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2253 48),Z7098,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3226⟩,⟨⟨Z634,Z5046,Z634,Z634⟩,⟨(R u32 Z1576 32),Z6118,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R (R Z7355 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3536⟩,⟨⟨Z993,Z5152,Z993,Z993⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6534 u34 34) u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R (R Z7589 u34 34) u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3868⟩,⟨⟨Z1187,Z5298,Z1187,Z1187⟩,⟨(R u112 Z2070 112),Z6862,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7773,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4753,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1218 32),Z5373,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2162 u34 34),(R (R Z6922 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3081⟩,⟨⟨Z392,Z4931,Z392,Z392⟩,⟨(R u96 Z1446 96),Z5768,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,Z7202,Z2311,Z2311⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z737,Z5077,Z737,Z737⟩,⟨(R u32 Z1631 32),Z6230,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z7413 u34 34) u77 77) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3666⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5198,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1960,Z6686,Z1960,Z1960⟩,⟨Z2797,(R (R Z7643 u34 34) u98 98),Z2797,Z2797⟩,Z4012⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4792,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5413,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2204,Z7032,Z2204,Z2204⟩,Z3147⟩,⟨⟨(R u3 Z517 3),Z4972,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u89 Z1503 89),Z5871,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2345 u77 77),(R Z7272 u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5106,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z7508,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,Z3741⟩,⟨⟨Z1125,Z5242,Z1125,Z1125⟩,⟨Z2007,Z6772,Z2007,Z2007⟩,⟨Z2838,(R (R Z7737 u34 34) u98 98),Z2838,Z2838⟩,Z4236⟩⟩,⟨⟨⟨Z267,Z4862,Z267,Z267⟩,⟨Z1350,Z5561,Z1350,Z1350⟩,⟨Z2234,(R Z7073 u77 77),Z2234,Z2234⟩,Z3184⟩,⟨⟨Z588,Z5017,Z588,Z588⟩,⟨(R u96 Z1547 96),(R Z6005 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),Z7319,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩,⟨⟨(R u3 Z942 3),Z5139,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1828,Z6430,Z1828,Z1828⟩,⟨(R u50 Z2642 50),Z7539,(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3832⟩,⟨⟨Z1148,Z5267,Z1148,Z1148⟩,⟨(R u48 Z2035 48),Z6826,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R (R (R Z7755 u34 34) u98 98) u116 116),Z2985,Z2985⟩,Z4536⟩⟩,⟨⟨⟨Z346,Z4910,Z346,Z346⟩,⟨(R u89 Z1402 89),Z5685,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2261 48),(R (R Z7108 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3236⟩,⟨⟨Z671,Z5057,Z671,Z671⟩,⟨(R u32 Z1580 32),Z6134,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),(R (R Z7359 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3566⟩,⟨⟨Z1014,Z5166,Z1014,Z1014⟩,⟨Z1900,(R (R (R Z6548 u34 34) u98 98) u116 116),Z1900,Z1900⟩,⟨(R u50 Z2745 50),(R (R Z7594 u34 34) u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3872⟩,⟨⟨Z1191,Z5304,Z1191,Z1191⟩,⟨(R u112 Z2076 112),Z6868,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3033,(R Z7803 u116 116),Z3033,Z3033⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4760,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1232 96),Z5378,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2172,(R (R Z6994 u34 34) u98 98),Z2172,Z2172⟩,(R Z3104 u116 116)⟩,⟨⟨Z471,Z4936,Z471,Z471⟩,⟨(R u96 Z1456 96),Z5817,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,Z7220,Z2315,Z2315⟩,Z3328⟩,⟨⟨Z747,Z5082,Z747,Z747⟩,⟨(R u96 Z1645 96),(R (R Z6254 u34 34) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7445 u34 34) u77 77) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3699⟩,⟨⟨(R Z1091 u81 81),Z5206,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1972 u98 98),(R (R Z6721 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2819,(R (R Z7647 u34 34) u98 98),Z2819,Z2819⟩,Z4072⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4805,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1330 u25 25),Z5452,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2214,Z7054,Z2214,Z2214⟩,(R Z3154 u121 121)⟩,⟨⟨(R u3 Z530 3),Z4994,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R Z1516 u77 77),Z5951,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2351 48),Z7288,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5110,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R (R Z6364 u34 34) u98 98),Z1765,Z1765⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z7525 u34 34) u98 98) u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3760⟩,⟨⟨Z1131,Z5251,Z1131,Z1131⟩,⟨Z2015,(R (R (R Z6783 u34 34) u77 77) u98 98),Z2015,Z2015⟩,⟨Z2865,(R (R (R Z7742 u34 34) u98 98) u116 116),Z2865,Z2865⟩,Z4344⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4868,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1360,Z5566,Z1360,Z1360⟩,⟨Z2238,(R Z7079 u77 77),Z2238,Z2238⟩,Z3202⟩,⟨⟨Z600,Z5034,Z600,Z600⟩,⟨(R u96 Z1557 96),Z6038,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R Z7326 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3512⟩,⟨⟨Z971,Z5143,Z971,Z971⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6454 u34 34) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u113 Z2708 113),(R Z7546 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3858⟩,⟨⟨Z1164,Z5280,Z1164,Z1164⟩,⟨(R u48 Z2047 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7760 u34 34) u98 98),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4572⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4914,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1411,Z5692,Z1411,Z1411⟩,⟨(R u112 Z2275 112),(R (R Z7133 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3251⟩,⟨⟨Z679,Z5061,Z679,Z679⟩,⟨(R u96 Z1600 96),Z6150,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),Z7372,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3589⟩,⟨⟨Z1018,Z5173,Z1018,Z1018⟩,⟨Z1918,(R (R Z6566 u34 34) u98 98),Z1918,Z1918⟩,⟨Z2774,(R Z7599 u116 116),Z2774,Z2774⟩,Z3876⟩,⟨⟨Z1195,Z5309,Z1195,Z1195⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6876,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3043,Z7817,Z3043,Z3043⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4769,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1241 96),Z5395,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2184 u98 98),(R (R Z6999 u34 34) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3115⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4948,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1474,Z5839,Z1474,Z1474⟩,⟨Z2329,(R (R Z7250 u34 34) u98 98),Z2329,Z2329⟩,Z3339⟩,⟨⟨Z769,Z5088,Z769,Z769⟩,⟨(R u96 Z1649 96),(R Z6272 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3707⟩,⟨⟨Z1096,Z5220,Z1096,Z1096⟩,⟨Z1980,(R (R Z6738 u34 34) u98 98),Z1980,Z1980⟩,⟨Z2827,(R (R Z7651 u34 34) u98 98),Z2827,Z2827⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4822,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1337 89),Z5524,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2223,Z7059,Z2223,Z2223⟩,Z3163⟩,⟨⟨Z557,Z5001,Z557,Z557⟩,⟨(R u32 Z1522 32),Z5966,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2361 48),Z7308,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3447⟩,⟨⟨Z883,Z5122,Z883,Z883⟩,⟨Z1797,Z6402,Z1797,Z1797⟩,⟨(R u113 Z2613 113),(R (R Z7529 u34 34) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩,⟨⟨Z1138,Z5259,Z1138,Z1138⟩,⟨Z2021,Z6799,Z2021,Z2021⟩,⟨Z2882,(R (R Z7746 u34 34) u98 98),Z2882,Z2882⟩,Z4396⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4887,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1388 89),Z5575,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2242,Z7093,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z617,Z5041,Z617,Z617⟩,⟨Z1572,Z6098,Z1572,Z1572⟩,⟨(R u48 Z2403 48),Z7336,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3522⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5147,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1869 u116 116),Z6474,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2718 113),Z7563,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3862⟩,⟨⟨Z1180,Z5292,Z1180,Z1180⟩,⟨(R u112 Z2061 112),Z6853,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,(R (R Z7767 u34 34) u98 98),Z3005,Z3005⟩,Z4628⟩⟩,⟨⟨⟨Z366,Z4919,Z366,Z366⟩,⟨(R u32 Z1425 32),Z5720,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),Z7175,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3258⟩,⟨⟨Z697,Z5066,Z697,Z697⟩,⟨(R u96 Z1604 96),Z6178,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R Z7386 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3616⟩,⟨⟨Z1029,Z5182,Z1029,Z1029⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,⟨(R Z2781 u114 114),Z7608,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3880⟩,⟨⟨Z1199,Z5333,Z1199,Z1199⟩,⟨(R (R Z2133 u73 73) u121 121),Z6882,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3047 u121 121),(R Z7840 u116 116),(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4749,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1209 32),Z5361,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2143,Z6897,Z2143,Z2143⟩,Z3075⟩,⟨⟨Z379,Z4927,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5744,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,Z7184,Z2305,Z2305⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z724,Z5071,Z724,Z724⟩,⟨Z1624,Z6198,Z1624,Z1624⟩,⟨(R u48 Z2461 48),(R Z7403 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3658⟩,⟨⟨Z1042,Z5192,Z1042,Z1042⟩,⟨Z1954,(R Z6666 u116 116),Z1954,Z1954⟩,⟨Z2787,Z7617,Z2787,Z2787⟩,Z3885⟩⟩,⟨⟨⟨Z184,Z4784,Z184,Z184⟩,⟨(R u89 Z1281 89),Z5404,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2189,Z7020,Z2189,Z2189⟩,Z3140⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4967,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1489 u25 25),Z5852,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2342,Z7268,Z2342,Z2342⟩,Z3399⟩,⟨⟨(R Z774 u77 77),Z5103,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1654 96),Z6290,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2511 113),(R (R Z7502 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3716⟩,⟨⟨Z1119,Z5231,Z1119,Z1119⟩,⟨Z1993,Z6765,Z1993,Z1993⟩,⟨Z2835,(R (R Z7734 u34 34) u98 98),Z2835,Z2835⟩,Z4204⟩⟩,⟨⟨⟨Z261,Z4859,Z261,Z261⟩,⟨(R u89 Z1343 89),Z5541,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2230,Z7065,Z2230,Z2230⟩,Z3180⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5014,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5982,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),(R Z7314 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3458⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5136,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1814 u67 67),Z6422,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u50 Z2639 50),Z7534,(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3829⟩,⟨⟨Z1143,Z5264,Z1143,Z1143⟩,⟨Z2027,(R Z6812 u116 116),Z2027,Z2027⟩,⟨Z2958,(R (R Z7751 u34 34) u98 98),Z2958,Z2958⟩,Z4484⟩⟩,⟨⟨⟨Z320,Z4906,Z320,Z320⟩,⟨(R u89 Z1399 89),Z5658,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2254 48),Z7099,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3233⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5052,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z6122,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z7356 u34 34) u98 98) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3538⟩,⟨⟨Z999,Z5153,Z999,Z999⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6538 u34 34) u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R (R Z7590 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3869⟩,⟨⟨Z1188,Z5301,Z1188,Z1188⟩,⟨(R u112 Z2071 112),(R Z6863 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3030,Z7774,Z3030,Z3030⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4754,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1219 32),Z5374,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2165,Z6930,Z2165,Z2165⟩,(R Z3100 u116 116)⟩,⟨⟨Z403,Z4932,Z403,Z403⟩,⟨(R u96 Z1450 96),Z5770,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z7209 u116 116),Z2312,Z2312⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z738,Z5078,Z738,Z738⟩,⟨(R u32 Z1642 32),Z6238,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R Z7415 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3668⟩,⟨⟨Z1076,Z5201,Z1076,Z1076⟩,⟨Z1966,Z6694,Z1966,Z1966⟩,⟨Z2807,(R (R Z7644 u34 34) u98 98),Z2807,Z2807⟩,Z4028⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4793,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5414,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2205,Z7039,Z2205,Z2205⟩,Z3151⟩,⟨⟨Z518,Z4973,Z518,Z518⟩,⟨(R u89 Z1505 89),Z5883,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2346 u77 77),Z7274,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5107,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6318 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7522 u34 34) u98 98),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3756⟩,⟨⟨Z1126,Z5247,Z1126,Z1126⟩,⟨Z2009,(R Z6773 u116 116),Z2009,Z2009⟩,⟨Z2839,(R (R Z7738 u34 34) u98 98),Z2839,Z2839⟩,Z4288⟩⟩,⟨⟨⟨Z283,Z4863,Z283,Z283⟩,⟨Z1351,Z5563,Z1351,Z1351⟩,⟨Z2235,(R Z7074 u77 77),Z2235,Z2235⟩,Z3189⟩,⟨⟨Z590,Z5019,Z590,Z590⟩,⟨(R u96 Z1548 96),(R Z6006 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),(R (R Z7322 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3467⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5140,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1844 u34 34),Z6434,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2645,Z7542,Z2645,Z2645⟩,Z3852⟩,⟨⟨Z1151,Z5271,Z1151,Z1151⟩,⟨(R u48 Z2038 48),(R (R Z6839 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,(R (R (R Z7756 u34 34) u98 98) u116 116),Z2988,Z2988⟩,Z4560⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4911,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1403,Z5686,Z1403,Z1403⟩,⟨(R u112 Z2269 112),(R (R Z7129 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3248⟩,⟨⟨Z676,Z5058,Z676,Z676⟩,⟨(R u32 Z1581 32),Z6138,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2428 112),(R (R Z7360 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3572⟩,⟨⟨Z1015,Z5167,Z1015,Z1015⟩,⟨Z1906,(R (R Z6558 u34 34) u98 98),Z1906,Z1906⟩,⟨Z2748,(R (R Z7595 u34 34) u98 98),Z2748,Z2748⟩,Z3873⟩,⟨⟨Z1192,Z5305,Z1192,Z1192⟩,⟨Z2083,(R Z6870 u116 116),Z2083,Z2083⟩,⟨Z3034,(R Z7804 u116 116),Z3034,Z3034⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4761,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1235 96),Z5380,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2178,(R (R (R Z6995 u34 34) u98 98) u116 116),Z2178,Z2178⟩,Z3105⟩,⟨⟨Z472,Z4940,Z472,Z472⟩,⟨(R u96 Z1457 96),Z5826,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,(R Z7221 u116 116),Z2318,Z2318⟩,Z3333⟩,⟨⟨Z749,Z5083,Z749,Z749⟩,⟨(R u96 Z1646 96),Z6258,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7446 u34 34) u77 77) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3701⟩,⟨⟨(R Z1093 u81 81),Z5211,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1974,(R Z6725 u116 116),Z1974,Z1974⟩,⟨Z2821,(R (R Z7648 u34 34) u98 98),Z2821,Z2821⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z5459,Z1333,Z1333⟩,⟨Z2217,Z7055,Z2217,Z2217⟩,(R Z3156 u121 121)⟩,⟨⟨Z531,Z4995,Z531,Z531⟩,⟨Z1519,Z5954,Z1519,Z1519⟩,⟨(R u48 Z2352 48),(R (R (R Z7297 u34 34) u77 77) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3441⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5113,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,(R Z6378 u116 116),Z1770,Z1770⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7526 u34 34) u98 98),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3761⟩,⟨⟨Z1133,Z5253,Z1133,Z1133⟩,⟨Z2016,(R (R Z6787 u77 77) u116 116),Z2016,Z2016⟩,⟨Z2866,(R (R Z7743 u34 34) u98 98),Z2866,Z2866⟩,Z4376⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4876,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1380,Z5570,Z1380,Z1380⟩,⟨Z2239,Z7083,Z2239,Z2239⟩,Z3207⟩,⟨⟨Z612,Z5035,Z612,Z612⟩,⟨(R u96 Z1558 96),Z6050,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),Z7329,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3514⟩,⟨⟨Z980,Z5144,Z980,Z980⟩,⟨(R Z1866 u98 98),Z6462,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2712 113),Z7549,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3859⟩,⟨⟨Z1167,Z5285,Z1167,Z1167⟩,⟨(R u48 Z2048 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7763 u34 34) u98 98),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4576⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4915,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨(R u112 Z2279 112),(R (R Z7134 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3252⟩,⟨⟨Z680,Z5062,Z680,Z680⟩,⟨(R u96 Z1601 96),Z6154,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),Z7375,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3613⟩,⟨⟨Z1021,Z5177,Z1021,Z1021⟩,⟨Z1920,Z6570,Z1920,Z1920⟩,⟨Z2775,Z7601,Z2775,Z2775⟩,Z3877⟩,⟨⟨Z1196,Z5312,Z1196,Z1196⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6878,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R Z7819 u116 116),Z3044,Z3044⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨Z158,Z4773,Z158,Z158⟩,⟨(R u96 Z1242 96),Z5396,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2185,(R (R Z7000 u34 34) u98 98),Z2185,Z2185⟩,Z3121⟩,⟨⟨Z497,Z4950,Z497,Z497⟩,⟨Z1476,Z5841,Z1476,Z1476⟩,⟨Z2332,(R (R (R Z7251 u34 34) u98 98) u116 116),Z2332,Z2332⟩,Z3392⟩,⟨⟨Z770,Z5091,Z770,Z770⟩,⟨(R u96 Z1650 96),Z6274,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R (R Z7491 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3708⟩,⟨⟨Z1100,Z5224,Z1100,Z1100⟩,⟨Z1984,(R Z6742 u116 116),Z1984,Z1984⟩,⟨Z2828,(R Z7654 u116 116),Z2828,Z2828⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4839,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1338 89),Z5525,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2224,Z7060,Z2224,Z2224⟩,Z3165⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5002,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),(R Z5970 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2362 48),(R (R Z7310 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3449⟩,⟨⟨Z920,Z5127,Z920,Z920⟩,⟨Z1799,Z6404,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R (R Z7530 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3820⟩,⟨⟨Z1139,Z5260,Z1139,Z1139⟩,⟨Z2022,Z6804,Z2022,Z2022⟩,⟨Z2890,(R (R Z7747 u34 34) u98 98),Z2890,Z2890⟩,Z4400⟩⟩,⟨⟨⟨Z300,Z4888,Z300,Z300⟩,⟨(R u89 Z1389 89),Z5576,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2243 48),Z7094,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3222⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨(R u32 Z1573 32),Z6102,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),Z7342,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3524⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5149,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6478,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2719 113),(R (R Z7568 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3863⟩,⟨⟨Z1181,Z5293,Z1181,Z1181⟩,⟨(R u112 Z2064 112),Z6859,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,(R (R Z7768 u34 34) u98 98),Z3006,Z3006⟩,Z4632⟩⟩,⟨⟨⟨Z372,Z4920,Z372,Z372⟩,⟨(R u32 Z1426 32),Z5727,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),Z7176,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3260⟩,⟨⟨Z714,Z5067,Z714,Z714⟩,⟨(R u96 Z1605 96),Z6180,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),Z7389,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3617⟩,⟨⟨Z1036,Z5183,Z1036,Z1036⟩,⟨Z1934,Z6602,Z1934,Z1934⟩,⟨(R Z2782 u114 114),Z7611,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3881⟩,⟨⟨Z1200,Z5338,Z1200,Z1200⟩,⟨(R (R Z2134 u73 73) u121 121),Z6883,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3048 u121 121),(R Z7842 u116 116),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4751,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1210 32),Z5366,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2146,Z6913,Z2146,Z2146⟩,Z3077⟩,⟨⟨Z380,Z4929,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5745,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,Z7186,Z2308,Z2308⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z735,Z5072,Z735,Z735⟩,⟨(R u32 Z1628 32),Z6202,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),(R Z7404 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3663⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5193,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1958,(R Z6670 u116 116),Z1958,Z1958⟩,⟨Z2795,(R Z7619 u116 116),Z2795,Z2795⟩,Z3886⟩⟩,⟨⟨⟨Z185,Z4789,Z185,Z185⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5406,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2193,(R Z7023 u116 116),Z2193,Z2193⟩,Z3141⟩,⟨⟨(R Z511 u66 66),Z4969,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u89 Z1497 89),Z5862,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2343 u77 77),Z7270,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3412⟩,⟨⟨Z775,Z5104,Z775,Z775⟩,⟨(R u96 Z1655 96),(R Z6298 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2513 113),Z7503,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3719⟩,⟨⟨Z1121,Z5234,Z1121,Z1121⟩,⟨Z1996,Z6766,Z1996,Z1996⟩,⟨Z2836,(R (R (R Z7735 u34 34) u98 98) u116 116),Z2836,Z2836⟩,Z4212⟩⟩,⟨⟨⟨Z262,Z4860,Z262,Z262⟩,⟨Z1347,Z5547,Z1347,Z1347⟩,⟨Z2231,Z7066,Z2231,Z2231⟩,Z3181⟩,⟨⟨Z567,Z5015,Z567,Z567⟩,⟨(R u32 Z1535 32),(R (R Z5990 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),Z7315,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z936,Z5137,Z936,Z936⟩,⟨(R Z1815 u67 67),(R Z6425 u116 116),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u50 Z2640 50),Z7535,(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3830⟩,⟨⟨Z1145,Z5265,Z1145,Z1145⟩,⟨Z2028,Z6814,Z2028,Z2028⟩,⟨Z2959,(R (R Z7753 u34 34) u98 98),Z2959,Z2959⟩,Z4492⟩⟩,⟨⟨⟨Z330,Z4907,Z330,Z330⟩,⟨(R u89 Z1400 89),Z5666,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2255 48),Z7100,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3234⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5053,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z6130 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),(R (R Z7357 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3543⟩,⟨⟨Z1005,Z5155,Z1005,Z1005⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6542 u34 34) u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2731,(R (R (R Z7591 u34 34) u98 98) u116 116),Z2731,Z2731⟩,Z3870⟩,⟨⟨Z1189,Z5302,Z1189,Z1189⟩,⟨(R u112 Z2073 112),Z6866,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3031,(R Z7776 u116 116),Z3031,Z3031⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4757,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1221 32),Z5376,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2166,Z6955,Z2166,Z2166⟩,Z3101⟩,⟨⟨Z405,Z4933,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5772,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,Z7211,Z2313,Z2313⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z739,Z5080,Z739,Z739⟩,⟨(R u96 Z1643 96),Z6242,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R Z7416 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3670⟩,⟨⟨(R Z1089 u81 81),Z5202,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1970,Z6698,Z1970,Z1970⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7645 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4032⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4797,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5417,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2209,Z7041,Z2209,Z2209⟩,(R Z3152 u121 121)⟩,⟨⟨Z519,Z4975,Z519,Z519⟩,⟨Z1507,Z5887,Z1507,Z1507⟩,⟨(R Z2347 u77 77),Z7276,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5108,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7523 u34 34) u98 98),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3758⟩,⟨⟨Z1127,Z5248,Z1127,Z1127⟩,⟨Z2010,Z6777,Z2010,Z2010⟩,⟨Z2841,(R (R Z7740 u34 34) u98 98),Z2841,Z2841⟩,Z4292⟩⟩,⟨⟨⟨Z289,Z4864,Z289,Z289⟩,⟨Z1353,Z5564,Z1353,Z1353⟩,⟨Z2236,(R (R Z7076 u77 77) u116 116),Z2236,Z2236⟩,Z3190⟩,⟨⟨Z591,Z5030,Z591,Z591⟩,⟨(R u96 Z1549 96),Z6014,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),Z7323,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3500⟩,⟨⟨Z967,Z5141,Z967,Z967⟩,⟨Z1851,Z6438,Z1851,Z1851⟩,⟨Z2646,Z7544,Z2646,Z2646⟩,Z3854⟩,⟨⟨Z1160,Z5272,Z1160,Z1160⟩,⟨(R u48 Z2039 48),(R (R Z6840 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R (R (R Z7757 u34 34) u98 98) u116 116),Z2991,Z2991⟩,Z4564⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4912,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1405,Z5687,Z1405,Z1405⟩,⟨(R u112 Z2273 112),(R (R Z7130 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3249⟩,⟨⟨Z677,Z5059,Z677,Z677⟩,⟨(R u32 Z1582 32),Z6142,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),(R (R Z7361 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3575⟩,⟨⟨Z1016,Z5170,Z1016,Z1016⟩,⟨Z1912,(R (R Z6559 u34 34) u98 98),Z1912,Z1912⟩,⟨Z2749,Z7597,Z2749,Z2749⟩,Z3874⟩,⟨⟨Z1193,Z5306,Z1193,Z1193⟩,⟨Z2084,(R Z6872 u116 116),Z2084,Z2084⟩,⟨Z3035,Z7812,Z3035,Z3035⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4763,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1236 96),Z5390,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2181,(R (R Z6997 u34 34) u98 98),Z2181,Z2181⟩,Z3108⟩,⟨⟨Z475,Z4942,Z475,Z475⟩,⟨(R u96 Z1458 96),Z5827,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,Z7231,Z2326,Z2326⟩,Z3335⟩,⟨⟨Z767,Z5086,Z767,Z767⟩,⟨(R u96 Z1647 96),Z6262,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3704⟩,⟨⟨(R Z1094 u81 81),Z5213,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1976 u98 98),Z6734,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2822,(R (R Z7649 u34 34) u98 98),Z2822,Z2822⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4819,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1335 89),Z5488,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2218,Z7056,Z2218,Z2218⟩,(R Z3157 u121 121)⟩,⟨⟨Z544,Z4996,Z544,Z544⟩,⟨(R u32 Z1520 32),Z5958,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),(R (R Z7301 u77 77) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3445⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5114,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u3 Z1783 3),Z6398,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7527 u34 34) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3762⟩,⟨⟨Z1134,Z5256,Z1134,Z1134⟩,⟨Z2018,(R Z6790 u77 77),Z2018,Z2018⟩,⟨Z2869,(R (R Z7744 u34 34) u98 98),Z2869,Z2869⟩,Z4384⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4878,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1383 u25 25),Z5571,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2240,(R (R Z7085 u34 34) u98 98),Z2240,Z2240⟩,Z3208⟩,⟨⟨Z614,Z5036,Z614,Z614⟩,⟨(R u96 Z1559 96),Z6054,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2401,Z7330,Z2401,Z2401⟩,Z3519⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5145,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6466,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2713 113),Z7551,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3860⟩,⟨⟨Z1173,Z5287,Z1173,Z1173⟩,⟨(R u48 Z2050 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7765 u34 34) u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4604⟩⟩,⟨⟨⟨Z354,Z4916,Z354,Z354⟩,⟨(R u32 Z1418 32),Z5712,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2280 112),Z7164,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3255⟩,⟨⟨Z681,Z5064,Z681,Z681⟩,⟨(R u96 Z1602 96),Z6158,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),(R Z7377 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3614⟩,⟨⟨Z1023,Z5178,Z1023,Z1023⟩,⟨Z1922,Z6574,Z1922,Z1922⟩,⟨Z2776,Z7603,Z2776,Z2776⟩,Z3878⟩,⟨⟨Z1197,Z5317,Z1197,Z1197⟩,⟨Z2110,Z6880,Z2110,Z2110⟩,⟨Z3045,(R Z7837 u116 116),Z3045,Z3045⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨Z159,Z4775,Z159,Z159⟩,⟨(R u96 Z1244 96),Z5397,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2186 u98 98),Z7012,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4951,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1482,Z5842,Z1482,Z1482⟩,⟨Z2333,(R (R Z7254 u34 34) u98 98),Z2333,Z2333⟩,Z3394⟩,⟨⟨(R Z771 u77 77),Z5096,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1651 96),Z6278,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z7492,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨Z1101,Z5227,Z1101,Z1101⟩,⟨Z1988,Z6750,Z1988,Z1988⟩,⟨Z2830,(R Z7674 u116 116),Z2830,Z2830⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1340 89),Z5531,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2226,Z7061,Z2226,Z2226⟩,Z3167⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5007,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5974,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),Z7311,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5131,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1808,(R (R Z6410 u34 34) u98 98),Z1808,Z1808⟩,⟨(R u113 Z2615 113),Z7531,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3822⟩,⟨⟨Z1140,Z5261,Z1140,Z1140⟩,⟨Z2024,(R (R Z6808 u34 34) u98 98),Z2024,Z2024⟩,⟨(R Z2891 u116 116),(R (R (R Z7748 u34 34) u98 98) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4404⟩⟩,⟨⟨⟨Z308,Z4892,Z308,Z308⟩,⟨(R u89 Z1390 89),Z5583,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2247 48),Z7095,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3224⟩,⟨⟨Z622,Z5043,Z622,Z622⟩,⟨(R u32 Z1574 32),Z6106,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R (R Z7353 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3525⟩,⟨⟨Z989,Z5150,Z989,Z989⟩,⟨Z1871,Z6486,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z7571,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3864⟩,⟨⟨Z1185,Z5294,Z1185,Z1185⟩,⟨(R u112 Z2065 112),Z6860,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R Z7770 u116 116),Z3018,Z3018⟩,Z4640⟩⟩,⟨⟨⟨Z374,Z4921,Z374,Z374⟩,⟨(R u32 Z1430 32),Z5733,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z7179,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3261⟩,⟨⟨(R Z720 u77 77),Z5068,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1606 96),Z6182,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),Z7393,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3618⟩,⟨⟨(R Z1037 u116 116),Z5184,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1945 u34 34),(R Z6606 u116 116),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2783 u114 114),(R Z7612 u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3882⟩,⟨⟨Z1201,Z5353,Z1201,Z1201⟩,⟨(R (R Z2135 u73 73) u121 121),Z6889,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R Z3049 u121 121),Z4743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20571 ok20571)
