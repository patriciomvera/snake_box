import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s25403 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 6346391613663047041048) (lf 106505) (lf 106505)) (node (lf 134702591025317) (lf 7822320309438543102010) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101266) (lf 1125976880844161036) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2039929) (lf 1044932977467654194) (lf 2039929) (lf 2039929))) (node (node (lf 1252030385236410391) (lf 9298140881439586730008) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001528610995) (lf 801729254290505748) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853205) (lf 81366410772500) (lf 14832853205) (lf 14832853205)) (lf 1056893)) (node (node (lf 1318945) (lf 6420223629252828135454) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 666609712007053320) (lf 1056825) (lf 1056825)) (node (lf 2007269) (lf 1107996566926999574) (lf 2007269) (lf 2007269)) (lf 3440941)) (node (node (lf 130304007577741) (lf 9371756729744811786280) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1098989367538040840) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 945849385739436070) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3506545))) (node (node (node (lf 3020038157) (lf 6420223625954293252120) (lf 3020038157) (lf 3020038157)) (node (lf 65424633258007) (lf 88520619204628) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885001) (lf 945832894944395276) (lf 16711885001) (lf 16711885001)) (node (lf 68727731871803) (lf 1044950569653698642) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1270064574955225115) (lf 9297870667660967264284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124061) (lf 141302814277654) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 765693303332323348) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 125355869667493) (lf 7379481342685233922078) (lf 125355869667493) (lf 125355869667493)) (node (lf 14295867593) (lf 115454223958024) (lf 14295867593) (lf 14295867593)) (node (lf 132506789159081) (lf 945840589646381082) (lf 132506789159081) (lf 132506789159081)) (lf 3408193)) (node (node (lf 61026049777679) (lf 7896107275837910876200) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 137447141654536) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 1107996566926999590) (lf 16846315731) (lf 16846315731)) (lf 3277179))) (node (node (node (lf 1216014783430656015) (lf 7600833261072361553944) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825639449) (lf 725160913262510092) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 2550317070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 1126035154961088622) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069837) (lf 9297933718055750565916) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091053) (lf 1125990077601628196) (lf 16980091053) (lf 16980091053)) (node (lf 1056863) (lf 9076599806370551054356) (lf 1056863) (lf 1056863)) (lf 3277079)) (node (node (lf 127555161366692) (lf 9150422816960100646942) (lf 127555161366692) (lf 127555161366692)) (node (lf 1777865) (lf 115454224023560) (lf 1777865) (lf 1777865)) (node (lf 62129722466349) (lf 801730896981180452) (lf 62129722466349) (lf 62129722466349)) (lf 3457357)) (node (node (lf 16174686381) (lf 9150485875051465343020) (lf 16174686381) (lf 16174686381)) (node (lf 133055538446547) (lf 9002677717688710758412) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028069) (lf 134148204118054) (lf 139104933028069) (lf 139104933028069)) (lf 5829855753602429288464))) (node (node (node (lf 46731190542357) (lf 7600896311467144855576) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487963) (lf 1044923633632083980) (lf 33539064487963) (lf 33539064487963)) (node (lf 8191345281055680184474) (lf 1044946171204288526) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513899808129212)) (node (node (lf 1302559) (lf 8855274910680699322396) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 93469293789226) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 93461307244566) (lf 1777873) (lf 1777873)) (lf 3490079)) (node (node (lf 1417261) (lf 9298140884738121613342) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 127550328455176) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057627309) (lf 801730901007810596) (lf 132507057627309) (lf 132507057627309)) (lf 3359067)) (node (node (lf 1482805) (lf 9150512897748741242926) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 6567779557548658819084) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511255) (lf 945849387618811946) (lf 69827109511255) (lf 69827109511255)) (lf 8855220860888101011472)))) (node (node (node (node (lf 303117) (lf 6862900447727854010392) (lf 303117) (lf 303117)) (node (lf 134702322458773) (lf 8043699252721969889338) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401625) (lf 8560054939110678544396) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 945866979804856394) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210760) (lf 6420178592157042720796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 945844442366623764) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 693635709025861652) (lf 14832804045) (lf 14832804045)) (lf 2105597)) (node (node (lf 270353) (lf 7379454321087469649950) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 765688905285599240) (lf 1564857) (lf 1564857)) (node (lf 974953) (lf 115456103563286) (lf 974953) (lf 974953)) (lf 3162419)) (node (node (lf 6936768500368374268044) (lf 7896026211044618059816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271330831) (lf 1108000964973576200) (lf 61029271330831) (lf 61029271330831)) (node (lf 1153054011597586640) (lf 1125993373518610470) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3252619))) (node (node (node (lf 42334217707533) (lf 7379454317788934766616) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 88520618311688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 9224434963340837355532) (lf 51133398278171) (lf 51133398278171)) (node (lf 1702428837122097210) (lf 1098993765584846930) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 120407194837147) (lf 6641584557038233780252) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107765) (lf 135250735710230) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 1044916484390043668) (lf 14967070927) (lf 14967070927)) (lf 3211535)) (node (node (lf 1324087980348211239) (lf 6862999530218191224862) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125358554317000) (lf 81365337014280) (lf 125358554317000) (lf 125358554317000)) (node (lf 1080992018976014504) (lf 1098962979258679322) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3522881)) (node (node (lf 104465417232554) (lf 9150512894450206359592) (lf 104465417232554) (lf 104465417232554)) (node (lf 14027432081) (lf 1044912086343335948) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 115456103563302) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))) (node (node (node (lf 26939175854089) (lf 7379481339386699038744) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 1157509776025010188) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 90162503909390) (lf 138003542139083) (lf 138003542139083)) (lf 68727329366109)) (node (node (lf 85837127663781805736280076) (lf 6862999529118679597084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 97867339808806) (lf 4228341815) (lf 4228341815)) (node (lf 1056857) (lf 9224281845351552991252) (lf 1056857) (lf 1056857)) (lf 3490073)) (node (node (lf 1400875) (lf 7600959365160463040542) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 909811792090447880) (lf 1663051) (lf 1663051)) (node (lf 1639371844329504812) (lf 90167335764004) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3408207)) (node (node (lf 32439284441139) (lf 7379517380278345973806) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 909804095509020684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 1126034055449444390) (lf 136905641074869) (lf 136905641074869)) (lf 5829873768000938803216))) (node (node (node (lf 117108525703317) (lf 7822320290746845429784) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624193450011) (lf 1107974028415385612) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956382669815962) (lf 1062964968028782606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 115457138711704186634747966)) (node (node (lf 34636696870927) (lf 8043681221830785957916) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325175) (lf 1125997774183022642) (lf 17114325175) (lf 17114325175)) (node (lf 9445732885817342951584) (lf 127550328455190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424553)) (node (node (lf 90671650296583557193433100) (lf 6641611585233067819048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 135247849373704) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 945846089083928612) (lf 139104127393965) (lf 139104127393965)) (lf 3408225)) (node (node (lf 64324987297813) (lf 8043618184630142189620) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 9002749775282748817420) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 9076861027243566923818) (lf 136905775538391) (lf 136905775538391)) (lf 8043681215233716191248)))) (node (node (node (node (lf 4899086345) (lf 7822131139562495524888) (lf 4899086345) (lf 4899086345)) (node (lf 9002857885867424645268) (lf 8855419042361449857082) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901657) (lf 8560090967907697573900) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456473) (lf 9076843030437243453514) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454292) (lf 7379409283991684235292) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224227824150620029098) (lf 88520619048980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 6567779561946705330196) (lf 14832738461) (lf 14832738461)) (lf 3219847)) (node (node (lf 1319057) (lf 7895963155152276619294) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 76973196017672) (lf 1548473) (lf 1548473)) (node (lf 974887) (lf 1126029657402867734) (lf 974887) (lf 974887)) (lf 3309875)) (node (node (lf 8707709974640019669132) (lf 7379535391378320605224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059751022794) (lf 1099005860212703240) (lf 122059751022794) (lf 122059751022794)) (node (lf 9445818463007429755056) (lf 1062947375842476070) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3449251))) (node (node (node (lf 112160656195725) (lf 7895963151853741735960) (lf 112160656195725) (lf 112160656195725)) (node (lf 1107989974287311026) (lf 97867339808776) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232909905947) (lf 9224470992137856385036) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067229371) (lf 1062977062791118952) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 981886983952629915) (lf 7600815248872875294748) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 88521021112346) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 1107966880112754708) (lf 17114587351) (lf 17114587351)) (lf 3408145)) (node (node (lf 57727112241161) (lf 8043600158137004769310) (lf 57727112241161) (lf 57727112241161)) (node (lf 15302557900) (lf 801722100888010760) (lf 15302557900) (lf 15302557900)) (node (lf 15906726059) (lf 945840591525789722) (lf 15906726059) (lf 15906726059)) (lf 3162443)) (node (node (lf 3288670225) (lf 9298140890235679752232) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 6051198665889813790732) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 1062977062656868390) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506557))) (node (node (node (lf 82209907429036952849072136) (lf 9150368770466037219352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 88520081588236) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 115454224154638) (lf 138003676356811) (lf 138003676356811)) (lf 114852675792889672658288700)) (node (node (lf 121506572230805) (lf 7896026204447548293148) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228309039) (lf 115459526115366) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 8707908119275567382548) (lf 1827037) (lf 1827037)) (lf 3244315)) (node (node (lf 163831125213227) (lf 9150485867354883948574) (lf 163831125213227) (lf 163831125213227)) (node (lf 181425459019851) (lf 90162503909384) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507057873069) (lf 6567806592340562624548) (lf 132507057873069) (lf 132507057873069)) (lf 3195219)) (node (node (lf 102816619602099) (lf 7527172397661583638574) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832804051) (lf 693631310979350540) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040563618513108) (lf 8707664936990316838954) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7379409277394614468624))) (node (node (node (lf 116558702772373) (lf 9150485864056349065240) (lf 116558702772373) (lf 116558702772373)) (node (lf 67623924883483) (lf 10804838414) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369947) (lf 1062977062656868366) (lf 8389369947) (lf 8389369947)) (lf 140204578889951)) (node (node (lf 52228882882575) (lf 8043708243428550230044) (lf 52228882882575) (lf 52228882882575)) (node (lf 9371806279240076607646) (lf 1126015366369067090) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16242262244) (lf 137447141064726) (lf 16242262244) (lf 16242262244)) (lf 3162411)) (node (node (lf 97318390292621) (lf 7895990182247599030312) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 93465870680072) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298226494919463764140) (lf 1062939679395774500) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3514795)) (node (node (lf 101716973740197) (lf 7379535399074901999670) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907479) (lf 801717702841647116) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 9224480015829785559082) (lf 136905775308983) (lf 136905775308983)) (lf 6420169582758764707864)))) (node (node (node (node (lf 40133852274697) (lf 9150296712871999160344) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307680295) (lf 9150539933640156676168) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 9224173754562449391628) (lf 14564384921) (lf 14564384921)) (node (lf 9445854496202495295672) (lf 1107996566927294538) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227823600260169882) (lf 97867339808790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087631) (lf 738671710131486740) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 125905692598437) (lf 7379472335485979164702) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 1476509704) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 738675008666370074) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 61026049810471) (lf 8043618178033072422952) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 1108015258624950280) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 1125997771565187110) (lf 16443662515) (lf 16443662515)) (lf 3187075))) (node (node (node (lf 25840603766799) (lf 9297915701458217795608) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 10805428232) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 81366410756110) (lf 50033349713947) (lf 50033349713947)) (node (lf 138004481663163) (lf 1108013059601711208) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 15944730714125) (lf 9297915703657241051164) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 1157518573728776228) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 8707628896098669903892) (lf 17114587295) (lf 17114587295)) (lf 3522833)) (node (node (lf 128104984289445) (lf 7822257243650597011486) (lf 128104984289445) (lf 128104984289445)) (node (lf 1761487) (lf 1107966880112607240) (lf 1761487) (lf 1761487)) (node (lf 1126029664986939562) (lf 1107970178648227866) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 3293515)) (node (node (lf 11879702673) (lf 7379535393577343860780) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 7453151215494289850380) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 1126027458379579430) (lf 136905641320661) (lf 136905641320661)) (lf 3408255))) (node (node (node (lf 114361021759633) (lf 7379517368183718068248) (lf 114361021759633) (lf 114361021759633)) (node (lf 12416524441) (lf 909815644810723340) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 945849385739436046) (lf 120410684874907) (lf 120410684874907)) (lf 139105067180221)) (node (node (lf 8117288054694580748428) (lf 7600896313666168111132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341871) (lf 801734200817762346) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 9224480003735157653524) (lf 1826977) (lf 1826977)) (lf 3391773)) (node (node (lf 102266259734699) (lf 8043735266125826129950) (lf 102266259734699) (lf 102266259734699)) (node (lf 128656686547147) (lf 93461307244552) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104396091621) (lf 9224137738959569895460) (lf 139104396091621) (lf 139104396091621)) (lf 3391829)) (node (node (lf 1089973376620331187) (lf 8043681231726390607918) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134704470319253) (lf 9076491715581447454732) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298262528114529304756) (lf 9076707904856236048426) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6715371526736136437776))) (node (node (node (lf 30238650343447) (lf 8043708241229526974488) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399648923) (lf 738678859507204116) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 1126027458379579406) (lf 6241820701) (lf 6241820701)) (lf 1153061709118423230)) (node (node (lf 104464343359642) (lf 9150566931048665137180) (lf 104464343359642) (lf 104464343359642)) (node (lf 499769) (lf 1126029660020228204) (lf 499769) (lf 499769)) (node (lf 15638241445) (lf 1044946171204288534) (lf 15638241445) (lf 15638241445)) (lf 3309867)) (node (node (lf 103915460059277) (lf 7822230227550390878248) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906611405) (lf 1107983372787269640) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574767) (lf 1125990074984284196) (lf 69826572574767) (lf 69826572574767)) (lf 3375473)) (node (node (lf 99517816152213) (lf 7896107283534492270646) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577667287) (lf 1062926485121449996) (lf 16577667287) (lf 16577667287)) (node (lf 1144050661371822262) (lf 8560235103986494619698) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7600761203478323494936))))) (node (node (node (node (node (lf 172041) (lf 6420178589958019465240) (lf 172041) (lf 172041)) (node (lf 134702591025301) (lf 7896107285733515526202) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 6567806579146423091212) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 9076843017243103920178) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1252047977422454807) (lf 9372062965723380514840) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 105015911211163) (lf 1157522970701611028) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 909808493555531796) (lf 14832853197) (lf 14832853197)) (lf 1056889)) (node (node (lf 270367) (lf 6641584558137745408030) (lf 270367) (lf 270367)) (node (lf 1056817) (lf 76967290437640) (lf 1056817) (lf 1056817)) (node (lf 16443547813) (lf 1126010965704917014) (lf 16443547813) (lf 16443547813)) (lf 3457325)) (node (node (lf 103915460010125) (lf 7379517376979811090472) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 1107996566926999560) (lf 44535523139599) (lf 44535523139599)) (node (lf 111225898279995991730552880) (lf 1044928579017981990) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539313))) (node (node (node (lf 5167521805) (lf 6641584554839210524696) (lf 5167521805) (lf 5167521805)) (node (lf 34638307581975) (lf 134151224172660) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564270233) (lf 9224317869750525509644) (lf 14564270233) (lf 14564270233)) (node (lf 69827243499579) (lf 9076843034835289964626) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1270064576834273307) (lf 9371657643955939688476) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107771) (lf 129753177489430) (lf 8389107771) (lf 8389107771)) (node (lf 8523604047) (lf 801722100888158228) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 125356406538405) (lf 7600842271570151194654) (lf 125356406538405) (lf 125356406538405)) (node (lf 15369609417) (lf 127550328258568) (lf 15369609417) (lf 15369609417)) (node (lf 136904835670185) (lf 1044919782924927002) (lf 136904835670185) (lf 136904835670185)) (lf 3440961)) (node (node (lf 104465417232554) (lf 8043681228427855724584) (lf 104465417232554) (lf 104465417232554)) (node (lf 14027448465) (lf 1126035154961088520) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 1126010965704917030) (lf 16846315699) (lf 16846315699)) (lf 3309947))) (node (node (node (lf 1216014783430770703) (lf 6641611576436974796824) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 666609719321985036) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 115454224023566) (lf 121510733439179) (lf 121510733439179)) (lf 9372076526007534436538)) (node (node (lf 51131384569883) (lf 6862972507520915324956) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091037) (lf 1157562554194542628) (lf 16980091037) (lf 16980091037)) (node (lf 761945) (lf 7748542319452104507412) (lf 761945) (lf 761945)) (lf 3408153)) (node (node (lf 127555698237604) (lf 9297996769550045495326) (lf 127555698237604) (lf 127555698237604)) (node (lf 1908937) (lf 127550328324104) (lf 1908937) (lf 1908937)) (node (lf 68726792233005) (lf 909817289648685092) (lf 68726792233005) (lf 68726792233005)) (lf 3490125)) (node (node (lf 11879653521) (lf 9298140892434703007788) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 9076464693983683182604) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 135247849963558) (lf 139104933028053) (lf 139104933028053)) (lf 6715299469142098378768))) (node (node (node (lf 3556974613) (lf 8043618169236979400728) (lf 3556974613) (lf 3556974613)) (node (lf 33539064422427) (lf 1044912088021794828) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675162) (lf 111058056986638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872510601273245884)) (node (node (lf 17044242358287) (lf 9150422815860589019164) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 1125993376136511530) (lf 17114325179) (lf 17114325179)) (node (lf 2105561) (lf 97859890626582) (lf 2105561) (lf 2105561)) (lf 3178789)) (node (node (lf 59926672416811) (lf 9371927861033094037534) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 129749620146184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 8707773020082839044132) (lf 139104127590605) (lf 139104127590605)) (lf 3391835)) (node (node (lf 64325524299827) (lf 9371873826633658515502) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832803989) (lf 7453223273088327909388) (lf 14832803989) (lf 14832803989)) (node (lf 69827109511223) (lf 9224317886243199926314) (lf 69827109511223) (lf 69827109511223)) (lf 7896026197850478526480)))) (node (node (node (node (lf 303125) (lf 7379409281792660979736) (lf 303125) (lf 303125)) (node (lf 6936804533563976614036) (lf 8043708259921224646714) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901717) (lf 765688909849247756) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 9224317903835385970762) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107194376) (lf 6641539521041959993372) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 1157540562887917588) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353237) (lf 6272586620770541846548) (lf 16980353237) (lf 16980353237)) (lf 2105593)) (node (node (lf 1319071) (lf 7527028273677414498334) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 801717702841434120) (lf 1564849) (lf 1564849)) (node (lf 860199) (lf 127550731649046) (lf 860199) (lf 860199)) (lf 3195187)) (node (node (lf 8707709976289488486564) (lf 8043600163634562908200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920488879407095882) (lf 1126015363751493640) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1153054011597586608) (lf 909824986230177830) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3375481))) (node (node (node (lf 5167620109) (lf 7527028270378879615000) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669491) (lf 88521021014024) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 1107962482066833420) (lf 51133398212635) (lf 51133398212635)) (node (lf 1702429936633724986) (lf 1108000964973805650) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 120409073885339) (lf 6715371533333206204444) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 137449758998550) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 1062930883167961108) (lf 17114587355) (lf 17114587355)) (lf 3244303)) (node (node (lf 1384489) (lf 7379508364282998194206) (lf 1384489) (lf 1384489)) (node (lf 14228750536) (lf 738671705165299720) (lf 14228750536) (lf 14228750536)) (node (lf 1117020815994978472) (lf 1107970178647638042) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3547567)) (node (node (lf 12752126127) (lf 7896161319033439420456) (lf 12752126127) (lf 12752126127)) (node (lf 16174948553) (lf 76973196034060) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 1098993765584617510) (lf 68727597867061) (lf 68727597867061)) (lf 3416479))) (node (node (node (lf 44531361898505) (lf 7600842268271616311320) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639157) (lf 738678858970333196) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 90167335747598) (lf 122610245066955) (lf 122610245066955)) (lf 68727329366077)) (node (node (lf 85837127663781805736230924) (lf 8043591149838238384156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341807) (lf 141299189956646) (lf 4228341807) (lf 4228341807)) (node (lf 729121) (lf 8560235087493820203028) (lf 729121) (lf 729121)) (lf 3522841)) (node (node (lf 32438747504683) (lf 7822320294045380313118) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 945840589646282760) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314162220) (lf 1098968476816818212) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3457359)) (node (node (lf 168228903354419) (lf 7600878309163263246382) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544308438262509879316) (lf 945832893064855564) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461525) (lf 1126035154961088550) (lf 139104664461525) (lf 139104664461525)) (lf 6862891436130552741904))) (node (node (node (lf 117110136316053) (lf 7896107267041817853976) (lf 117110136316053) (lf 117110136316053)) (node (lf 32439015923739) (lf 1107962482805096460) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 115456103563278) (lf 1810525) (lf 1810525)) (lf 115457138711704186634616894)) (node (node (lf 52228882915343) (lf 9150485866255372320796) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 945866983227408458) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 129749620146198) (lf 1925349) (lf 1925349)) (lf 3457321)) (node (node (lf 90673421238059478307651596) (lf 6715398561528040243240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832738507) (lf 137447141064712) (lf 14832738507) (lf 14832738507)) (node (lf 9298240007368016167116) (lf 9224317882944665042980) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440993)) (node (node (lf 93089501971846011145191444) (lf 7822320306140008218676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 9076536751577721241612) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538359) (lf 9224434979833511772202) (lf 136905775538359) (lf 136905775538359)) (lf 8043708236831480463376)))) (node (node (node (node (lf 2751668233) (lf 7895918115857467949080) (lf 2751668233) (lf 2751668233)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 801717706868277260) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 1062960570116702282) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118759605141657) (lf 7526983236581629083676) (lf 118759605141657) (lf 118759605141657)) (node (lf 9224227824150620029082) (lf 1125988427461771284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 7748371182666264117268) (lf 16980353181) (lf 16980353181)) (lf 3252619)) (node (node (lf 1351717) (lf 8043537107742221467678) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 1107962482066030600) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 135247849963542) (lf 1908841) (lf 1908841)) (lf 3326259)) (node (node (lf 8707709976289488437388) (lf 7600896320263237877800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465169) (lf 1108013059601661960) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 97863917256742) (lf 16577896691) (lf 16577896691)) (lf 3506553))) (node (node (node (lf 112161729937549) (lf 8043537104443686584344) (lf 112161729937549) (lf 112161729937549)) (node (lf 135252279746738) (lf 111061479538696) (lf 135252279746738) (lf 135252279746738)) (node (lf 52232909840411) (lf 9224479999337111142412) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067032763) (lf 9003074085033454960744) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119859250954395) (lf 7895963154052764991516) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107373) (lf 88521021702170) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 1125981278890672148) (lf 14967038111) (lf 14967038111)) (lf 3440913)) (node (node (lf 57727112224777) (lf 7379535385880762466334) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430101705) (lf 909808493555515400) (lf 14430101705) (lf 14430101705)) (node (lf 16846250187) (lf 9076743924857162055706) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 7583703057) (lf 9298239969427482083368) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 666609713215078412) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768820) (lf 127550731649062) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539325))) (node (node (node (lf 82209907429036952849055752) (lf 9371729699350954491928) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 765700456734605324) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 127550328455182) (lf 122610245001371) (lf 122610245001371)) (lf 114852675792889672121417788)) (node (node (lf 121506572230797) (lf 8043600157037493141532) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309023) (lf 141302814277670) (lf 4228309023) (lf 4228309023)) (node (lf 1827033) (lf 1044916484793237524) (lf 1827033) (lf 1827033)) (lf 3277083)) (node (node (lf 163831125229611) (lf 9298059819944828796958) (lf 163831125229611) (lf 163831125229611)) (node (lf 120410416455883) (lf 909817289648668680) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639757) (lf 7453250307880231714852) (lf 139104127639757) (lf 139104127639757)) (lf 3227987)) (node (node (lf 133602945179827) (lf 7600959373956556062766) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510330785941) (lf 6272586616372495335436) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513076) (lf 801734199542693930) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7526983229984559317008))) (node (node (node (lf 116560313385109) (lf 9298059816646293913624) (lf 116560313385109) (lf 116560313385109)) (node (lf 94905178124558541550665770) (lf 10805428238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 127550731649038) (lf 6241869853) (lf 6241869853)) (lf 140204578693311)) (node (node (lf 86441664369572614550798358) (lf 8043735265026314502172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516157) (lf 141302814326888) (lf 516157) (lf 516157)) (node (lf 15906709733) (lf 909820588183601174) (lf 15906709733) (lf 15906709733)) (lf 3195179)) (node (node (lf 103915460059301) (lf 6715425583125804515368) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 909824986230177800) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 9076861023945032040484) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539297)) (node (node (lf 101716973740181) (lf 8043618185729653817398) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856315822162) (lf 909804095509151756) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310421719) (lf 8707773027779420438578) (lf 140204310421719) (lf 140204310421719)) (lf 6715317487938654404632)))) (node (node (node (node (lf 40134926082057) (lf 9297870665461944008728) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680279) (lf 9150548940839411433544) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368585) (lf 8707773006888699510796) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 1126010965705211978) (lf 2056315) (lf 2056315))) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 111055640731670) (lf 1548349) (lf 1548349)) (node (lf 8523604059) (lf 9002749779680795328532) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 125906229469349) (lf 8043555122140730982430) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105529) (lf 90162369511432) (lf 2105529) (lf 2105529)) (node (lf 128108474212521) (lf 765696601867206682) (lf 128108474212521) (lf 128108474212521)) (lf 3359035)) (node (node (lf 34637770743823) (lf 7527172394363048755240) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965201) (lf 1126029657402867720) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 945866977925742630) (lf 16846348531) (lf 16846348531)) (lf 3195259))) (node (node (node (lf 43432789811215) (lf 9371702677753190219800) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 134151224066056) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694811) (lf 765693303332175886) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501134042) (lf 1126027458379628648) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 33537051025429) (lf 6862963500321660567580) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 801730904430362660) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 765693307895758868) (lf 778333) (lf 778333)) (lf 3162391)) (node (node (lf 128105521160357) (lf 7896044219945569435678) (lf 128105521160357) (lf 128105521160357)) (node (lf 14362984648) (lf 1125981278890524680) (lf 14362984648) (lf 14362984648)) (node (lf 1941613) (lf 1125984577426145306) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 16174686383) (lf 8043618180232095678508) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461395) (lf 8559955859918876213260) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641320629) (lf 129749754937382) (lf 136905641320629) (lf 136905641320629)) (lf 3473791))) (node (node (node (lf 1220629) (lf 7600878297068635340824) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 945844441829752844) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 1044928579017981966) (lf 138003407855771) (lf 138003407855771)) (lf 9445872513900345131228)) (node (node (lf 8117414157133615939732) (lf 7822257242551085383708) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341855) (lf 1044928582843695146) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 84664945688598) (lf 1810649) (lf 1810649)) (lf 3440925)) (node (node (lf 128654538801323) (lf 8043744273325080887326) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491853515) (lf 97859890626568) (lf 128657491853515) (lf 128657491853515)) (node (lf 132507057823917) (lf 7453286336677250744356) (lf 132507057823917) (lf 132507057823917)) (lf 3424597)) (node (node (lf 133053122248883) (lf 9150485876150976970798) (lf 133053122248883) (lf 133053122248883)) (node (lf 16443449557) (lf 9224065668171392303116) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040562678857908) (lf 9224281857446180896810) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6420241635954756255760))) (node (node (node (lf 47830836387863) (lf 9150512885654113337368) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 1157515274120101908) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369933) (lf 1126029657402867726) (lf 8389369933) (lf 8389369933)) (lf 1153061708849987774)) (node (node (lf 122056529404058) (lf 9298140883638609985564) (lf 122056529404058) (lf 122056529404058)) (node (lf 499761) (lf 137449758998638) (lf 499761) (lf 499761)) (node (lf 16443613413) (lf 1062960569982205974) (lf 16443613413) (lf 16443613413)) (lf 3326251)) (node (node (lf 130303739125901) (lf 7896017203845363302440) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832738445) (lf 945866977925742600) (lf 14832738445) (lf 14832738445)) (node (lf 69826438094895) (lf 9224480012531250675748) (lf 69826438094895) (lf 69826438094895)) (lf 3408241)) (node (node (lf 134702322573477) (lf 8043681236124437119030) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038163) (lf 76973196230668) (lf 14967038163) (lf 14967038163)) (node (lf 1117028513516011702) (lf 8707809056576439468082) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 303113) (lf 6641539518842936737816) (lf 303113) (lf 303113)) (node (lf 103915996881045) (lf 8043681238323460374586) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 7453250294686092181516) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950812216) (lf 9224434984231558283314) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 6198817663272125448220) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610971) (lf 909815645347594260) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353243) (lf 1044916484389912596) (lf 16980353243) (lf 16980353243)) (lf 1056881)) (node (node (lf 270365) (lf 6715371534432717832222) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 738667307118723080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1876133) (lf 1044950569250865174) (lf 1876133) (lf 1876133)) (lf 3506477)) (node (node (lf 130304812884133) (lf 7600878305864728363048) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104534031) (lf 1044950569250865160) (lf 52232104534031) (lf 52232104534031)) (node (lf 111225898279994892218925104) (lf 1062942977795899430) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3178869))) (node (node (node (lf 24740957921293) (lf 6715371531134182948888) (lf 24740957921293) (lf 24740957921293)) (node (lf 65425170161687) (lf 137449759055994) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711884953) (lf 1044912086746726412) (lf 16711884953) (lf 16711884953)) (node (lf 1702429936701104218) (lf 1062964968163213394) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1270064576834289691) (lf 6346436651858344083484) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074925) (lf 10805428246) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 909808493555662868) (lf 8523603999) (lf 8523603999)) (lf 3383707)) (node (node (lf 125356406571173) (lf 8043564129339985739806) (lf 125356406571173) (lf 125356406571173)) (node (lf 15369674953) (lf 7382089736) (lf 15369674953) (lf 15369674953)) (node (lf 1117024664621449416) (lf 1062934181702844442) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473729)) (node (node (lf 104465417232554) (lf 9150485872852442087464) (lf 104465417232554) (lf 104465417232554)) (node (lf 14027432137) (lf 666609712007069708) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 1044950569250865190) (lf 16309182643) (lf 16309182643)) (lf 3342715))) (node (node (node (lf 1187857) (lf 6715398552731947221016) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 1157506477490077708) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139091) (lf 127550328324110) (lf 138003542139091) (lf 138003542139091)) (lf 2072701)) (node (node (lf 85835946946058649289785356) (lf 7379481341585722294300) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9298010295745849426076) (lf 93469293232166) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 761937) (lf 909808495971876884) (lf 761937) (lf 761937)) (lf 3424537)) (node (node (lf 127555698294953) (lf 9371783745845017919518) (lf 127555698294953) (lf 127555698294953)) (node (lf 15638077641) (lf 7382155272) (lf 15638077641) (lf 15638077641)) (node (lf 1639378441600868428) (lf 945846087204519972) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539277)) (node (node (lf 16174686377) (lf 7379508373079091216430) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 9224038646573628030988) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 137447141654566) (lf 139104933028021) (lf 139104933028021)) (lf 7895891089861657165840))) (node (node (node (lf 46732801155093) (lf 7527172385566955733016) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232283) (lf 88520082178060) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029609626) (lf 1098989367538040846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 69827243729007)) (node (node (lf 34636696870935) (lf 9297996768450533867548) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292335) (lf 1062947377252237362) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 111055640772630) (lf 1777825) (lf 1777825)) (lf 3211559)) (node (node (lf 59926403964965) (lf 7379472340983537303592) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802504204) (lf 7382286344) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127590573) (lf 909817292064899108) (lf 139104127590573) (lf 139104127590573)) (lf 3318163)) (node (node (lf 64324987412517) (lf 7379517383576880857140) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416725) (lf 8707601870102859120652) (lf 16443416725) (lf 16443416725)) (node (lf 69826975031351) (lf 8707908131370195288106) (lf 69826975031351) (lf 69826975031351)) (lf 9150404794865009737744)))) (node (node (node (node (lf 1677860873) (lf 7526983234382605828120) (lf 1677860873) (lf 1677860873)) (node (lf 9002857885867424759972) (lf 8043735281518988918842) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 9076563773175485513740) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554777) (lf 8707908148962381332554) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101165808427156) (lf 6715326497336932417564) (lf 101165808427156) (lf 101165808427156)) (node (lf 138001260044443) (lf 1062938032678469652) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832803997) (lf 738671705299648532) (lf 14832803997) (lf 14832803997)) (lf 2105585)) (node (node (lf 1319069) (lf 7600815249972386922526) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 909804095508938760) (lf 1564833) (lf 1564833)) (node (lf 974959) (lf 1099005860212703254) (lf 974959) (lf 974959)) (lf 3227955)) (node (node (lf 8707655931444491223180) (lf 9150404808059149271080) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 1062977062656868360) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011597390000) (lf 945853783786012710) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 7600815246673852039192) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322675) (lf 90170758299656) (lf 135802505322675) (lf 135802505322675)) (node (lf 67626206978075) (lf 1125976880844750860) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140467) (lf 1126015363751723090) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 102265185861787) (lf 6862945485923151052828) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107757) (lf 738678859909857306) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 81371242741780) (lf 14967070879) (lf 14967070879)) (lf 3293455)) (node (node (lf 22542605918217) (lf 8043591150937750011934) (lf 22542605918217) (lf 22542605918217)) (node (lf 15302492360) (lf 81366410756104) (lf 15302492360) (lf 15302492360)) (node (lf 16846266603) (lf 1125984577425555482) (lf 16846266603) (lf 16846266603)) (lf 3424585)) (node (node (lf 12752117930) (lf 8043744278822639026216) (lf 12752117930) (lf 12752117930)) (node (lf 14027399313) (lf 666609712141336588) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 1108000964973576230) (lf 66528305913909) (lf 66528305913909)) (lf 3441021))) (node (node (node (lf 44531361882121) (lf 7895990173451506008088) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 738667313360044044) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 97859890626574) (lf 138003676356819) (lf 138003676356819)) (lf 114852675792889672658419804)) (node (node (lf 86322065875085) (lf 6863008536317934354460) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 111061479538726) (lf 4228341791) (lf 4228341791)) (node (lf 1056849) (lf 945837292990906388) (lf 1056849) (lf 1056849)) (lf 3162395)) (node (node (lf 1342104577880981547) (lf 7896107270340352737310) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181424653697099) (lf 84669777526792) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639378441399271468) (lf 1107975676205776932) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539279)) (node (node (lf 168229171789875) (lf 9371765740242601426990) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544308438262711230484) (lf 1044912086343401484) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664461493) (lf 7453286339975785627690) (lf 139104664461493) (lf 139104664461493)) (lf 8043483056850111528976))) (node (node (node (lf 117110136348821) (lf 8043681219631762702360) (lf 117110136348821) (lf 117110136348821)) (node (lf 67623924949035) (lf 1125988426924900364) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869909) (lf 1098993765584617486) (lf 6241869909) (lf 6241869909)) (lf 115457138711704186097745982)) (node (node (lf 52231030431771) (lf 9371846795140289593372) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 1044946175029739594) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 7382286358) (lf 1990885) (lf 1990885)) (lf 3506473)) (node (node (lf 90673421238059478307602444) (lf 7379481348182792060968) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906480331) (lf 909820588183601160) (lf 15906480331) (lf 15906480331)) (node (lf 8855504637150434525356) (lf 8707908128071660404772) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473761)) (node (node (lf 93091568025198314593337364) (lf 7896107282434980642868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641470487) (lf 9224110704167666089996) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672215) (lf 1107978974741250090) (lf 140204444672215) (lf 140204444672215)) (lf 5829873772398985314328)))) (node (node (node (node (lf 4899151881) (lf 8043492068447412797464) (lf 4899151881) (lf 4899151881)) (node (lf 31339772796951) (lf 9298140900131284402234) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384969) (lf 9002812825677532119052) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 9224434997425697816650) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 7600770212876601507868) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 10804838422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 8560027921910960783380) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 1315079681447624741) (lf 9150341752166807830558) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 1125976880843948040) (lf 1548449) (lf 1548449)) (node (lf 8121098345) (lf 137447141654550) (lf 8121098345) (lf 8121098345)) (lf 3391797)) (node (node (lf 1433647) (lf 7822257249148155150376) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1126027458379579400) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 1098976173398310950) (lf 16846332147) (lf 16846332147)) (lf 3539321))) (node (node (node (lf 112161730035853) (lf 8855193843688383250456) (lf 112161730035853) (lf 112161730035853)) (node (lf 135252682408119) (lf 115459526115336) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626341195803) (lf 693635708220506126) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578791643) (lf 9224435013918372233320) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 119859250970779) (lf 8043537106642709839900) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107357) (lf 90170758316068) (lf 12685107357) (lf 12685107357)) (node (lf 17114587343) (lf 7453250299084138692628) (lf 17114587343) (lf 17114587343)) (lf 3457297)) (node (node (lf 89464347826477860678582280) (lf 7527109338470707314718) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695945) (lf 1044916484389896200) (lf 1695945) (lf 1695945)) (node (lf 16846250155) (lf 1044919783328120858) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 11879702701) (lf 9372062974519473537064) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 6272559594774731063308) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 1099005860212703270) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3359103))) (node (node (node (lf 114359947894924) (lf 7379508360984463310872) (lf 114359947894924) (lf 114359947894924)) (node (lf 12416622745) (lf 801729253753634828) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356763) (lf 7382286350) (lf 138003676356763) (lf 138003676356763)) (lf 114852675792886373586534460)) (node (node (lf 103914386137229) (lf 7379535384781250838556) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 10805428262) (lf 8523341879) (lf 8523341879)) (node (lf 1827025) (lf 9224416953340374351892) (lf 1827025) (lf 1827025)) (lf 3293467)) (node (node (lf 102816082665643) (lf 8043699237328807100446) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398221003) (lf 90167335747592) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104127639725) (lf 7748398213060121411620) (lf 139104127639725) (lf 139104127639725)) (lf 3277139)) (node (node (lf 133603213615283) (lf 7822320302841473335342) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443416787) (lf 6567734521552385032204) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618382004) (lf 8707773023381373927466) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7895918111459421437968))) (node (node (node (lf 116560313417877) (lf 9371846792941266337816) (lf 116560313417877) (lf 116560313417877)) (node (lf 94905178124558541550665754) (lf 725164212334313492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 1099005860212703246) (lf 6241820749) (lf 6241820749)) (lf 140204310257855)) (node (node (lf 86441664369572614550765582) (lf 8043744272225569259548) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516153) (lf 1108013059601661985) (lf 516153) (lf 516153)) (node (lf 16443580645) (lf 909824986230177814) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 95119232770189) (lf 7379508369780556333096) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906513101) (lf 1044932977064558600) (lf 15906513101) (lf 15906513101)) (node (lf 8523751535) (lf 1098968476817408036) (lf 8523751535) (lf 8523751535)) (lf 3178861)) (node (node (lf 103915996995749) (lf 9371783759039157452854) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384979) (lf 945832893064986636) (lf 14564384979) (lf 14564384979)) (node (lf 140204310192311) (lf 909824988646293554) (lf 140204310192311) (lf 140204310192311)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1155085) (lf 9371657641756916432920) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 9372062992111659581512) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 909804097925365772) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 9224480033421971603530) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738740763) (lf 8855148809891132719132) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 111061479538710) (lf 4094124085) (lf 4094124085)) (node (lf 6376087583) (lf 9076536755975767752724) (lf 6376087583) (lf 6376087583)) (lf 3449251)) (node (node (lf 125906229502117) (lf 6715398556030482104350) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 2550251528) (lf 1450145) (lf 1450145)) (node (lf 136905372803273) (lf 801725399423041562) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)) (node (node (lf 61026049810447) (lf 7600959370658021179432) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448525) (lf 134148204118024) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 1044946171204288550) (lf 16577880275) (lf 16577880275)) (lf 3219847))) (node (node (node (lf 43433863553039) (lf 6420241640352802766872) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 135250735710216) (lf 3825655833) (lf 3825655833)) (node (lf 67626072629275) (lf 81371242594318) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501002938) (lf 9076897090125446414440) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 51129237069845) (lf 7379472334386467536924) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 801730902282879012) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 9224137730163476873236) (lf 778329) (lf 778329)) (lf 3211543)) (node (node (lf 101166882300068) (lf 8043618172535514284062) (lf 101166882300068) (lf 101166882300068)) (node (lf 12101532535098593320968) (lf 2550317064) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727060930637) (lf 9224480007033692536858) (lf 68727060930637) (lf 68727060930637)) (lf 3375437)) (node (node (lf 11879686313) (lf 7822320301741961707564) (lf 11879686313) (lf 11879686313)) (node (lf 133055269994707) (lf 8707529812508821061644) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664576213) (lf 1099008059235991590) (lf 139104664576213) (lf 139104664576213)) (lf 3506559))) (node (node (node (lf 1946361877) (lf 7379535382582227583000) (lf 1946361877) (lf 1946361877)) (node (lf 16711622809) (lf 945832896219463692) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 945853783786012686) (lf 138003407790235) (lf 138003407790235)) (lf 9445872513900345131196)) (node (node (lf 8117414157133615939724) (lf 7896044218846057807900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 1062942981353209898) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 90162503909398) (lf 1810641) (lf 1810641)) (lf 3473693)) (node (node (lf 128655344107691) (lf 8855419026968287068190) (lf 128655344107691) (lf 128655344107691)) (node (lf 128657491869899) (lf 111055640772616) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104396091597) (lf 8560090981101837107236) (lf 139104396091597) (lf 139104396091597)) (lf 3539285)) (node (node (lf 133053390684339) (lf 9298059828740921819182) (lf 133053390684339) (lf 133053390684339)) (node (lf 14564368533) (lf 738667307253137420) (lf 14564368533) (lf 14564368533)) (node (lf 2023543) (lf 8560235099588448108586) (lf 2023543) (lf 2023543)) (lf 6715398548333900709904))) (node (node (node (lf 47832447000599) (lf 9371873814539030609944) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 765700457271476244) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 135247849963534) (lf 6241755165) (lf 6241755165)) (lf 2105473)) (node (node (lf 999903581619609754) (lf 9371927859933582409756) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056829) (lf 1126035157578367094) (lf 1056829) (lf 1056829)) (node (lf 1941733) (lf 111058056986646) (lf 1941733) (lf 1941733)) (lf 3375405)) (node (node (lf 97318390243469) (lf 8043591156435308150824) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 1062960569982205960) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 801734195516096550) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 134702322573461) (lf 9150485880549023481910) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650899) (lf 1098955282677284876) (lf 16577650899) (lf 16577650899)) (node (lf 1144050661371592886) (lf 945853785665323058) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 172045) (lf 6715326495137909162008) (lf 172045) (lf 172045)) (node (lf 134702859460773) (lf 9150485882748046737466) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901719) (lf 7748398199865981878284) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 1125997771565678642) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 6346391615862070296604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 1157536164841340948) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 6051225691885624573972) (lf 14832853149) (lf 14832853149)) (lf 2105599)) (node (node (lf 270361) (lf 6862945487022662680606) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 76968364179464) (lf 1564861) (lf 1564861)) (node (lf 909417) (lf 1062964968028782614) (lf 909417) (lf 909417)) (lf 3522861)) (node (node (lf 130303739076749) (lf 7822239234749645635624) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556239) (lf 115456103563272) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057856721) (lf 1098971775351734310) (lf 132507057856721) (lf 132507057856721)) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 6862945483724127797272) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 88520081375240) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 9224416948942327840780) (lf 1794139) (lf 1794139)) (node (lf 1702429936701104186) (lf 9224435001823744327762) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 102815008792731) (lf 6420223628153316507676) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 134151224066070) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 945837291111497748) (lf 14967070935) (lf 14967070935)) (lf 3162383)) (node (node (lf 3691372583) (lf 8855220868584682405918) (lf 3691372583) (lf 3691372583)) (node (lf 15369674957) (lf 134148203331592) (lf 15369674957) (lf 15369674957)) (node (lf 1117024664621449384) (lf 84669777625114) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506497)) (node (node (lf 11812593834) (lf 7822347321140702724136) (lf 11812593834) (lf 11812593834)) (node (lf 16174948557) (lf 76968364195852) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 1062964968028782630) (lf 2007157) (lf 2007157)) (lf 3375485))) (node (node (node (lf 9346855575561) (lf 6862972505321892069400) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 725164211797442572) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 84664945688590) (lf 121510733439131) (lf 121510733439131)) (lf 68727732084845)) (node (node (lf 85837127537679366701088780) (lf 8043564128240474112028) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 141298653020198) (lf 1564735) (lf 1564735)) (node (lf 1056861) (lf 9076707892761608142868) (lf 1056861) (lf 1056861)) (lf 3473689)) (node (node (lf 1044936280432255140) (lf 7527172388865490616350) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15638143177) (lf 84664945688584) (lf 15638143177) (lf 15638143177)) (node (lf 1639378441600868396) (lf 1044925280483065892) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3359055)) (node (node (lf 1466419) (lf 6863008546213539004462) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731860) (lf 76968364261388) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905641205941) (lf 1108019656671526950) (lf 136905641205941) (lf 136905641205941)) (lf 9297843639466133225488))) (node (node (node (lf 99516339658901) (lf 7600959361861928157208) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 1098955283550339084) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 1044950569250865166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 69826975227999)) (node (node (lf 52228882915351) (lf 9371783744745506291740) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292319) (lf 97867340300338) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 115454224154646) (lf 1712289) (lf 1712289)) (lf 3260711)) (node (node (lf 59926403964941) (lf 7600833269868454576168) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432139) (lf 134148203528200) (lf 14027432139) (lf 14027432139)) (node (lf 130307497500845) (lf 8707809048879858073636) (lf 130307497500845) (lf 130307497500845)) (lf 3375457)) (node (node (lf 64324987412501) (lf 7822257255745224917044) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 738667312084975628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672243) (lf 1044928579421143082) (lf 140204444672243) (lf 140204444672243)) (lf 8043618164838932889616)))) (node (node (node (node (lf 2751602697) (lf 7600770210677578252312) (lf 2751602697) (lf 2751602697)) (node (lf 9002857885867424759956) (lf 8043744288718243676218) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973286937) (lf 9224137725765430362124) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554745) (lf 1044946171607187530) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118757994471572) (lf 6862900449926877265948) (lf 118757994471572) (lf 118757994471572)) (node (lf 7010609527555859234970) (lf 1157554856539291668) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353229) (lf 6272631656766815633428) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 1319065) (lf 7822176178857304195102) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 1044912086343319560) (lf 2105535) (lf 2105535)) (node (lf 909351) (lf 1108013059601661974) (lf 909351) (lf 909351)) (lf 3277107)) (node (node (lf 8707709976289488486540) (lf 9371765736944066543656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 127550731649032) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011328954544) (lf 1044932977064558630) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3424633))) (node (node (node (lf 94568470151309) (lf 7822176175558769311768) (lf 94568470151309) (lf 94568470151309)) (node (lf 104465954169010) (lf 10804838408) (lf 104465954169010) (lf 104465954169010)) (node (lf 67626341195859) (lf 9076897039547911536652) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204713140459) (lf 9224480037820018114642) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 119857371906203) (lf 7379454319987958022172) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107741) (lf 1157515274522755098) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 1098959680723795988) (lf 14967038159) (lf 14967038159)) (lf 3375377)) (node (node (lf 57727112241189) (lf 6863008537417445982238) (lf 57727112241189) (lf 57727112241189)) (node (lf 15302557896) (lf 765693303332175880) (lf 15302557896) (lf 15302557896)) (node (lf 15906726091) (lf 909811794506760218) (lf 15906726091) (lf 15906726091)) (lf 3490121)) (node (node (lf 3288702993) (lf 9150548923247225389096) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1126015363751493670) (lf 68727329169461) (lf 68727329169461)) (lf 3473789))) (node (node (node (lf 82209907429036952849072140) (lf 8043564126041450856472) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 1157515273583230988) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 111055640772622) (lf 122610245066907) (lf 122610245066907)) (lf 114852675792889672658419772)) (node (node (lf 103914386186389) (lf 7379517370382741323804) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341883) (lf 141300800765990) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 9224317874148572020756) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195163)) (node (node (lf 163830319906859) (lf 8043681222930297585694) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459003467) (lf 1107970178647539720) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507057873101) (lf 1125990074983694372) (lf 132507057873101) (lf 132507057873101)) (lf 3162451)) (node (node (lf 168229171806259) (lf 8043618181331607306286) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368595) (lf 6051225687487578062860) (lf 14564368595) (lf 14564368595)) (node (lf 139104664330421) (lf 8560090984400371990570) (lf 139104664330421) (lf 139104664330421)) (lf 6862900443329807499280))) (node (node (node (lf 98966516727957) (lf 8855337958876459368472) (lf 98966516727957) (lf 98966516727957)) (node (lf 67623924949019) (lf 1125976881314611212) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869901) (lf 1126015363751493646) (lf 6241869901) (lf 6241869901)) (lf 115457138711701987074490430)) (node (node (lf 34636696838159) (lf 8043699236229295472668) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 1107996569813041226) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 135247849373718) (lf 1990891) (lf 1990891)) (lf 3522857)) (node (node (lf 97318390292645) (lf 7600842277067709333544) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 1044928579017981960) (lf 13758980237) (lf 13758980237)) (node (lf 9298240007368015970476) (lf 1044925280886259748) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490145)) (node (node (lf 93091568025198314593222676) (lf 8043681235024925491252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 765688905285812236) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672183) (lf 1125993373519167530) (lf 140204444672183) (lf 140204444672183)) (lf 6198808653873847435288)))) (node (node (node (node (lf 22541666230281) (lf 8855148807692109463576) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772698647) (lf 9371927876426256826426) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 9076599801972504543244) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 1098989367538335818) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 32437673631771) (lf 7822131141761518780444) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224218816401005428890) (lf 93469293232150) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087639) (lf 8707601874500905631764) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 99517413531813) (lf 6862963501421172195358) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 81365202747400) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 738675003834531866) (lf 66528037642313) (lf 66528037642313)) (lf 3424565)) (node (node (lf 25841409253391) (lf 7896044225443127574568) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448785) (lf 129749754937352) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 1107983372787269670) (lf 16443662547) (lf 16443662547)) (lf 3162491))) (node (node (node (lf 918828892453732493) (lf 9150341748868272947224) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135252682399922) (lf 127554154201096) (lf 135252682399922) (lf 135252682399922)) (node (lf 67626072694859) (lf 738671705165299726) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791611) (lf 1099005860212752488) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1286173) (lf 9150341751067296202780) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 765702107411333156) (lf 16980091067) (lf 16980091067)) (node (lf 14966972575) (lf 8560054943508725055508) (lf 14966972575) (lf 14966972575)) (lf 3490065)) (node (node (lf 89464347826477860678565896) (lf 7600896314765679738910) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1761481) (lf 81371242594312) (lf 1761481) (lf 1761481)) (node (lf 15772246187) (lf 9224434971037418749978) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 11879702697) (lf 6715398563727063498796) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 6567707499954620760076) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 1108013059601661990) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3383707))) (node (node (node (lf 936845490254913676) (lf 7600869289869380583448) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622837) (lf 801717708143345676) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 135247849373710) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245805)) (node (node (lf 121506572181645) (lf 7527109337371195686940) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 17247879206) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 1107966880113344532) (lf 2105567) (lf 2105567)) (lf 3375389)) (node (node (lf 129205167038635) (lf 8043708244528061857822) (lf 129205167038635) (lf 129205167038635)) (node (lf 119860593524939) (lf 1107975676205760520) (lf 119860593524939) (lf 119860593524939)) (node (lf 130307900154029) (lf 765702103988781092) (lf 130307900154029) (lf 130307900154029)) (lf 3293523)) (node (node (lf 102266796671155) (lf 7896107279136445759534) (lf 102266796671155) (lf 102266796671155)) (node (lf 14295916693) (lf 693631315811188748) (lf 14295916693) (lf 14295916693)) (node (lf 9150688575524852891828) (lf 909820590599782442) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043492064049366286352))) (node (node (node (lf 954862087519273109) (lf 7896134288639582126104) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103916399648939) (lf 1157509776561881108) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 1108013059601661966) (lf 8389369941) (lf 8389369941)) (lf 9445881521099733975230)) (node (node (lf 122608365592731) (lf 8855419025868775440412) (lf 122608365592731) (lf 122608365592731)) (node (lf 516145) (lf 1126027460996972648) (lf 516145) (lf 516145)) (node (lf 1908965) (lf 945866977925742614) (lf 1908965) (lf 1908965)) (lf 3260715)) (node (node (lf 130303739125925) (lf 7600869298665473605672) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432077) (lf 97863917256712) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574799) (lf 1107975676206366756) (lf 69826572574799) (lf 69826572574799)) (lf 3285391)) (node (node (lf 103915996995733) (lf 7822320307239519846454) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415315) (lf 1044912086343532556) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371822294) (lf 9076707909254282559538) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7379400274593406222360)))) (node (node (node (node (lf 1946296333) (lf 6346436649659320827928) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258023) (lf 88520082333708) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 9224281840953506480140) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979451) (lf 8707908153360427843666) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1270046982769180699) (lf 9150296715071022415900) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124077) (lf 127554154201110) (lf 4094124077) (lf 4094124077)) (node (lf 6376054863) (lf 9224110708565712601108) (lf 6376054863) (lf 6376054863)) (lf 3482023)) (node (node (lf 98967590600869) (lf 6862972508620426952734) (lf 98967590600869) (lf 98967590600869)) (node (lf 9445588753034933305504) (lf 111055640576008) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803241) (lf 909811792090546202) (lf 136905372803241) (lf 136905372803241)) (lf 3375425)) (node (node (lf 34637770711055) (lf 7822320299542938452008) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448521) (lf 135247849963528) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 111058056986662) (lf 16577880243) (lf 16577880243)) (lf 3244411))) (node (node (node (lf 43433863667727) (lf 7379472332187444281368) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 137449758998536) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357961290) (lf 1107966880112607246) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372081034554964132026) (lf 9224480049914646020200) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025421) (lf 8043555121041219354652) (lf 33537051025421) (lf 33537051025421)) (node (lf 12684992669) (lf 1062939680670842916) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 7453286327881157722132) (lf 778321) (lf 778321)) (lf 3227927)) (node (node (lf 1044936280432255140) (lf 8855274911780210950174) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1712329) (lf 111055640641544) (lf 1712329) (lf 1712329)) (node (lf 68727060930605) (lf 765702099425345572) (lf 68727060930605) (lf 68727060930605)) (lf 3391821)) (node (node (lf 11879686289) (lf 7896107278036934131756) (lf 11879686289) (lf 11879686289)) (node (lf 133055538430163) (lf 666609718046916620) (lf 133055538430163) (lf 133055538430163)) (node (lf 134706483601589) (lf 1108015258624950310) (lf 134706483601589) (lf 134706483601589)) (lf 3539327))) (node (node (node (lf 29139004497941) (lf 7527109335172172431384) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1157540562351046668) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1044932977064558606) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345000124)) (node (node (lf 8117414157133615890572) (lf 8043618171436002656284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 1062942979205726250) (lf 12819325103) (lf 12819325103)) (node (lf 1810593) (lf 90167335747606) (lf 1810593) (lf 1810593)) (lf 3490077)) (node (node (lf 128655344124075) (lf 9150566932148176764958) (lf 128655344124075) (lf 128655344124075)) (node (lf 1679437) (lf 115454224154632) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 8707664933691781955620) (lf 139104396091565) (lf 139104396091565)) (lf 3359063)) (node (node (lf 133053390700723) (lf 8043708253324154880046) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704738771093) (lf 6272631652368769122316) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 8707809052178392956970) (lf 8523817079) (lf 8523817079)) (lf 8043564121643404345360))) (node (node (node (lf 47832447049751) (lf 9150548914451132366872) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276699) (lf 1157518572655034388) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 137447141654542) (lf 8389369885) (lf 8389369885)) (lf 1056895)) (node (node (lf 122058542678175) (lf 6346436652957855711262) (lf 122058542678175) (lf 122058542678175)) (node (lf 466993) (lf 76966753566728) (lf 466993) (lf 466993)) (node (lf 15906676901) (lf 1098989367538040854) (lf 15906676901) (lf 15906676901)) (lf 3391789)) (node (node (lf 130304007577765) (lf 9150395800859894513704) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 111058056986632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946281) (lf 909820588183601190) (lf 62129856946281) (lf 62129856946281)) (lf 3482023)) (node (node (lf 101716973625493) (lf 9298276005921082507318) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577716439) (lf 1107962482066243596) (lf 16577716439) (lf 16577716439)) (node (lf 1144050111280234678) (lf 8707908135768241799218) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 6198817661073102192664))))))
set_option maxRecDepth 524288 in
private def p25403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3c23e836501961d043bf86dc8947000400181090092003c00686c104c21a943da87470e36085c1118a63038e02dc025804504e6143c3608223044e128c312879b0f421a4434a86bd0e6e020c24f838b006233461af834e894719fc251866e985f1b041118217185e0294366868f0eea143c28587310a8d30be3608223038e09cc28786c10446085c113850b0e62151c3ba868f0d761e5c0418625093e2af633f866e84c31b5c38f826094c71a0423f830501961c84526c7ab0db11cc634285830dcf0c143be877f0e49183615581690dfe1c0c34d869f0e421b74130c6e70b65030e26380b701c60034024804b021201140018001000a183406181a1007a1cc410e80810d761af434786910eea1c2c399850b039e098404d83510e9b1d3401780310ea205d40bd8d708ea31d440c383731aa51d461b78dd48e9b1d4434086850a8d1cc605b800d021201143a682af000a011455e8a6300620d7c1a68a4d0e612b661eb83be94cf029436986950e6e0d42531c02f0062298c0ba836f1b99298e1b78d5a8e9b001405b8abd0e9a000c000812701021aec35e868f0d221dd4399850b0ea21e7e533834c8ea31cfc23f80cb0db21b7434d869f0ef61d042c183610a911cfe2a6854708fa0d842c1873f0f561dea2a2c7890f3d030e07184c70c1a02dc006800f008a0014360821d0e9a151415082af01861d440528a63157b00bc55e8d5f02f6354255ec18702ea3742531c045001e0034360821d0096143c2858a6300861a9c347877514d71534533c35f0061298e00080050702126453183e901061aec34787750a9a0d2c1b0838b14ce1cf2531c02f14c6295c6e74a6382ea357452bc34306751d46007800d0d82087402286cd0d9e1a3c34887750d521af4021808307020fa4285803114ae0d7c2a6474d95b22af439ac175005d1516007800d01c61b04113821d0c1a02dc024804b021201140018001000a16cc38f87210e4a1a9434d869f0ebe1b643be80cb0976130c239847908fa11fc2a28a6f0e9a0d3c39987350d221a4c35e87530ea2020a2a2c5450a9a020c3ba87990d751d36535802e8c1b02dc0228161005d16ce10b82230609131e05b80e3001a003c024804b0212000c0008005032e1b04109821d044e1d3426382fd04c60a9c15780c3029a1bc437986f70d1e1a4434a87750f0a1aa435e86d30086020c0528381093e0fa4287850b14c616cc668860d1782076c2cc859f185d2f065e08bb103fa2fa25e0c1fb03f22f02732c50309e133460228003000a00bc0188cd106760df46b64e638b3e13c26b6c3431ad933460c38cd1067537ce2cf81da99a30c841a18e3319a2082403a45b38b6616dc20383b1099e0fcc3b387b70ebd298e53185470696160c1c5877914cf1edc3a34a57867600c41be83431bfd131e3a6800f001a038c0cb86c1044e084c001800514ce097c138809b098e2b9452b4757876a1d5c2db86970f0d295e007800d032e1b041118217043a012402581090006000452b83050e3e1c84352869b0e8e1b6406584bb08fa398a263c00f001a065c36082270426000c00284c715cb075c0ef859f0b4635ec0fc8cd8898f003c00681970d82088c10b821d009204240018001000a131c6f980cb0db21a6c39083050d021a1455e818715ca053c2a38c158de2183e3cc8774898f003c00681970d82088c10b80b70092012c08480450006000401b835f098e032c36b86d90d4a1a6c3a38721060a130473144c786be065c3608223042e131a306cc1714aa30545db8be10b260f9428282090bae01dc306860f0125131e25d84c7060a1c7c35287471cc7065c0a786f30df21a4434b86a90e72010c1a7850f071537ce05b8045000a11f423f8a6314de29ac0a78e45069d29be1b7803094d737cc0c38d5a94cf1d34007800d01c6065c3608223042e089c024804b0212000c000814d0de61bdc34887770d521af436980430106029424f850f08e6032c36b86d90d4a1a6c3a3875f0e420e2c182843909920fca531c14f0de2293634787750a991d36007800d01c6065c3608223042e087405b80490212000c000800502c20aac3a680cb0db21a6c390830514c6293452b8a430a0a07e40924a63808a00ba52ec20902491d36071800d001e065c3608213043a089c10b82230e9a020c155800500020424024804b0976130c263847308f211f423f83050e3e1c8439286a50d361a7c3af86ff0efa15140b64751876a0fca2a2c50f0a16160c1f98545076a1dd43cc874e8e9b0aac0028003000204240248e6103d605840cb80b70096011435d86bd0d7e1a3c34886930eea1e1437987330ea21aac021850f0a16054c138809b0e9a032c36c86db0dba1a6c34e869f0e421d6c381830502da132434086830d0a16cc2a283cd06be0ed401b8a5714d6298c5378a5d14ce168c30583fd0bf51d3625d84c708fa0c141a7872907161a8c3a64e618e2a1c5c34d869d0e421b6c18286e7898e032a360c12901021b9c3bb86c09cbf0d4472ece4502a51bee0cb81528d331a6437d4e5b8f3a1aa272cc5a109e1395e3ce87509cab1e2439a4e5386de0cc2371c6e30de1028e05c80a29ca3073472683b49c9f1d943ab47558eee1d52726c7570eca1c42371c7990dc5392e0f281cc9c930f5c03a4e478eee1c3a722c6f91c871d9439c46f58f121bd2372c79d0dc9) (q (ReplayFast.packedGroup 6 0x1401882fd06de350a17ec0b7008a00bc01880c300061a3c1b782fd03f2329217ec50506de048c353824d00de01d456682fc8d1f0dbc34746bb8b4613c2353c36f1949024e087842301250d860f88361022e0efc1e087ff08261a4e0878092832b026c06180b701c600340228003000a00bc0188161032a053437986910d7a020c040821307d2109c1b7869308721a9c355c5a30b4a36ba353c3c103be076c6a28361856605f40fc81f1199e2a2454583608d27350c347859f0b46169470e83ef1c151a3e0ef81db056605f40fc81f119922a1c542836185020c7a0cac36f0329067e08582e101f106562138003000a06542778d7f0872328456c8d80832b109c0ca8439033e168c2d28de2833f13c4282854a832b376c6a985a304c1049e32384a28187065409380c3001a038c0cf83608cdf0d3c263ce550ea50d8600083608947029431486d50eca1e8a1b0c50f1825067e13784a2832b049c061800f001a038c2638001033e0d84071851109de19bc10e84a30d82097c0ca815e8cdf305c2cd8c1886c3038c26380c3024e067c337800f001a038c000800506c2087425180810d82097c35e8195034200f4348815f0e6614dc1a88c1c8cdf0034000800501360d84251c21d07db020435e86910e16073a1b0cbe11832141410bc53509e1067e007800d0002300c10e86c10342302a093c0050002000c05b84c7001e0034071851101860d841f6819f009204242518217034200f430681268c4b14dc2784127800206540068c1d0a6e057c12f80a50d9e1a4435e81268c1b0d44533873304be1a440ef86bd0426020210bc0050002000c05b8511042e128e276859f14d22f0c5f581f900ea01bc091841f04b2024a10bc00300021b0410982170446077c12f80a50daa1a5c3d1862909330abc5314361976a294c606836117bd0fb606180e30a22131c05b80030002001424c85110006000400283ed18662f145f68a6d06c3167c1b043ed801e00342888003000a0fb224ccbb5181e294c6068bdf0b460d860fc81db00ea01bc11582fd883e024a0cfc0c30a22109c0cf843b0002143c61584c11841067e04d84270186038c28884c70002067c21c82fd0002000c007800d0a2200141b083ed85120fcc572819504261b021b0cc330982308a17ecc0d0982301a0cfc0050002143c61682fd033e06541f942fd981e2f7c60285a30a66098628284f0833f038c287809500220034007800300020014360821305fa067c285838f181630b45328c2501f60a241a18932833f09840cf42fd983e2ee45f185a303f2076a130c53706b9067e6078c050a660d72061c00d01c6144426380b70092042402280c305fa06540d0819f007a0d8424c83ed00060004533835105421ccc39b86910d2a1af43d080830102085c1308a630d4a18943da867f094219ba1f6c1c7001a0424251835087d70fb41f584ce8947000c00087330e6e1a4434a86bd0da6128a24cc427087210f424c454b9aaa2b6464744998a220114002802f0a9612622d9c6910e660d322a5c17507e635ac6bd84c18b3a13021f9c53507e513061fe83c08933000c2608de31be2126465e44c18b4632ec56c8de0824f049c04044a3814a0204150827304c2127e3db871a86c302dc002802f00620d840ba836f1ac90fce144815e86c30dbc6eb42fd86c20abc17e80050002000c0848049098e003c00680e30d82183405b804b008a0fcc02186a70d521a3c34887750e66143c285879f016e1cfc25143f3893e109c07180c3098e02dc022800507020fcc2518387087210f4285800f001a1b041138213008a000c002802f006213042a5817502f635cc1fe8d668a970df46ef8cb91bd212662ce8ad8887f1a342b0849887e7127c1c08361055e0bf4239809b084e003c00680e30d82088c11382130186131c05b804b02120114001800507e61dd434786bb0f2e020c1f4850f0a1610fc21c843d098112661d381c10b1910fe24c838b0e8e1d243a586a50d361a7c3b387630f76133c33783eb0c4e10fa1f9c361055e0bf424f80050002000c0848049098e003c00680e30d8218341f9834b0a9913060178031098205d457282891af1130619d834306420eec6ee43f3800a000400181090092003c00686c10c1a012c287850b0e7d0d8624f8473000a000400181090092131c007800d01c61b043068223042e02dc531826101961a9436c86dd0e8e1d7c34d869f0e421d042d9868509921304007800d01c61b041138045000a0d8402186a70d561a3c34987750d7e020c2a383f30872128a1b0c68509921304007800d01c6012c0228001000a0d84366868f0eea152c01780310e9a05d40bd8abe8e9b0df456f46cd8d82089c35d80830a1e0fcc21c838a86c30d2c1b0449f800a000400181090092131c007800d01c61b0430680b70096011424f80430d4e1aa434786910eea1b3c39980a506a20a84287850b0e99128e01780310ea205d40bd836f1ac5127e1c080050002000c0848049098e003c00680e30d82183405b8045093e0a8415780a50d9a1b3c369868f0d221a543ba86bd0e6e020c1f4850b14d600bc018835f069e1d440ba817b1ada0cea24fc0050002000c0848049098e003c00680e30d82183411182170186012c53182610d4a1c6c3a387b5185e128c05286cf0da61a4434a86bd0e6e020c24f850f0716) (ReplayFast.packedGroup 6 0x82e04a810b0e7203e208ec19501c60254006800f009204240018001000a047411c830906221cfc147834b0542211c3ff8253049a20143d18806823b04740ca80c3016e038c008800d001e012408480450006000400286970eea1ce43ff880b10f2082c353802e84170c1c04a8c91191e082c13588050e8e2022353c095022e20143a386a710111d1e1538307058e0a5c16e8631100e206c11d8a628e73025439c809b0e8d1dd62768693083e108c1974697816e025439f87750ffe202c43c802f012a05340de8697030632441358c8e90f301c403785bf109e217e1908036909f045c15c820c8eeb02dc087808d0ebe00ba08ec195016e038c04a800d001e012408480030002001408e877506120c4439f828f0696211c3ff8253049a01bc402880703923242423c2a10472095412c824f120624143d1c1c905921e7e73081ea8eeb04740ca80b701c60254008800d008a000c00287751922323c64f826b005e0534183830b03161a3e296868e8eeb04740ca80b701c6004400780450eea00ba3cdc52d0f2f13cc2784775812a1dd4183830b03161e5c038876300dd1e5e349841f084a01d410684fb0ba2155427847758e7e1d7c038806f05721d8e1f2820c8ebf043c34984e3083e108c03a89090ea30ae40de831e829b1cfc1ef82b30299047605b8045023a00ba3a6c0cb0db61b7c34e86a10eb61ec41e686510816206c2e288188e93043c0464747861a03ec17584d3095a12dc349884f007a21e239fc10b01f11ce618680fb05c20bac26984b70d261aae430803d108d0f7e14783df01f205364048093126504760ca80c301c60254006800f0006060c08e814d06120c6414780f90d4e0d2e48382591011053608e817d0306038c04a800d001e053408b86ab0d7e02343ff80fb05c212b4413809b10650536001814d023a065406180e306961a9e651826b19411a5e2a5826b15022a0c18f434b8306025400680490212000c0008697058e0c3404686a706962024406880505ba0b8c23e82a7100e2074065823b0cfe1b0636f83050d421c9a1a5c30d01f60b8425684b710be218c1a588608d4f05841af800319421b041c38cac8d2f0a3c1ef80f9011a20221efc10b021e202208ec17d030602dc071809500220034007869706c2047408b83df0d7d1a5e0ff806f04b21a562828122823b02dc007800d00220254071819503061a9c34a814d02fa061c0b083610412045c08e86968e17123c33146bf8d5603e418f87ff09c61a4a355c10b021e1ffa34bc045016e00c41af809b054206540618095001e0124084837b0d7e0c3c33186ab04d60d3c39c86970df2053c0ce8d928d570c341638003000235f46c486ab09e218d40d382f1095a03ea35fc6a904d62b2c564831e8d532b14563831e829b05840ca80b701c60114001814d0d5229bc65a8cbf04d6029430681508d53065435f86a887bf0b9c1ef46bf808a02dc53746a9801e0034008809501c602dc0c186a701861aa2355c9b11316085453146a99afe09ac6c546a78d2a1aa4184831903fe03e40378259120d1a56147819f06120d8408b83df9212024c3ff414d8136060c0ca80c3016e0254008800d001e011401883df029a1a5435481ff049e01ba34ac2dd051d0f7e1b780031949053602280b70062030c3538045016e00c404d8427030e060c0ca809500220034007814d06e20da4299835d0d2a1aa4320864306320c6c0ff8663096a01d41ef84e88d2b0a3c184830f05c60d8431d82090cc5053602280b70062026c0ca80c3001a0584071837706f61a540a646a986c2045c4138093132105366bf8acd159e362c0a686f30d221aa435e8043010602041c083e9044236842fd85ff0676108433884e886c301bc1b080748d2b35fc0ce8d9e850324840498802832b030c05b80e3001a01140ca802f006205c40bd817902ea001414085a31a9d0a061af8003000a0a0410980810d7a1a44399836f1a860d3c21384390d2a327c6498a7b0a6a0a2432083bf07aa0f4433146958d2a2b646b546958a6a0a2432081dd0d12123c0fe86628503077c0ed827d0512327c5608ac30e7d06560ca80b701c600340018005050213b42cf85a30b4a1afc34a8d7b0d5635aa35fccd9199e1aae1f78083076e395c35e469583f201bc03a812304b20d82306c6d305fb1ddc37b4281832a030c05b80e3001a0bf435f860d001a011400282810426020435e86910de61ccc3858161029e34fa140c095001e01140ef81db04be067c05286d30d2a1bdc39b870b0562097c001800502c21aac0a68d59191e2adc55c82810e7f07cc18f46bf85fa065406180b701c6003435f860d807a183235fc00d008a000c35f821301021af434886cf0de61ccc052825f03ba07e43858161029e328235fc095001e011400181df03b6097c0cf81f903e2029436986950dee1cdc35f870b99a200da35fc2b104be05840be8117029a240416f854a8d5706d40de8900832b030c35f84390d5606521b0c41f0d25065635f8439032a00f404d8427016e038c04a83608d9b07e4037454b94fa29fc18f4361808a000c002802f006205841af83610a961b061a685b39c8a05421b0c04500620d7c017800d001e000c1b08213010216cc35e436183be076c0cf83608d7f030c05b804505fa00c42d186a786de368a347c4fd09e10bf606180b7008a))) (q (ReplayFast.packedGroup 6 0x7140db8801102e0a041528685007a203c04080d701ba11ac246849109262044406881b0b5e150c0b686550e061dfc3d740d7821a035c43e40818d0a0a940008005092a12a425a84af102a207440982d90af2251c04086bd0d221b3c04f814b0c4605a4336887f0df9251e11d85e5060a2af448cc71f10ff1edc3da487d873e13a420d80728f3b000c002867d0d0e1a24345881d1036206415485ab048607bc38a869b0e420c1416782d5013e0204367879d0d79214e15482430b56082a07cc0050002000c084804b0092003c0068011012a038c06183df021603e407d82eb096e211c3c48821007a20b2423c849007a219a3c4c30b0acd1d8e2f185e510fd066e14e823b03920c140cd81ea8e9b1eac38a46d190a600f443e4697908a00f442d4567868605122a5c843007a215a1f8c7f1007a1fe21efc10f011a1a4c20184d309b6138c20f8423084a106407d8909129a252c4a888910d06019c49585ad0486046408e847508ee251c4a982c3063e0374163802d12320a94105c1ef060a066e38a87ab0e41047634183cd0eb21a6c3b4878d099e0fc43024119837a06dc48c8281054a07bc38a87170d361a743908701060a066c0b440c381c60254006800f009204240018001000a047430d80c304720c24188873f02321ffc129824d100a201c15386bf06960a4c14a81c7029207ac38b8e610d3a0b44380880302d20554400411986220c2411c825504b2093c4238907120a240c1498295054e071c0a481eb0e2e398434e82d10e0224040b4815511fd030e08e80c301c60044006800f0092012c08480450006000410585670ffe04645d9880b000600041ef861b016e1d3403843df80060004002876307be07dc1588205101209bc5f043df8ebe200440580b707be07f40fc8071149e29fa1e5c753029b1e243684119801a082c07180110002000c02281090096003c08e85670ffe152c1858119027a011408480e30416159c0a64119800a000400181090092003400787ff0022202c187830b060e0b1c30d8805054e04640a385231032090c24c8e6103de206c2d385ad0cbe122c4084119801a20141878307016e0114017800d001e1ffc08c80111016186c04a81090006000434b83311ca60f2c1bd83af0876119c40a4697808a02dc00680110d2e202a3a6c30f06160c1c1f183e50e9a197c157881a8ec702dc037454b801a082c008880b001e1ffc30d80b7008a000c002854b029a290c3b182b9005d290e05b8071016e1a5e1908030829b1ffc05b814c8a97003400787ff0c36011400180050a9601bc3b1802f02f20acc34b8c8e8ec729e453d831f037a071401b8801102e0dec1be8c970cc21d8a2a5c735005e06f40c1806f0c3602542a582950d2f09c44044567816e043c0468693083e108c34b807512120c2c2b3814d1363051c385c4f7065d053608b802e823b030c0718095001a003c0018001000a04740a683090e7e02dc4d887ff04a61c2a4d8c25504b21a545ee47638a7e206a3a6c3e306420f94406847d01961b7434f874106ca14ec331881b0a7a205c1d585210b2105360028001000604240258049001e003400880c3023a082c0a6830b060e02dc07185670ffe202c4d888010f460aac5358763178a2ec4521820f0b4e29f440884790e9929f628288010642173c406881b0a862ef429685708ec702dc3d180710ec6046c53e4a7f85560f8c190880d08fa032c36e869f0e0605b429d85430cc6206a53ec801028a30041908521101a205c2a0887917f129ae5ee81f9176526c6006820b01c6003c0028001000604240258011023a0124061814d0ace1ffc4d8811717b926c6006820b01c6001400080030212012c0078011023a0124061814d0ace02dc385c06f1765159e18680b7011a1a4c201841f0846109420c8075121225344a5895108f21a0c2b3891905561c2a2b3c30b060e045c0c9832f0ace0caa0a6c0e302990f7e155880b07be05240b487030d3e1b74065847908fa29ac40843258a4618620a6c0b70d2e1ffc405814d10021e8c1928bb30556202c05b8071136205240b487030d3e1b74065847d14d70c8440649b187be0ac41028a6b10110f7e04a89b107bd29ae5ef826b17c126c65f7826b17e10c963d18bb3100201c40fc81f7149e292c5f6831f06420c940e2880d102e15045f288798a5a15b23d1c06f17621dd62828124829b06f40a6875f00de29145d88a4102e60c7a3afc1bd0572045c3a3ca4f14960c7a0a6c1bd012a1d7c0378747176a2edc135814c8ebf06f415c811703111d1e0378bc5148a29042d1831f0566077234bc0b70d261a5c201841f0846109420c8919129a252c4a882ab08f21a0c385c0cb0db21b6c34d869d0ed21d6c1f583c68d7f0a9c3d143cb854e061c190881108f2032c36d869d0eb60f2c2d385af0e16206a353c10f0d26138c18f41958f221c5a08ec195016e038c04a8011001a003c024804500060004002811d005e00c40ba86a706121cfc35f87ff1016094c126806f100e324464f82210a6a0c8c64e87398b3613c235fc10904b2211c483890902aa240401e833512191a9e05b8045005e05d40bc8171012a082c353830d061e1afc09e87fe8d7f02dc017817502f205ec0b8808d0d261dd426d841f0846109403a8909109e051c27a85d1042e1982353c13d0d7d1a5e087875f0119) (q (ReplayFast.packedGroup 6 0x440068045000600040028751005e1bfc33f878f0d7a21d237fc0050002000c024800d0022020404180e10eb61cfc08586ff01fd1b0608486d107e21a5c06282d5042a1b023cec523064a185c2dd85fe8eb7042c07f84b9096e12cc26b84d3092a042402282b1063e06f40db802f108e1b441f886bd0eb60aac06286d70db21b74352869b0d3e1ed4390870302d205243ce869703a208c4148859b0bed1e7616a8763157a0c140ce823f10a11d6e41e803d10811af629183250c2e169c2dd8bc1045e17fa070c10b01fe12e425984ad092a020c040800d001e012c08480030002001435e878f01c2208c3f78837106620c4153875a8f1f19fc34188828edf09b40e7475b88e6031420383b08e631a8c3b940e1800a0004001804501061cfc08580ff09ae038437fc4ad01651af608580ff097212cc25684d709a2125408486bd10461fbc41d883310620a9c062867f08e61b5c36c82250d4a1a6c41787610ed20fac220861b0c4618744138839056e1b3e2e1865e8d7b042c07f84ad09ae1cfc02280e1016518c633f83ed90b2215437e885c81c3042c04f81bd05660c7a04fc02f0f45020e08580e1010200440078049009604240018001000a020c11c830906220c5c18d825504b2093c12e873f01fe125426884d3095a12cc25b84b9011e0fb404f80a700d218c435e86fd1316262411289868d7b265c4cc8225132918c64be8979044a25ea04fc00f07da027c05943ed8cfe1a0c4da409f84be0204006800f0092012c08480030002001404f863107da031445988a9115622dc20380f90b56169c45c865f051a06a21f6c003000a1b6436d869b0d3a1c8438b83050d7a07ac10d83ec8d7b260416a89728c6318c445482a505362292348c69d0f1d18c6153897d12fe25ec23984070a87031c1d8c4cf0db21eac3b4409f8212027c1d882a7018a1b6436d869b0d3a1c8438b830503d6086c4c782d912d50ec6458803d114d027e4b4803d12ed020e085808d0d26100c26984db09c6107c2118425083203ec07f82c705c20b9c17582ef013e02a403383b1078e020c33f86831439020e2a1846d010627b40cd89f88a8727bc0cd89fa878f28644f589f70d06066a1d8ca070d0628045018a05044b11b4041409f858e027c4c889a5130622bc1508683047e052e36080c4813f01d418582c7013e231446788ed11d6235433f823f1362045c45e829f02960c140b4872101871eac37f409f86160c1c04f80c50db21b6c36e869b0d3a1a7c3b4875b0e0604f408b8209018611e41e383cd076208940b681690a76052c33189db0b522772112c9bf044a27021d8ca03140e089634183ea818726f450089d5029605a204fc30b05420aac3ac89b88107125c1d840818212012c024800f001a004407180c301020254184873f044a1ffc12d8819000a000c1298805049a201c34186fd013e1b3c34886bd0106101c1a5880b0fda0c6c18c8311047201142a180f90b4e16b42d5881110361234331865f01ba18c40ed828f02f61c5619080328dfb0b240cd45438212012c024800f001a004407180c301020254184873f044a1ffc129880510160a9414e8801069611ae18b830905361bf4401429b82aa068a112c319062208e404a8003000a095412c824f04ba2214484890512062454211808f00d2243c2d6840b01f20a9414e88ff013e1d0c367890b0d2211d435e811d010503e634181ef0e2a1a6c390878d060a0894302408181c600340028001000604240258049001e004404a80c307be03e43ff808110160a6c2a1830b058e202c084803d05020b941768807103a051428985210a46205c40c8577047e1cc214dc0050002000c084804b0092003c0068011012a038c06183df01f211ac04087ff06161d64400880b053e0a6a3acc11702791d0e0868491005a0372235c0050002000c084804b0092003c0068011012a038c06183df01f211ac40243b1880a0ec426783c70e031da4350c7ab0eb1124e350876f099d11ae04080e3001a001400080030212012c024800f0022025406183df01f2202c2358701058e0b941768807103a19fc0cd446b800a0004001810900960124007800d0022025407180c307be03e440580810537202416f87008103038c00680050002000c084804b0092003c008809501860f7c07c87ed021a202c3ff8081057611ac06d848d0922124c14d880d1036200406bc2ad01ad11ae071800d000a00040018109009601240078011012a030c1ef80f90fda020415d810d10161ffc036881105362004235831f036e1c0614086fd807a150e19a880e88d71a24345868d1036206440b8477055a16a4205853f079a05b43ad87910e010a6e0de875f022e00b40a3851b066102060028001000604240258049001e0034008809501c6030c1ef80f910161ffc3f688050f3a02042a1829b06260afc16188011036035c4068321102216bc3ba814719360c8c2354543821a036c18f8491092606f4406881b10020aa406b408181c600340028001000604240258049001e004404a80c307be03e4402880b0ffe1fb4040829b06260afc16180d51002206c06b880d06420c8c40881250b5e051c5f4846b8a46176a06bc47b0a8605b41b287050ee21d0a040c1090092003407180c3000a0004001804b001e004404a83df01f220143ce87ed021a202c3ff831f037a) (ReplayFast.packedGroup 6 0x9341298317061208e40848045190e2ebc39a8c891916068c0cb83eb0fe2210c10e8223054e1e7a0b4c09f04b2094c037409f81060204008800d001e012c08480030002027c0b48829121222bc34980f10806107c212899f134a11e4341854282d3027c041800d001e024c3ff80c78076085204fc083010200440068049021201140018001000a027c063854b10161fdc01c80ef10920bb43558a45176229040b4830704e905a60db8169063e20fc0b981a285db1fdc03786ab0d7a0c1c18782ed05be0b9431846bd82d21d7c41f46ab836e00bc05686a585be0a6a34bc4a909d117f620d83e68bcb06f42f243f1895215041f845e5822e0ae4271454b813e020c008800d0503152c14085c7866a11022ddc3530721135e3fc885710c2135c42d45918fda201c40484d71009159e3468590850300f401d82808a9706dc2b345418902120c19844e394f629e418f449585da0b7c17285c68883203c01c884a81c31c8418240c7813e020c0408011001a012408480030002001406382c7060e0c3c070880b0072212413ac2ed05be0b9431885c681c31e24063c09f01060204008800d009204240018001000a031c40587f7007221240db827502d220fc08b8aaf01c105a60db82ab018a1b7434f870302d205240d4427580de29d46438a77175e141418f811b83060492063c09f0106020400680450006000400280c7023609d21f8c39f068213a208dc04500e2046c5238a49179e08140fc831f17aa06dc5e8822f043a0fae40380391089046e1f5811b155d0fae070885e84eb29d453b8baf0ea200ba08dc11710bd038608b8aad0ea1031e0378a75190e29dc5d7802f037a060c18f409f8d26107c211809f06161c2c1978505028d02a61dd83bd0b42119204fc6930846107c27184e109b6043c0468083010200440228001000a027c03a8751005e02a40db80a7015e0cbc19584fd06a60dfa054c10f011a1a4c20f807501521a9a04fc6930846107c271810f011a011404f40a9856202b2053c0a7007a00ec49040a7929200e44e9409f80ea1d440178bcf02360cba041c081002200340078049009604240018001000a042c04180a904720c2439f80ff092a12b425984b70972027c05380c7105220ec4198831104e19fc167862301c2094412588371046178414e866b047f246418240e1907619fc4188225105e188c16788250bca1bf433588230f6a095c35288370ece101c19084cf08de20aa063c3170612094c126825b0f1e06ac084854b0d2e1bf4355409f82160c2407f84b9096612b4268849506360c44084809f0fde20ec41988310cfe11cc11280c7105e1b5c36c86a50d361d843b484cf07d6101c22088370c3618743678838813f042c18480ff097212dc256873f04720114129824d04b61e3c0708253062e0c24059829b013d038608486d107e2152c34b82a705aa1b043cf40a981060044006800f01c20bac0548829104200f410ac335105902a610a80e105de0bac17382e1061e0c2c18382c70106042c008800d0092012c08480030002001413a84b701f602a419a887510ba212442c85c710da19fc311849b0b76150427484030bfa21c42f1823f101a19ac3da86a50e3e1e2c1828605053e169c427883e8bfb107420b8869044a21aa2a0c49b0cfe0e841ce886f10ca15e4237866d0f6a1a9439e877906ca160c2a08513107e045c0a345bb891a12441954275801a020c07082eb00221e24423421581c20bbc17582e705c20c3c163808302160204008800d001e01240848003000216ec41487ef1076209c41288210cfe0a8401e80c5105a1b5c36c84b7073e1a9434d871b0e420c1411f8215106e09d421086230c3e13a44198485107116ee07082ef05ce0b841878307058e020c0408011001a01240848003000216ec318833505de0bac17382e1061e0c2c16385fc8c631fdc43a885d10b219fc15080c50dae1b64352869b0e361c84182823f042a21c413a861b0c46187c43688730b8a121432f45fd8212011434b88470da21aac1f8867f0542031436086d90d361c84182823f0bfa148c0a38117005e1084192820903f62eda2fec87b007a21422ddc0e105de0bac17382e10106004400680490212000c00080050b760cd42e3c63110e916ee08486970d560fc42a584d784761afa070c08302160044006800f0092012c084804500060004002873f01fe134426984d7095a12cc25b84b901c2029c37f82bb063e16ec414883b106620c4416867f044a00f4417882100da06d438a80de8b770aec18f80450ea206dc42385fd0b7608bc0e985f7046916ee35e83250066171c2e285bb06de0df431e81590ec714e427845fd836e1aac36882bb0d2e1e743b1880d102e03342fe8c17043a2ffa40bc5fd19820874658480d83be2b942cc85a30c46187c32f88808dff042437f88231076209c33f86fd0eb620923d1c59f03b91bfe3d1867f0f1e1bfc43a47a382121e8c3ad83ec8f4704242b381b70a961aac37e86970eb708bc0ee859f04691bfe29183250c2e164c2ff81dd045d038608580ff097212cc25684d709a212540418081001a003c02581090006000407086ff0fde20ec41988310cfe11cc11280c7105e1b5c36c86a50d361d843b484cf07d6101c22088370c36188c30e85c9104e20e4158865e8dff038408580ff097212cc26b84d30106)))) (q (q (ReplayFast.packedGroup 6 0x270a01fc69f0fae00fc3ef469f807600f4492469d820a0184122808a8d3700640d78025061d16f62de85cb09e11a5e0df80568cfb0e9424184e88b071a142c146318b9e122c32f45e58d12095c2e2861481bf043406f45db855e194a2eac4fd0659171e26884d506fd16ee2b482808b5b0424013847d0195164608282ab004a032a1ecc59707b20efa152c2490822133c15280868ae71a34345831b86860c6a123c247026d15be030847904e9152e3b886b68a8706cc1cd804e89af11641ad449587ca0cba235c593088313d427844238a062972203c47f058619543d884038ee21b7a1f6c59309e10fae28084f0879b0f3447e88e7013a228a1e6c3cd128a026450b43df8dce16121e6c09b012e258a1e3c50506610ec6282832e86a7041c23f805f05850d2e3bf86ea84eb041c13a43398f221b12191c72306090c6e27b8524861f041c045805305db1b143c886b285a31edc38c42c78ee21b22161c2af019503e62d580f8855b133c152c6c50f221daa14dc69f0d690a0627e833084eb022c10a80ca84770ecc72681ca8473140c091414b87ca052a112c4f706860cb2111c6a30d71085636c87ab0d85082e34f877c83d715cc275856e8337176c27685d482d31a8c377414b8a020cc208ec1b30736161207cc2a90ca903c6157847f0c1219543c680ef8f561ea2063c3c90d421e32062c5a509e102a635186ca813f16940ef408d8b460a2c0ef4083851602b2040c437076901a628f861880cf06f43ac404b80960a8c14f88c0809722ec15688e480930ec406540458022003400780490096000c00280830102019c034808d00d2093404f8045007602a442c819b10cd02a60548335066e21da054c24d00fe0cd442d404584b609341298317047204244058805100e206434186fd06960114408840b0b5a03e415286a51001011612d8819008a101c19b8812808b123412d8819049a201c129880506360c5c18883090472042402280a908d620040d182a5051a03e42d385ab0cbe206a054c48d049a094c188810d01ba085419081550065027e126806904460fac220809f007201fc42483331099027e034880b0446171a034c31b062e0c2411c810d0212095412c824f04ba027c06280f1007602a44ba8983134a01fc34189a10dfa10644c8808f00d2267c20585ad01f20a9414d896481530974127825904aa0c6c11c810d0846023c03480c7073e02a4077833312f626bc4d589ad0d06102c2d6846d023103be03f898b12e6261c4c6846d081616b408e40c7862e0c2411c89a912ee26144d38683081616b437e80f913260a9414d8966818b0974127825904aa0c5c1848239021a24244818905122a108c341808f0dfa01a41a5890f081616b407c82a5053623fa04fc09f121200e44b6409f813e04340848423011e01a4062803912d601fc1998970818b0e7c0548915121e244c1998683044a244204fc09f007200ec4b7409f920200f448640678102020c008800d001e012c001809f00ce02363ff80c71051019e0868109011a1a4c049806700d2100c26984e1084a10644848975133e26944d0803b0b5a1a0c1218225133a04744d184750b76266a04fc081021a020c008800d001e01240258109008a000c0008005013e05a4405803901de03c401d884910ce06dc06282bb02960c7c1728859033701fc19c886a829719f4344868b10e621c40cd806d029621a20cdc68d10de1a24439830f148a179441f80330a7e0df454740c5836e043442a8495018a0c7c33e86890d1621cc4298870818b0ad416188730d0203141f64169800a0004001804b0092003c00680110106020404f82808297102c2d484770233133c38083cc8157133c335887f0ecd02a608684870d2d029e1f28072813f0434084808d0d26024c03380690806134c26d84e1084a106404f803901de029c0db8119018a02a4055823b048627f2062c2e50eb502ae05480ab018a1a0c50d807f13f9046615a82df0d4d03160cd83c7053a27f42d6820a815727c403f8a028153279403f89ec814f042405389d513ae27144ed85ad04861a0c08e822508ea27644e88353015203341bf84fd065d02a60548460813f1a4c20c8425021a02340348067012602dc4a6894b07be24ac4a885ad019e090c3418119044a1a9c4a782c7015624cc14e820a8103020c0408011001a003c02481090006000404f8239018a052c4148909115e095412e80ef12ea09d44d2414b8472094c12c825b10aa202c3fb82ed10e1031604f8317061208e40418081001a003c0248109000600040028169018a1ffc3f7803901de00ec410882d03d6052c15082ab104e0a6c40f41eb873e0c6c18b86830d0a20dc41a851d0b1d031611c810904aa093c12e80c501de00ec19a81ea843713e4091421586220c2414782950b46076a0f5c977135209d445840c5910a240c48a8905054e1a0c06286d90db61a6c34e87210e2e0c1410d81ea82d3027c18d8319062e0c2411c8083010200340248109000600040028253049a096412d8169042a0b441918bb10a0a04940d181550162135c2c8432384b20934129831b06320424022802f0062150c0aa80b10b220c8c26bc03b07e2135a2a1c3170612068a168c10907d6150c01c82d10fda201413a88188a87200c3f8884310a20bb60778275854e1a0c0a54223807a00ec401421584b2) (q (ReplayFast.packedGroup 6 0x106c2548481073e0c7a20ac4a7082921ae0ba881710ca21ac092474b886e1d2a438c8010ca121b60ae815b0242049443382b110d921ae158886a90df14dc42a815b10db0b7c435c1b7053121a624680de90cf0494129812090cb05d440b825302490eae1d5858e90c3122418f40d5840a035242fc1210572048a42ec39d072112d625a867890b712d433d44e98a46051a22bc4570ec10ace0af82b302b5105620a84e88fe309443f886190bd6203242cc36b06820c7a42bc24d10a5215629b815c90a706f4159829890a3093414c46cd821a043c366484f821a043c038484d8b4a0ef20ddc3a10376163a257c4af063d0afe15f80da80af015c0dc815a8f5309443bc86190bd61e6a20bc4170c2d0ee620983b90801132e26184c90996187c16787a8864b096c19240c988fe03bc52680c30ca60324138816a8487090c2d586048fef0db43fb4849858215a4330451b8a3613c2423c4410cc5035606a806e842b0854043484386fa0cb2420c15b05be057241fc48309120efa3c7c035006206fc02c43d387a61df603a807104aa1a4a2b9c5730f1d1dc62b987708e5315cc39447418ae61d023b5c5730ef91c662b9876a8cfb15cc38c44e98ae619f21f8c57307e10c7e2b984e8853315cc18f4297852e0c1c14c483d9046258241dc09911c920e619a832c8f0f393c3c348378b4a0f02055c4a505b602aa31cc63901591fee44c80790ff51fce446807b0fe520d62cd8216906723bc4aa8097141120c622d80ae905f221c48d809b122d20b623f80ca905716940ee482984e2054a413c3d70661200e29a88029047285404b88fa904309b417e481f8d221b122d9c5b3069d207606680348d571aac021407d927624bc03e8808903718744a2481986de0d6240bc1750241204e2ee866a9023045c0c5434d9cba0d3231fc63f0699203e35286f6901b13ec27848078a6205ec0ad480589fe13c2400c0ef0d2d15ce2b9880510022bca402c50710090ede21b83b6900b142c56b4803851a057a400c50f15a51ffe143815e8ff314bc1b983588fef14bc1ac47f184a2185a06cc0d901ba0aec03947ef890211923f0c2bf031d1f7e20d841306751ede1a0832e8f6b168422d83be8e5b09ac39647ab95422a7c18f473b8b2a1cea3d4c6510f4303bc070479f990a000c5a1479d8a46175a3ccc4f909e11e4622d87608f1f0ae40da831e8f1b297c52d831e8f1707042c647898c9611c435c423f847e19a23c2c25302891cee0fd81da840304ec10082388e0f1c8437c87110e0d18fe31f873a8eff09ac17e477d8b420efc1de83f50ed518ee321863b056e198a3bcc2510c291dde11081ce846f06b40e64233846e0c24119477387a60efa3b8c5a107ae0ef41df832b07ea0cfc3b5476d84b618523b5c445089a13a23b4c6410cc60c1c33d4767801632b23b2c3d507791d862d083c08cdf19bc1db475f874e16323acc28b0ddd1d461d0858c8e970d443a1c4c707691d06057810d01a613a2220c59508811aae35586f88d3314443a0463f8d32053a31ec63f09de18f23a0c7310a1a1cfe0028b648e7b0e7419647318a1a3522397c005160d1cb610f82fc8e571b7c182472989ee1c2c1968413091213a2393c5290a4a096c392c4170c291b8e371814e8e4713dc27847219c9e390c38fc439069e0ed438ec35f07860f1a38cc27b0e311c6e1d480588e330a1418f4717840a049238ac62d09e1072e0e585b50e131b2c384471386f60cc2387c2e701fd0fae2ca83ea8e0f09ac0e681510e0707840b081248e03124c3de46ff8b460a2c0ee46fd8b2a3992377c0cd01651bae36c873a8dd3033403a46a384161b22082c2d5128d012608280488d370e6434d42a58af61a8a083c1070549101e082840681e31a04078469d820a298a2b7c40d0add126608284988d17103434e45db8d02176a07cc68301f10b0e08282c280d31a2c034466d849a08ba192c68b0649182634186088c0f1a0c30340c9820a0322065c105019519ae33f866a8cd319fc336464f8cfe19a2302c6830c090426340864e80a70424029404f8212013a2c2c6850b09022e083808a810f041c0434089820e0222328c6810ca1195634086548c9b1a0432646538d02194a2c0c6850b011b9e39587068dc31dc439746df8ee21b8236cc71d0e251b563b286d48daf1dfc3a546d38efe1d02368c7910e591b3e3bb86d28d971e643c244cf8ee6133a364c76d099d1b163b584ce8d2f1da426746898ece133a182c7270609040e392830481e7040c07940518212014207ac10301e918c634486308d1b044434b45438212150a08ec6850239019e12980668d0f094c42740558222015202cc11100b1036e08680da80af044402b40d9821a036206ec10d01b903fe08580fe8b1f1a342c7458d8d1a16322c5c68d0b1516263468588811f043c0474091821e0242331c6890cc5186634586188cf71a1c33d46178d16185a30ac68b0c29184e345861281f7042c07d40fd821603f233cc6870cf119de34386768cc31a24330465f8d12197a32ec6890cb9196e344865a8d830afc3a146bf8f221ba235ec1cf035a054235cc305099e1cc439446b78e3e0c1235ac3050e561ca217ec1cf02a606b617e870e834f069c18581ac8d5b14c40bd815c8d571d9435646a78c8e16c2352c7770f411a8e2bb87e10076249a34fc9bb0c3e) (ReplayFast.packedGroup 6 0x7bc0d9822883df065404b82d10222042c3eb82a10e561a7c27281010d6a0c8c18287b30672152c3dc894f03de24b4139895f064a169c2e28815093f19444b04273832a025c08581ef125a1cac08887d702020b44150832306720c142a587b9129e22bc4ae86b7093e1ad43d9831509be09cc33185cf0d0e25620f7c101032a025c16882a106460ce4395805f03de022a343c061001a022a139c1950542025c34f810b021a0c5418e881512c2176c32885ab0a7e169c496882f0d0e045c0e3818b029209ca457c4e7063a14842b347b980320e64324c08b09d302e402942d182161a14341895d1236257a114c58d12b907be0ca810b012e1cac088800d0fad065639583190222042c080810d062a137c18e810f11361f34166822911f6198c2d382d10b8a170c465807711e60a741208065081a288432288b5123623dc0d983230672065404581ef0032044c27488e88c8b005c0d888af01150b4626f8315021a08a447d86610cc61654085889b059a1cac273831d11f2092420882d10ace23dc322862f0c920a7446585cd09e1192608681110f9a06cc20882490d06169c08086b50f2a1454304413f8dfa04fa322c10d02221f3418e84e7045223ec39588f904921044168856711ee06cc34184df062a198433185950216226c166869f0202190c1e68535094a102c13186b50f7e181e2ef866a88172b8456d857f15b90b4608688f90d06137c18a86610cc616542d3810b11360b3408887cd0202139c18e851309ea18242c6879511ee06cc35a829f053a22fc465823f0c8614d44088526847f1364186862f08d619ea114c10b021a226c16681110f9a1cac27382a3045223e41248411047e0b44289840b0c8a18f420882490d021364080830d0d6a1e5430342d18c8a0924208823f0c7a1a0408681110f9a136408084e7063a0c342b388f703661ad43ca82d10c0f181c2ee867a85a3043418e84e70ace145447b423f8d02043408887cd0216226c34f84d90202139c18e830d15f20b4433b83cd094a1924289856711ee06cc2bf823e8c93042c086889b094a1a0408887cd0202193c47b81b307361ad435c87950c921822327c4e7063a1632168c681021a04443e6810109ce177416885130c0e1e5435a840b835e06cc45f878b11ed0b462ee869f15f21a0408681110f9a042c08084e7063a159c57b88f70366145c29e86b511d220cc3ca840b064223ca114c2a30d021914085810d11360b3408887cd0e561a7c27283190202139c18e82290c7a0f3457c82d10ace185c30c8af711ee17742d3857f0366193c3dc87bf01de1ad4328824108ee232c4a3c5c911e50b4634f810d02221f3451f8019002e23a429188b484531364186867b05461a04322810b021a226c16681110f9a1cac34f810109ce0c742ee85e70bde234c03c823d155619042c6853511ee2a5c0d9826b0d6e0b44114469f89b20c3430d86790d3d2516088810b0f9e06cc49f492b821604344a0809911c51cb6085810d0e591fd6085810d021e1fd404c8808924f150c05c8086924323e404b895e902b025c23f89608e57042c086810f102a025c3fe47018d060924208881f0c0d1a7e26f83150c361984088810b021a139c1e6891910761f9c3958701035e06cc34f878b14211c0608688df09be0c5430d8661142a11fc157810b127a129416d810f10c604443f3867f0202139c18e87010d6a1efc55e85dd124228442b385df142614745028399081e1ae2490c1010d6a1e0c087886302221f9c27283190736229435c85130822185c5094701821624f425282db021e218c08887e70cfe139418c8101048a08f41248241133227cc50989e9123628441cd89210c2e24242ee85f1141a2af450784050e01248628985230b0628143c0840f0925246e273831d0a3e159a395c10b021a0f3426f83150c36198448c883b09ce0c742c68575142103d603c823d0e5603d248cc10b021a188c30f883c9077042c086861d0e5b20ec4a1419983321cb248bc36f10320d6c1f8832c922b092c11a4911836a064a487c487057d243613c81dc81230954035841f0121102e20585a90c09242e24380dc9213095c2e4861892070f6c1f0831e8083396c02049018b3614b432146ab8d56054a47fc35b073a0d7232bc52d0b2a195c32048fd8742163a413c505104d214614381f903ae077427784ed0ffe057409181b505ca05cc42848ed850e215225cc4b90ced23ae0ee824b03bd239e1b7835690db14c427f886c90af0b7409288570471233e3fb84a906b523161a184f70a5123060fd8238917b0c7418681aa91730c5418e818b116d1d5e3238756916f0444086802e916704440868030916329c42878a728ba7182c2e948af86720c8a10ac2f305ea085406548ab855e1942454c017144d229e0c381248fab07e410d40df890e037a3e2c7d500f21f120c8cacd044e2a720c6c18d06260642452c1b30736160a176c249082202241768050914709340db8144910f0924302418388760ed20bfc18502fe0a620bec17d03060a62318c2bd0c61220e29987388b7716ec0cd4881878601c243ec3ad00b103f617784b901f921060ba815b02ba2104435487b884210741d848778a6e0b9416e815e90eb18f432185950cc521be282853710ce0494090815d056221ba439c2b702b9106e29b83c786b214141e3835b065a))) (q (q (ReplayFast.packedGroup 6 0x14c2a587810b0615e40d5891e858f042c08887cf021a223c0138321126907be273831d03dd0b0e08581110f9e139c18e839b073224fc49981ef8a3a159a0cac0ab0216043409f888f08e604443e787f50202139c18e84930d2e133c3d886ed149a088c0548195127e159c48d851d120e24cc0d882450f710656055810b021a04fc447847302221f3c3fa869f09ca0c6418a84df0afa06cc0ca85a70cc6186439685130bb614f429f8935105e07bc49c82c3125209043dc832112650b0e085810d111e0abc08887cf06320c54161801d105a014c02d80170422045c48342c3862a0c740c984f9022e0c8429441ef821604443e7810d111e0c5418e80610b5e0b0c494801d0326044c08b8907002e091409b4195821604443e7810d111e0c5426f88ab1286198c2e185c5127224a41208686827f02ac3fa811102160404086831509be043c04c849d0f9606541e6867f0c9e23841cd813f0cc2198c43a85a70a6607bc49585c30b8a236c464807708da10340328697150a1a8421c83c883df043405580990c9e238424e810b032a0f3433f81110f960e6c26f8315027e198c2d3866110ea14cc3fa8249082213ac0f7851502022bb4304842b103d07be3008111021a1f2c470839b0202144c29286090f26124c237846d11ae0c8446d413f8222043405580990f96193c470839b0366042c0ca83cd0cfe04fc24e87f50d3e0404396863d08e22be457d857f15ee07bc495824908221ae4249864b0f2618220f7c111021a1f2c51f8019002e235429188ac832b0434055809909ce0c740ca858d11c1065609f80ab01321364086830d0cf619e42ee859b03de24ac163847111ca18bc0ca42c781561fd420882490222043404c87cb073606cc342813f093a040418a84df063a1c0435c84930a321e4c45686050b4e198c396864100960aa429a8811119107be26c830d0cf6044408680990f960e6c0d98685093a1fd418c8101062a137c18e82730696233446e8079047a2a8c2048aa50afe1eac3058663154e1e243964195821a0c5426f847108da239446d85bd0cc504fe088810d015602643e587f502160bdc16d80e901ca0b5c16983cd11862334327827311c224ac1cd82ed002e04fc45640ab832a139c18e80ab0b1a2842055c10f032a218c0558a13082209242f6810d11be04443f3810b127a040418a84df063a06cc1cd80b910461984331859503de02f415382ab017602fc4f489bb061e173400b8999022e085c0c541ef821e218c08887e7021624f408682db01d2039416b82d3079a0bb44e789f3047e005c4518998817b07bc1cd81b30d720c1405e80c10a960b1c2a180e3010d07be0d981ee817306cc2088249055e02e40f7c0ed01d6039c182854b058e249a05cc2af08fe0e6c0d9841104921ae426780e901ca088c2a180b9020d02ae2f68195021e218c08688df02221f9c085893d0d3e139418c8101062a137c33381ef048a08f4120899913e627a448d827314220f341cd84a50d16198c30a832510461774502847f081e02aa345c10f10c6043446f810b127a04042d385c90b8a28344118479081a21c22f6c195021624f434f810d062a139c26f831d0d0a19fc3408a2514220f34411862f108e159a0f7c195115e199c0f7810f10c6043446f81110fce042c49e869f09ca0c64080831509be0c7418280e10646152c163864501de1afc50286b71332005c3458a0d0bda198c30c88230a26147423f85db026e2844089839b0a7e014c4dd801d03251ade0ca88af0cce07bc08887e70d3e246c35b839b142122be085893d021a0b6c16983cd04e627ca333c10d032a237c085893d062a137c15382af13d2199c41146b7821e218c08688df02221f9c085893d09ca040418280e1058e03bc3228a05064a17b45068479081a018435c80e7010d1916163854b081e1ee22f6c5a70b86208c23f865083df04443f381b10366266448d8a10832b1a7c088810b020204343958195012e0a843eb81ef097a1324261840d0812103c208895912b6253c4af824706960f3424f84e90d6a06c40d98913115e2572274c4e5021609141208913125a1724192449f89ca0c6408587bf0f6619ac2ee86150b4e170c24f434b89b20c342f6867a848f042c08682c9059e24c4114c273079907be0858195012e04443eb82a10e560c64080810d062a07bc48980170362091411483cd0c9e2574342839b05a20b24498827312be14641a5830f00a6016c02f86b3125a1a4435f8609048e169c0898210869709140d880170216043418a831d003a009405c882f0116064c36381130696091a168c2450362005c18286450a9613a2114c72b048a044408580970fae06c400b82a10202139c18e867f059e191418280b90a96014c1cd822883df042c0ca809702221f5c395869f0202043418a84df05a207bc17a823d04920904498895f125a246c4ae839b04e60f342f785dd0be2256c250866b0f7a124c40a86678b8a198a2f7c10b021a025c13983cd02221f5c1cd82a109ca0c6408085e50c2e1de440a89610c7a144c2d38afd0ca21ebc3d8820b0926199c452427389b20c342f7867a83df065404b810b021a07bc16582cf124a0f3409fc13f09b20c741868272827f0c6418a84df063a1984331862f047e04fa139c67b0cf206942cd85350c8107be0ca80970222042c3eb84e7063a) (ReplayFast.packedGroup 6 0x103c25286c8854f02ec08887e7021e218c00e831509be157c2aa85690cbe15945088a09004e11f415386dd0196016c17c805f13d10be618c83150d76083a153c1110fce0e6c0d9801d0a761364273829b0da6082c2a183630b020e1c05fc3490722282a05dc0b1003a0be417d82ab017e0a9c05d82af137627a450a855f1422172c08887e70736043c431801d0a761394029830f0a9610342088781141a10ac2c285131211172e08887e7021e003443145c18caa0e5c40043df83660e6c1ef453f821a04443e688df016200740d781b3117e157c29e43c98aba20ea0ecc39b0d460472026c10b021a02c400e86570b06019404c81c9079a126c33f81110f9e11cc3fa85a70202043c2e185c500ee24e4494840d00c2090402640658162160c3fa801d0cae169c29d811102160404086810f0f96223c0e4849d079a19fc29f85c30b8a01dc46d88c908da10341208065009b2a4c21e843b150a0f2429781d90eba1a8452080a90d2e0134045453f8216043444782db093a04443e587f509ca0c64396883b08e219343d387af10fe082c33585dd0c2e144c08e88e10a3e14fc4564583803a195c2d380b10a76139418c811102160434087809b013a1f243f681c9079a188c24d82cf0b06228415181090f4e1ebc43f820b0cd6177430b8513023a227428f853f1109160e085810f021a1fb42e185c500ee225c445857980ca2a4a0f6c10b021a02c400e865703920f3444d82cd0e56169c0808265123209bc2e185c511e6232c120806501c21d340f6453d8216043447b809712b9006e085810d016213641868677079a139418c86170e56044428f851d0af214f400b801b0fd115e6085810d116a025c48945638996158a2b3c017048a014c05f86b48ac7139418c861702221f9c08788630a3e266429fc0170a7b28fc51e86651471132e273831d0c16163a215c0b10856284a24bc0b10216043441e443189ca0c6418a84df00b6018402f820f07ce279a215c10b021a2482205c0b1021604344f9892f01322332163c01d0a5a190432182c38a5a158c38a41958c8218f42cd885a8163042c08680b10329098e3168722848714c40af423f8222042c4ab87eb0072277a10bc59f0f2d07be29781d986e60d6a0e4c4d9061a19e20d4c4f50c16149200ec10d021602c400e81959566143c558413f870e067431f40c78cf202ae05586210c3e258a055c81b1279007609f810d0156031c04e81110216026c3e4864f113a0e6c0d98685021e1fb434f831509be065433188a108e20a8c00e83cd0c7a0b3c57c853d112606a4206840f112e0c8444841a98216043c08687ed09ca040434486b910fe08f4124866b111a227c2ee8778803b043405580c7013a042c04d81a91116137c18a866311420a8c238813f02221f24327889d073606cc342810f0fda1a7c26c810109ce0c74186867b0cf207242cd86410d2e1b24299853501de0a6c329853d0a7e224c417837f0316007408b8053002e22120d4c0c7021602ac04e809b021a137c18a866311420a8c238813f02221f24327889d073606cc342810f0fda1364080830d048206a433d85dd03921b1435c86910592090c4468273113d0726086810b021e1fb4204841111320d2c44f41a98156031c04e810b021a026c26f83150cc6193c44e869f079a18f42ba8afa832b04fc08680ab018e0274088810b01361f24327889d073606cc342810f0fda1a7c08085a7032a228423882a30ca21ec4249840d0812104444b8899113e17241a5888b079a090426541958b4e04fc08680ab018e0274088810b01361f24327889d073606cc342810f0fda040418a84df0cc216540ca85c50b9e173444f889709e2085c124841108da18bc3628493079a1a441678609060a144c131840a832b137c18a8661027e043405580c7013a0444085809b0f92193c44e81b30d0a043c3f6869f02020c74186888b053a09040ca83cd10ea0b3c29a86b50f7e19a42bc81a911110656086810b1116137c18a86610b2a04443e4839b021e1fb426c8101061a19ec31785dd09e216f42e0889700ee227c2368065151a1c042bf8a90827f02ac063809d021a042c04d810f0fda136418a84df061a125c24d8433086222641e6867b0cf217d42f981ef111a14cc27886410cc6172c2e68897111601dc0ec806503922a02063c1110216139c18e813f0f9e031c1cd858d127d031e273831d0b1a02ac3fa819512561044080810b021a04fc4478473047e031c1e6849b09261e0408887cf127e0b0c2ba88a48587042c09f80ab032a24ac28a893e818f02ac3fa81951256042c086813f111e11cc26c810109ce0c7418680c70b1a19ec49f85dd0a2a1c02154c0a904461922063c0ab032a24ac085810d027e223c23987f5092e10cc218893b0822042c086888f09b20c5426f830d0cf619e42ee85f303de14cc32084f10cc617342d385cb1252221c49c805f018d07be1fe8aea832b08fc085813f0156043416181ef032a125c24d893b06960f3211fc10b027e1a7c086831509ce137c18e86850cfe1a04512893f079a250c2b3823f0cc507be085813f021a223c05587f509ca0c642068409081e24e449d893306960f340f78945058e10ac30b8619121217c42e18929125e1cb4154805f04820b5434e442b83de2514085893f058604443e7831d061a144c2918907002e)) (q (ReplayFast.packedGroup 6 0x2ec00d82f5003a14ec13480bd102a125c2ed87b10c8a253c3d7820b059624941648931002e244c45185130a42047429e40bd816201243958097009e02ec00d810b021a0b3c1e682cb124a0b24498826702221f5c150801d0a7602f429e80bf105e159426c831d061a030633c867b106a069205fc39b004a05ac38280c30a961dec0298585002e144c4518912817b042c08887d709b20434186855d0ab2157c4aa80370cf219ec013883514a502ee088810b0162012404b87d7003a043434286810a7a25842ae855f12aa00dc0138a1e809f044408580b10092025c3eb801d09b2043418681af036620bc29e85510abe013c33c867b010f166c320404f8222042c0588049012e1f5c0d9853d003a04340d7882f0ac22554013855f102a125c2ad855105421cac29d8319062a18f405585db14da1ec4356818708062b8c2d6835304d613c402d892d15d21664108401b821602c4024809705421cac080810d062a137c00d84bd098610242068411081e256c4ac842b129e0d2c27483cd0d6a127c30d89190b86197a00dc10b0162012404b872b003a14ec086804f047a09241208931085624b413983cd00c2125c40a863d1232176c3d887a710fe021c250895b0be2006c2f7853c810f044408580b10092025c3eb810109260e6c335853d0bba006a030c01d09ca0c5426f85e50b8a240432f404f8222042c0588049012e1f5c150872b0202043408180e1060a1b4c1058645129e0184168804f010e1ae423e847910660c844ac40878162012404b810b1226253c00e853b09ce0c7404385810a7a02e6290858e810f12ec08580b10092025c08887d7003a14ec26c810d09ce0c341c4895707220d24297833312b612841e686790cf6166c32082c312aa009c1b1404f8202012415080e100c21ad43d981030536044408580b1012e1f5c00e853b09b2043418680c1009e12ec0128027105e20cc2b484970ca6186c06340618222042c0588049012e1f5c150801d0a7604341cb839b106614f42ae8561092e20bc01280c8809302c400e81110216040408684e7063a043c49e88630fce02ec0248061010e10ac34184110172195c0e483cd05b602f405f8a108183040c35c829b0182013a05cc10f10c6021c21584110d06018405d81110fce042c49e80b1003a0404086831509be031450880b903660e6c05e8a1505b603a407282d705a6197c1e682ed139e102c296862d002e00644cc8a050a36228a062c10b127a02c400e84d9021a139c18e830d018a0b6c1e6858f019719e433d859b0f3503160878863010e10ac2088061009202ec08887e7003a0404273831d017f02fc289858e817f1a0c29d80f10c1228543ca855f0d6a06bc4dd408780c2012405d81110fce043c43180b1003a14ec2728319020222bc0438a230c32144c1ef8a1100d2266400b8a3a810f02c44578061009202ec08887e7021e218c085893d003a14ec080810d0cae07241e6867f010e28440d980bd0d6a130c20687b3141a19542e18a14810f042c08680b1003a195c0e485630799018602480bb02221f9c0878863021624f4058801d0a7604040868301047a0924120840b085627a413983cd094a021c2e285c9092e283423f840d00c2195420387b1004a009c24989bb10660e6c2b08a10810f043c4318249085608f4205824513320bfc00e84e506320c5426f80690f52284432f82f9092d01260878863003a139418a84df0b4e012450a865f010e08f4124840b0f5210aa043c01d062a137c2d38049142a197c296810f10c61394043805b00c228341f384fd1cb1021e08887e7017e26ec0d780bb021e218c0588101010e132426184110b2210ac20188af0609021e08887e7017e26ec08788630162042c086869b140a021c23e847910660c84506408782221f9c0878863017e26ec34d8a05004a06bc2d380bb021624f405884e50202164413a86db0806005c19c8999010e0c94072842b0d060c12024c1110fce02fc4dd8025035e043c431810b127a02c423f80c508561044124804900b6126407282148093031421585a9141a16ac4f4810f10c6092402481110fce02fc4dd8025035e169c05d80b1003a14ec18c83150422044c190816d140a191438240c58b4e04443f380bf137606bc17c8a110d0202ec08788630162139418c81010c3222bc034851d133228141228645060901262d381110fce02fc4dd81af05f22844012810f10c6139418c810d141200dc024842b00d222a44cc404982221f9c1cb80bf137600940d785a70176043c431810b127a02c418c83150b56104412489e90092016c108811301ad012623f8681093203b402440bf8b4e02ec08887e7021e218c085893d016200742728319062a0a9c24b868108fe02fc17f81b10366266450880690ac210ac50485ab08220e5c01389e9022e084402d80cb00921b6c0738339010d02fe153849708fe04443f3810b127a007429d84d909ce0be4508856114120e5c01380c505361b4c0278363007602fa062c1110fce0074153849705f228442b08a09004e15442ad80bb021e218c2728319062a137c36e85ad06a6016c03089e9041e283406283e685f311fc34080bb02221f9c0878863021624f4058801d0a76139418c8101021a02e41cd842b0c3222bc289811d0f021e0c105854b0d6a159c11e899908160c941398a05079a) (ReplayFast.packedGroup 6 0x169c01c80b10036026c04c810b1282013439682af08e6007429d86550f661ec4086865703920f3433f802702021ad402982d50815014e33f810b021e202408887cf09ca040418e830d0c8a1ad449982d90a46247c0d285310fe1009e00d80b100720264085809b1282043c40481110f9e00740868907002e009c32b81c9009a0f3441d8a3e804f02c400d80390136043c0858099101204443e780170362250400e853b09ca0c6408686150c32013c02e8053004a009c41789350ad2155c391872d0bce17ac2f4859b015601f4555405d821604443e7831909ca18640278513021e202400b81b10d66152c36887810b0a24fc28e80b91265013e1cd8399127e14744994039803602c400e853b09ca0c64088810d00ba019430c804f00ee1fd43e5803901760e6c1cc88e10a3a235205dc111021a1f2c4568017036202ec0284039822204343e5810b111e00e445e88c28177044408687cb115a005c0d8831909ca186428986b30a961b443c0858511c2147446a80b9881e0cf203bc31909ca006c03286190a2602c4088810b021a0c54087809d0f921fb444282450362005c05c889d0a3a224451c8a3b081e0e6403b86ed026e04d408980bb00a21acc19c808b00b607a4108888a8177042c086831d061a06840d5888880ef0434088810b0f920e6408787ed081e01da05cc10b021e0434058801b013a1fb408887c9002e06c4122801d0a760e6c08e87810f06152c0b48053001204da027c0b10036017418c84e500ca1864289801d0a76013c19280bb022204343fa87cb11c202e446a40bb8632139400d80650c32144c058801d0a760444085810d021e02743e487ed113a224405cc39b023a103c00c878100ef1b8419e405d82160434495809d113d013e00d84e50632043402788e300ca01a2027c01b0162139418c810b021a027444f858300d1006e05884e506320444086801b11be1f3402e81b1036622d429e804f085601a428f84cb0c2d013e00e801b00ba02c408688df02221f340d9853d00ee14fc24b81af117e1584477847b072e156c2a881b1116a0bfc181810b1136043c3fe853b02020c34208804f011201e407388d3092619b43d880f9017a232a027c01b00ba14fc24b810d02221f340d788bf003a02c446f81b30a7a1584477847b05f614ec36180ef009e194a04bc0e301d60ab40444077821a04443e681b1116a043c3fe84e7063a006405c88e880c31364273830d0cf20e44161852d06b50176086801b0216226c08887cd00ba00e445e88c680bb025c086801b11be02c4085889b059a043c3fe8101062a137c02e861b04ca197c2d381c9079a19fc0f6842b08220924191869100ed0176086801b11be043c3fe81110f9a017400b88b500c20a7c14e88bf00ce232a030c10f021a006c3fe809702221f3402e8017116a006447480610856092434188df0216226c166801d0632040418e83230d2202ec29680bf0c5a146c061c805028d02fe00e852d021a006c46f810b11360b3408787fd01620c64080830d079a240432184a50b4603d411888d28177043c086801b0ffa22d4474806108560924208831509be197c2d38077910e14243044061821e043400d87fd003a139419286570b8a170c46588f300ee15e202ec09700ba043400d88df0216226c16681110f9a00742728319020201442a58061017e10ac30a80bb0bca195c4658a25053a0c1205fc10d0222006c3e6805d00a2152c04b88df0216226c166810f0ffa007418c8101061a1a0c12482ed060a01e414f829d11a622fc46582310aaa159405ec1d309e10186086811100361f3402e80510d5e21fc2a588df0216226c166810f0ffa02c42ee806108560bb403c807b01ce234c47a866b0bea0f32030c097021a006c46f810b11360b3400e8101017602f4182829f053a22fc46585550aca01842f384f0817b043400d88df0162007408586850cfe289429e83cd0a5a18b42ac84f08177043c086801b0ffa08f412088d3119609cc030409780ba043400d88df0162042c44d82cd02221f3404b84bb009e02ec1e680bd0186014435780bf10fe204a061c10f021a1ff4088800d0f9902fe027810d0036237c24b82a30d02042c44d82cd021e1ff400e853b09ca0c6408086b10a9603bc18281090492169c30a842a817b02ec31e810b021a02c4027801b1136038c55540bb821a042c0588497012e11ec419801b09b20c3405d88f110b619e42cd82c68177043400d8497012e11dc479810b016211ec41984bb11be0a8c340805d11360b3408787fd02221f34080803b01ea234c139842b0492040c14d805100320c844744097892e025c027c61b09b20c34085810d0162125c00d804f11bd025e086801b11be0a8c340805d0216226c166810f0ffa02c400e853b09ca0c6408086530f4e1ec43d9887f0d6a08f4124824111a610ac4658273079a129433584930bba10344a3861480bb043400d88df0216226c166810f0ffa04443e680b1003a14ec2728101099a13141cb839b106614f42b0854f0aba125c025805d0ca61ecc35a8245047a092445a88d30856147c3f8405d81621364085810d061a186c027c61f009319e41e6401b8162007429d810b00921cac04b804f0176006c17a8269048e10ac20880bd092e20542ed87ad067202fc02e808a817f02c40248097021604443eb872b009e))))) (q (q (q (ReplayFast.packedGroup 6 0x1362a985690099013e085810d062a137c238846f08da228444988970aa60b0c2de865e809b0c74186815d03490126085810d016200e41e680270036005c04d810f013a1fb42088683003a13641868049009a20bc14f802508e211bc4508893058619e2012c7b30a76042c080810d099e194c01288a0809b0434088810b0f92040402684cf072e0e6c449856111390136085810d0099012601380b10036005c04d810b021e043404e87ed049204443e48683003a0404025882f00920136238846f114215a4449404981620434085801b002e027408080270d06026c08887c9021e1fb4124804b105e00e41e6801d09b20c3402488a10aaa159438a867880970a7c0d786b48093009c058801b002e026c085810f021a02743f68249082204443e48683003a14ec08082a30ca61ad43d881b3035e124c44e882f072e15844494039804e02c400d80170136042c087810d013a1fb4124841102221f24341801d0a760404311849b059e00e445084710546194c3d887b309261ad41cb839b035e224c44e8561105d00e600b82cf0036126c31180270162026c085810f021a02743f6824902221f24341801d0a76040401c846f112615742b4889d105e06cc14f83df0d6a145c3df88910cd219ac2bb85e1112a0ccc44c4039803a02c400d80170136027401282cf0936188c013810b021e04343f684110d060404344887f0c0d0096086811102161f241cb839b1126157444e40178036042c08680b1003a005c32b8039013207241e6849b02221f3c23985a7004e1fd42088683020200941cb84930f260122012c01b016200e404c810b021a007400b84fb0cae07241e6849b02221f3c23980270fea09242088683126a012c02685610a9e20bc155802504ea017c494856f09e216fc49c404d821604443e78101127e25141cd805c8097042c088800d0f9d00e6058801b0fea044408687cb001a00e2024c5df110d00e6085810d0162007400b865703920f3400d888f093a04443e585a7004e1fd412484110d0614ec08080390092238402582fb035e22ec2b0855f11ae1704396404b821a04043fa81110f96042c447849d0092238416d8053072e013c1e488d6809306cc1cd805280730434058801d002e195c00d87f508e211b421684290e5a236c57885cf07b223240318a92802f006c058804d01321fd4025801d0162006c01c84710e5a013404c810d08de235c23688db02221f2c00b88e1073606cc01387f50492104429d810b0092038c01d808911b21b1c030820b079a15d42c0404b821a044400687ca8093044408687cb073606cc028854b0f02047428b832111a900e6088810d003602c402680990f96005c470849d004e1fd42088683003a14ec080851503b1006618c831d0289005e086801b0162013404c849d004e1fd42088683003a14ec26c810b02020c340348017115a00e426786c9092602a436987b1003222ec03288d70aba012c024872c803301a4088810d0f961fd412484110a760c6418a831d0abe1cb407c88c9022e084402d808b0032051c29088d480cb044408687cb00520d92025c0690a7604342b0855d0096194c3964039803602c40268099021a005c45681110f960e6446a85210071005e00e80b1003602640348111021a1f2c24e80270fea0924208868309b2042c080830d00ca0e5c46b855d0e5a005c024c61b0c3a012200bc099021a04443e581010fea12740348065072e235c2ae872d0ac2012c00b81b10a76013c32980e50f5a0ce40444069821a11c4237872d0aba235a032c0170362014e04b84cf04460142027c111021a1f2c29d8101098a0e5c46b85610aba012c39686b50f66194a026c0b100360074088810b021a1f3c447804d079a01dc0348397073624d449f85610aba20bc31e802506fa29b2026c10b009a241c08887cf004e006c058801d09b20c340278397073624d449f867b0cf2153c2ae8086809f1fd408581110f9e005c0d8810d111e11cc12484110d0614ec080831509be0aa43d98783099e10d42ed872d0cbe18b4027893f0f3600e2027c5190239013608581110f9e02c400e810d09ce0c740268945035e20bc2b08935072e01dc027858e809b006c085810d111e11cc08887cf004e02c43fa824908221a0c00e853b020201341e6849b00ca24cc029806900ee0e5c1cd8393126a24fc49b85610aba06ec417872d123e0aac32982d90f4101de058801b021604341e680690936223c23980270fea1044341801d0a76139426c831902020c5426f830d021e124c3d885db0e5a197c29689010c86168c2d08431020e08c4200807c80d30c5426f861b0cbe20ea029c10b02221f3c08085130a42014a032c0190732017615484ce809b0074027804c80a7076449f404f89b20c34065404d89b20c6418e830d0cf619e4296859b018500e6273831d0b1d009e00d80b1003a14ec27283190222042c080810d021e00e404c847301361f3c4048941004e0134192861900d224cc289804f127e25142078685023a1e043228493047a126c114840a809b009c00d80b100720264085809b1282139c18e804d128a147c2c7404d8b4e00e4058801b013602640858941009a1cb41578473003a14ec32a87af04161e9c43f810d0cae07241e6883b0936009c08887cf09ca0c6402982f50cd6177430b85130a3e013c2c2893e80a7) (q (ReplayFast.packedGroup 6 0x3bc1f9422b845607cc0ed426584ca053a06ec06f00e6123406e41cb843a072a24dc5350c850bbe1778daf1a4210f46cd42ef85de10ec21b8d1e85df0bbc69644998b4a0efa072c0a901c9125e04f891510551256056849385ce077a0b9c17303ea05742758124848716940ed41938486064a0fdc48d01b501de2cc81fb03b601dc0ee448b8b2e0ef4280841488ff165c1df447d8842184a23dc03107461e3a23cc56d0ad60b0423bc48b0cbd039620980e488e7120420984a7063d105620a832e88e30a4417080ae882b0cc420a83be88df0cbc196841310c111b61b7832c88d3065c0ce8da888cf065c0d08dd28473082411c4463819a041a03ec4a100f90b1e1cf82c6881713d420541478a6a051a030c52f00c102e606680b90dd111762088b6888a30334056444984aa083221ac50f175510ce2838b648863142c58742fd832e0bf2216c5950a5a2032215c5070a12370a20fc41f1b6d10a62858e10883f14346d944178a1638fa208c50d16c9103e5b4850f173d10360cb877e8817164c2e944098a6a0a7a114c533045103c612f80f0880f0e9c1ec44038cfe1a0431343df8a560f660e2858c879b14bc2c643cb8b3e18921e4c1c300b10ee66c9850d1b2d0e960b4862a873714246d643998a1e35da1cbc50d1b890e4e11083ef04750e260ce882881470f2c051430f861e1be21b8c461002d0a6e283829a86d3142c63343658a1e35920d8c1b11a8e0d8e2878d6e86a7143c5bf434b8a1e38ea19ec50f172d0ce62878b86814b038c05243259c3e142c6d3432388721d0c061430f9c9e060a182c50b1add0c0e2858e34860337142838db885ff36ec2838db08587143c16142fb8af618aa17cc43704da397a17bc50f1c590bd62878e2485e7143c70942938a1e3422045c30d09be0c54149808a85df10e46d142ed8a1e3822174c5071b490a8e151850f0a223862151c2a31b3d0b8e2878dd685b714442878e2a8553143c70d42a7854e0aa469c42d98a1e2dda16bc50f19750b562878de085a7143c6f641d98a1607620d7c1af0bed0b46246878e859f141c5fb42cd8a0e363a165c1730e2d0b262868cb0858f137426a83a508c60d5a161c507195103c61f780f10eed0ade2c982b6857f06c46a342b98a22344a15bc60b0bad0ad62858cd2855f05d409242ad887a0d3a155c5111c450aa62888d26854f143c2868d2a854714346d042a185c619ea14fc84102ea22da14ec5d90ba2095c20b40978a66025a14dc5091a2509d6158820e84e7143c6b442698a1e142c71042679b1e14246cb4265982a1522128c0e304d61aaa0e7c1cf1b4909260b2814e848f2ddc2838b74848b06740a942418a1e37f20e7c5071b5106560ca81ce847b143c2858e30845311741ad42238a1e142c707420b8a1e34ba0f6c1ed0a16082a084c2230a160422111ce010a1e363a084c5071b25025e08484510892025a10ac50f1be9082e2838d2683db348c2878d3483d307a4283850b1b3d07a66ce850f1c1d04261ae810906b507666f3850f1b05074e2878c248393141c6da41b396a2143c5aa41b18a0e142c6a441af8bf60ba425a41ad84a218620d1c4d301fd05b60b2826b02da06b472540b784da054a050c0b70141065605286d50e21039e0f380e682ef109c728416d84d605420b5cdb70a0e370a0b4c6d90f49051e144815c828700bc019849101b5050625487ee826f04dc05ec50f017904de629850718a904d60668070823b315c2868c54812f025c18f838d06b1045e27684eb04fa077c172815e82130e3c04b4107805e1c6c01a41058572062a081c2570c31040612a84190d2503ee1ad83590952118a07cc4370ead03d6323862881e339341d940ef85ca15ca04bc369012d03b615f803281d70ad406d40e98c660adc32f40e784d60732072c35d11fe12ba070c4ad01f5035e17580fe8197032c286850918e5032e63b850718f90326087810d00dd031e0568464818b1c242db40c388720d3a060c51118f902fe2878c3c817b142c63940b18162312205dc50f18d502e620f806e8163143c62540ab8a1a315a054c48109120d6a04ecc4f0a16318204dc28703b902661fe83bc812f0dc418f408b88c6005a044c3b30f0e16d2043c6930126106419d407d8cfe041203bc50310ad01a616f886a80cb0cfc42c40638b2e1d92030c36d119d015e346805680bf140424a405d82860c5c0a0405382ee21b2028c4a70771006e27f801a809f13fc453404d85de12e2025c4210649012627e88428073123c42440378a6e057a014c5050659009e1858317045d009623484d108cd00760da81a28037061c090401789b2042c086830d003a02c401c83cd002e19e433d852d010d005e085810d016200e41e6801b002e027404d801d0092009421984bf0976009c08787ed049204443e486830a7604040e4852d0c5a0b0c27888930aca20bc01b802914b20d8c42a874514a6099c02540498c360722012c10b021a02c401c83cd004e006c00b809b021e02743f6841102221f24341801d0a761364080830d00920bcc02780251142194c3d88493072e0e6c1c98893113a22542a781950cf1009600e80270d0602c400d801701360274085810f021a1fb4208804905e600e41e682cb1112013c01286e704ce0bdc08887c90a76136418e830d009a224c028882f0aca0302028c02902d5) (ReplayFast.packedGroup 6 0x10560b2863e87e30fec03f43ef859e2fea1b1c50b06c50fb61e38c1904d62f6a1e3c27104da2f5212bc25704190dc61898317041d0d7612a8748864f0f5c03b431f895212041e7807f01161cf218ec28703bd05b65a48b7d16da2d4c5c0816d16e50c661ce8315868a0cb20a0c3bd02820f02087c4f7065a0ddc08740dd8622094c06e4077862a0ef2006c00d00ed0c560068414861b00342374299801a12f2130c00d097d039600680e4847f003424540ef801a03ba118c00d0949025e0068096845f003448141d1801a245a0d2c00d10a105f6006817c82ff00340bf4053801a014a0c8c00d10a501a60068068831300344374177801a106a032c00d00c9055e00683c682ab00342b94111801a1dc2087c00d0e510436006876a8217003438c40c9801a19f2045c00d07e101fe006831e80f7003414c403d801a00fc01e8a56807f0d9c1ac403d88e60d72015c36d09fa20e43fb402386da0a0200fc50107d900661fe8790802f07843ba401186da14bc2b5400f886e0d3a006c019001a00ac45b88b1021a044453784d909be08fc0118461002e055401e84d909be0434088800d14de00ac011823f08c2005c01f801106320c7409e801f001d00fe18c830d045e0744064403d89b2137c0868111001a29bc230801704be13140858a33146a28ac0718439124a1f5c01e8a66803f01ec015800d116e136426f810d022229bc011823f08c2005c0ab88b3098a087401f884f01920c9c00f407b80222ad40028a2e807f004455d8005146100ae008800d11660df445c4023847e0dc200fc1d509e100660088019145a002c514401980220c6418a831d061a001400184e280230034086811114de1cd400c400d801a004400f80090995007e00884cf1495004627b83190216043418a831d061a043c00f823f0d9a004452a878d0686017c011803f011601ba011ca690a222942008c01f0d9a08fc000802306860042011c001146a28c426284e509b20c641868231080228f41f7822100fd00461d883c30d9a08fc27b810b021a043c01f806f03c2004200fc19103490036266800d0056007c00380011451007e26284e509b20c64088810b021a0c34087823f0d9a008c1188401003d008e366823f0a0a05dc01f401f804601fc03d87f3003e1f0a0bbc10f021a01bc03883c303c21b3411f80010216004613080ad084e097c008407f82220434468801f0fc5008e262811102160434087807f0ff6007c3e24011946a3944518400d899a008c0068189001a0ec41e18505021604340878a37145208fc3668a351462142451e803f00de07840bb400d8216043c261800d0022202a011c023005713245304023800e00040118321021a043c0388a2880470444085810d00561f24011889280570444085802b003e1f4a266c4cd0012133e0028a26899b0c6418a831d061a1d1c265c001145913262838a64898b2a942878a94811702b4057825f084e022a261c1110216043c3e880150f810a962d1828903bd0a3e27e85708033006445b42618216043405741a5834a28a211fc10d021e0f5c038423586da17520d2c0011481022e0e38319021a0c5408781e1041e2204728403f811620d4441803e83430d0c3854177815a02bc12f8176811713640454191800606260038a26818f166c152401388be02ba007c111021e003c3ec800d1049003e088810f0026003c3e1407986be16ca01dc50b164500762d082a4803300740c486cd00322a440018a38803b006426c83190222042c273830d00f200745708ad515ce0e440cb822f154a08744e587dd0076247203cc01914e500fe26c831509be0c3414740198032143c5384019863a0c340d284d909ce0e4403c80c7046a00640c88017007e0a2c0d0419189b2042c08684df032202b423040198b3e06241fe833b106e0d0c13080190c6a230408185f6846b01e4063859f09b2139c1c881890216043426f830d0cf208d41fe833b0bfe17dc41b846504c202b427581d10246148c00c4235861a1364085810d062a137c11a40c7847e031a152c52d100908fe26c84e7072201e42cd8319061a08bc11f83fd054909861308188854b062413084d90216043418a84df063a14b40c784c30c72118211fc59b0312139418c833b0bfe17ec1a186190dfa18dc31a801680f3136427383910312139418e80790b1e1e2c2a88805047e031c2d0840114ad031e26c810b021a0c5426f830d0522031c00b423f89b2042c086831509be0c342d285a3046b117c00b80af052906862878acd15a210e4558419189b2137c230828b08bd01e618684d90cf606842738391063a06940c484e50632042c08782350322212c49189e3139601e45548a950bc6199410f89e115562a6439d861483430c6418a831d061a06820c8c319061a08d4088810b070e0a945778191139906860ce81a10d5100fe088810b007e08fa0c4c4c5063a0c544598188898b0c7418a818b06fa06221b8c4d90216043426f80af015a0a3422f428f851e0dc2261c4e509b2042c18a84e7061a005c3a0828e897f12f438987b7063d12f61ee83e3063d12ee12d84b9837a0512081c87b00960d0c0818694896b12241f344af89ee14aa252c4f90949124e2d282e10925129610d8853024912862828120893f05d40ac449d837a1f821f9c1d1093201b40594147857621a2077c24b028e))) (q (ReplayFast.packedGroup 6 0x16841de444b9bee37642958e1c877f143c689428f886e0d0c19681a106be0f0c1a784c7010106b62fb81ad0bfd07ae297828e807f0cfc2c2803e837715c40dd81ea84bb167412e844b077d11e61d087f6837713cc0dd43d184de07321e3c4fd066714bc23c4075878e0e3c1eb83fb06560cc419f833309da154c03f848700e90f1e1eb853f06610d561c78354878323f43fb858a8543134426983e682830f442a882a109b2050419d438f879e0d041954355878200fc1aa83c7071e13321e0c35709de0ef42c2833f0ac60f022c2c4eb0659160e28288168b0316041dd83bd089e13b42b987b700fd160624184890775158e1e783c6857b00e433082bd0ee915761eb83ba8aaf16742b181ae871b15742b342758eea219c13a435787ea0fec2ab838d06aa13ac1ab438d87f60fd42ab838d06661544195435787f60fd42ab8357067e0cb21abc3fb07ea155c1e3835686ab00fc1e38354890b33fc67d86471a050a762808597053a121423f44cb87a2132c2bc457b86ee00a22bcc3d10e25137626e84e107ce15ce19f832e825f18ec097876887f30ffc1fc4567868613dc1ef455786d6155a052c2711052183405244cd899a01fa043c00700120004595407580ea021c038439b9a0e389c6348da71bf614ac6ef42ab8556142c1cd42ab855636921e3c44b078d14ae13685728a4b14245b0451d9672001464e45198a122eea043c255010d124624880d88933147403d411582ca1b8c08a419385ca0b74185830703260562103c20700f5122e19784b50659110e22185110a1e30aa221cbff0a1a2fea08ac1650229092e27681dd03be125c1258211860e0842206c44b0886122c42643f380da21a210fc21f081901ce0fe8072828f07dc486409f8932027c41580b307e6051a0e9c1d317ed057627684eb022e0572273c3770655106620c856688df05e423744c98752015203cc4ed049e09540ed402f805e00c40b08078880f000c5a8425180062d52122c19d04a1039e073826b048a1c321aec35f0645091637a824481231414048835d03fe024c19743ed8a56101c29243df87be14921d2c3a500e90f1e221807e83730fb41e38c0304de303a0dac1b50372050a062c26d0c8e0312261c1dd032237ca250c4f903f214843ea8df30942049225fc3d70e1512c606684e7015e135425b878f06420cea16fc30b05bd125612d84be80e70f94039431984fe125200dc505003509de27b8318802313f4008417384ee05ca15bc4f5056d128612684c8830f120c28c40e9890a03a2027c5fb096217e200dc04906fa061c00d804f098621e42508281005218c426181ea8aef01ec0be813909410f6619685450352182c26a83d9095d036e18980da8aeb2c942878b1c8ae7087417e456f9982144465140c1818231521fcc3f900fd15b62858e388ad733bc2848ce88543042c3b0413188aa01fa097c4b1054104b6097812d026115a60e0858e8acf120c253807e8acb0ff419d40c5818a0732271c3d70b4a01da26cc553089e01fa0aec2870ffe13640ae43a589c60ef21cfc3a50eed018627e836d0fee01841cf42638c5e098a2b1c38f071a01fc20e825c814710ec0518182873f0cc4196839f053113fe676850719d101a627f86ad00d2201a26bc59f050e0552229c45311cd1166066802e8827116426b835709de0e3c1c683bf078213a4209848d00fd157e1a184f70a4a157620e81a080cb0e3c1c6829909f60194198412d825a04cc654412f966a04bc59542e785ce01ea2adce3719a60f14710455987661e1c2d8455786ce01fa23ec47d0c260f3c19741c58c1613ac0d4813d8a56071409e447f87aa11fa01fc38d007d12ee1048423047212ec2eb455589ee0c9a037c0cd00dd11ce18b872509d611cc0e2852a8aa70f041df855187f60f4403f454b8a0a07e40c881da8a9300c448780328a8b0cbc0d483a7045d150e2858b6e861b0e9c18644b389660b8229fc4ed07790d6626f83588a7b122403f452183f21e8a175c4a708c902b616e82e701590b7e16f82eb0159147e066836082c7142459a407d82c601f228ec1390241146e2858b348a3312a41ce807e8a2f108430a4515868613dc1fe859d0676068418f83c083230b740928123049a06421fbcbf70a122ffa0aac1dd02aa077a12ec59d077e0ef422183f700fd039622c80e504ba0c8419b83ba84bb0d9c1b5832f079e01fc1fd838f067501ce2cc85010bae017c039825d01250556125803710aa21dc0aa451384b2051227dc32d065e0e7414c4491892201c2274c0af05c202ca273c0cd0dde0b84057420d86260c5c10640e589da116407283c081330f5c04c44e587ae1ed206cc0d900e1138e080807081cb13b4275845901ca0efa26fc0cd08f513660ee88eb02a9133e2d1808d01de026a160c65d058221ca1e3cbd3078e2f6a266c3d106620f44265c4ed077d132616e81908987071426144c5868e1c2a261c5210755109612e84250d250b8617080fe8097148c02586170b2614042ec44bf8c3201740a281bd084511a662884691b0112f625b885c85bf0ac416f807a894b391c3aa86a5039a0ed42d7862889170f3c03f447389d61c9a11fc3d5047d11be18983070356056217dc43704da1d2c1da87530dea151417d815288c32d6c5b381e516a1106e5aa8b7703ca2e72098cc8d02623252097c12f1659) (q (ReplayFast.packedGroup 6 0x11400d81510207144420b4045843a01142888ba280e30f5c41380d10d8239240488070808b14140008003008a30cc5e283d7104e0c9c0d083b10992165c61381030fca180c618431f80c608ec18f801b074308fc1d0431f80c608740ca823b0a0a1444285831f169e0bac5c9431f800210440688bd8824f089421f829c80c708ec0318101003605441f9410196d60004600406384760c7c00d815100360d24119840b16d236fc0018cb1020234ac03180e304de10f40938dc6881708840ca840b00061492205c40b0a0a15e400d8101047e32a4655865b08fa32bc323860313fd054611f815082c7058c2088b13000e2ce2208c00100062f0a0b1c41102c6001c2848b0e882300040018518863f0c7c5b4800117fd0c7e1108195063e2d1c0008bd0863f0bac1fb80010a490bae11f850506920684175829d044a295c068843f063e12f413a80b487e7372c2848db8847708ec1f982d282030f5c03a86e9026a04042c043f3801600142888b3908820f5c0d042cd859a364a11dc23b000a10441f8c00516d10f6621e80a4832b038c137843d03290f4e1fe85a1106e213400681410a0a0f3c26343bf824612e409243a182a215421ccc123093a049210dc1ff0435026e1e9809a86530a74194815085a714441cc4181830221f2108c511077d05461a182eb071a0a7419d83a105a5037e2868c98813f10ac20f409b8b4a0a1c04d831d013e125c47582e5093e084204fc5a5050e026c0a88497013e07d406f831887a70a1c1e98497092611421e9c1a502a1064e2848b6882a31694143831d0326125a068c3d700ea03443db857307e21602097c4eb025d005e38886f904da05440e68161002d0f1e27c8762877718541f642758a0a09d2068c4db01a10e36270838c86cf0db41e341b5862606d216fc59f09850af618482de81bb096406e42bb891e0af204cc59d013107ae1b681ea81cb0394209403f86ce00fa12dc2bb07e508ae2cf822a8077044c01d404b84b6012a1cbc4f507b10cf628184ba861b13dc2a242eb8a2a08fc14e83fb068613dc186822485a70a742b38751062e1852108c23f0422125a132c3971b95098e17582ac84771cc46a6420396ae000c64e40d181a20f4a0b2c07f088e0eec24684e881a71344069844709d104561018092817f142c290404f80160014599403b8b2200ec2328165001600140278b17022a2c8401d8465017e002c002804f02ca2c5c1a182250342017c1bb83c316322c9c14c821d03ca115411d83e90961059619e804f8b22001400480bf038e13dc16981970a22143c1a1822503420f0c588837d02ca013c5ce841b168a098c1f64165844a0d7c1a180050016002421a8b3902ca017c132857d05390b4e27b80050016002401d84650a2208940d0848909660ddc169883502222ce2169c2d3165e0fe414c8455096112ce5848835162510d65cc804916250446146811110050b662858cb6822b033422d8791106212cc37740bf817e001416c41118dde044422840bf8076119408a808d05160cf4086800b017d0cf60048434822b142c08a850f000a2e3a08ac03b08ca1bfc0f080050a7a146c0cb833d02ca04540958225118a0d7c2be82648a3700ec23280050a1e133c5b8411188aa035a086c75908a21154387403b8076146c2aa83d7022204341bb84308aab16842aa451b812e00ec00580050282146a144c3d702220ddc08641418b4213dc28a834305120f541e7829d02820e9c11245218a22343a04ac5a10a4100ee0028095164202540028097163e0014124803a812b02542c3c005067110c6002800908611106002858e86bb142c2888e02849308941ae81a0812b09240028095018614d4002850f09ee1ce40d08441173e2ddc1e18b4508360e4a04ac249000a161c04a80c38a1e162a04ac59b000a025c04a850f16e2030c3cd8b96812b001400480950b320a940b64587800a143c2c34599844a0df458642498492164628780050b17142c5c74249800a1644287853d172e162c061c2490df2390c17580c28b23025c1a9c00506a5163e2858b9288531444214458b81de2dc22c3c699173d15c62878c6286bb0f0c1ae456d878606822b1c59b0d1d157e27b8738860b10741f34097812e143c288855f09ee0c122afc8831aed0d6e0438b0500062ec201ec4f7007a068206dc78f01b601621a0c50f19ad0cae270802b0719025e1ad8097001600142878b3706de0d041ee832a8aa31444287856c86b700240028431000a002c004853309ee0684580803d80ca00f2124c1970491022e1b7881906b613dc045832c8a7f00145c3453d8b461e6a290c4450ee513ce40780f488cb119468b8005168d12be1be8280895708fc1fe859d09820ef41e787ef08ff12ac0d6446b879e06b2147c4f7051d11962878d19000a2d32152c343009d03be07782a4871f169403a83d715b220fc42683fb08c90ca6391834309ee153c2c3838f02820ca2175c35f04490a76462831b0abe1db2031c3d500c611fc14e82ea851315cc08640ef8b460a2407781dc8817142469142b78412108c1f285ba84c718040e542538a0a164c10483e5056e12ea0e2c59f0a961482027c5930c1611ac0e284af06120934129804f0bf2102c131867889b30c441b044cd83f20642105c20b1a3d064612181911055131e731863503590e761ce853c890f) (ReplayFast.packedGroup 6 0x18441a383de83f70a1c0ae8199005614dc476803703df074448840a5887602920e7c00117b906ee28781b882d305a43b741b9880e32320d7c5010c4906ae1bb831481d314c4074419f89b6134c22f41998a6e0c1c18981ab0565065629782168327129439b417b84d610e472f416b87ca0a020a8c36f019a137c537878f10320eb42c240e98d5a1fe41b9880703de05ec07481ba828305440b5814101d6001401d828f174505ae0a0844102a314440a0c3f1000a03ac59e800b165a042c0e383430342017c1e184610725042e0c98b6081d7006403880d081cf01c46a240e58032161a070c019039d03466a2801904e5030600c809b81362fd2055c00516bd026e00c809980022d7a04ac00117e901c6002801906722d7a028c50b18f1013610e8194803301341018018809b00640fd804d018202ac026c01901ca07ec153801906aa0dbc0b5804d031201c404d801903f60d541b681510a1e143404c404d803207ec1ab835506de115c1b68151009a01440848063035e0ae429580011815018e5b2800117f5013600c835706aa0dbc22b80e5052e07ec1b6815104660254026850f00c501362878099024e09bc071804c8133141c6db404d84421994497804d13e9025600c835706aa0dbc22b850f020101460708dc48043096c1cc40198042025401080eb003233d40cf8d010282014200cc0eb02d61414010810b1a02034404c8019106a08fc67e8c83041633cc0738cfe821703ac010851119c903ae0b58505004203ac271810b0332067e0b583d301a106665c18003198d042e07585dd021605062d2819881d70504068802101d6386410881b9033d08460a080d1004203ac2258da0837305ac029815082d705ac0dc821103f60b4a108c1b902d600841b241b982d606e41aa81fb06da0e820dcc16b037200ec068802104220d0c25f800b198d084601d80d1004210a20dcc51102d705ac0dc8203807e0d5c2068836833308fc194416b82d6080c0cc81fb1a99080e0b581b901ca0d5c1aa836f08ae35246a08d4f1a2e33745ee866504de0e7c00384270aba32320dcc16b033300846a1416b833206e41aa836d03f605440b541fb86ae0d5422b836b007e155c2b2832104b906e60cc8021028203446d0419f8a0e38420a0c021028207a20ccc19906aa0dbc286800917f5066628680211b3d0646297879682c7142c1a5410b804214242888d9c81d700842ee82a281c3144472040ab8a1e02aa06fc5170a4d02562b88c4e80ef0e0412240518a1233e2010c021047e01442d2834900ee1414266809501a20ca40b140d38a1e026e0cc8003000e2c4204ac0210692014403b8505099a05041e9816280ef0d2401085a5047e01dc06883290aa200841a485a5047e0344194809e80ef014404a808680eb0cfc2bd4051804216941a4805101a2034c282801b00ea026c3b1407581a60084282819103ea169403b834900ea07ec06f81750b061cd40e1810681bf00841a480510b4a034c00d85050ec5034e1a480210b4a08fc02880d1065201d409780050006037c10140bf800a353a028c349004201d402883fd098200640dc884c80a300841a48075047e16940698051106e21342268445079e01fc19f837700520cb419d824b01d611ea028c3f507f601442a984cb01c10146028810b067e139a03ac5a505120f5c03a8ad9071e213409a83770831011621e804480430d2401085a1017e0ff4108819f010e050411f850509e201dc260863508d5084601080bf00320ff42d0819f09820ef40dcc44d088a0f3c03f833f06ee15941d18548833f026405fc021017e067c04a81b90006001c58541b9966200045db419f869200840a080bf051215bc0018246817f008405f819f044e02540dc419f804202fc1a4814105120a6c3cf40bf80420d240a080bf012a058a0cccbbf00022cda06ccbb300022cb204ac5a1012a13941eb8ad9090e0e9406c83f512160c44349408786b6021c002800b160102fe01080bf0a0a102414483490282034c0cf8575000606620cfc21f000604be2078511025b2d9407ec50716c102fe010823305120d240a085a101a602fc0d9851c81a716843da845b0f22034c1ea83cf0aa60fec070c33706ee0124097832c817f088405f805d08ca038c0d9812d0422241407e80e1033e126a0d9c00b000606ca11dc6630c79066661c8c3f187630d40cc8c3c843f087c66b850f1961087e108851119110846108821f05ad08466568ca1070e09120d7cb71043e2e7a0b2c5110b1d00861a4802101a3145425583fd047e14542ce84c1077a113c1e78165035a0cfc2b28679035e0c2430c402184220084068801b02a2032a068c5050476209c03883d701a21dd40488490847708ec57f8003174908ee0038001162d084601080bf07ae068406540bf817e2c6c0058b16817f00140018c368043008411d821105d6006c0a880be85d70844010823b003605442b542118042084409342278006001c58141b9965200045d640718a0a01c2093cb3d00022f1a022c19701490086022823b07e6008400d815106b900861f980450042142c18f4021808a08cc11d8343044a054411f82eb00a612fc2648127052e0c9c23381a7044e271c3ee89b7004206e21f9c0450476018c00d815104cd0c9e2088b78863f2dd40008c1080c72d6c0008bf0808b018c119823b063e)))) (q (q (ReplayFast.packedGroup 6 0xb8a036c06d048202ec295829280db06841e18505028209b414780171c9e060c1d983b504160fa42138a57096e02bc036812502c21af410e8bc900022cfa0a0c50f051e37d206ec0bd03420f8c112814101ba0dfc13b83a714ae0c6c2f483c681bb01fc0d083dd0d260f8c282807504c203541fc857714ae19d425484b70ace14e40d384b109e20a5c2f582f08197032c00d80dd000205262878ba081bb143c61640cb817a08941af81a1078614141cd8d1118f638546f58e0517360c8c10e8d3705fa000412f8c2908a201d437784ad04c102f61a1805f044a14140e281f902820a742b08124804f0c942858de51bfe38347198c7104da10dc25286f7048d005600a8055004e02f203ec54b03b9009e29d804d004e014628280850281013603e810e804f02ec028804d0a16032c591802700022ea2026c051009a141429d8343034208941e183dd021a171c1ce8a5707da0fa430080dd0c8e156206ec28f18c90316282809d859607e4092816f034a1a5415780dd00f609f40eb82e503ba13bc0af40819c86393c1a7871d01010146028836900a214ec28281a1028231646378c6d18860f0c0e28c5d04da087406287030d79014629d8149016e0144285809d18be316c63a8c45086e09b410e816901e90526026850f051e318a026c50f18fd005600a804d0aa1043e2118239014a06f428940b78a0a07e40928695077e06f4126825906120c440c781d700de0a5200ac055009a0054013808b8a1e142c5c780011849009e28281c5102e01d414f82af04c21e1427784d307fe009c24a85fa802b0154026801503b1013602a853b02820154026808b0a7601f400a8505068606841128085078602dc1f68601021a171c27d8a5707d2043c1d982ec821f1d3c365850f0d4e385a086c817055e05d409c810380da041a05bc505010a0b8a026c1c5011614ec03e850f016e01fc28283430342089414783c307ba1a4c6848e29170e0fb402686011a62072c0f0806f00023082079c4e900da0e6205bc28f1bf9022e05b80150a1e38b40d0822506be0f0c1918def011603465d080011859022e28282cb034201fc157857702ea34ec0368283057a056200ac0150aa2005429d814080fb0f9402f823902960824021c5230576066a00ac015038a094c03e81630bba0424285850f04d2065c13681530dee391c2958505039a20840f08219024a058471b819702a61bdc35286f10c1e1bcc72d86470116189c2a68547085e10ec55e83950f761ef436b86df071603cc021407d81a207141298015032e141429d81a1044a02141e1835f042a09b429581531536121467b8cff0df21bc437b8e4f0c1e1a9428780c510420ecc2a6862703c601f2068c015016f1414154808583420f8c01f8065010900560cb805b01a20054087835d0a22040c05b826d002e1bdc7218e4f0d4a142c155840315ea10dc045810c821f034400a8163021e142c6fc852b1a09043e0b18253021210dc136852b0116142c68640158a76050406880150292065c1a1822506be143c6fe826d0a560d345a0838100020cec5e583ff021d052617b801581a20a3c00a412b824204e423141298a0a1c1a00ac07f0692065c0a485050a760d0c0d0822507ba1a4c2878e07034e14e468a83ed17421c8c10e85eb1392005442240d1832e14140e281f9001a049434a81610256142c288814f0de61be437281290426075c12f80d11c7a0aac08184370115034672181c503f2034413f81671c5e098c69941678e420a3c69e414180fe14141a181a1044a017c1ee83ba8233006426e40d180fe08c2058c1130281027e2a8809e814f142c21540a58412029a03fc13b0435012e210804a80ab02c400c80d100aa06e402a807f00be0d0c15f407f80aa029403f8d430a66059a03fc055014a2d440008bdd00fe0afa052c055014a04646a1853702cf00f40d840a580aa04646a18d4f19ba015469f8d49033a059c0528d1682cf2d440a881ce823301546a78d490a0e0a3c6a3405789fa015a086c43705f20d3c04083b7070a0e0c23a84050231015602a81b1054a0b4a04bc04906fa0334018818110390236046828b021901560b38055012e0d920b3c1bb02ce143c5f3800116a9059e02a807f06c5023e066821f0452088203fc22506f606841ee837700fe0f0c1af8343009213dc1f68425011e0c8c232408f88aa01bc37787590562095a045c4f30df5015602a850f06c60a3c6bc408587f2295a02bc37907c60cc2020c04106a1015602b80850a1e3594287803f0046355c1b181a71ae2065c1a184f716aa11b45f3818d00aa059c02387da810b143c6b2850f06c60b4c6b08d791aea135c0ca859f19be34646b8815501c610ec323825f0945008e011836d06ce08941e08011062611da02bc0570a1e355c6bc852b19bd015e2878d650a1e14dc01f802b06c635e46ba8d7105820cac01e808b0c8e2d5402b808f19322f9c66f8047010a1f1a123c197016d09162cf8722847f0a64262807e8477038c251404180821cca0f5c68f04750046008847903d508a61be804902d6033410f887d006103b60e1845881b7036c076878e844f04d422486e8822b0f9402f86e9022a04d2110c463020b062c08284d8843f0c5c1068360842f0db411441bb83760944108c1bb193107ae0f58569002105ae1be816a81bf037c294420389c2) (q (ReplayFast.packedGroup 6 0x14441a040c9808a050a045c5030192059a022c50f008a000c5bf4045808a006c0a5813b008a10b4045828f02bd011609d814b0a0605cc02280c982d60aba022c14b027605cc09c830b0402143c288804500ea06841a18225078608bc1af81810646060c33983971a72069c11980c901ee0bc20c1c28f00062e820c0c13b068600640a5839705b505ce09d8167029505ae03a81a10b92159a0b3c01903420d0c11283db0b8e0c34200839d14ad04e6100850302fa023c0928139040d058e27c801902da0a720aec1750a0a1dd413a886508de083a0adc4ef09da0a7a0a7c019029d052e0b5815a828700440b3413b8a16143c0a140df862e0dc41df404581be011409d852d0b461e6209dc551008a031c06fc00d0122037c09d80a3844a0a74051875e824300442878b7f0006331206fc0910022006427c816c814713e409c81210382037a048c01102950116006815b0122011400c80110aa2167c26b811702aa097c285850f02c6074c13481ed02ce156c0514091808a14dc27c829f079602420adc019002205a40a5c50b0a1e059c0a1c003171d045e0ba8173028613ac0ae811702b603cc0da814a828705cc0ba829f10ca205c27781490286070c03d827d093e0b940ef417f850e0c7447582e682df0a1c059416d8342089410184b4808b0034022816b81a60064008814e82cf143c15a41658eb6075a0afc00700062c52069c01101a5053e2828e53007e0dbc23682d10bf904ee27c81f10276048a022c00d00320114008816905b2000c2a14045801a01120a0c7530e6e1c7a022c141008a006400885050036053c11140458282006c28280190022053c022814102be00440b2850b19a90596022814102be142c0018b9482bf0a3c00d80110a1e142c66980030a1614140b28b91171a0f140af80f882830504008801902d2088a0a0c04500320044287850b02d205040b38b348283050471d41698a0a0d0c0d0822509160a8442e87de82830a3c001814082cf00045dd4141800e2c3a022c00d0116006400880451986000c5bd40458a16144400d8505003200440228141029f0d0c1c6848a8283142c00880031995011600c8b4117162e145c48141164201145a5408b8032022a0a0c5050b3e0b7c0a781f1028215da0afc1e105bd05662a0845e829f07d4486414b83e201ea0a4c15d050e05cc432831d093e046c172807a828308b413f81de827b000c0008bc482570d0c1cb411f8a5e0db40ab411b82de04840db815881e70abc0ba84eb09da13e408f815b1146076a06ec4d3094e11fa03cc1f9019a01bc03c836081ab033423886ee81a3081408d40cb83f20b7a033c06706c1023e0be8120809701fc27c817d0255004600c8011009600ec02a404b809600440288109002201442878071011e304c0008b76817b115407b80ae811f023c05e40bb87ba1eda025c0bb0096154205dc04b002201c405d80bd868601fc0d083dd0c2a0894282801b07d902ee02580918a22143c2218001173d012e008804b0a0a220a025c0110a0a166c038804b012202de03a826109a60ffc33881ac812300440258071011f141400d820300fe166c0d0807504c20f8c34980d507f219c42bb8a570bfe12a416e81ea8097004428288350096022e2878c2100022e1a025c0110b361a3c04780910116141409481a1044a0d7c2e3885d14ae0fa4287866f0096109c07940918a1e302c0008b70811f143c60e800116fd01c62ca807107ca0cf2038c50507ca017c11c82090f3901b60bf849880a3168c03e404d826a02443744015855a1bac1e84011803201340088053002a01b40264015802201340298051009a044c00a82f480a300440268053009a00442828051021a0682028c051009a044c00a808f00e20a3c179408f98360a3c614407180022e6a028c04d00a20044029806d8226005411e405180a20042026c06d00220134028c53700790136026835300a9013602a858700aa0134002850f0a160a3c5c7404d800a0522013c04d047d0046013805100220762028c0510056023a008c01100560142008c05500e2004402a8051016e10c4257816b078607a40b18109086e09b428582fb1ca2079471b40118176076405d805100e6015c27e80bd06da08d4140833300220eac189865e817b02ec02a843100a202ec04b8137032e142c28781e902c607b41ec8d0a817701440398023011f02dc0288055011e143c0048c20816f014402a808f0a1e0344002828f16fd023e1a1804880a30144013c113002a009a036c59100a9014602a859109ee0d0c02f8051007e019401e808514ae0a7423983cc80a308941af81a107860d0c02f805500a202dc047806d01d502de0d083e30686017c11284f70b8e0dfc27d83a714ae0c6c14e85e90a721c8a036c465064600140b6405183420f741a1805f044a014418b822b0ebe0a72028c051068613dc14e86150279014627b85391cc501361ba83450ba9012e5eb8001169900e61f2842300be08e40a58209056e00e40254027804e01341b6814b00450136013823d007a01442778190804f01b401380b70036013405d850b017a0c7c2958ba900022c8a05ecb4300022f3205dc50b181200045b7407d83f201f205bc1c50aa1013600d850b184e00045ca402780da013405b8027060501b60d08225017a032c06e801b06ea0a6403682d5051e) (ReplayFast.packedGroup 6 0x19406d81d107ca239c6dc84ef01ba029a02cc00316d5015e0778112807705343678140806b0c5c188818f10cd009e002812c803b085c2b1802700ee00740588035004e158c1dc401d803a0152013c52d0075007600e8027018e027a013c05900ae13f403f802708aa01ac067806d01ee02d2035c27b050a01b2018c0d9024e00c202cc0c7042e006c022852d07d605a4026c3f7000204ba01ac5a30d1d00c60038b06805f002c0028b2c802b056c00a80691b5200bc0a4815d01160ba200ac5051a42056c0ba8409055e06246d781e100ee00546c6807d022d004e018803508b200bc009804d00b20454106404d806200d422c806f0172016418b8692806300bc00980cd00f2025c08a806a805f1414068802f0062134c22a86ef050a02b403781ff02fa01ec076808e806303340188299009900c61bb8031075a00a2017c151009a004c28280d100f2006409182910616033406a815909aa1e3c1af805904be109c02283e500ee0144017834f1b0235f40c98d8880f30064066815100f20f8c0468451015e0a34041845e8127044c02a408d82a20064066811102460b84041c4d501061cd41e48582810701540088013022501e600981350dd20954041809300f204541d88179044d020e0a88019019a1144057828d033e1df2035c21f020900d622c83a91039004e00c80cd00260a1c0b780e908a212b406b80368027004c03580350a5e0dcc1ac40618022018403b4035806a0c1c18881f704f2059203cc0cd020e1a4c18581a280d7030c03b4035802601e4066801100ee0dbc01a401380f201ac1a4808301d2004c37f812304f2025c0c58462810701ac009806f019a169412181470632093c03d406b80260c5c28f4013869203340f981f7015601ac18c801300f501ae2d181d50245004e18580ab0692033403584d301fe134c26d8083002501ae046806b019a1df2055c08d00d603342d283a4811b02341eb8134811b04d41e18097011900d601a81250315023603c8055018607f402881e1011a02ac090800501f22daa092c0cd006206fc40e4123819a1bbc22884ad08be136c240877c81d30334267828702de1144256845f0902120c09a86e9103a09540fb817102fe01ec27782bd0ffd03162a08130815b04f434940519b8203140748505003201446ca80ad16ce14346e380c70002141c5fe8db5028604aa056c0191b5614140568d871a5204a403b8883023b032c04f405181d20144657800316cd03a602380e9003236aa074cdc916ce14140568d87000600046578bfd01d201dc0a88e531a520f0c187838881d302b46c38507002e14346da8d950942371a056c0e900ee02b46e080191b562d9c0898d4b00022ff428284091b920a3c0e440ad815a031608e8d4a815b031408b80ac81d33704074853b023a352c2828177031210fc2838db50296058a08ec00516cd043608b80f383f203ca074cdbd01d22ff40008b66815b2ff40038cae80ef04746a181e9024a339403b82a2808713e4038804280ef01dc5ae801b015901de27c83af021a35fc0d0812b1b3e0f8c02381231b16057c5f981ab02860fe4105807714ad04361d78b5d09f20684095810d0159057e0008b5c826f191c50a41258032366a091c2a3038a048a081c1030ee9048e5ae80051a8502b60008bf280f303340fc8079024601bc092825902fa09fc05681d6825704ac0b6411d800a2d72078c04516bd011e02380f11871010e11c820907ca0cc4021805e808f047409b84f7008e0214627414b810a032e01f8343046a0202023cb1d09ee011c62680f11872032c002805481e3000c58e4047963a04dc2b68047000630e2023c34309ee0064628832d18820d7c1918c47029606ac0a1804701e2315a0a5cb1d00022e9a0a1c3430e160f8c27b832d017606ac1fc8a57030e12c206fc3bf01be083c0a2885e819f19640c28205019e0b1209ec25504b2048a093c00301b102f60548304807700ec02283630abe0b4a025c04b01a5020614e85670b1a0c5c1c686148097002c01d800500222cea00bc017086e0202024c1c70225010602084fe808f098422884ad0ddd01060208ce501b6049a020c349188204f46708b3d068600646738ced070e06740258cf1086e0be4286804119c633bc0238245178e012429c404b827a33846208ced033a0e1c59e834309ee00640258ce30a7a168c6758001178e06ac197832d0ace0d7c244841d082a3374006807d07cd012e09e8ce1188206741c38b3d09ee0064673817b000600140938cdb1902337403a8261019a02f4025413d86862cf427b8003000a049c1978c81021a3372090c00516c503f65b5828f01f9044e39f8121022614d42cd87230285044e089813d01d6050c0028b5d051e2daa09ec1210296057c09e8019068613dc195848a82bf141c0058ca8829714dc01e8143800a03f209ec593035d04ee0008b6082430ee409080b10545048629b813b02421d9a09dc5370a1a04840058cb0824300f404f40c381a6001406981210186143c01d800902762c4406d8b7e8277143c1478ba08243143c06980190a7d036e1b7822481a70154022c0110296140c02280d306de394c236803f07c20cd4117845301b5032601f8723034216e42b34045824204ec00d814b027603242168019008a00442878ccd051e04f459d413b808a052c064812b0022))) (q (q (ReplayFast.packedGroup 5 0x7841f480888067004400980588013004400480130e5d009e03d834300be032a00ac0190022026c009c015002606c40088026802700540098465002200cc06d80768067005412480ea802b005403f850501a215dc185801b0356163403f850501a215dc18580130342089446281030d82019a00ac505001e027c00a859b016d005600c809f038a004400780510036141406880130086197400a846d00de394c163833509de0a64012c0dd11cd005600c8001052e01dc01282ef002a00cc68d8d8504de04da019c01904da005c50a86471b4d005600c82ef004a00046be8001052e005450a86471b2100c6147804a802b09b41388d1c800b001400080450365001600a8001008a08440028b36802b143c000400f8072043a000c00100aa001400a8043006e01dc007828f02590056000805700a9003e0758001801e00c401e803700ee012400080fd001e0054038853b006500062828049017600f4007803700ee014c05680a5000200cc021828f059d00ce282800f106a00cc03f80a28093003c060403d801e018a019c835009900560298b6300022fe2007c03700ee141401e801902ea160c03a840910ca0abc1e4804303c200cc1af8015001e10dc1478737028a391c352811b04be073402e80f5009201440068d9280bb01a46c880f31955012628380f51952043c028403d806e01dc01e850500921024021828f00b7000c096404980b600c201ec019000603c201bc019006e00f45fa80491b1a0434073403d813200de03580ef069201e4030853700e60b04028804300ca015401f803d03f6011c0cc858900ba020c03e825f02aa215401b84ed03dd020e6928d271a462d1c323857f026626ca03ec43b05fe191c11d84fe80f314dc03c8cad00fa13dc161407d995a398c164407980ca06ca035c09300cb019429b811f00d6003406482cc80d7062429b8157087e141414f811f00ca01ac04e803d059901ae0b1805880cb0ebc024c53700ca012401f81a10ace00f406480bc8093014c0244065809214dc282829f00b30fbc02c80010865016609d8bf68093012402a4043803200ee01d80771b5e01946968059020100ee08080791a9e141401d800d00d500e601c804280f713dc0424039885a00e2036c04500ed01ae01f8023060202045b5808500d901965b58101002601b202cc059196601e46a7806b1b1201941324079800a2daa037ce5306de02a407d406d800632ca035cb6b000632cc079803a80cb04a40e28d9880772dac6cc8059196600ec28280be8077011c0098d2d16d600646d7800500aa01d4130806500ee0bbc094803b1b12160c67883c901c6028439a40659ca6) (ReplayFast.packedGroup 4 0x4e42e4877502c200b409f8d27018a0a14059401f803e089404f401f813e0a741d380190342002400f84b4802f01140004013802e0422005c00500160154004804500263282011c02b0045007e150801e80170044005800905ad009e00b83b88047006401f84f7004e04ac040401d80023632002c0090009005e0008045002e039402a4017802e00040228055003a0024027401d80020114004801d01b6021a00ec0910001005e00080d30a16143c00480310016334a000c009000206e4008c009005d000601980190a0a007400081c70012004403b814f1106008c095803501bd004601480010026006401485050012004401d859b0d1e04ac02d401180320074028802903ce000400b826d08d20042019c01d00a200a40f380330006042a019c01903420f0c020800316be0e4c5b44029803a008600c80090a0a0464656850d058632c41a181a10256122c150802b003f0e443ef401d80120074656850d05860054658401d803a000c22e401d80b6005600f850106860a9430580290352153c1f6401380062d62008c23702a5002601980270032002400a8013002201dc0198343044a0684124828f00aa017c1f1803b00a2008414e83a706fe0074153402180fe06841e18225068613dc00980110002158c2e3802107da21741b0860114ae)) (q (ReplayFast.packedGroup 3 0x4a000c0190006001402a800100da1414022828f0076166c3cd800902550016004801900aa011400e801900aa011400380030a0a001401d853d0255001600280190006001c1228055008a2d7c000861b0a72006402a804500360252003c055008a0382000c00100060054011400180aa011400380010015001e02a8045001e008400383ee801f00fc00180550a0a0744236814f04c213bc19a802480070154001811d008a0034013400b808a00341664003808a007c0068003002e099a001c019001e01140058b5f0006329a005c019001608941af81a107b60114023834300da14141478249007610b40b383ed0356) (ReplayFast.packedGroup 0 0xc300220154022800300420154022800100b5000e02a8001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25403 : (runProg 6 (evenMask 217) (s25403,get4 s25403 0) p25403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h98 h99 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s25403 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4922,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1348,Z5710,Z1348,Z1348⟩,⟨(R Z2238 u75 75),(R Z6970 u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3052,(R Z7719 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5049,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1505,Z6190,Z1505,Z1505⟩,⟨(R u112 Z2375 112),(R (R Z7175 u75 75) u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z777,Z5194,Z777,Z777⟩,⟨(R u32 Z1638 32),(R Z6714 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7375 u75 75),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3530⟩,⟨⟨Z1137,Z5351,Z1137,Z1137⟩,⟨Z1977,(R Z6860 u68 68),Z1977,Z1977⟩,⟨Z2864,(R Z7571 u83 83),Z2864,Z2864⟩,Z3831⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4938,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1376,Z5887,Z1376,Z1376⟩,⟨(R u112 Z2285 112),(R Z7018 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3115,(R Z7819 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5071,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),(R Z6272 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),(R Z7215 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3337⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5225,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u98 Z1749 98),(R (R Z6741 u68 68) u71 71),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2673,(R Z7416 u83 83),Z2673,Z2673⟩,Z3615⟩,⟨⟨Z1167,Z5376,Z1167,Z1167⟩,⟨(R u112 Z2064 112),(R (R Z6880 u68 68) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),(R Z7610 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4958,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z6034,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2318,(R (R (R Z7055 u71 71) u75 75) u83 83),Z2318,Z2318⟩,⟨Z3156,(R Z7851 u119 119),Z3156,Z3156⟩⟩,⟨⟨Z680,Z5100,Z680,Z680⟩,⟨(R u96 Z1560 96),Z6398,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2459 48),Z7246,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3427⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5265,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R u99 (R u98 Z1846 98) 99),(R (R Z6772 u68 68) u75 75),(R u99 (R u98 Z1846 98) 99),(R u99 (R u98 Z1846 98) 99)⟩,⟨Z2750,(R Z7490 u83 83),Z2750,Z2750⟩,Z3675⟩,⟨⟨(R u96 Z1242 96),Z5470,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6914,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2983,(R (R Z7627 u83 83) u119 119),Z2983,Z2983⟩,Z4734⟩⟩,⟨⟨⟨Z472,Z5004,Z472,Z472⟩,⟨Z1472,Z6078,Z1472,Z1472⟩,⟨Z2343,(R Z7146 u71 71),Z2343,Z2343⟩,Z3208⟩,⟨⟨Z724,Z5144,Z724,Z724⟩,⟨(R u96 Z1601 96),(R Z6478 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),(R (R Z7320 u75 75) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3465⟩,⟨⟨Z1095,Z5305,Z1095,Z1095⟩,⟨(R Z1946 u34 34),(R (R Z6812 u68 68) u83 83),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2776,(R Z7518 u119 119),Z2776,Z2776⟩,Z3733⟩,⟨⟨Z1307,Z5563,Z1307,Z1307⟩,⟨(R u98 Z2179 98),Z6948,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3005,(R Z7669 u119 119),Z3005,Z3005⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4926,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1353,Z5720,Z1353,Z1353⟩,⟨(R u48 Z2249 48),Z6976,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,(R Z7799 u119 119),Z3078,Z3078⟩⟩,⟨⟨Z590,Z5059,Z590,Z590⟩,⟨Z1510,Z6206,Z1510,Z1510⟩,⟨(R u112 Z2385 112),(R Z7189 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5198,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),(R Z6719 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7379 u75 75) u119 119),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3553⟩,⟨⟨Z1142,Z5357,Z1142,Z1142⟩,⟨Z1997,(R Z6867 u68 68),Z1997,Z1997⟩,⟨(R Z2887 u119 119),(R Z7577 u83 83),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3854⟩⟩,⟨⟨⟨Z263,Z4942,Z263,Z263⟩,⟨Z1383,(R Z5962 u68 68),Z1383,Z1383⟩,⟨Z2302,Z7030,Z2302,Z2302⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7827 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z648,Z5075,Z648,Z648⟩,⟨(R u32 Z1532 32),(R Z6286 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R Z7221 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3384⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5236,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z6748 u68 68) u75 75),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2677 u115 115),(R Z7420 u83 83),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3619⟩,⟨⟨(R (R Z1198 u71 71) u119 119),Z5394,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨(R u112 Z2071 112),(R Z6895 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,(R (R Z7614 u83 83) u119 119),Z2958,Z2958⟩,Z3874⟩⟩,⟨⟨⟨Z359,Z4969,Z359,Z359⟩,⟨(R u32 Z1432 32),Z6044,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2329,(R (R Z7082 u71 71) u83 83),Z2329,Z2329⟩,Z3175⟩,⟨⟨Z695,Z5116,Z695,Z695⟩,⟨(R u32 Z1573 32),(R Z6406 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2466 48),Z7271,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3437⟩,⟨⟨Z1042,Z5269,Z1042,Z1042⟩,⟨Z1871,(R Z6785 u68 68),Z1871,Z1871⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7497 u83 83) u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3682⟩,⟨⟨Z1255,Z5522,Z1255,Z1255⟩,⟨Z2159,(R Z6924 u75 75),Z2159,Z2159⟩,⟨Z2988,(R Z7631 u83 83),Z2988,Z2988⟩,Z4751⟩⟩,⟨⟨⟨Z498,Z5014,Z498,Z498⟩,⟨Z1482,Z6094,Z1482,Z1482⟩,⟨Z2347,(R Z7153 u71 71),Z2347,Z2347⟩,Z3233⟩,⟨⟨Z738,Z5152,Z738,Z738⟩,⟨(R u96 Z1605 96),Z6530,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2487 112),(R (R Z7326 u75 75) u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3510⟩,⟨⟨Z1116,Z5327,Z1116,Z1116⟩,⟨Z1954,(R (R Z6816 u68 68) u83 83),Z1954,Z1954⟩,⟨Z2780,(R Z7548 u119 119),Z2780,Z2780⟩,Z3759⟩,⟨⟨Z1327,Z5603,Z1327,Z1327⟩,⟨Z2189,Z6956,Z2189,Z2189⟩,⟨Z3028,Z7680,Z3028,Z3028⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4930,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1359,Z5743,Z1359,Z1359⟩,⟨(R u48 Z2261 48),Z6986,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3086,Z7806,Z3086,Z3086⟩⟩,⟨⟨(R Z614 u75 75),Z5063,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1514,(R Z6218 u119 119),Z1514,Z1514⟩,⟨(R u112 Z2389 112),Z7204,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5202,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),(R (R Z6727 u68 68) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7391 u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3560⟩,⟨⟨Z1146,Z5363,Z1146,Z1146⟩,⟨(R (R Z2027 u71 71) u119 119),(R Z6871 u68 68),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2892,(R Z7583 u83 83),Z2892,Z2892⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4946,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1409 u75 75),(R Z5986 u68 68),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2308,Z7035,Z2308,Z2308⟩,⟨Z3138,(R Z7833 u119 119),Z3138,Z3138⟩⟩,⟨⟨(R Z668 u69 69),Z5080,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1546 96),(R Z6298 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),(R Z7225 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3393⟩,⟨⟨Z999,Z5253,Z999,Z999⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z6753 u68 68),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2714 113),(R Z7470 u119 119),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3661⟩,⟨⟨(R u32 Z1218 32),Z5410,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z6903,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7618 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3878⟩⟩,⟨⟨⟨Z378,Z4976,Z378,Z378⟩,⟨(R u96 Z1446 96),(R Z6050 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,(R (R Z7100 u71 71) u83 83),Z2335,Z2335⟩,Z3181⟩,⟨⟨Z704,Z5132,Z704,Z704⟩,⟨(R u32 Z1577 32),(R Z6422 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2472 112),Z7278,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3445⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5274,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6793 u68 68) u83 83),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2764,Z7501,Z2764,Z2764⟩,Z3699⟩,⟨⟨Z1281,Z5542,Z1281,Z1281⟩,⟨(R u98 Z2167 98),(R Z6933 u83 83),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2993,Z7638,Z2993,Z2993⟩,Z4774⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5018,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1486,(R (R Z6118 u71 71) u83 83),Z1486,Z1486⟩,⟨(R u48 Z2351 48),(R Z7158 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3249⟩,⟨⟨Z742,Z5167,Z742,Z742⟩,⟨Z1624,Z6650,Z1624,Z1624⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7331 u75 75) u83 83),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3517⟩,⟨⟨Z1124,Z5334,Z1124,Z1124⟩,⟨Z1959,(R (R Z6825 u68 68) u119 119),Z1959,Z1959⟩,⟨Z2785,(R Z7557 u119 119),Z2785,Z2785⟩,Z3763⟩,⟨⟨Z1335,Z5653,Z1335,Z1335⟩,⟨Z2208,(R Z6960 u83 83),Z2208,Z2208⟩,⟨Z3035,Z7687,Z3035,Z3035⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨Z159,Z4934,Z159,Z159⟩,⟨Z1371,Z5771,Z1371,Z1371⟩,⟨(R u112 Z2275 112),Z6991,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3104,(R Z7813 u119 119),Z3104,Z3104⟩⟩,⟨⟨Z622,Z5067,Z622,Z622⟩,⟨Z1518,(R Z6250 u75 75),Z1518,Z1518⟩,⟨(R u48 Z2403 48),(R Z7211 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3328⟩,⟨⟨Z922,Z5212,Z922,Z922⟩,⟨(R u96 Z1653 96),(R (R (R Z6732 u68 68) u71 71) u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R Z7407 u119 119),Z2646,Z2646⟩,Z3572⟩,⟨⟨Z1161,Z5368,Z1161,Z1161⟩,⟨(R u48 Z2048 48),(R Z6876 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2928 113),(R Z7587 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3866⟩⟩,⟨⟨⟨Z308,Z4950,Z308,Z308⟩,⟨Z1413,(R (R Z6014 u68 68) u119 119),Z1413,Z1413⟩,⟨Z2313,(R (R Z7040 u71 71) u83 83),Z2313,Z2313⟩,⟨Z3151,(R Z7838 u119 119),Z3151,Z3151⟩⟩,⟨⟨Z676,Z5086,Z676,Z676⟩,⟨(R u96 Z1556 96),Z6356,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2437 112),Z7233,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3399⟩,⟨⟨Z1028,Z5261,Z1028,Z1028⟩,⟨(R u99 (R u67 Z1809 67) 99),(R Z6762 u68 68),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R Z2731 u119 119),(R Z7484 u119 119),(R Z2731 u119 119),(R Z2731 u119 119)⟩,Z3668⟩,⟨⟨(R u96 Z1235 96),Z5454,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6909,Z2110,Z2110⟩,⟨Z2975,(R Z7622 u83 83),Z2975,Z2975⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z4992,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1456 96),Z6070,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2339,(R Z7111 u71 71),Z2339,Z2339⟩,Z3193⟩,⟨⟨Z719,Z5140,Z719,Z719⟩,⟨(R u32 Z1581 32),Z6451,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),Z7292,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3452⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5293,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6806 u68 68) u83 83),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2771,Z7511,Z2771,Z2771⟩,Z3708⟩,⟨⟨(R Z1302 u81 81),Z5546,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2172,Z6944,Z2172,Z2172⟩,⟨Z2997,Z7665,Z2997,Z2997⟩,Z4787⟩⟩,⟨⟨⟨Z518,Z5031,Z518,Z518⟩,⟨Z1498,Z6178,Z1498,Z1498⟩,⟨(R u48 Z2361 48),(R Z7162 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5184,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1632 32),Z6686,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2552 113),(R Z7371 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3524⟩,⟨⟨Z1129,Z5345,Z1129,Z1129⟩,⟨(R u98 Z1967 98),(R Z6837 u68 68),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2796,(R Z7563 u119 119),Z2796,Z2796⟩,Z3826⟩,⟨⟨Z1341,Z5666,Z1341,Z1341⟩,⟨(R u99 Z2223 99),(R Z6966 u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3047 u115 115),Z7712,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4923,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1349,Z5711,Z1349,Z1349⟩,⟨Z2242,Z6971,Z2242,Z2242⟩,⟨Z3054,Z7721,Z3054,Z3054⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5055,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1506,Z6192,Z1506,Z1506⟩,⟨(R u112 Z2376 112),(R Z7180 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5195,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1640 32),(R (R Z6715 u68 68) u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2557 113),(R Z7376 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩,⟨⟨Z1138,Z5353,Z1138,Z1138⟩,⟨Z1981,(R Z6861 u68 68),Z1981,Z1981⟩,⟨Z2865,(R Z7572 u83 83),Z2865,Z2865⟩,Z3832⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4939,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1377,Z5943,Z1377,Z1377⟩,⟨(R u112 Z2286 112),Z7021,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3121,Z7821,Z3121,Z3121⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5072,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),(R Z6274 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2409 48),(R Z7216 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3339⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5227,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u98 Z1750 98),(R (R Z6742 u68 68) u71 71),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2674,(R Z7417 u83 83),Z2674,Z2674⟩,Z3616⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z5377,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨(R u112 Z2065 112),(R Z6883 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2937 113),(R Z7611 u83 83),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3871⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4966,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z6035,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2326,(R (R Z7061 u71 71) u75 75),Z2326,Z2326⟩,Z3157⟩,⟨⟨Z681,Z5104,Z681,Z681⟩,⟨(R u96 Z1561 96),Z6400,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2461 48),Z7265,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3433⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5266,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u99 (R u98 Z1847 98) 99),(R (R Z6773 u68 68) u75 75),(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨Z2754,(R Z7493 u83 83),Z2754,Z2754⟩,Z3677⟩,⟨⟨(R u96 Z1244 96),Z5501,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z6915,Z2136,Z2136⟩,⟨Z2984,(R (R Z7628 u83 83) u119 119),Z2984,Z2984⟩,Z4739⟩⟩,⟨⟨⟨(R u2 Z473 2),Z5007,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1474,Z6079,Z1474,Z1474⟩,⟨Z2344,(R (R Z7148 u71 71) u119 119),Z2344,Z2344⟩,Z3210⟩,⟨⟨Z735,Z5145,Z735,Z735⟩,⟨(R u96 Z1602 96),Z6490,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2482 112),(R (R Z7321 u75 75) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3488⟩,⟨⟨Z1099,Z5306,Z1099,Z1099⟩,⟨Z1948,(R (R Z6813 u68 68) u83 83),Z1948,Z1948⟩,⟨Z2777,Z7541,Z2777,Z2777⟩,Z3735⟩,⟨⟨Z1314,Z5565,Z1314,Z1314⟩,⟨(R u98 Z2180 98),Z6951,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3006,Z7672,Z3006,Z3006⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4927,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1354,Z5727,Z1354,Z1354⟩,⟨(R u48 Z2254 48),(R Z6978 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3080,Z7802,Z3080,Z3080⟩⟩,⟨⟨Z591,Z5060,Z591,Z591⟩,⟨Z1511,Z6208,Z1511,Z1511⟩,⟨(R u112 Z2386 112),Z7190,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5199,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),(R Z6720 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7384 u75 75) u119 119),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3555⟩,⟨⟨Z1143,Z5358,Z1143,Z1143⟩,⟨(R Z1998 u35 35),(R Z6868 u68 68),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R Z2888 u119 119),(R Z7580 u83 83),(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3858⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4943,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1390,(R Z5970 u68 68),Z1390,Z1390⟩,⟨Z2304,(R Z7032 u119 119),Z2304,Z2304⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7828 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z654,Z5076,Z654,Z654⟩,⟨(R u32 Z1533 32),(R Z6290 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R Z7222 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3385⟩,⟨⟨Z989,Z5237,Z989,Z989⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6750 u68 68),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R Z2678 u115 115),(R Z7421 u83 83),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3620⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5397,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R u112 Z2073 112),(R (R Z6897 u71 71) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,(R Z7615 u83 83),Z2959,Z2959⟩,Z3875⟩⟩,⟨⟨⟨Z360,Z4971,Z360,Z360⟩,⟨(R u96 Z1440 96),Z6046,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,(R (R Z7091 u71 71) u119 119),Z2332,Z2332⟩,Z3176⟩,⟨⟨Z697,Z5122,Z697,Z697⟩,⟨(R u32 Z1574 32),(R Z6408 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2467 48),Z7272,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3439⟩,⟨⟨Z1044,Z5270,Z1044,Z1044⟩,⟨Z1873,(R Z6786 u68 68),Z1873,Z1873⟩,⟨(R Z2758 u53 53),(R Z7498 u83 83),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3684⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5524,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2161 u34 34),(R Z6925 u75 75),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2989,(R Z7632 u83 83),Z2989,Z2989⟩,Z4757⟩⟩,⟨⟨⟨Z501,Z5015,Z501,Z501⟩,⟨Z1483,Z6095,Z1483,Z1483⟩,⟨Z2348,(R (R Z7154 u71 71) u119 119),Z2348,Z2348⟩,Z3234⟩,⟨⟨Z739,Z5154,Z739,Z739⟩,⟨(R u96 Z1606 96),Z6602,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2507 113),(R (R Z7327 u75 75) u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3512⟩,⟨⟨Z1119,Z5328,Z1119,Z1119⟩,⟨(R u98 Z1955 98),(R (R Z6817 u68 68) u83 83),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2781,Z7551,Z2781,Z2781⟩,Z3760⟩,⟨⟨Z1328,Z5610,Z1328,Z1328⟩,⟨Z2193,Z6957,Z2193,Z2193⟩,⟨Z3029,Z7681,Z3029,Z3029⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4931,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R Z6988 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3099,(R Z7808 u119 119),Z3099,Z3099⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5064,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1515,Z6230,Z1515,Z1515⟩,⟨(R u112 Z2390 112),Z7208,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3322⟩,⟨⟨Z883,Z5203,Z883,Z883⟩,⟨(R u96 Z1649 96),(R Z6729 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2628,(R (R Z7393 u75 75) u119 119),Z2628,Z2628⟩,Z3561⟩,⟨⟨Z1147,Z5365,Z1147,Z1147⟩,⟨(R u48 Z2039 48),(R Z6872 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),(R (R Z7584 u83 83) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4947,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1410 u75 75) u83 83),(R Z5998 u68 68),(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2310,Z7036,Z2310,Z2310⟩,⟨Z3141,Z7834,Z3141,Z3141⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5082,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6334 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2434 112),(R Z7226 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3394⟩,⟨⟨Z1005,Z5258,Z1005,Z1005⟩,⟨(R u99 Z1796 99),(R Z6756 u68 68),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2724 113),Z7472,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3663⟩,⟨⟨(R u32 Z1221 32),Z5413,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6904 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7619 u83 83) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨Z379,Z4978,Z379,Z379⟩,⟨(R u96 Z1450 96),Z6054,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,(R (R Z7101 u71 71) u83 83),Z2336,Z2336⟩,Z3182⟩,⟨⟨Z706,Z5133,Z706,Z706⟩,⟨(R u32 Z1578 32),(R Z6428 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2473 112),(R Z7279 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3446⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5275,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1899,(R Z6798 u68 68),Z1899,Z1899⟩,⟨Z2768,Z7504,Z2768,Z2768⟩,Z3701⟩,⟨⟨Z1284,Z5543,Z1284,Z1284⟩,⟨Z2169,Z6934,Z2169,Z2169⟩,⟨Z2994,(R Z7639 u119 119),Z2994,Z2994⟩,Z4775⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5019,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1488,(R (R Z6154 u71 71) u119 119),Z1488,Z1488⟩,⟨(R u48 Z2352 48),(R (R Z7159 u71 71) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3253⟩,⟨⟨Z747,Z5173,Z747,Z747⟩,⟨(R u32 Z1627 32),(R Z6660 u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2549 113),(R Z7335 u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3519⟩,⟨⟨Z1126,Z5340,Z1126,Z1126⟩,⟨Z1960,(R Z6831 u68 68),Z1960,Z1960⟩,⟨Z2786,Z7559,Z2786,Z2786⟩,Z3764⟩,⟨⟨Z1336,Z5658,Z1336,Z1336⟩,⟨(R Z2210 u35 35),(R Z6963 u83 83),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3037,Z7707,Z3037,Z3037⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨Z161,Z4935,Z161,Z161⟩,⟨Z1372,Z5776,Z1372,Z1372⟩,⟨(R u112 Z2279 112),Z7011,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,(R Z7814 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨Z1519,(R Z6261 u75 75),Z1519,Z1519⟩,⟨(R u48 Z2404 48),Z7212,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3331⟩,⟨⟨Z924,Z5217,Z924,Z924⟩,⟨(R u96 Z1654 96),(R (R Z6734 u68 68) u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2670,(R Z7411 u83 83),Z2670,Z2670⟩,Z3589⟩,⟨⟨Z1162,Z5373,Z1162,Z1162⟩,⟨(R u48 Z2050 48),(R Z6877 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R Z7605 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3867⟩⟩,⟨⟨⟨Z309,Z4951,Z309,Z309⟩,⟨(R u32 Z1414 32),(R Z6018 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2314,(R Z7041 u71 71),Z2314,Z2314⟩,⟨Z3152,(R Z7839 u119 119),Z3152,Z3152⟩⟩,⟨⟨Z677,Z5091,Z677,Z677⟩,⟨(R u96 Z1557 96),Z6358,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2456 48),(R Z7234 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3422⟩,⟨⟨Z1030,Z5262,Z1030,Z1030⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6763 u68 68),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2734,(R Z7485 u119 119),Z2734,Z2734⟩,Z3670⟩,⟨⟨(R u96 Z1236 96),Z5459,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6911,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2976,(R (R Z7623 u83 83) u119 119),Z2976,Z2976⟩,Z3884⟩⟩,⟨⟨⟨Z459,Z4994,Z459,Z459⟩,⟨(R u96 Z1457 96),Z6074,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,(R Z7112 u71 71),Z2340,Z2340⟩,Z3205⟩,⟨⟨Z720,Z5141,Z720,Z720⟩,⟨(R u32 Z1582 32),Z6470,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),(R (R Z7294 u75 75) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3454⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5298,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6807 u68 68) u83 83),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2773,Z7514,Z2773,Z2773⟩,Z3710⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5548,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u98 Z2176 98),Z6945,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2998,Z7666,Z2998,Z2998⟩,Z4799⟩⟩,⟨⟨⟨Z519,Z5033,Z519,Z519⟩,⟨Z1502,Z6180,Z1502,Z1502⟩,⟨(R u48 Z2362 48),(R Z7166 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R Z3262 u119 119)⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5185,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1633 32),(R Z6698 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2553 113),(R Z7372 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3525⟩,⟨⟨Z1131,Z5346,Z1131,Z1131⟩,⟨(R u98 Z1968 98),(R Z6856 u68 68),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2807,Z7566,Z2807,Z2807⟩,Z3827⟩,⟨⟨Z1342,Z5667,Z1342,Z1342⟩,⟨(R u99 Z2226 99),(R (R Z6967 u83 83) u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3049 u115 115),Z7713,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4924,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1350,Z5712,Z1350,Z1350⟩,⟨(R u48 Z2243 48),Z6974,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3075,Z7726,Z3075,Z3075⟩⟩,⟨⟨Z567,Z5057,Z567,Z567⟩,⟨Z1508,Z6202,Z1508,Z1508⟩,⟨(R u112 Z2377 112),(R Z7182 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5196,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6717 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7377 u75 75),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3533⟩,⟨⟨Z1139,Z5355,Z1139,Z1139⟩,⟨Z1992,(R Z6863 u68 68),Z1992,Z1992⟩,⟨Z2866,(R Z7573 u83 83),Z2866,Z2866⟩,Z3842⟩⟩,⟨⟨⟨Z261,Z4940,Z261,Z261⟩,⟨Z1379,Z5951,Z1379,Z1379⟩,⟨(R u112 Z2287 112),(R Z7023 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7823 u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5073,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),(R (R Z6278 u75 75) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R Z7219 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3341⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5230,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u98 Z1752 98),(R (R (R Z6744 u68 68) u71 71) u119 119),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2675 u115 115),(R Z7418 u83 83),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3617⟩,⟨⟨(R (R Z1196 u83 83) u119 119),Z5379,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R u112 Z2067 112),(R Z6884 u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2939 113),(R Z7612 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3872⟩⟩,⟨⟨⟨Z353,Z4967,Z353,Z353⟩,⟨(R u32 Z1430 32),Z6036,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2327,(R (R Z7062 u71 71) u75 75),Z2327,Z2327⟩,Z3158⟩,⟨⟨Z692,Z5105,Z692,Z692⟩,⟨Z1570,(R Z6402 u83 83),Z1570,Z1570⟩,⟨(R u48 Z2462 48),(R Z7268 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3434⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5267,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u98 Z1856 98),(R (R (R Z6775 u68 68) u75 75) u119 119),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7494 u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3679⟩,⟨⟨(R u96 Z1245 96),Z5511,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,Z6916,Z2146,Z2146⟩,⟨Z2985,(R (R Z7629 u83 83) u119 119),Z2985,Z2985⟩,Z4745⟩⟩,⟨⟨⟨Z475,Z5012,Z475,Z475⟩,⟨Z1476,(R Z6086 u119 119),Z1476,Z1476⟩,⟨Z2345,(R Z7149 u71 71),Z2345,Z2345⟩,Z3222⟩,⟨⟨Z736,Z5146,Z736,Z736⟩,⟨(R u96 Z1603 96),Z6515,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),(R (R Z7324 u75 75) u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3500⟩,⟨⟨Z1102,Z5317,Z1102,Z1102⟩,⟨(R Z1950 u34 34),(R (R (R Z6814 u68 68) u83 83) u119 119),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2778,(R Z7542 u119 119),Z2778,Z2778⟩,Z3756⟩,⟨⟨Z1316,Z5588,Z1316,Z1316⟩,⟨(R u98 Z2182 98),Z6954,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3018,Z7673,Z3018,Z3018⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4928,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1355,Z5733,Z1355,Z1355⟩,⟨(R u48 Z2255 48),Z6980,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3081,Z7803,Z3081,Z3081⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5061,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1512,Z6214,Z1512,Z1512⟩,⟨(R u112 Z2387 112),(R Z7202 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5200,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),(R Z6723 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7385 u75 75),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3557⟩,⟨⟨Z1144,Z5360,Z1144,Z1144⟩,⟨(R u99 Z2004 99),(R Z6869 u68 68),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R Z2890 u119 119),(R Z7581 u83 83),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z4944,Z293,Z293⟩,⟨Z1399,(R Z5974 u68 68),Z1399,Z1399⟩,⟨Z2305,(R Z7033 u119 119),Z2305,Z2305⟩,⟨Z3132,(R Z7829 u119 119),Z3132,Z3132⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5077,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z6294,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),(R (R Z7223 u83 83) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3388⟩,⟨⟨Z992,Z5242,Z992,Z992⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z6751 u68 68) u83 83),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2712 113),(R Z7422 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3654⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u119 119),Z5403,(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨(R u112 Z2074 112),(R Z6901 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,(R Z7616 u83 83),Z2962,Z2962⟩,Z3876⟩⟩,⟨⟨⟨Z366,Z4973,Z366,Z366⟩,⟨(R u96 Z1444 96),Z6047,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,(R (R Z7096 u71 71) u83 83),Z2333,Z2333⟩,Z3179⟩,⟨⟨Z702,Z5127,Z702,Z702⟩,⟨(R u32 Z1575 32),(R Z6418 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2468 48),(R Z7274 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3441⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5271,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6789 u68 68) u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7499 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3688⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5531,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u34 34),(R Z6926 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2990,Z7635,Z2990,Z2990⟩,Z4763⟩⟩,⟨⟨⟨Z504,Z5016,Z504,Z504⟩,⟨Z1484,Z6098,Z1484,Z1484⟩,⟨(R u48 Z2349 48),(R Z7155 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3235⟩,⟨⟨Z740,Z5156,Z740,Z740⟩,⟨(R u96 Z1607 96),Z6606,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z7328 u75 75) u83 83) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3514⟩,⟨⟨Z1121,Z5330,Z1121,Z1121⟩,⟨(R u98 Z1956 98),(R Z6821 u68 68),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2783,Z7552,Z2783,Z2783⟩,Z3761⟩,⟨⟨Z1330,Z5611,Z1330,Z1330⟩,⟨Z2202,Z6958,Z2202,Z2202⟩,⟨Z3031,(R Z7683 u119 119),Z3031,Z3031⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z4932,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨Z1363,Z5745,Z1363,Z1363⟩,⟨(R u112 Z2273 112),Z6989,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,Z7811,Z3101,Z3101⟩⟩,⟨⟨Z618,Z5065,Z618,Z618⟩,⟨Z1516,(R (R Z6242 u75 75) u83 83),Z1516,Z1516⟩,⟨Z2401,Z7209,Z2401,Z2401⟩,Z3324⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5205,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),(R Z6730 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u51 Z2633 51),(R (R Z7394 u75 75) u119 119),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3564⟩,⟨⟨Z1148,Z5366,Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R Z6873 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),(R Z7585 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4948,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1411 u75 75) u83 83),(R Z6002 u68 68),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2311,(R Z7038 u71 71),Z2311,Z2311⟩,⟨Z3145,Z7836,Z3145,Z3145⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5083,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),(R Z6350 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2435 112),Z7230,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3395⟩,⟨⟨Z1014,Z5259,Z1014,Z1014⟩,⟨(R u99 (R u67 Z1798 67) 99),(R Z6758 u68 68),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 Z2725 113),(R Z7475 u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3665⟩,⟨⟨(R u96 Z1229 96),Z5416,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6905,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7620 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z4981,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1451 96),Z6058,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2337,(R (R (R Z7103 u71 71) u83 83) u119 119),Z2337,Z2337⟩,Z3184⟩,⟨⟨Z714,Z5138,Z714,Z714⟩,⟨(R u32 Z1579 32),(R (R Z6434 u83 83) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2474 112),Z7282,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3447⟩,⟨⟨Z1070,Z5280,Z1070,Z1070⟩,⟨(R Z1918 u97 97),(R (R Z6802 u68 68) u119 119),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2769,Z7505,Z2769,Z2769⟩,Z3703⟩,⟨⟨Z1287,Z5544,Z1287,Z1287⟩,⟨(R u98 Z2170 98),Z6935,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2995,Z7662,Z2995,Z2995⟩,Z4778⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5020,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1489,Z6174,Z1489,Z1489⟩,⟨(R u48 Z2359 48),(R Z7160 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3256⟩,⟨⟨Z749,Z5178,Z749,Z749⟩,⟨(R u32 Z1628 32),Z6665,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2550 113),(R Z7345 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩,⟨⟨Z1127,Z5342,Z1127,Z1127⟩,⟨(R u98 Z1962 98),(R Z6833 u68 68),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u51 Z2792 51),(R Z7561 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3810⟩,⟨⟨Z1338,Z5662,Z1338,Z1338⟩,⟨(R u99 Z2217 99),(R Z6964 u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3044,(R Z7708 u119 119),Z3044,Z3044⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨Z247,Z4936,Z247,Z247⟩,⟨Z1374,Z5787,Z1374,Z1374⟩,⟨(R u112 Z2280 112),(R Z7012 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,Z7817,Z3108,Z3108⟩⟩,⟨⟨Z634,Z5069,Z634,Z634⟩,⟨(R u32 Z1520 32),(R Z6262 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2405 48),Z7213,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3333⟩,⟨⟨Z927,Z5223,Z927,Z927⟩,⟨(R u96 Z1655 96),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2671,(R Z7412 u83 83),Z2671,Z2671⟩,Z3613⟩,⟨⟨Z1164,Z5374,Z1164,Z1164⟩,⟨(R u112 Z2058 112),(R (R Z6878 u68 68) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R Z7606 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3868⟩⟩,⟨⟨⟨Z310,Z4952,Z310,Z310⟩,⟨(R u32 Z1419 32),(R Z6022 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2315,(R (R Z7049 u71 71) u119 119),Z2315,Z2315⟩,⟨Z3154,Z7840,Z3154,Z3154⟩⟩,⟨⟨Z678,Z5092,Z678,Z678⟩,⟨(R u96 Z1558 96),Z6359,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),Z7237,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3424⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5263,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R Z1844 u34 34),(R (R (R Z6766 u68 68) u75 75) u83 83),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2748,Z7488,Z2748,Z2748⟩,Z3671⟩,⟨⟨(R u96 Z1238 96),Z5466,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6912,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2978,(R Z7624 u83 83),Z2978,Z2978⟩,Z3885⟩⟩,⟨⟨⟨(R u2 Z470 2),Z5002,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1458 96),Z6075,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,(R Z7121 u71 71),Z2341,Z2341⟩,Z3206⟩,⟨⟨Z721,Z5142,Z721,Z721⟩,⟨(R u96 Z1599 96),Z6474,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R (R Z7307 u75 75) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3455⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5303,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6810 u68 68) u83 83),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2774,Z7516,Z2774,Z2774⟩,Z3715⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5549,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u98 Z2177 98),(R Z6946 u83 83),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2999,Z7667,Z2999,Z2999⟩,Z4814⟩⟩,⟨⟨⟨Z522,Z5035,Z522,Z522⟩,⟨Z1503,Z6186,Z1503,Z1503⟩,⟨(R u48 Z2363 48),(R (R Z7168 u71 71) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3264⟩,⟨⟨(R Z774 u71 71),Z5186,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1635 32),Z6710,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z7373 u75 75) u119 119),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3527⟩,⟨⟨Z1133,Z5347,Z1133,Z1133⟩,⟨(R u98 Z1969 98),(R Z6858 u68 68),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2840,(R Z7567 u83 83),Z2840,Z2840⟩,Z3829⟩,⟨⟨Z1343,Z5669,Z1343,Z1343⟩,⟨(R u99 Z2229 99),(R Z6968 u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3050 u115 115),(R Z7714 u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4925,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1351,Z5714,Z1351,Z1351⟩,⟨(R u48 Z2248 48),Z6975,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,(R Z7729 u119 119),Z3077,Z3077⟩⟩,⟨⟨Z588,Z5058,Z588,Z588⟩,⟨Z1509,Z6204,Z1509,Z1509⟩,⟨(R u112 Z2378 112),Z7188,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5197,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z7378 u75 75),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,Z3534⟩,⟨⟨Z1140,Z5356,Z1140,Z1140⟩,⟨Z1993,(R (R Z6865 u68 68) u119 119),Z1993,Z1993⟩,⟨Z2878,(R Z7575 u83 83),Z2878,Z2878⟩,Z3848⟩⟩,⟨⟨⟨Z262,Z4941,Z262,Z262⟩,⟨Z1380,(R Z5954 u68 68),Z1380,Z1380⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,⟨(R (R Z3127 u53 53) u57 57),Z7826,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z647,Z5074,Z647,Z647⟩,⟨(R u32 Z1531 32),(R Z6282 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),(R Z7220 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3382⟩,⟨⟨(R u51 Z954 51),Z5231,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u98 Z1755 98),(R (R Z6745 u68 68) u71 71),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2676 u115 115),(R (R Z7419 u83 83) u119 119),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3618⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u119 119),Z5390,(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨(R u112 Z2070 112),(R (R Z6888 u71 71) u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,(R Z7613 u83 83),Z2946,Z2946⟩,Z3873⟩⟩,⟨⟨⟨Z354,Z4968,Z354,Z354⟩,⟨(R u32 Z1431 32),Z6042,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2328,(R (R Z7069 u71 71) u83 83),Z2328,Z2328⟩,Z3163⟩,⟨⟨Z693,Z5110,Z693,Z693⟩,⟨Z1572,(R Z6404 u83 83),Z1572,Z1572⟩,⟨(R u48 Z2463 48),Z7270,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3436⟩,⟨⟨(R Z1041 u68 68),Z5268,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u98 Z1858 98),(R (R Z6780 u68 68) u83 83),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7495 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3680⟩,⟨⟨Z1254,Z5521,Z1254,Z1254⟩,⟨(R Z2158 u34 34),(R (R Z6919 u75 75) u83 83),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2987,(R Z7630 u83 83),Z2987,Z2987⟩,Z4749⟩⟩,⟨⟨⟨Z497,Z5013,Z497,Z497⟩,⟨Z1480,Z6091,Z1480,Z1480⟩,⟨Z2346,(R Z7152 u71 71),Z2346,Z2346⟩,Z3228⟩,⟨⟨Z737,Z5147,Z737,Z737⟩,⟨(R u96 Z1604 96),(R Z6518 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),(R (R Z7325 u75 75) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3503⟩,⟨⟨Z1105,Z5319,Z1105,Z1105⟩,⟨(R u98 Z1951 98),(R (R Z6815 u68 68) u83 83),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2779,Z7547,Z2779,Z2779⟩,Z3758⟩,⟨⟨Z1317,Z5601,Z1317,Z1317⟩,⟨Z2185,(R Z6955 u119 119),Z2185,Z2185⟩,⟨Z3026,(R Z7674 u119 119),Z3026,Z3026⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4929,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1356,Z5738,Z1356,Z1356⟩,⟨(R u48 Z2260 48),Z6981,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3082,(R Z7804 u119 119),Z3082,Z3082⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5062,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1513,Z6216,Z1513,Z1513⟩,⟨(R u112 Z2388 112),Z7203,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5201,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6725 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7386 u75 75),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3559⟩,⟨⟨Z1145,Z5362,Z1145,Z1145⟩,⟨(R u99 Z2014 99),(R (R Z6870 u68 68) u119 119),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R Z2891 u119 119),(R Z7582 u83 83),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4945,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1407 u75 75) u83 83),(R (R Z5978 u68 68) u83 83),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2307,Z7034,Z2307,Z2307⟩,⟨Z3133,Z7832,Z3133,Z3133⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5078,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z6296,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),(R Z7224 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3392⟩,⟨⟨Z993,Z5247,Z993,Z993⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z6752 u68 68),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2713 113),(R Z7464 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3658⟩,⟨⟨(R u32 Z1215 32),Z5405,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z6902,Z2083,Z2083⟩,⟨Z2965,(R Z7617 u83 83),Z2965,Z2965⟩,Z3877⟩⟩,⟨⟨⟨Z377,Z4974,Z377,Z377⟩,⟨(R u96 Z1445 96),Z6048,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,(R (R Z7099 u71 71) u83 83),Z2334,Z2334⟩,Z3180⟩,⟨⟨Z703,Z5128,Z703,Z703⟩,⟨(R u32 Z1576 32),(R Z6420 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),Z7277,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3443⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5272,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6791 u68 68),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2763,(R Z7500 u83 83),Z2763,Z2763⟩,Z3697⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5537,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2164 98),Z6932,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2991,Z7637,Z2991,Z2991⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5017,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1485,Z6099,Z1485,Z1485⟩,⟨(R u48 Z2350 48),(R Z7157 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3236⟩,⟨⟨Z741,Z5160,Z741,Z741⟩,⟨(R u96 Z1608 96),Z6622,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2515 113),(R (R Z7330 u75 75) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3515⟩,⟨⟨Z1122,Z5332,Z1122,Z1122⟩,⟨(R u98 Z1957 98),(R Z6823 u68 68),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2784,(R Z7553 u119 119),Z2784,Z2784⟩,Z3762⟩,⟨⟨Z1333,Z5612,Z1333,Z1333⟩,⟨Z2205,(R Z6959 u83 83),Z2205,Z2205⟩,⟨Z3032,(R Z7684 u119 119),Z3032,Z3032⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨Z158,Z4933,Z158,Z158⟩,⟨Z1368,Z5746,Z1368,Z1368⟩,⟨(R u112 Z2274 112),Z6990,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3103,(R Z7812 u119 119),Z3103,Z3103⟩⟩,⟨⟨Z621,Z5066,Z621,Z621⟩,⟨Z1517,(R Z6246 u75 75),Z1517,Z1517⟩,⟨(R u48 Z2402 48),Z7210,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3326⟩,⟨⟨Z920,Z5211,Z920,Z920⟩,⟨(R u96 Z1652 96),(R (R Z6731 u68 68) u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R Z7398 u83 83),Z2645,Z2645⟩,Z3566⟩,⟨⟨Z1160,Z5367,Z1160,Z1160⟩,⟨(R u48 Z2045 48),(R (R Z6874 u68 68) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R Z7586 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3865⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4949,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1412 u75 75) u83 83),(R Z6006 u68 68),(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2312,(R Z7039 u71 71),Z2312,Z2312⟩,⟨Z3146,(R Z7837 u119 119),Z3146,Z3146⟩⟩,⟨⟨Z671,Z5085,Z671,Z671⟩,⟨(R u96 Z1549 96),Z6354,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2436 112),Z7232,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3397⟩,⟨⟨Z1015,Z5260,Z1015,Z1015⟩,⟨(R u99 (R u67 Z1800 67) 99),(R (R Z6760 u68 68) u119 119),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2726 113),Z7482,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3666⟩,⟨⟨(R u96 Z1232 96),Z5419,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6906,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7621 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3881⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4983,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1452 96),Z6059,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,(R (R Z7105 u71 71) u83 83),Z2338,Z2338⟩,Z3189⟩,⟨⟨Z715,Z5139,Z715,Z715⟩,⟨(R u32 Z1580 32),(R (R Z6436 u83 83) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),(R Z7288 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3451⟩,⟨⟨Z1077,Z5287,Z1077,Z1077⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6804 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2770,(R Z7508 u119 119),Z2770,Z2770⟩,Z3704⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5545,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u98 Z2171 98),(R Z6942 u119 119),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2996,(R Z7663 u119 119),Z2996,Z2996⟩,Z4779⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5030,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1497,Z6176,Z1497,Z1497⟩,⟨(R u48 Z2360 48),(R Z7161 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3260⟩,⟨⟨Z766,Z5183,Z766,Z766⟩,⟨(R u32 Z1629 32),Z6670,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7370 u75 75),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3522⟩,⟨⟨Z1128,Z5344,Z1128,Z1128⟩,⟨(R u98 Z1963 98),(R (R Z6835 u68 68) u119 119),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2795,(R Z7562 u119 119),Z2795,Z2795⟩,Z3823⟩,⟨⟨Z1339,Z5665,Z1339,Z1339⟩,⟨Z2218,(R Z6965 u83 83),Z2218,Z2218⟩,⟨(R Z3046 u115 115),Z7710,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u2 Z258 2),Z4937,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1375,Z5879,Z1375,Z1375⟩,⟨(R u112 Z2281 112),Z7015,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3109,Z7818,Z3109,Z3109⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5070,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),(R Z6270 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2406 48),Z7214,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3335⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5224,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),(R (R Z6740 u68 68) u71 71),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2672,(R Z7415 u83 83),Z2672,Z2672⟩,Z3614⟩,⟨⟨Z1165,Z5375,Z1165,Z1165⟩,⟨(R u112 Z2061 112),(R (R Z6879 u68 68) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2934 113),(R (R Z7608 u83 83) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3869⟩⟩,⟨⟨⟨Z320,Z4956,Z320,Z320⟩,⟨(R u32 Z1420 32),(R Z6026 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2316,(R Z7051 u71 71),Z2316,Z2316⟩,⟨Z3155,Z7842,Z3155,Z3155⟩⟩,⟨⟨Z679,Z5097,Z679,Z679⟩,⟨(R u96 Z1559 96),Z6383,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2458 48),Z7240,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3425⟩,⟨⟨(R Z1037 u83 83),Z5264,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u99 (R u98 Z1845 98) 99),(R (R Z6771 u68 68) u75 75),(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨Z2749,(R Z7489 u83 83),Z2749,Z2749⟩,Z3672⟩,⟨⟨(R u96 Z1241 96),Z5467,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6913 u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2982,(R Z7625 u83 83),Z2982,Z2982⟩,Z3886⟩⟩,⟨⟨⟨Z471,Z5003,Z471,Z471⟩,⟨Z1466,Z6076,Z1466,Z1466⟩,⟨Z2342,(R Z7122 u71 71),Z2342,Z2342⟩,Z3207⟩,⟨⟨Z723,Z5143,Z723,Z723⟩,⟨(R u96 Z1600 96),Z6475,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2480 112),(R (R Z7316 u75 75) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3456⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5304,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1924,(R (R Z6811 u68 68) u83 83),Z1924,Z1924⟩,⟨Z2775,Z7517,Z2775,Z2775⟩,Z3716⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5561,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2178,Z6947,Z2178,Z2178⟩,⟨(R u51 Z3004 51),Z7668,(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4821⟩⟩,⟨⟨⟨Z531,Z5044,Z531,Z531⟩,⟨Z1504,Z6188,Z1504,Z1504⟩,⟨(R u48 Z2364 48),(R (R Z7169 u71 71) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5193,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u32 Z1636 32),(R (R Z6713 u68 68) u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2555 113),(R Z7374 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩,⟨⟨Z1134,Z5349,Z1134,Z1134⟩,⟨Z1974,(R (R Z6859 u68 68) u119 119),Z1974,Z1974⟩,⟨Z2841,(R Z7570 u83 83),Z2841,Z2841⟩,Z3830⟩,⟨⟨Z1347,Z5705,Z1347,Z1347⟩,⟨(R u99 Z2232 99),(R Z6969 u83 83),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3051 u115 115),Z7718,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25403 ok25403)
