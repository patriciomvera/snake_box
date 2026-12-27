import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s43452 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3473689) (lf 1107976775717404692) (lf 286731)) (node (lf 122606218076311) (lf 1116985074618007587) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 6862963501421172195358) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1318932) (lf 8389369941) (lf 8389369941))) (node (node (lf 1269899) (lf 3342661) (lf 10335764506) (lf 1269899)) (node (lf 101716168335525) (lf 1080976068271767619) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 7600959373956556062766) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 945847192018108454) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6420178585566483398790) (lf 3195253) (lf 14093746258) (lf 6420178585566483398790)) (node (lf 855780697969049742) (lf 6641539514444890226704) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059683840142) (lf 9150666036628746534988) (lf 122059683840142) (lf 122059683840142)) (node (lf 69826975031351) (lf 1157560360539963508) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210760) (lf 702645109250031640) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 9371864807339775852568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 141296371875848) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711701987074490430) (lf 9396240396) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 1099005860212703252) (lf 11208302727)) (node (lf 1319065) (lf 810743594935025710) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 9371864810638310735902) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 882794047717539862) (lf 6376087639) (lf 6376087639))) (node (node (lf 112710479093899) (lf 3490125) (lf 11006738468) (lf 112710479093899)) (node (lf 8560118009301034123428) (lf 1117009263874179139) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 9371846809433940754486) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 1157540566109143108) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059469) (lf 3506553) (lf 16375562356) (lf 114908697059469)) (node (lf 11879686313) (lf 7379535378184181071888) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 9150566962934502342742) (lf 14027432137) (lf 14027432137)) (node (lf 66528306077785) (lf 8559982879317617229832) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50029859659787) (lf 1134990677303123992) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 891801246301208588) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 6125057700878335901710) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989886728896521) (lf 3522857) (lf 10067214358) (lf 1188989886728896521)) (node (lf 94569275629700) (lf 927840484519862324) (lf 94569275629700) (lf 94569275629700)) (node (lf 46734412161093) (lf 7896026211044618059816) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 891801247240732698) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980775231620) (lf 3408225) (lf 882796794617561126) (lf 7527046286980775231620)) (node (lf 1417261) (lf 1117024657037197347) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9298077849736501100602) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856946281) (lf 108862456578118) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039680132481045) (lf 3473791) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 11363464596172608667668) (lf 6198808653873847435288) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14631485651) (lf 9372081032898448162936) (lf 14631485651) (lf 14631485651)) (node (lf 9445854496202495295672) (lf 9002956938666584981512) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1286173) (lf 1134992876326379548) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 7379517370382741323804) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 141296640409612) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 9076680867865308987406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 738675008532152346) (lf 110512261243017)) (node (lf 1384489) (lf 981886979388497978) (lf 1384489) (lf 1384489)) (node (lf 12027664488512367419458) (lf 9298239969427482083368) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105567) (lf 747687706754334756) (lf 2105567) (lf 2105567))) (node (node (lf 9961593105864873598986) (lf 3342697) (lf 115461874925636) (lf 9961593105864873598986)) (node (lf 846773498580074636) (lf 7379382255796850196496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960037978252) (lf 9150666026733141884986) (lf 120960037978252) (lf 120960037978252)) (node (lf 1675407239156768820) (lf 17248993398) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118209782161559) (lf 927820693310300176) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 8043537104443686584344) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 121510330785989) (lf 738678858701897736) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658288700) (lf 6125057699778824273932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 1080950779504255006) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9371864809538799108124) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195859) (lf 945844441963970574) (lf 67626341195859) (lf 67626341195859)) (node (lf 3457297) (lf 1044913187063660558) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 1098986069003108372) (lf 1138821)) (node (lf 7010483411371519295630) (lf 783720897659125804) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 8043591150937750011934) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 17247862804) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217674763) (lf 3260743) (lf 747687705345048612) (lf 42334217674763)) (node (lf 128104984289447) (lf 1135019264605519939) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 9372026949020989390894) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551554600) (lf 91270270517286) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7600842271574581174406) (lf 3162487) (lf 14093860946) (lf 7600842271574581174406)) (node (lf 3288719377) (lf 7895918111459421437968) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 9372062994310682837068) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537855774774) (lf 6051171642093026263048) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 972865490711134344) (lf 774702703288090648) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3825655833) (lf 9298239960631389061144) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 725157614727577612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754602934462) (lf 1044913185855012878) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 6125057705276382412822) (lf 13355835527)) (node (lf 1351717) (lf 927837185984806947) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 8043744273325080887326) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 1157540563022135318) (lf 6376054863) (lf 6376054863))) (node (node (lf 112709673787525) (lf 3195219) (lf 11006853156) (lf 112709673787525)) (node (lf 8560118009301034107016) (lf 981902372551442467) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 8043744286519220420662) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441600868396) (lf 1107993271278157892) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114908697043081) (lf 3244411) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686377) (lf 7896107262643771342864) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 9298239994716249522262) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445145505848) (lf 91268592222216) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102815008792731) (lf 711654507528044572) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 9297870667660967264284) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 17248124940) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 738668411462385678) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499207) (lf 3506477) (lf 10067329046) (lf 110510650499207)) (node (lf 10846928735012546469922) (lf 1135006070465912884) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1459212463857246274) (lf 8855274917277769089064) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 778333) (lf 17248239642) (lf 778333) (lf 778333))) (node (node (lf 25839664226315) (lf 3514795) (lf 11140956198) (lf 25839664226315)) (node (lf 59927477723149) (lf 1144046255204073507) (lf 59927477723149) (lf 59927477723149)) (node (lf 59929625468997) (lf 8855364999165921312826) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279994892218925104) (lf 108862456676422) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47830836387863) (lf 684626312694005776) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622757) (lf 8043483061248158040088) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158293) (lf 141302814277665) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 6124958620587021942796) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237020685) (lf 783713199668355102) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074925) (lf 7379535384781250838556) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1157507577135939598) (lf 14564384981) (lf 14564384981)) (node (lf 3293449) (lf 891790798927478798) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7379454317793297612932) (lf 3375425) (lf 738675009471676442) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 918844280247222307) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393167559) (lf 7527055302971760164908) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 945846092506480676) (lf 2105565) (lf 2105565))) (node (node (lf 87420906365063) (lf 3211631) (lf 134153572876356) (lf 87420906365063)) (node (lf 34637770711055) (lf 5829873768000938803216) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 9371864833728054919240) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028021) (lf 1108000967859552338) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 819742003801809030) (lf 963849490866135056) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16577405111) (lf 7379508360984463310872) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206597) (lf 1157532865501102088) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754468896956) (lf 747674511205515276) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 34636696870927) (lf 1144001175226703902) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 9150566931048665137180) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1157559254183215118) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 882790193923571732) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 11074084997) (lf 3391773) (lf 15570108436) (lf 11074084997)) (node (lf 8191210140627843072142) (lf 918828887084392492) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516153) (lf 8043618172535514284062) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 135250735710228) (lf 14832853149) (lf 14832853149))) (node (node (lf 42334217805837) (lf 3408201) (lf 747687706284572708) (lf 42334217805837)) (node (lf 97318121808009) (lf 981897974504865827) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 7822320306140008218676) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 91270270631974) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854093) (lf 3277175) (lf 135255500439656) (lf 26939175854093)) (node (lf 7583703085) (lf 8043537100045640073232) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 8855419053356566134862) (lf 5436448785) (lf 5436448785)) (node (lf 140204310192311) (lf 8559928836122088685576) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 900803493190197272) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 6420178592157042720796) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 725162012774154252) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056893) (lf 7231799294908138962958) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 9002749780780306956310) (lf 7305658333200028598407)) (node (lf 1315079681179164706) (lf 1080959575597105187) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1450145) (lf 9371927861033094037534) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 141297311399958) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293049477) (lf 3342675) (lf 1107975676206366756) (lf 95118293049477)) (node (lf 12550774923) (lf 1135024762163740707) (lf 12550774923) (lf 12550774923)) (node (lf 128107668906181) (lf 9150666024534118629430) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574767) (lf 13288874054) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12483739828) (lf 7600977371862391160848) (lf 12483739828) (lf 12483739828)) (node (lf 1522263958689046594) (lf 9372081014206750490710) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775456473) (lf 115457848393736) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008776331) (lf 918820090991108124) (lf 102815008776331) (lf 102815008776331)) (node (lf 1414197357364871227) (lf 8043537106642709839900) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9076798002144061472918) (lf 76973196189708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 91268994875406) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92918464454789) (lf 3440943) (lf 1044917585110171670) (lf 92918464454789)) (node (lf 100617059377319) (lf 981884780365135907) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 8043681228427855724584) (lf 117111747289221) (lf 117111747289221)) (node (lf 761937) (lf 141297579819034) (lf 761937) (lf 761937))) (node (node (lf 43433863553039) (lf 3228003) (lf 11141070886) (lf 43433863553039)) (node (lf 90673421238059478307602444) (lf 1144050653250650147) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 8855401027962940342330) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140753663295664) (lf 14093918290) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1252047977422454807) (lf 711647910458277904) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16443154597) (lf 7379409281792660979736) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045589) (lf 725156514947497992) (lf 64327672045589) (lf 64327672045589)) (node (lf 1702429936633724986) (lf 747674506507747340) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736230924) (lf 837756396606275614) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107757) (lf 9150422815860589019164) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 747686058359308302) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 127552879132686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3506497) (lf 9002893898167406329882) (lf 1006739467)) (node (lf 57727112224777) (lf 1080973869248479299) (lf 57727112224777) (lf 57727112224777)) (node (lf 117661570236615) (lf 9371864818334892130348) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 1157559255659610148) (lf 1777825) (lf 1777825))) (node (node (lf 113811198713999) (lf 3375473) (lf 127556637229126) (lf 113811198713999)) (node (lf 11142328850567662002190) (lf 6862891436130552741904) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929432590) (lf 9372026963314640552008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138555110105268) (lf 1157560359734657128) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 963870386419851398) (lf 1080943082922598416) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292311) (lf 8043618169236979400728) (lf 12819292311) (lf 12819292311)) (node (lf 1098997070630109380) (lf 10805641224) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243729007) (lf 107761535320076) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882882575) (lf 900812289283219496) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 9298239962830412316700) (lf 4228309039) (lf 4228309039)) (node (lf 122060556427418) (lf 88521021014036) (lf 122060556427418) (lf 122060556427418)) (node (lf 3162391) (lf 1044925280483049492) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 13221798021) (lf 3359007) (lf 16509747220) (lf 13221798021)) (node (lf 270361) (lf 1080958476085649452) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 7600959365160463040542) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 738678859641421846) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797121271134789642) (lf 3539273) (lf 891802893555384356) (lf 9887797121271134789642)) (node (lf 128104447385737) (lf 1135020364117164067) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 9372026952319524274228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957033337000) (lf 13154656324) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 16375513198) (lf 82209907429036952849072140)) (node (lf 11879702701) (lf 7527055287578597376016) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 9298239993616737894484) (lf 14027448525) (lf 14027448525)) (node (lf 136356019486902) (lf 9126969352) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 32437539397643) (lf 981868287690563608) (lf 32437539397643) (lf 32437539397643)) (node (lf 12416639157) (lf 7379409283991684235292) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 1157515273583230988) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105597) (lf 9076473702282449567758) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926016521) (lf 3375401) (lf 107762206408726) (lf 40134926016521)) (node (lf 99517145063557) (lf 1144009971319816227) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 9372080983420424912926) (lf 565315) (lf 565315)) (node (lf 17114587355) (lf 738678859909857306) (lf 17114587355) (lf 17114587355))) (node (node (lf 6346382602072256233604) (lf 3440987) (lf 7748515307749944885286) (lf 6346382602072256233604)) (node (lf 1532079) (lf 1117012562409111587) (lf 1532079) (lf 1532079)) (node (lf 128107668906121) (lf 9372080996614564446262) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648386740367253550) (lf 1157540566243360838) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 9298239956233342550032) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 9372081016405773746266) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812360920) (lf 134149546344456) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 981871590655615114) (lf 981870486713819164) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564859) (lf 7527055294175667142684) (lf 1564859) (lf 1564859)) (node (lf 8120901719) (lf 1157559254048997388) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 747675611656667150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261111941) (lf 3424565) (lf 1098960780638715926) (lf 110512261111941)) (node (lf 100067236446375) (lf 1135007169977540662) (lf 100067236446375) (lf 100067236446375)) (node (lf 116561655931012) (lf 9371864816135868874792) (lf 116561655931012) (lf 116561655931012)) (node (lf 106390194915959185433296928) (lf 1107974029354909722) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43433863667727) (lf 3178857) (lf 1098969576329019430) (lf 43433863667727)) (node (lf 11611185293) (lf 5756068777307456864272) (lf 11611185293) (lf 11611185293)) (node (lf 120960239378628) (lf 8855419042361449857082) (lf 120960239378628) (lf 120960239378628)) (node (lf 68727597867061) (lf 2105452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985504407) (lf 810727102260609040) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 6641584554839210524696) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 88519813005320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732019261) (lf 82472767504396) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990879889489084556) (lf 927828389891956766) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12685107357) (lf 7896107269240841109532) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 891801246435426318) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 135249460641806) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10403029131) (lf 3195205) (lf 10335649818) (lf 10403029131)) (node (lf 89464347826477860678582308) (lf 1144024264971190339) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117661570228358) (lf 9298239971626505338924) (lf 117661570228358) (lf 117661570228358)) (node (lf 23757078562) (lf 1157533967026012198) (lf 23757078562) (lf 23757078562))) (node (node (lf 96217938911367) (lf 3482023) (lf 135253218738246) (lf 96217938911367)) (node (lf 97318524477583) (lf 8855139796094808195088) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378695822) (lf 8855401037858544992332) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2023543) (lf 10805526636) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 1134986279256612880) (lf 31337759301641) (lf 31337759301641)) (node (lf 16577388695) (lf 7896107267041817853976) (lf 16577388695) (lf 16577388695)) (node (lf 48934106587159) (lf 1044923633363648520) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975227999) (lf 9396125708) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86441664369572614550798358) (lf 963862685005930536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 6715371534432717832222) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 107762944606228) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 11140382740) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548875) (lf 3490073) (lf 91267652698132) (lf 548875)) (node (lf 105014032031887) (lf 1116985074618228776) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 8043555122140730982430) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 115459526115348) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 3162439) (lf 7305658340891777351716) (lf 1155085)) (node (lf 92919941079177) (lf 1117004865827602467) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 9371864819434403758126) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1157540564095877158) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600770206283894702214) (lf 3277173) (lf 14093762642) (lf 7600770206283894702214)) (node (lf 1450033) (lf 7379409277394614468624) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9298239989218691383372) (lf 1712209) (lf 1712209)) (node (lf 1684415537923154006) (lf 135250735743094) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84628054252200188107194376) (lf 711652306357305368) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515577) (lf 9371900836136794882072) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 1157559253780561928) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754603131102) (lf 9003056020057410568204) (lf 140754603131102) (lf 140754603131102)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 1108013059601661972) (lf 13355786375)) (node (lf 1319057) (lf 819750794189783086) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 9298086841542593069086) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1157533965952270358) (lf 6376087631) (lf 6376087631))) (node (node (lf 112711552835723) (lf 3539277) (lf 11006754852) (lf 112711552835723)) (node (lf 8560081976655523119240) (lf 1135023662652096547) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 9371864823832450269238) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 1157552660737228868) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015049) (lf 3539321) (lf 16509780086) (lf 97316511015049)) (node (lf 11879686289) (lf 8043618164838932889616) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9298140915524447191126) (lf 16174948557) (lf 16174948557)) (node (lf 66528306077753) (lf 6125057697579801018376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50031738740763) (lf 1143997876691820568) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 8043492070646436053020) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 9395511308) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 7305649321597894688782) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989886728962057) (lf 3375405) (lf 10067230742) (lf 1188989886728962057)) (node (lf 98967322140804) (lf 981883680853491747) (lf 98967322140804) (lf 98967322140804)) (node (lf 11953868503918762827842) (lf 9371765736944066543656) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587343) (lf 10335035418) (lf 17114587343) (lf 17114587343))) (node (node (lf 7527046286980976582788) (lf 3440993) (lf 108862791794726) (lf 7527046286980976582788)) (node (lf 59926672416805) (lf 1117024657037197379) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 9371864826031473524794) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856946257) (lf 141300532625478) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243039680132513813) (lf 3506559) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 11363716799950966136868) (lf 6862891440528599253016) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 141296371245064) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 1044909887723470856) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15944730714125) (lf 1144000075715076124) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 7896026204447548293148) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 88520215658510) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 108861181181966) (lf 3211529) (lf 3211529)))) (node (node (node (lf 6198790635083801870468) (lf 3359035) (lf 738675008666370074) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 1080966172666970147) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468216364308684866) (lf 9372026945722454507560) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1826977) (lf 882795697723179044) (lf 1826977) (lf 1826977))) (node (node (lf 87420906365067) (lf 3178861) (lf 127556503011396) (lf 87420906365067)) (node (lf 1433647) (lf 7600743184681767469072) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 9298239979323086733370) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675405039931916340) (lf 1319034) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100615985488007) (lf 927820693310562320) (lf 100615985488007) (lf 100615985488007)) (node (lf 11437512784544570728486) (lf 7379472332187444281368) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134705007206611) (lf 747686057956655112) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672121417788) (lf 90169349013516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 17044242358287) (lf 1116979577060089886) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 8043735265026314502172) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 1157552657113350158) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490065) (lf 1107963581846962190) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 13288128532) (lf 1138823)) (node (lf 8191075032088930599054) (lf 810742495423397932) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 7896026205547059920926) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 10805428244) (lf 14832853205) (lf 14832853205))) (node (node (lf 24740957921293) (lf 3293511) (lf 747687705479266340) (lf 24740957921293)) (node (lf 101716168335497) (lf 1144026463994478627) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 9372080992216517935150) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361843598065704) (lf 141298385125414) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7600842271574514024582) (lf 3211639) (lf 15570141288) (lf 7600842271574514024582)) (node (lf 7583703087) (lf 8043492064049366286352) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 9372081008709192351820) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672215) (lf 7231763262812585050120) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972878685320454294) (lf 783709902542848024) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8120639543) (lf 9372026936926361485336) (lf 8120639543) (lf 8120639543)) (node (lf 103366625961301253300994070) (lf 1157503178955145228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153061708849987774) (lf 1098956382188765198) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 90170020102166) (lf 11208417415)) (node (lf 29140078370853) (lf 954858784151855150) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 8855419026968287068190) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1044923634303172630) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293082253) (lf 3227987) (lf 945846089083928612) (lf 95118293082253)) (node (lf 12550791341) (lf 1080981565829988387) (lf 12550791341) (lf 12550791341)) (node (lf 128106595147913) (lf 8855401025763917086774) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639371844329504812) (lf 1157560357318737988) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114910844559497) (lf 3277179) (lf 114910844559497) (lf 114910844559497)) (node (lf 16174686353) (lf 8043681215233716191248) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 9372026971011221946454) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955257345633878072) (lf 7748380183268449107976) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407194837147) (lf 774704902311346204) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 9371657643955939688476) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 1044923633632083980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 738668411596603406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001325703) (lf 3522861) (lf 945838392502534166) (lf 92919001325703)) (node (lf 1324083581899038754) (lf 1144013269854871604) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 117111747322053) (lf 9150422822457658785832) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 945844442769276954) (lf 778329) (lf 778329))) (node (node (lf 43431850270731) (lf 3539297) (lf 11140972582) (lf 43431850270731)) (node (lf 11068316686594672459788) (lf 1144046255204073539) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551661581) (lf 8043735281518988918842) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789224625) (lf 141300532723782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447000599) (lf 702640709056036880) (lf 47832447000599) (lf 47832447000599)) (node (lf 16443187381) (lf 6198817661073102192664) (lf 16443187381) (lf 16443187381)) (node (lf 48933972254741) (lf 17247862817) (lf 48933972254741) (lf 48933972254741)) (node (lf 1702429936701104218) (lf 78074720927756) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51131384569877) (lf 783713201077731358) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074909) (lf 7527109337371195686940) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 725164211931660302) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 9076689875064563744782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7379454317793767399558) (lf 3408193) (lf 91269800181786) (lf 7379454317793767399558)) (node (lf 26940786663433) (lf 981894675969933347) (lf 26940786663433) (lf 26940786663433)) (node (lf 113812943986823) (lf 9371765739143089799212) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 1044925284308811812) (lf 1810593) (lf 1810593))) (node (node (lf 96216999387271) (lf 3244399) (lf 135253084520516) (lf 96216999387271)) (node (lf 61026049777679) (lf 6198808649475800924176) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 8855419050058031251528) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641074869) (lf 1157560358258262098) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963857191877664902) (lf 963849490866397200) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101717107859607) (lf 7379517368183718068248) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 891801246032773128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153060609204125884) (lf 747674511339733004) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52228882915343) (lf 1144001175226966046) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 9298140883638609985564) (lf 4228341807) (lf 4228341807)) (node (lf 122060556427474) (lf 88520216494094) (lf 122060556427474) (lf 122060556427474)) (node (lf 3277077) (lf 10334978068) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 13221568645) (lf 3440925) (lf 884756) (lf 13221568645)) (node (lf 1318945) (lf 954857684640038947) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 9150422816960100646942) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 141303753916436) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887652997286160605194) (lf 3424585) (lf 107763145932836) (lf 9887652997286160605194)) (node (lf 128104984289445) (lf 1080977167783411747) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 9371864822732938641460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 891820489163980868) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898509) (lf 3309943) (lf 15570255976) (lf 44531361898509)) (node (lf 3288670225) (lf 6420241635954756255760) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 9298239990318203011150) (lf 7583965257) (lf 7583965257)) (node (lf 139654621749462) (lf 9076437670186895654920) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 17044376608779) (lf 918817891968114712) (lf 17044376608779) (lf 17044376608779)) (node (lf 3825541145) (lf 6641539521041959993372) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 1157507577001721868) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 7305586271203111387150) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1122313) (lf 3260711) (lf 9076536757075279380502) (lf 1122313)) (node (lf 1315079681447600162) (lf 1080959575597277230) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 2105521) (lf 9150666011339979096094) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1157559254720086038) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093893) (lf 3391829) (lf 90168141660196) (lf 112710479093893)) (node (lf 1532077) (lf 1135024762163740739) (lf 1532077) (lf 1532077)) (node (lf 119310502109321) (lf 9298239977124063477814) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856700463) (lf 13288611910) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1491124) (lf 9371864802941729341456) (lf 1491124) (lf 1491124)) (node (lf 1522266157712302146) (lf 9150666044325327929434) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905775456441) (lf 127552476479496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194820747) (lf 918820090991370268) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548475) (lf 6862963500321660567580) (lf 1548475) (lf 1548475)) (node (lf 9076798001593970114710) (lf 88520082178060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 747675610717143054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3457327) (lf 82470754942998) (lf 110510650499205)) (node (lf 96218610196615) (lf 1080963973643788342) (lf 96218610196615) (lf 96218610196615)) (node (lf 116561924391109) (lf 9371846801737359360040) (lf 116561924391109) (lf 116561924391109)) (node (lf 729169) (lf 88521021702170) (lf 729169) (lf 729169))) (node (node (lf 25840603750411) (lf 3260771) (lf 9002956955159259398182) (lf 25840603750411)) (node (lf 11879686309) (lf 1144050653250650179) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114897932) (lf 9150548933142830039098) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011328954544) (lf 17248698450) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1252047979033067543) (lf 756683906732064784) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 134702859460773) (lf 7600770210677578252312) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 1157502079175065608) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 882782497342128140) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 900806791725080606) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 9297996768450533867548) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 747675612126429198) (lf 16711885013) (lf 16711885013)) (node (lf 3326221) (lf 9530343438) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1812045835) (lf 3522881) (lf 108861986488346) (lf 1812045835)) (node (lf 57727649128457) (lf 1117002666804314179) (lf 57727649128457) (lf 57727649128457)) (node (lf 963883583378350214) (lf 8855419034664868462636) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105553) (lf 1107975679092113444) (lf 2105553) (lf 2105553))) (node (node (lf 96217938911371) (lf 3408241) (lf 13288439878) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 7379400270195359711248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 9372062992111659581512) (lf 114912858267791) (lf 114912858267791)) (node (lf 136355885252788) (lf 127554154348648) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1253401) (lf 1080943082922860560) (lf 1253401) (lf 1253401)) (node (lf 16577454263) (lf 7527172385566955733016) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653364932) (lf 9127862280) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827243728991) (lf 108861046964236) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52231030431767) (lf 918826688060915747) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309023) (lf 9372026939125384740892) (lf 4228309023) (lf 4228309023)) (node (lf 120960977617050) (lf 90170758299668) (lf 120960977617050) (lf 120960977617050)) (node (lf 3211543) (lf 90167335747604) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 882795696314450053) (lf 3408159) (lf 999444) (lf 882795696314450053)) (node (lf 270353) (lf 1135001672419213347) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 8043681222930297585694) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 1157515274254319638) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743115) (lf 3391821) (lf 891802894360690724) (lf 95117487743115)) (node (lf 128104984289417) (lf 1135020364117164099) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 9372080995515052818484) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355079848104) (lf 13154394180) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 16509747310) (lf 82209907429036952849072136)) (node (lf 11879702697) (lf 7379508356586416799760) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 9372026969911710318676) (lf 14027448521) (lf 14027448521)) (node (lf 139654554370230) (lf 1044909887320129544) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 50029725442059) (lf 981868287690825752) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416639145) (lf 7526983236581629083676) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 747686058225090572) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105593) (lf 675618017618608142) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 108861718052886) (lf 40134926082057)) (node (lf 99517413499013) (lf 1144009971319988270) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 8855211866882985787432) (lf 581699) (lf 581699)) (node (lf 14967070879) (lf 738675009941438490) (lf 14967070879) (lf 14967070879))) (node (node (lf 7526974222789667537028) (lf 3539291) (lf 882796793678037030) (lf 7526974222789667537028)) (node (lf 1433739) (lf 1135026961187029027) (lf 1433739) (lf 1433739)) (node (lf 8560262142083443769540) (lf 8043681238323460374586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1648379043718479918) (lf 1157552660871446598) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 9372026932528314974224) (lf 64325255864341) (lf 64325255864341)) (node (lf 119861130461395) (lf 9298276037806919712880) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812360888) (lf 135249057988616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981886983952629915) (lf 1080949679992627228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 7600842270470639566876) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 1107974028415385612) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 7305793436785970806798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 6125057707475405668378) (lf 92919001391241)) (node (lf 95668787273862) (lf 1144014369366499382) (lf 95668787273862) (lf 95668787273862)) (node (lf 116561924366468) (lf 9371909852132142661672) (lf 116561924366468) (lf 116561924366468)) (node (lf 1827037) (lf 88521021800474) (lf 1827037) (lf 1827037))) (node (node (lf 9961448981879765196810) (lf 3211625) (lf 91267653271590) (lf 9961448981879765196810)) (node (lf 12684992653) (lf 5829855753602429288464) (lf 12684992653) (lf 12684992653)) (node (lf 990906280989720716) (lf 9150566947541339553850) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528305913909) (lf 2105454) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 819734301515366416) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 6715371531134182948888) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 141296371138568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366109) (lf 8559964867118130970636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224602) (lf 963857187447529502) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091067) (lf 8043681221830785957916) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 1157533965415399438) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 9530458126) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155211) (lf 3227973) (lf 10335666202) (lf 1155211)) (node (lf 89464347826477860678582280) (lf 954875276826345507) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 11140382753) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955783) (lf 3506545) (lf 13288554566) (lf 113810124955783)) (node (lf 12819226791) (lf 9371648630159615164432) (lf 12819226791) (lf 12819226791)) (node (lf 114363102445710) (lf 9371909871923351961676) (lf 114363102445710) (lf 114363102445710)) (node (lf 69827109511255) (lf 141303619682414) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 31337759285257) (lf 1143993478645309456) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 8043681219631762702360) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 1157552656710696968) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457138711704186634747966) (lf 9396142092) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798350) (lf 981877083783626787) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 7379454321087469649950) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 141300398063636) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 945847186716147732) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 141841429446666) (lf 3522841) (lf 891820483057057812) (lf 141841429446666)) (node (lf 122606218076303) (lf 1134999473396146216) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 7379481342685233922078) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 141301337702420) (lf 8389369933) (lf 8389369933))) (node (node (lf 42332338626571) (lf 3211591) (lf 91270471270436) (lf 42332338626571)) (node (lf 128104447402149) (lf 1117004865827602499) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9371873826633658515502) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361844068098120) (lf 1044926383820439590) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 134154512400466) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 7526983229984559317008) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 9372026965513663807564) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537923153974) (lf 76974940848136) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119307280507017) (lf 711652308504789016) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655861) (lf 8043744270026546003992) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907479) (lf 1107974028146950152) (lf 65427317907479) (lf 65427317907479)) (node (lf 140754603131070) (lf 891790796242714638) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 127551536955412) (lf 10134610055)) (node (lf 303139) (lf 918829986595848227) (lf 303139) (lf 303139)) (node (lf 1548465) (lf 9371873817837565493278) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 10805755926) (lf 8523604059) (lf 8523604059))) (node (node (lf 86321394720901) (lf 3490127) (lf 134151425392676) (lf 86321394720901)) (node (lf 8560118005452542083208) (lf 1135023662652096579) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 9371873831031705026614) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 141300398391364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 3187075) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686381) (lf 7600959357463881646096) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 9371927891819419615318) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445950943288) (lf 90169080578056) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10404369013426366930954) (lf 1143997876692082712) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16711622837) (lf 8855148809891132719132) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 10805673996) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 90169483231246) (lf 3219847) (lf 3219847)))) (node (node (node (lf 84122371432583) (lf 3391789) (lf 134150485868566) (lf 84122371432583)) (node (lf 98967590576260) (lf 1080962874132160564) (lf 98967590576260) (lf 98967590576260)) (node (lf 1459208065542299714) (lf 7379535391378320605224) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14966972575) (lf 10805788698) (lf 14966972575) (lf 14966972575))) (node (node (lf 1171471) (lf 3473761) (lf 115459861659686) (lf 1171471)) (node (lf 59927477723173) (lf 1135039055815114787) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 7896134307331279798330) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 111225898279995991998988336) (lf 1157559257941311558) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 11363716799950966136852) (lf 7379400274593406222360) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158341) (lf 88519813898248) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979451) (lf 9076842994153359736840) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537051025429) (lf 756691603313459230) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 8043600157037493141532) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 141296773791758) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 7748524301755060109326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7379382255801213173892) (lf 3391803) (lf 9002749782979330211866) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 1135009369000722467) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468220762355195970) (lf 9372062974519473537064) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810649) (lf 891802896977936420) (lf 1810649) (lf 1810649))) (node (node (lf 96216999387275) (lf 3244397) (lf 13154222148) (lf 96216999387275)) (node (lf 26941189316623) (lf 8043465042451602014224) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 9372026955618059157562) (lf 1695823) (lf 1695823)) (node (lf 1675407238955171892) (lf 2105466) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118209782210711) (lf 954842291477176336) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639143) (lf 7379481339386699038744) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319301) (lf 1157516372826439688) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792886373586534460) (lf 738667312890281996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870935) (lf 1134993975837745182) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 8043744272225569259548) (lf 16980091053) (lf 16980091053)) (node (lf 12765570287955625000986) (lf 141296774512654) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522833) (lf 747680004065902612) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 9262121092) (lf 3293467) (lf 1098987168514752532) (lf 9262121092)) (node (lf 8191210140627843104918) (lf 819749694678155308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 8043600158137004769310) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 17247879188) (lf 14832853197) (lf 14832853197))) (node (node (lf 42333143965709) (lf 3342663) (lf 9002758795676143108132) (lf 42333143965709)) (node (lf 128105521160359) (lf 1144026463994478659) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 9371765743541136310324) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803273) (lf 1157559255793827878) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3228023) (lf 15570157672) (lf 1187857)) (node (lf 3288703017) (lf 9371657637358869921808) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 9298122896727891165262) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672183) (lf 7305550239107557474312) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 810731500307120152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825639465) (lf 9372080980121890029592) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 88520081440780) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105473) (lf 1107963581577723918) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 738672809508896790) (lf 13355901063)) (node (lf 10773132750418941878306) (lf 963865983540641827) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1515681) (lf 9150566932148176764958) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 1157552657650221078) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479126669) (lf 3277139) (lf 90167336337444) (lf 112710479126669)) (node (lf 11745468555) (lf 1117010363385823267) (lf 11745468555) (lf 11745468555)) (node (lf 128107132035269) (lf 9371909859828724056118) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639378441399271468) (lf 107762945048644) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 6493974569610265067656) (lf 3309947) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12550856885) (lf 9150485859658302554128) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 9298276023513268551766) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 107761266884616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102814874558603) (lf 783712101566103580) (lf 102814874558603) (lf 102814874558603)) (node (lf 1531963) (lf 6862945485923151052828) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1157552656979132428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 9002749776382260445198) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187370119) (lf 3359023) (lf 1044917584304865302) (lf 110511187370119)) (node (lf 1324087979945549858) (lf 900819985864613942) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 112713432342661) (lf 7600959370658021179432) (lf 112713432342661) (lf 112713432342661)) (node (lf 778321) (lf 1157540563290570778) (lf 778321) (lf 778321))) (node (node (lf 25840603766799) (lf 3162467) (lf 134151559610406) (lf 25840603766799)) (node (lf 11068532865974057410596) (lf 1135043453861691427) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12249124504285802504260) (lf 8855392020763685584954) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140753663492304) (lf 14093533217) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 47832447049751) (lf 702640711203520528) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058213) (lf 6420178589958019465240) (lf 12685058213) (lf 12685058213)) (node (lf 64327672045637) (lf 141303619682337) (lf 64327672045637) (lf 64327672045637)) (node (lf 1702429936701104186) (lf 9002650696090946486284) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 85837127663781805736280084) (lf 819741998096760862) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107765) (lf 8043618171436002656284) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 738678859104550926) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 891790799732785166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454317793767399556) (lf 3440961) (lf 747682208726433818) (lf 7379454317793767399556)) (node (lf 31338833174537) (lf 981894675969933379) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 8043618180232095678508) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777873) (lf 1157552658589745188) (lf 1777873) (lf 1777873))) (node (node (lf 113809185431687) (lf 3285391) (lf 13154336836) (lf 113809185431687)) (node (lf 11142112670088899641358) (lf 6420169578360718196752) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 61028197523471) (lf 9150666034429723279432) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 141302814310504) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419859607) (lf 981863889644052496) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135802102669479) (lf 9371765728147973521432) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 1157533965012746248) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140754468700348) (lf 9002758782482003574796) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 52231030431771) (lf 783718698635870248) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 9371927859933582409756) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253867162) (lf 88520752545812) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293461) (lf 747687700647411732) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 11074117765) (lf 3473693) (lf 901140) (lf 11074117765)) (node (lf 270367) (lf 981879282806915107) (lf 270367) (lf 270367)) (node (lf 499761) (lf 9297996769550045495326) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 10805526548) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797112474236461066) (lf 3457353) (lf 882795694300626980) (lf 9887797112474236461066)) (node (lf 101716168319113) (lf 1080977167783411779) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 8043744285419708792884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136355549880520) (lf 1157533969039278148) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 26939175854089) (lf 3342711) (lf 16375513196) (lf 26939175854089)) (node (lf 7583703081) (lf 7600833256674315042832) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 9372026966613175435342) (lf 5436416017) (lf 5436416017)) (node (lf 139654621749430) (lf 738665108095533064) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 32437673631771) (lf 927825091357073432) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 6715326497336932417564) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 725164211797442572) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056881) (lf 82472901722126) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 738672810448420886) (lf 22541666230281)) (node (lf 99517413531813) (lf 1116988373153112110) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 9298239963929923944478) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 1157560354231730198) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835717) (lf 3424597) (lf 9076897052742051069988) (lf 112711552835717)) (node (lf 1417355) (lf 1144031961552699427) (lf 1417355) (lf 1417355)) (node (lf 128106595131529) (lf 9372026953419035902006) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438094895) (lf 17248600134) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1523892) (lf 8043708236831480463376) (lf 1523892) (lf 1523892)) (node (lf 1522266157846519874) (lf 9298239996915272777818) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641238745) (lf 9127690248) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073901723) (lf 927827290380066844) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 8043555121041219354652) (lf 12685107355) (lf 12685107355)) (node (lf 5973401685) (lf 141296640311308) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 747675610851360782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001325701) (lf 3506479) (lf 82471560249366) (lf 92919001325701)) (node (lf 100617059360903) (lf 1116992771199516707) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965060) (lf 8855355982071061905448) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1056857) (lf 1098966830100152346) (lf 1056857) (lf 1056857))) (node (node (lf 43432789794827) (lf 3309923) (lf 9076843010646034153510) (lf 43432789794827)) (node (lf 11879686285) (lf 1144052852273938467) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 9298122885732774887482) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 17248878696) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033116695) (lf 783705503086960656) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1098981675520925860) (lf 7895918115857467949080) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400632900) (lf 725157614459142152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727732084845) (lf 9395404812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730843) (lf 918821190502735902) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107381) (lf 9371783744745506291740) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 882794047180668942) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 9530359822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1812062219) (lf 3547567) (lf 115459056353306) (lf 1812062219)) (node (lf 57728185999369) (lf 1135017065582231587) (lf 57728185999369) (lf 57728185999369)) (node (lf 113263121064070) (lf 9298140892434703007788) (lf 113263121064070) (lf 113263121064070)) (node (lf 1712289) (lf 882796797234806822) (lf 1712289) (lf 1712289))) (node (node (lf 113810124955787) (lf 3441009) (lf 13288456262) (lf 113810124955787)) (node (lf 11879702695) (lf 7600761199080276983824) (lf 11879702695) (lf 11879702695)) (node (lf 122609439662223) (lf 9372081006510169096264) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554908508340) (lf 141303619682412) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 13745439023113) (lf 1116971880478695440) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282290327) (lf 7600959361861928157208) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269854716100) (lf 17248092168) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243728959) (lf 115458116829196) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 86440483642843358226989070) (lf 918826688061136936) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341879) (lf 9298275991627431346204) (lf 8523341879) (lf 8523341879)) (node (lf 122060489244826) (lf 91270269943828) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227927) (lf 90168141053972) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 9597689991) (lf 3490079) (lf 127550597431316) (lf 9597689991)) (node (lf 1319071) (lf 1135001672419401772) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 7600977379558972555294) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 747686058896179222) (lf 16980353181) (lf 16980353181))) (node (node (lf 112709673787531) (lf 3440973) (lf 115459727441956) (lf 112709673787531)) (node (lf 128105521160329) (lf 1144027563506122787) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 8043618185729653817398) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621220008) (lf 17248583748) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 999534) (lf 82209907429036952849055752)) (node (lf 11879702673) (lf 7379517363785671557136) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 9372081013107238862932) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 82472499068936) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 1080947480969371672) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639129) (lf 7600770212876601507868) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 882794047046451212) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105585) (lf 6125012664882062114830) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188972293469110281) (lf 3457321) (lf 115458787917846) (lf 1188972293469110281)) (node (lf 810742502202318980) (lf 918833285130780707) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 680003) (lf 7379508369780556333096) (lf 680003) (lf 680003)) (node (lf 14967038159) (lf 747686059164614682) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 9002893904764476096550) (lf 7527046280383705464964)) (node (lf 1532043) (lf 1135026961187029059) (lf 1532043) (lf 1532043)) (node (lf 7969930299079227113608) (lf 8855337977568157040698) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648386740299874350) (lf 108862456561734) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299797) (lf 9372080975723843518480) (lf 64325524299797) (lf 64325524299797)) (node (lf 14363033811) (lf 9372063014101892137072) (lf 14363033811) (lf 14363033811)) (node (lf 9445854497302812229816) (lf 9127804936) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983818403978) (lf 1116978477548462108) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325083) (lf 7379508363183486566428) (lf 12819325083) (lf 12819325083)) (node (lf 5973385289) (lf 1157560353560641548) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 107761669537806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3408183) (lf 7305649328194964455450) (lf 110511187435657)) (node (lf 100066833784966) (lf 963872580610506787) (lf 100066833784966) (lf 100066833784966)) (node (lf 1630279) (lf 8855419032465845207080) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 747687700647411745) (lf 1827033) (lf 1827033))) (node (node (lf 9961593097067841052682) (lf 3228009) (lf 9076897053841562697766) (lf 9961593097067841052682)) (node (lf 97318390243469) (lf 6420151563962208682000) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362968211596) (lf 9298140900131284402234) (lf 114362968211596) (lf 114362968211596)) (node (lf 68727329169461) (lf 17248977012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834823) (lf 900799095143686160) (lf 100615582834823) (lf 100615582834823)) (node (lf 65425170161703) (lf 7379454317788934766616) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530437) (lf 725162012505718792) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329366077) (lf 9002686724887965515788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 981871586225446942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 9150485866255372320796) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 10805690382) (lf 1794139) (lf 1794139)) (node (lf 3408145) (lf 945833994456023054) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10403045515) (lf 3260741) (lf 134150754304026) (lf 10403045515)) (node (lf 89464347826477860678565896) (lf 981896874993221667) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535120453701) (lf 9372080991117006307372) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 11141390374) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697607) (lf 3539313) (lf 945864780781600838) (lf 113811198697607)) (node (lf 11745419407) (lf 6198817656675055681552) (lf 11745419407) (lf 11745419407)) (node (lf 122059751022734) (lf 8855419052257054507084) (lf 122059751022734) (lf 122059751022734)) (node (lf 69827109511223) (lf 141303753916526) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 48929945329673) (lf 1143993478645571600) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 9371846792941266337816) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 141296371859464) (lf 52232641470487) (lf 52232641470487)) (node (lf 115457138711704186634616894) (lf 134149814779916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 1080956277062172707) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 7895963155152276619294) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 108862456250388) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 1044926379994693652) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1106053) (lf 3195163) (lf 13153894420) (lf 1106053)) (node (lf 122606218043535) (lf 1144006672785104936) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 7379508364282998194206) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 141302814277652) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932939) (lf 3227975) (lf 8560036937906308562980) (lf 42333143932939)) (node (lf 97318121824393) (lf 1135019264605519907) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964745) (lf 9298239972726016966702) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621361844068098088) (lf 1157552658723962918) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7600842271574581174410) (lf 3342709) (lf 135254024044626) (lf 7600842271574581174410)) (node (lf 3288719401) (lf 7600770206279531741200) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 9298276018015710412876) (lf 5436465225) (lf 5436465225)) (node (lf 1684412239320891446) (lf 639585915219591176) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 828750302635278472) (lf 756688304778575896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825655849) (lf 9150666008041444212760) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 88519813840904) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708849987774) (lf 9529622542) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 84672461881366) (lf 11208351879)) (node (lf 319523) (lf 918829986596020270) (lf 319523) (lf 319523)) (node (lf 1548449) (lf 8043735266125826129950) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 17248206870) (lf 6376087583) (lf 6376087583))) (node (node (lf 95117487743109) (lf 3162451) (lf 135250937036836) (lf 95117487743109)) (node (lf 8560118009301034123400) (lf 1144030862041055299) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 9371900852629469298742) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441600868428) (lf 1157559257807093828) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 97316510998665) (lf 3219847) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879653521) (lf 7822320286348798918672) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 9150666042126304673878) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 7748371176069194350600) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404369013426501148682) (lf 711654505380560924) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416524441) (lf 9150296715071022415900) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 9396297740) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 7748371179367729233934) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92918464454791) (lf 3457325) (lf 135249997512726) (lf 92918464454791)) (node (lf 1368103) (lf 1135006070465789987) (lf 1368103) (lf 1368103)) (node (lf 1459212463588810818) (lf 8043618178033072422952) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 17114587295) (lf 10335821850) (lf 17114587295) (lf 17114587295))) (node (node (lf 17043571204107) (lf 3490145) (lf 127554489745446) (lf 17043571204107)) (node (lf 59926403915789) (lf 1135039055815114819) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8043708259921224646714) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991730552880) (lf 1157560357452955718) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 30238650343447) (lf 684626310546522128) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 7895909108658213191704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 2105377) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727731871803) (lf 1044909888528777224) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51129237069845) (lf 774706001822973982) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107771) (lf 9371765730346996776988) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 725162012908371982) (lf 8120901657) (lf 8120901657)) (node (lf 3260681) (lf 8560181040999756775438) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 9076536759274302636058) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 1144016568389681187) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757849154) (lf 9372080988917983051816) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810641) (lf 17248321572) (lf 1810641) (lf 1810641))) (node (node (lf 113809185431691) (lf 3162479) (lf 13154238532) (lf 113809185431691)) (node (lf 61026184060967) (lf 9371630615761105649680) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 9372080998813587701818) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104933028053) (lf 1157552661676752978) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782145159) (lf 954842291477438480) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639127) (lf 7600842268271616311320) (lf 12416639127) (lf 12416639127)) (node (lf 134704738771141) (lf 882794046778015752) (lf 134704738771141) (lf 134704738771141)) (node (lf 140754468896988) (lf 91268860657676) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 52228882915351) (lf 1134993975838007326) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091037) (lf 8855419025868775440412) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 141296774529038) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178773) (lf 10066509844) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 9463472261) (lf 3375389) (lf 14093533204) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 918828887084204067) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 141303619682324) (lf 16980353243) (lf 16980353243))) (node (node (lf 42334217707533) (lf 3375433) (lf 9076545771971115532324) (lf 42334217707533)) (node (lf 128104447402121) (lf 963883575726948387) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 8043618184630142189620) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803241) (lf 1157560355305472038) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9346855575561) (lf 3252619) (lf 134155988795496) (lf 9346855575561)) (node (lf 3288702993) (lf 7379454313390888255504) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 9371909873022863589454) (lf 7583965261) (lf 7583965261)) (node (lf 136905775308983) (lf 78074452492296) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454280) (lf 819738699561877528) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825639449) (lf 6346391615862070296604) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 141296639574028) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056895) (lf 6051207674188580175886) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 738672809643114518) (lf 13356032135)) (node (lf 1315075283132653602) (lf 981880382318559267) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105529) (lf 9298140884738121613342) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 141297311383574) (lf 8523604047) (lf 8523604047))) (node (node (lf 112711552868493) (lf 3293523) (lf 1107975676206350372) (lf 112711552868493)) (node (lf 1433773) (lf 1117010363385823299) (lf 1433773) (lf 1433773)) (node (lf 114912455598217) (lf 8855419040162426601526) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574799) (lf 13288128545) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674566190327676371080) (lf 3342715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12483739828) (lf 9298059812248247402512) (lf 12483739828) (lf 12483739828)) (node (lf 12470404365078758056002) (lf 9372062999808240975958) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905775554777) (lf 108860778528776) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073885339) (lf 900805692213190684) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371881811994) (lf 7379454319987958022172) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 9076770979996205891734) (lf 141296640294924) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 9076536752677232869390) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 3408175) (lf 9076843001849941131286) (lf 110512261111943)) (node (lf 1324087980348203042) (lf 927841584031490102) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 117111478853765) (lf 7822320299542938452008) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 1157552657918656538) (lf 761945) (lf 761945))) (node (node (lf 43432789811215) (lf 3195235) (lf 135251071254566) (lf 43432789811215)) (node (lf 11068532865974057410572) (lf 1135043453861691459) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12249052440094493409292) (lf 8043744288718243676218) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140753663492272) (lf 14094180434) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 1252030385236410391) (lf 711647908310794256) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16443220149) (lf 6862900447727854010392) (lf 16443220149) (lf 16443220149)) (node (lf 51132995510293) (lf 10805583994) (lf 51132995510293) (lf 51132995510293)) (node (lf 1702428837122097210) (lf 675616911396077580) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736280076) (lf 837756396002107422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 8855274910680699322396) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 1157515273717448718) (lf 14564384921) (lf 14564384921)) (node (lf 3195149) (lf 115458251046926) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3473729) (lf 107762474844186) (lf 1138699)) (node (lf 57727112241161) (lf 1080973869248479267) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393151111) (lf 9297996777246626889772) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 141298250907684) (lf 2105561) (lf 2105561))) (node (node (lf 96217938927759) (lf 3342703) (lf 115462009143366) (lf 96217938927759)) (node (lf 11142328850567662002214) (lf 6641530507245635469328) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 61029271330831) (lf 9298239987019668127816) (lf 61029271330831) (lf 61029271330831)) (node (lf 138555110105300) (lf 1157559260223012968) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 963870386017198214) (lf 981863889644314640) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819292327) (lf 7379535382582227583000) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269854716114) (lf 9127075848) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153060609204125884) (lf 747674512145039372) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 34636696838159) (lf 819747495654899752) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341883) (lf 9150666010240467468316) (lf 8523341883) (lf 8523341883)) (node (lf 999920078253867162) (lf 141297310679060) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326229) (lf 11006148628) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 13221601413) (lf 3490077) (lf 16375513108) (lf 13221601413)) (node (lf 270365) (lf 1080958476085461027) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9371783745845017919518) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 725164212468531222) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887797121270329483274) (lf 3490121) (lf 108862657576996) (lf 9887797121270329483274)) (node (lf 128105521160357) (lf 1117005965339246659) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 8855419039062914973748) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355549880488) (lf 13153894433) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 82208726765350394861289480) (lf 3375481) (lf 16509747308) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 7379481334988652527632) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 9372081009808703979598) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371592886) (lf 747672307484491784) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50029859676187) (lf 954846689523949592) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639513) (lf 6862900449926877265948) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 738678858970333196) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105599) (lf 675618016813301774) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 91269531746326) (lf 40133852274697)) (node (lf 95119098552453) (lf 1135002771931029550) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 9372026940224896368670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 88520753365014) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552966797) (lf 3359063) (lf 107763280150566) (lf 112711552966797)) (node (lf 12550791307) (lf 1080983764853276707) (lf 12550791307) (lf 12550791307)) (node (lf 128107132035209) (lf 9372062982216054931510) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740367253582) (lf 945864784204152902) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 1523894) (lf 8043744265628499492880) (lf 1523894) (lf 1523894)) (node (lf 120410953392339) (lf 9372026973210245202010) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641238713) (lf 9127706632) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 837756402579759242) (lf 927827290380328988) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685107355) (lf 7379481341585722294300) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 1098966829160628236) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 9002758783581515202574) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187370117) (lf 3391797) (lf 1098960780236013590) (lf 110511187370117)) (node (lf 819750800968704134) (lf 1135007169977434147) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 112163609419908) (lf 9298077839840896450600) (lf 112163609419908) (lf 112163609419908)) (node (lf 729121) (lf 1157559254988521498) (lf 729121) (lf 729121))) (node (node (lf 43433863536651) (lf 3342691) (lf 91266847965222) (lf 43433863536651)) (node (lf 12684992677) (lf 1144052852273938499) (lf 12684992677) (lf 12684992677)) (node (lf 121509793800333) (lf 9371909862027747311674) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 1319020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87421443301511) (lf 783705504496336912) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 8043492068447412797464) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1157503178686709768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727732019293) (lf 1044912086343385100) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 846764701413228684) (lf 927828389891694622) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107373) (lf 7822320292945868685340) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1157532865903755278) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 134149948997646) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597722763) (lf 3178821) (lf 127553684439066) (lf 9597722763)) (node (lf 89462576903014139050622984) (lf 1135017065582231619) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 117661167575174) (lf 9150666019036560490540) (lf 117661167575174) (lf 117661167575174)) (node (lf 9445732885817342951584) (lf 891803996489564198) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198697611) (lf 3457393) (lf 134153707094086) (lf 113811198697611)) (node (lf 11879702671) (lf 8043483056850111528976) (lf 11879702671) (lf 11879702671)) (node (lf 122059751022790) (lf 9371873843126332932172) (lf 122059751022790) (lf 122059751022790)) (node (lf 1135043461982617780) (lf 141303753916524) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 48929945346069) (lf 1134986279256350736) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577388711) (lf 7822320290746845429784) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 945844441561317384) (lf 1761367) (lf 1761367)) (node (lf 69827243663423) (lf 127552744914956) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664234464075638292494) (lf 927833887450095656) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 9372080982320913285148) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 141298384551956) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 882796790993436692) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 10134560903) (lf 3522847) (lf 127550731649044) (lf 10134560903)) (node (lf 1319069) (lf 1144008871808360492) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 8043699237328807100446) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 1157516373765963798) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3457357) (lf 127554355527716) (lf 95118293049483)) (node (lf 6789194545579406164104) (lf 1144027563506122819) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 8855337975369133785142) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 945863684692525124) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79724190736521) (lf 3473785) (lf 135256305746036) (lf 79724190736521)) (node (lf 16174686383) (lf 9371765723749927010320) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 8855419057754612645974) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393833) (lf 84671522357256) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673615371) (lf 1116976278525206552) (lf 32437673615371) (lf 32437673615371)) (node (lf 16711622839) (lf 7822131141761518780444) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 1157532865769537548) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 84671925010446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989885655154697) (lf 3506473) (lf 127553416003606) (lf 1188989885655154697)) (node (lf 98967590600869) (lf 918833285130903604) (lf 98967590600869) (lf 98967590600869)) (node (lf 1613893) (lf 7379517376979811090472) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 882794047985975322) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980976582794) (lf 3375457) (lf 9076680881059448520742) (lf 7527046286980976582794)) (node (lf 102266259734666) (lf 1144034160575987747) (lf 102266259734666) (lf 102266259734666)) (node (lf 8560226109437932765320) (lf 8043699252721969889338) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1974385) (lf 141300532609094) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678521868309) (lf 3408255) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 64324987297813) (lf 5829873772398985314328) (lf 64324987297813) (lf 64324987297813)) (node (lf 14631469267) (lf 9372081028500401651824) (lf 14631469267) (lf 14631469267)) (node (lf 9445854497302006923448) (lf 8560235080896750436360) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981886983952621706) (lf 1134992876326117404) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1532059) (lf 8043591149838238384156) (lf 1532059) (lf 1532059)) (node (lf 8120901717) (lf 88520082276364) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 8560172033800502018062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261177481) (lf 3424567) (lf 90170288537626) (lf 110512261177481)) (node (lf 100067236438150) (lf 981886979388424227) (lf 100067236438150) (lf 100067236438150)) (node (lf 47834058006599) (lf 9150566937645734903848) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 747687708901818404) (lf 1827025) (lf 1827025))) (node (node (lf 9961593105863934074890) (lf 3309929) (lf 108864805060676) (lf 9961593105863934074890)) (node (lf 103915460010125) (lf 6862873421732043227152) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960239378572) (lf 9371927876426256826426) (lf 120960239378572) (lf 120960239378572)) (node (lf 1675407239156768852) (lf 16510099574) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118207768879239) (lf 918813493921341456) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633159703) (lf 7895963151853741735960) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 725164211529007112) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329235005) (lf 84671790792716) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990895282853224588) (lf 1080950779503992862) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058205) (lf 8043699236229295472668) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978131) (lf 17248141326) (lf 67626206978131) (lf 67626206978131)) (node (lf 3440913) (lf 1044913186124136462) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1171595) (lf 3293509) (lf 135250265948186) (lf 1171595)) (node (lf 97318121824421) (lf 1080976068271767587) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 17248337958) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 3178869) (lf 127557442535506) (lf 113811198828687)) (node (lf 12819226767) (lf 6346391609265000529936) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378695822) (lf 9298140910026889052236) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440148023) (lf 10805526638) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210772) (lf 702645107102547992) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 8043699234030272217112) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 88519813742600) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711704186097745982) (lf 135249326424076) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 87421577519247) (lf 1080956277062393896) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 8043537107742221467678) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 141300532297748) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 1098969576328445972) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p43452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493e3cc879719721e6c65b8ca70dae1e7465a8433085236bc6dc86a10dee31ac924c23505c107ce3cb879d196a145c3cd8cb70b8e08643cc8cb9010604743ee87df0fc21ed43db87b9102221143ff886f118a06040f98bc7016e31ac35083d1059d07ce0a287990f2e32e43c68661086a108430483d30cb2073c20b81f30322083460752458f2e1e7465a8799197219cc334924f0d3e328c929924524921362929c7970f3632dc3378435085e0e5c92a923a8147028c00652458f2e1e6c65b8ca70f3232e436b92450dde360a922c7970f3632dc65385bf0f3232e436b878d0e56247c3dc883d12361edc3ef879d196a493c34f8ca30d4231ac3398669086610a4926924509c60b8425a82291dde09f437b82351885491604180af163e086c922524f8f2e1e6c65b879d196a1e6465c878d1afa3bb425584b5249a493c47a87b7123649549298ca70dae16fc39552538f2e1e6c65b8d7d24aa3bb425584b51d4a3afc23d8a5b0a86494c2dc8465088e495e8a98882a4ab0e541cb8c4300c22db2929cd7d1dda12ac25a87970f3a32d4926924f11ea1edc48d879b196e1e3433786690e56494636a8574a49f1e5c3ce8cb50f1a19cc33486610d92143c28485171946329458f84e3023e13fa926c315062e310c02f8b1ea49719bc21a842f031d49263cb879d196a1e6465c844b19461a7c6be84b51dd9491e18b92458a2e0472921cbc7016e077a920c3d30c121cac3b28919247f24cc498523da4722c7c01a923b831e2db291cc673086a10cc0578134a46f20a491ac8bd10fd48ce9198c8c9caf1e643cb8cb90f3632dc65386d71cad48ce11a8354a46308d4150522f80b20032916c60907a6073a709ce130e3e381a915cca50c62303a914c445244f19e443b9225924a233272bc797085219a421a81df178e36e470781c31cae488e1df8336a44319bc21a842f0316007c0c7521f8cd210d421481dea43b0efc197521b8102003290cc07d037d485e0ff81b8a42b19cc3378017001e1312909c041233320b43e0c9250f81093e8b9824e906f20dc8cc8464a423167c23c520f805a11e2906c07d0019482e19f8232a4131e5c3218676a40f10040d8820ea40b0c8411a829ea4071e4c2dc86210cb148062dc879307160fc437f84170e52479443651f78a4247da8ffc4210cc2083a8fec21f03b547ee32c877d127622fa8fcc53d0bd92d3606880cf169947de22584bca3eb18dc5b38c188da71e7429386d29b3f36746cf8436a3e719843318436a3e31e743694b678c16183422d4b5396a603345b351eb90d6105a640c6c10d75306628d91eb0ced301660c80d1019e301260ccc19019a32028f7c25f053d47768ee8416a3db08d415451eb893a13e28f4c46b0019479e3de88caa3cb1edc48d51e38cb2204449988c0a3c324cc42251df926622ca463c7bb118e1962450c6050d4a0b442698849119222828eec869127724f449d47f3924e1fca8edc93310ad4766153802f098522ae0d388ab1013243c40451d78d261d026ccc32107ba08d46cbcd991b2e10da8eac221239219bc21b51d38d261bba42cc1d1068e204c48e8858a3a30f741908436830f08840c34209843a08228e7cdf51bee10da3b7c6190edd473610e82211695461e8c387f2a39708842ec818ca39308840c651c7843a10041044031806200328e2d187105d24b63a7880d901a22f449651c3921e1f5a2bec57d0af219628e0c93d10c51e063c7862f0f0146fe3c78780a37b24cc40851bb882e23dc47c886ea37324cc47951b7915646d64878928a367127c23851b180f60b6405c48b7927a22da471c92511c546be3d088e30d4d46b68b9824aa357233c33c51a990661fde47687f6a34f1e743cc87971a2e1ac468951a5801e138a8d1c5e32319312e21984290032005c1704c498f3a1e6c6258c450cfa31228d0d19108c5222e45e888aa33f4584416519d80ee45b23d9c7b3106d466e41b846723331ecc44651978f4a10ec4428466a31710f48c5480783c6069c07088070fab249c3ea51958b3e00b40b85193802209028c8c88b117a20d23d5c7ab0009463e009800ca31b10f42bf918b88ce14d48c4c885230f249c454518580e6460e224918190ee1e843cfc79f000920ae3d9882a8a6710f4299517fa2a6229a8a3c073228d4526002914904651f9e49287e6a2fb0984120517b80e6070c0d25171844e45c28bcc01f001922be45e88ae91a7234c33c51778cf214cc469c8d3115b23b44565175893e1a528b9c679105e249c467517185d6093a8b7c269049945b600b800ca2d704ec70751698cde19a400c8574a2cf00341588244a2cb070c0a1516391a619e28b0c92510411f3649287cc8f4f243c3d3515f809204ca8aec07722ad456e3cd879906a21bc28acce6704d23b528abc029001945563d38004a2a7249443b51518f361e5c2ce8712990f1e743cc86a30d4a321a89ed13d105d453e33c88d50f5b1ebc3d68004a29b0094006514b800a452641089250f3d451e0e18098a28b003c03b9143803a00328a0c077001944fe2338885227b1e943d1c7a3000944ee33c84672273233c89bc92711091ea63d488d191a219e289ac71306f216aa899c59f0a8144c648788d0a25f249c417512d88763ad2895c227049d44a61bb87148a5f10f429751278a260c5434086c6a24b19cc33784690975) (q (ReplayFast.packedGroup 6 0x5404182290f361e5c68487991a1619cc3378435086610bc4678b33026601dc3248be1018218241e9823519260e4442c81372479216610b88588c9319cc2198435026603143d0808304521e5c3cc8d0b0f3a34143c6866f0cd210bc21480ab18e20c4435083d11a9635f41688843108e1efc3dc8819126a063c70481db0eca2e040ba81910c9238bc0fb81ff1841233e3d080150cd210d4214810d119e08d406180bd00f2076a467c7970cde10d42178c93247a22163cb810d0f42005433484350852221409b8be103b601e472b48858f361e5c68485c707221e6468583cd0f3a341428b831704361e8404182290f1a198421a8421068e215c3da87dd0ffa21ac08c817f082e03140a281ef042230823d0c2290f361e5c68487991a161e74682866f0cd210d421784290f4219f433f8ce918b2233459988cf0436221411a8c93079a077c5f091d9031e2e0409b8e0d0d8238228ecc391006601845c085c7026e060c1a391db0ff93536339866f086610bc02791d8910b1e5c3cd8d090f3a34143d0867d19d219fc62c88cd16661e646858669086a10a463886a11b5e022c44248cf8f2e1e6c684879d1a0a1e8433e8ce90cfe31644668b330f32342c334843508521b646498235047231c465a8884919b19cc21a843300be04d2442c1df17c121de3cd882f8f3a1a5a3d0ced50f2e1e6c3ce8669086a10a40ef8be10d2e1e5c3d08c931daa1e64685879d1a0a19cc21a8433046a08e414c8c71026a32d459947a58f3a1e6c14286968f431e6c3cc83390de21e5c5458a8d0cf2233c3d28885105e23343d088770f361e5c68487991a161b646a683cd1daa2a2c546879d1a0a19cc21a84330d2e1a541308299050a11ec09a8e8d1666092c1268317088a48047538465093e3b1292cc8cd0cf149562dc872aa4a71e6c3cb8d090f32342c21784290daa1b64928c3551925493e40889330ff9493664180d119ed490e3dc88f6a47b063c5c0523b804e04ca919c42f08520d52738c433085239c411d922b801e0b82738c673086a10cc0068cb7046a019c04d807f026132de219842900f60b8265ac1c105821a8404580c31b5d32b63ce879b0d2e018434a4ca78f3a1e6c7778e7105321a72651cd6d1ad212046bd4ca18e56126448f8c8d91f22252635c0150019310e00c80130551303e219842f05420a9c008914296db08a41aa4b1f8f3a1e6c11a869c913f0a6412040b78f3a1e6c05b8695113d23ce910800c913f1e5c3ce8cb50f3632dc05b8ca109a719f476a41f38ce619a426f40b78f2e1e6c65b879d196a1e6465c80b719461a7c0f98ca70dae1bbc77a41f38ce607cc019866f181e130c33d8b6d087e1e5c3ce8cb5016e328c287879919721a7c302879b196e1e342178429163e020c269889b113e1ed43dc88f3126a1b2420a8311062a1d946358c430daa1b649194c0f96da113c21f87970f3a32d43cc8cb9016e328c34f8d4b0a1e18140f980330f3632dc3c68433085e127c6468eed0cfe310c15482a704be2c7c0418c0f09a648ec44d87b5118219646568e5785b202f2656c7970ce610d4219813301e203bc9154b1f8f2e02dc65181f3006619cc21a8433026a395c58f4b6d83e600cc3378673097a32343cb879d196a1e6465c80b719461a7c3348435085e38240c7856d16da05d47178ca58b3e05ba607cc8d0f2e1e7465a8799197202dc651869f03e600cc3398435086601e403b91ff1ca204cc6f28c0f163e078c0678e2f194a11a40b84c8d8f2e1e7465a8799197202dc651869f03e600cc3308435086610bc2148421005200b4236821123aa38bc6568c0f02922db205bc1f300661e743cd86730cde02dc646844b0d2e1312646c7970f3a32d405b8c4303e600cc3cc8cb90cde10d42178c8d0d4248f46354c8d8f321e5c65c879b196e329c36b92451de902de05b8c8d1dea490c922c79b0f321bba921c6730cd248e622584d8991b1e5c3cd8cb70f3232e433786690daa1b5c6538bc7889615d205bc1f300661e5c3ce8cb50f3232e4339866f0cd21a849298c6b24722c7c64684e3098a020c05b867b178e4914653923b24a2490a91dc1f300661e5c3cd8cb70cde10d421785c72475490e3cc879719720f4c304879d196a145c18b821b0f3632dc3c68435248549163cc879719720f4c304879d196a145c18b821b0f3632dc3c684350dae16fc921c72b1232246c3da87b710221f7c46181cf023219640c881eb018a47fc6074c8d8f2e1e7465a879919721a84635925303e600cc3cd8cb70f1a19bc3348435085e10a421f844b194e1b5c2df8601191a19ec39589190f6a22cc2ad818f16da04e49214c8d8f321e5c65c844b194e1e6c65b86d70f3a32d40f980330d4231ac219842f055208d437b8eef0d823bea0f9c7970f3632dc3ce8cb50f3232e4339866f086610bc922867b0cfe310c0f98d7d098a0aa4350869f18d6328c11a844b191a1bdc36c8d8283e71e5c3ce8cb50f3632dc922867f18861e6465c924d00c2017c5b68b1f0432145c0f98ca30c0a1a7c72b8083023a1f743da889b09a1395e3cb879d196a1e6465c869f1b5e023492c41f38f2e1e7465a879b196e491433f8c4300be2c7c0308b6d24aa4934339866903e6138c225924f1cae31ac0459259a43e2f1a72bc7970f3a32d43cd8cb70cfe310c3cc843308520b8472b82350ded) (ReplayFast.packedGroup 6 0x73a932c6730cd2136a931c92124c32324401525f86161b2292ecd8309063a9a682c6811a09328e0b091c883a30f4c0e8475f8ebe328c74a84891d4539461af80b69a131e743cb8d090cfa3942684c79d0f2e342467851ed886610bc8f6525b8cfe4972929c7ff123a230a928c7b90fc1493640c81faa48324f440c523b8306493c0e8490b924e242a8b5c283048531c63cd879718e144e63cd87970e293a2e03c91fe9cdf31641a24c718b4e1c4a3afcca309221d7a1a2c79d0f321e5c1a28c711a7d39463418c629afb12446294d098cfe314a682c0391af533a63cc87970f3635043ce8d3f0ce619bc2628cf50cfa00dc6bd4cb78f361e643cb8d410dfe34c2649c7990f2e19842108435042230e43cd8d410f1a19cc33784bb1bc63a8c75d8e2d19ea07c423f86590e5647944614c718d4631f25c0cc8b0d66345a1a2c79d0f2e0d12599c433085e10a42108021005647523afc4831d7519263ce879b0d3a1e5c69e8b8b18c633c4341803b1af50d1634f86a518f50b463ce879b0ce619bc25e869482bb05741a286d51906020c674867b0c921e6c3cb8d090f3a34143c686730cc210cc21782d124422e0410c85c70e56246c3db87df0ebe35f459983170a2e047408c8033018a0a7c017825309fe49323afc87719d10b4616886490f2e1e7468287991a161d7c3508c7118b332dc006415d8c921e5c3ce8d050f32342c3af86a118e232dc168879b1a120e5462c815d00192f8636c916a868b19243cb879d1a0a1e64685875f0d4231c465b842905a233a433d879b1a121e343348435085e003491083551702324c19a85c7072e0efc1a281db026e2f826bec673086a10cc217804724760a7a1a2c6d9079a0d146a5c72b10ae24cc48c415d8f361e5c684866f085e0e5c1c58b81016e012c0ae91c89a8712d422b4cfb889248dc118475f99061d7c1688cc380f60032610c79d0f360a3c34b475f99f6308401580270ebd30866be86491cde1e5c219842f19851d7e674867b0f3a1e5c6828673086610d40998b33062e1e3428b86c911ee1ee4462886f11ea1edc48d8de51a961e6c68487991a1619842178429084238bc8ea8211170230842e3839703e207bc39586590ebe105a67dc00b05a219243cb879b0f3219bc33084350842008c00f801d24a638bc6f282111dea30840f186f10dde39444798b81028e052405b8cfb065a16ac65ac537037d320e16886490f3a1e5c68287991a1610a421982e118e2320c5998cb5243e2f82661c29f1d16099c62c4c8388660b443398435026a21fe098882f80fe450a168cce90c921e5c3cc8d0b0f3a34143cd8669086a10cc21482d1105e0b8463886a11b5e35f40ef8be101162ccc02880530d3920be1688ce90cf619243cd87971a121e64685879d1a0a1e343378435085e020c00792531afa350c0c786a1170231c42e38397014e1cac5998923062e145c08e87af8f7a1f92168cce90cf619243cd87971a121e64685879d1a0a1e343378435085e10a40199139031e2e042e3839705a22ccc05380a518e22f843508e09248204dc36a925085a31e6c3cb8d09086a10bc019866f2272063c5c083970b8e086400b808319d220bc33d8a8b151a1e64685879d1a0a0c5c28b803705a231c40588be107a61ebc64988850db204dc70747af88521924674867b0f2e1e6c684878d085e0d5436a872b12360abc15987b71906330c43683eb082d0b463c686a105a21b2475288f5088a1edc43f891b0f5e1cac41486d9046144e6019842f086619243cb882f18b20a7c00480070f32342c3ce8d050ce619a421a842905c204d46388b330d4236bc045810f17c237940ee82fd057e06a4080482f8f3609844178ce98c921e6c3cb8d090f3a3414219842922720b8492d8c590cfe497c90a800f014e33a46bd80391665497e3cd87971a121e74682925b18b219fc70386491cda44e465b800d11e62e049308e2d24be05d400e8d7aa4c3007c0158d7b04ce3a1a92fc7970f32342c32491390f3634243ce8d0524b6316433f8cb7001a497c72783bf19860f1c4798b810b8e0e543c68661086a10841088c2124a60fb439583af2382245a92fc6490f361e5c684879d1a0a496c62c867f1cda198421a84210322498474382671af6007c00e925ea4c31e6c3cb8d090f3a341492d8c590cfe393c3308435084200ac013925f9c5a08346f181e31841497601a8d7aa4b7192489c8cb7085210cc170842f05520a8491ec02123b3003c00651b983c6378a89cc6490f2e1e6c68487991a161e746828433085e31c43508eed0cfa19fc6748c590552017c02c8b33196a2f8490f87a180f602f2324c7a1002a192412082d90f4111862308e57a27219e2324c7a1010608a43cb879b1a121e64685879d1a0a1e343248ce90a2619f41688c71046a324c36c88850d2a3bba442c79b0f321bc2168c3110d420f4416886c923722112324c7a1010608a43cb87991a161e7468286490066017c599821b062e145c08e87dd0f6a21144428c93046a31c435083d105a122163cb864900c22e0402f8b330f3634243cc8d0b0db22212324c7a1002a1e5c3cd8d090f32342c3ce8d050ce619bc3348435086610bc21486490db2324c11a8c710d4235f442c818f03b638245c0807902ea02f40068e2f119f009409948598ce610d421980c3018201dc09946498f42))) (q (ReplayFast.packedGroup 6 0x330a48bce131c1d216e3cd8797225120f647c883c8f7f086491d47b78f361e642b286ee8c6301e400640fd923a1ffa07dc7970f361e7469e92691716005400b80fb0daa0e5c2e3878d0866003c21780fd055219ec395891b0f6e21b448b87bf10b622146528c370c62091c5f080b7028e0fcc1b040fb8f321e5c3ce8d3f0f3634f43378669085e10a407d4ca58f7203a43cb879d001a005c00a926917161e6469f879b1a7a19bc334842f085203ec442915b0daa03a43cb879b0f3a34f49348b8b072e171c3cc878d0cde19a43308435086610bc210800f002e03f4154867b0e561bbc1688919123615b43da87b7102221b45f083371a9632941064d4b8f2e1e749348b8b0432020c3cc8d3f032206a49168bf297c318c43cb879b0f3a34f49348b8b072e08643cc8d3f0f1a0cb41288ce519120f1c1f5841706120c1459d80a718f503f600792690f3a1e6c07e4bc7a4ba3b12431c86d082d1ee621a80771d1518c603d80e9001a1e74934879b086610bc00a800f053e03f63248697242903ee2ba83551a362f8464c40e98f2e1e749348b8b01f603f40128e270f2e1e7407d9269171603f40748c3701da345431880eb19120fdc014801d004e49d433d8025018a1e6c69e83970b8e086404187991a7e1e343348435085249cc0a386f9016e1ca448b89190f7e1ed440c881103f606440ed8bf30c1206540e88ce5026e0cb464c40fd8f2e1e6c3ce8d3d072e171c3c686730cc210d421984210266007c01180210092011c1088d090d3a30dc7168de324e607bc0f186f91c9e1ca448b87bf10c61e643cb879d1a7e0efc67283c7075d03ee3cb879d0866108459d8d4b01f600cc00e801f004600840278cf10a2a03f433d87b9060232223dcc7970f3a19842108435042230dc3cd8d3d24d22e2c1cb85c70432020c3c68309019a04746e487df24e61edc37c891b0e5103f63cb879d1676352c07d804f19e214540108033086610bc15082290f2e1e749348b8b0432020c3cc8d3f05b231ec1e8830f0596047442289330fb903ee6a587970f3a2cec9348b8b23d203ec678803701fa355c6b6879d0f2e19cc33084ff1b0213b468a40fd80161e743cd80270d2a303a07dcd4b178e1e5c3ce8b3b0f3634f49348b8b072e171c10c87991a7e1e343348435085e10a46a6867b24e20314012802701f634542859279191203e461b863101fa104c1878c7b240a326436c81370e562fcc48b81db0f7e064492640fd8f2e1e6c3ce8d3d24d22e2c1cb85c70432020c3c6842f084204643ef87b90f6e0fcc07e52798f2e1e6c3ce8d3d24d22e2c1cb85c70432020c3c6842f08420c2408c87df0f721edc1f880fd923602dc39486f9070103ee9388027018a352c6a6867b0f2e1e749348b8b167647a45e3879b1a7a0e5c2e3821901061e6469f878d0cde03ec07e8c3719120fdc18487b90232045c326851102ea05740fe91f71032346c3df86d7122e1caa3dcc7970f361e7469e83970b8e08643cc8d3f0f1a10bc3ef87e10f6e1ee448d886f0e56105c36c83d11932481463d52718f2e1e749348b8b1676352c8f486730cc213e46a587970f3a2cec68a926f191203446ef526f88661084936c253060147a600580070f3a1e5c3cd8661086a10cc2178421005a00a40178211054e30dc93886951a5647a40a48d15019e37226a5c7970f3a2cec005800724d22e2c10c808318c600d41898d4b0c9249b43db87df023a045c28580c51a2a47a4937526d862600d43cb879b0f3a34f41cb85c704321e34339866f0ffe20ec48d8181028a49b4261867b04f61ca412386f924e549b600580070f3a1e5c3308435084247a40148d151aae08440678c369a971e5c3ce8b3b18c60c4c9348b8b006a002c003879b1a7a0e5c2e3821901061e6469f878d0ce619bc3348661086a10a4210801d003e008c010806d042230dc6a5811d0fbe1edc3ff891b030249cc0a481470df234ac05b87290e4e16ac33d86d70db212ec68d8c99089614dc19680bb037e076a6a5c7970f3a19cc9364bc78f2e1e7459d8d4b178e142c28a8d1519e2001c00591e90ce6198427b4d4b8f2e1e6c3ce8d3d24d22e2c1cb85c704321e34219842f06120c4c1878c8918c631ec1298d4b0306356c401801f00461eec6f7892105b249cc15086f90cf61ca25e3c7970f3a2cec00580070f3634f49348b8b072e171c04187991a7e19bc3348433085e49dc0198037006a33c46318d4d0cf649ec14f8d4b18f602f493c86d50dae2f1c68d52798f321e5c3ce8d3f07a208a43cd8d3d24d22e2c1cb85c701061e3439589190f6a21141654d4b806610bc21987970f3a00d4631927b053e08a401b8cf11a9a19ec3cd8d3d072e171c3cc8d3f0f1a49e49028c990db2352c1a3527b8f3a1e5c33084350842009c01582531b8a084464480cd186d49e63cc87970f3a34fc3348435085e10a41e983cd078e2fcc64c8ce503b648140d4802704a630dc6e280cd191149de10c8183023a1ffc48e87dea4eb19cc3378433085e0a9c2618648a4e71e743cb866f0cc210bc21085b1070234ac0a580b6a4e31e743cb8673086a10cc237802308da34540998cf1167600dc0678d56a4df1e5c3ce8673086610d40998b3b24db198428584f91a2949a69109269198549ae49e885aa4d319bc21a842f001e063a933c435085e19bc0c551e3a3c6) (q (ReplayFast.packedGroup 6 0xd14170801102bd073610b81cc83a302dc0a2879d0f2e19a43308435084207420fac0b7028a1e5c3ce86690cc210d421081f503a306441068c37032e07420fac7970f361e7469e87991a7e02dc0a283d30c1219bc21a842f03ea16fc10b8397027207360c1924f039916e60678de48ab719bc33084750b55104e3378669089e15b21a3c0b7028a499a0fac18b171507ce29b856c816f02dc07bc0e903e502de05b80e90f3a1e5c219842902ba0b8463d8345012236ba05bc0e90ce619a426f80f7016e057400880e90f3a1e5c3cc8d3f03ea057c6d787551b81057e074879d0f2e057a0fac1f501d207de8ad8db883eb1e5c3ce815d016e03dc00880e902bf19cc21a8433011a2cec0988049022701fc00640b781ee004405b87b5126222cc3cc87970f3a34fc1e9860901d21e6c69e878d0ce619a467885c30226346c36b876508b2138c0ae8441068a3a9c2ad86f7046a057a0adc34502b9044e11480b70f6a215c3cc87970f3a34fc1e9879b1a7a044c0af815b19321b641c8834283a317c469b415f81ee0044074879d0f2e1e6c69e8673086a10cc684869d1c5a36b400f81c300ce393c906813082b703dc11480b70f6a21143cb879d046a0a0c14c8c7b02b601fc607415b8f321e5c3ce8d3f07a603a43398435086604c459d808b061e0b2a089c0f70f2e1e743cd8d3d02261b540ad82990f361e5c33786691bde15bc48b85a106f21c5a0adc79d0f36342434e8e0682271e5c3ce87991a7e02dc3da879b1a7a0f4c42b8229022632640ad8b1f046a3424703415b8f321e5c3ce8d3f07a602dc3da89310c121e343b280e90ce619a41a2811589be320a088c79d0f2e0434045811118f5044e36c8391068d0446008823500ce488403640f78f3a1e5c05b87b50222346c408811301ee1e5c3ce8435085e19bc0c78b8b026e3264339843301d204d459d8cf10c92045411a808b18f5044e3cb879d0ce610cc21a80e9026a2cec3cc8d3f0c12085c33481d1011a320c271844b19e21e5c3ce8673086610d40748135167619bc217818f1ab600dc5c541118f2e1e743398433086a03a409a8b3b116620443cc8d3f0c12085c3cd8d3d0cd21b5c2df811303a2156c046843f0221044e3ce87970cde10d42178139022504563cb879d0ce610cc21a80e9026a2cec337842f1aa600dc089c18f171503de3cb879d0ce610cc21a80e9026a2cec05b87b511361e6469f860901ee10fc225815d011a1444267411189c6320a07bc66f0cd2456c2ba40b78f321e5c3ce8d3f07a6085c074879b1a7a1e34339866f0cd210d421987fd1232044464c80b71716171c1cb818102fe00cc09c81351a362cec01a803718c633c40898229046a31ec0458115098a03dc2ba4115861e10fc225815d0a222282089c78d086610bc2148355055203de36a867b0e5502de3378435085e062c48c80e90f2e1e6c3ce8d3d0f1a19cc21a8433022a34ac2dc80b7167604d4709805b00ba318c34e83951b5a381c39481c3022502de3cb879b0f3a34f408a8d2b02b602dc1ca815f18c502de3cb879d0222326408a8d2b10d6085c3cc87970f3a34fc1e9878d12321e6c69e85b902b6105c460866f086a10bc214818f02be02dc0088ca506aa1b5439540b7a44210d4217866f031e043403388f30f2e1e6c3ce8d3d0b721e6469f8609042e03a43c686730cc202dc61b862d07ee196464485110a16320c68a926501ee128427c40b78f3a1e5c330843502b202dc1f483f119ca3224079920682bf10d4217866f031e00cc91087970f361e7469e85b911821f743cc8d3f0c12085c3c6806100aa33c428a86592406046c3168d37018a30dc8ff81b30019056e3ce87970cde10d42178313061e0c246318c7b19120ab40c7805511e504563cb879d10d61e6469f83d3042e1e6c69e878d02b605840af8c37016e0e2c1f984170f2e1e7440d821701d21e6c69e86730cde10d4219842f031e04540fb8b3b00b604c4709869d018a381c6d681c303e907de3ce879706260c3c1848c6318f6322402a82ad001904563ce879700ba018459d831318c50446435881b0ffa1e643cb879d1a7e0f4c10b80e90f3634f43c68673086a10cc1c88be1171607dc32585b90b8634ac678926702b6058461b80b707e6105c0fe80c502622cec08a879d0f2e19bc21784130626044463181fd00c230dc0ad91c8822b1e5c3ce879b1a7a07dc2e18cf10b7234ac32587fd17c22e2c1c8886b10361e6469f83d3042e03a43c68d9302b6058461b80b707e6105c0fe8313022a318c0308d5283ef1e5c3ce879b1a7a1ff45f08b8b07221e6469f86d912321f7410b878d0cde10d4217872b1a9604f40c792211a3600cc652800d03ee384c59d8ec51d160472762c0e90f3a1e5c2888515190633c422592649d171e743cb830f061231ec1568c889c27016c02e8d0883ef10d421787970f3a1e6c69e87fd17c22e2c3378d4b03160e443cc8d3f0db21e3448c872710d6206c1e9821701d219cc21981c3022634ac0ad8161186e02dc1f981f5082e03140888e128227230440d87990f2e1e7469f8609042e03a43cd8d3d0f1a19cc21a84330dfe02dc0ac8c370c5a19640fb80c50226384e0988b3a9a971e5c3cd879d1a7a1e6469f86d9067222147074ca580ae01546844be18722085c2e3813702fd03ee33484350852076a074c0fb01d2) (ReplayFast.packedGroup 6 0x12f43db85ab22b61bbc2258d0b0a1e205c1a38cb907021a5c1288c8b1cde497a40bc79b0f2e1c4a3afc79b013615f63ce8694868b16c41a3409b8f321e5c3cd8d41016e10d43378669085e10a404d81db03be01e41a2857d031e2e343af8cf50cfa35ec01b8b3d014a00323afc435068a10a4334809b03be076c03c9215001915f61a284290cd210d404d81df03b6134e03c91d8868b10a433484350136077c0ed80790daa1e643cb879b1a8202dc3c68661084248845c68219072e0d140198023003e00741088c390afa33d4289867d108a381c716843f0292051c4428c9309a634c465c854f1a3a0cb465a457d868a007c01187990f2e1e6c6a080b70ce619bc33084bb009e1edc63385ab0cfe205a1a2c7970f3248845c6879b1a8202dc21a86730cde10cc1a28cf51a9a130c633802924b604cc59e409b8f321e5c3cd8d41016e10d43398433013648845c6857d068a1d7c67a81351a9a2cf440fd25b18cd15f63cc87970f36350404d9221171a0e5c0058bf70daa02dc3c684350cc210840198023003e00741088c390afa33d433e88451c0e38b46f1843f027205240f184d31a3a34c47278537037115f6339866f0afa12ea3afc7970f32026c9108b8d000e002c21a86730cde10cc179834519ea130c42b8029026602ea1a2c7970f3248845c682f3087e1e6c6a083970daa02dc3c684350ce610cc33e88451c0e00dc0ba8b3d119e38b2179c7990f2e10d4339866f086613146748cf5167a1d7c014813281371e5c3cc881f19361e6c6a080b7086a19cc3378433085e026c179818f098a2e3467a8ce90cfa2cf46bd815f026600ec03b8c67055208e400642f381361e5c3cc8bf7042e1b543cd8d41016e1e34217842100660d141cb85c710b219f433f8cf518ce016402f815f167a020c18b8517023a1f6c3f187e1127a232447c884d1242200439381810df2051400687b9187205240a38d31197244941c082511a2e091c64580cf07ee1acc17948598f321e5c3cd8d41068a171c1cb803317ee085c36a878d0e56248446488030302057c007800d0f321e5c3dc807900ee30e48dc8e4e9037132c2718d0a868b00cc04d87990f2e2fdc10b86d50f36350405b878d086a19cc337842f171a062c1a284bb00ba01840af8b3d18ce020c18b85170cfe0e5408e84d30fc6167c4648d31124249521a2c7970f32026c40f8c9b17ee1b543cd8d41016e1e34339866919ea144c33e85c31036319c18a83950e56246c48e88f50d9239c41a284d91a15206e3cb8799171a0154006808100f607da269c7990f2e19bc334856d1036347204dc7970f32026c67a80b70f321e5c3cd84d31a81026e3cb8799103e326c5fb879b1a8202dc21a866f085e15f40c78b8d02be005c42b885923da319c92d8b3d0136003242bc79b0f32112c377457d8f321e5c3cd8d410afa1c961ca839718ce01845c6457d894200cc3db86d50f321e5c3cd8d41016e1e3433786610e4a2e342e3857d0cfe319c02f8b3d062e145c43587270df216a4698887f1a16112c68e81391c0a215c6ff487f842e181c046811d0fca1f8443a88f91196200432c8585030121ae05b8517062e1e643cb879b1a82171c10b891b1242247446487df100604740c1808d0272342c2258d1c8afb1e643cb879b1a821c945c685c7094200cc3db82170daa02dc3c6866f0cc2381c773872b0272246c4908d1d123a232422588c31006342c0c0850f0c0e05142be85ab1a611c9625080330f6e085c36a87990f2e1e6c6a080b70f1a01740308b3d18ce0c5c28b867f1dce3aec42b872512361bbc48e844b0fbe342c046811c90af1e643cb866f0cc21be42bf85a91a612116289867d0b86328240fc79b0f320ce4378481b9c0e3a8c2a38ee6902f3aec7738e2d0b0234c2408c717068d1f766828cf48f7b167c0b541cd839a05723ddc79b0f321bbc228800c8f6b004c2508456868f1e643cb8cb7068e34c23b2c219072e171c0bf92630e5519262508068868f052c71a40f781ee2fb45ea81a3175503de07b8c17032e337a0afc6690ce6137c0ae815f068a3b620afc4290866057a0fbcdad1c9e070c70341f58f7a207a0e8c67f072a46ec36441118942019a07bc19d032a30c2074c0b70d823b6205bc79d0f2e19a421a842901d202dc0ef8bf2816f03a43cb879d0ce610d4219842f0852108405b8145022204d48ea8b3b171603dc0ae808d1aa605d46c741cd868a36ba08ac43308524922088c0e90ce619a408a8111042e1e643cb879d1a7e18241e981d103ee073c07484330852024463d815fa2b60b82088c2170f321e5c3ce8d3f0c120f4c01981f51a3607440fb81cf0cde19a42ba8013022205740af845682231e643cb879d1a7e18241e9803303ea346c0e8834717161e6c69e85c7072e07343378669026e326421784290aea004c1aa821703ee073c0748673086a10cc225811110fe2cea0fbc0e90ce619a408a87970f3a00cc0fa8d1b0cde19a40fb86d50aea004c07484c708ae19240af8dae8c931e5c3ce87991a7e00cc0fa8d1b0cde19a436a85750026131c22b80e90eaa057c6e041f7902e1eec49b88110f6a24643cb879d00660d1c5c587991a7e18241e981d10f3634f42e38397039a04dc64c80e90f1a19cc334843308521cac3b284df02ba0d1417082351a1207dc07486690ce6137c0ae84290866)))) (q (q (ReplayFast.packedGroup 6 0x33d4019879d0f361a7414c81c90f321e5c3cd8d41072e015c05b878d0cde19a4217842906aa326c07688451c1e10fc09d834483931e5c3cc9267171a19842108435042230e467a803300ae329c70d809b1b9d03b63cc87970cc2108421a821118720cfc6f78dc5013707c4235404580ae1e643cb879b1a8202dc21a86730cc2108404d8cf50cfa07240198023003e084461c80ed1dde378c71681f108d62e340228b3d019e154627f8d1688d708543cc87970f3635042e180b70cfa144c02b878d0cde19a43308397029234c42d886f90e52246c48f8921123a23e446488c3112a200c32c84990306154421f83458aea3472076c7990f2e198421081c90042008c339843301da2cf4075c4ff060203aa0e4c7990f2e026c67a84350ce619bc3308433085e10840998b3d039200bc016818d04222e3461c80371aae03341808c8a839302dc3cc87970f36350404d8cf50cfa3b543cb87990ce610cc21a8133167a026c3ce879b0cc2108434e84ff24da03ae3cc87971a2e02dc64586b308d5026e339866103921e5c3cc80eb167a10cc2108d1701360d14015830108d71e643cb8d17191603446f343458f321e5c68b809b01d62cf421a86610842084461c80cf1bcd045646487e281d710d4339843322bd026e3cc8797016e1e6c3378661086610843598c8b06022ccc12a802b005e2e3465c87150689015e3cc87970f36350405b878d0daa026c33d805724422e3410c83970b8e1cac48d891d0fbe23d408a808301d603b459e83170a2e1b1c08e8037006a33d4633846b1a2e49bc3b2446b8ce619840e4c46b09fd03b63ce879b086a19cc21981330092011c34e40eb822a020c3cc87970f36350436a805724422e341cb809b0cf61e342e3872b1236247447a87df043202dc062815f167a03ac0768c8b1a2e0c2c28486b30d8d057e18b8517023104563cc87970f36350436a805724422e341cb809b0cf61e342e3872b123624743ef8219016e10d43378669085e10a40ef8bf7022a2cf418b851702be07240628029004e046408d808b011a00dc01a8c7d1a1633d4633920523ee1bda0e4c0b70f2e1e6402b8115167a0c5c3c6879b1a821b549108b8d072e026c33d85c70e56246c48e88f50a2e1b1c3398661086610840e4875f005a00ac27f830117011d963598c8a8ebf1d7c0878dc502ea37223afcd8f02ea364a0e4c7970f32015c08a8b3d02be02dc28b84290cd210d40ef8bf70f36350436a9221171a0e5c04d867b0f1a171c39589211192200c48d891d1186086433084211aae354c6ad81810392051432c85ff842207c461c415f816e0c5c3c687990f2e1e6c6a086d500ae48845c68397013619ec2e3872b1236247428b87df043210d433986610866108401980230042007c00e811b042213fc1808c391a2e03646454115886a19cc2198135003a04c202bc09b0cf61b543cc87970f3635043ce878d086a19a4214811500ae1d7c2ff81df17ee1d945c683970b8e1cac48d891d0fbe057c466869682bf085c01980b70f321e5c2198429167a018c18b85170532057a3b2c09b195a04522ffc09b022a1e643cb85ff195a2e322ffc083022a00cc04d867b0daa1e643cb879b1a8202dc3c68219072e171c395891b123a1f7c2ff9247167917fe3cd811501361d7c3ce805f0d2d15f62d88d30868f1e6c2be4057822a00cc04d867b0daa1e643cb879b1a8202dc3ce878d086a19a4214800f110a077c5fb821700ae33d434e85130b8601540288b8d167a0e5c18b872b123624743ef811d011639c463e40578f321e5c2148669086a003c0ef8bf7042e0044019809b0cf61b543cd8d41016e1e34219805700a62e3459e83970b8e0c5c28b872b123624743ef815f823a022c1708c7c822b026c33d86d50f321e5c3cd8d410f1a10d4339866f0cd210cc217818f171a1d7c1a381450eca045425e815f10ee104c00a829f06ea1bbc0b7859f0ad9104e3cb8799171a10d43378669085218c40ed8bf7027234742b6859f001a1ee40b541158f321e5c3cd8d41086a10bc337818f171a171c1cb86d5013619ec3c6872b124223244018219068e05140c0875f123224cc44d86730cd210cc214843f082617fc2258d0b0f76077c09a8bf7167a2f8401a808d1936319c08a81cc8f7702dc28787990f2e10d43348429010618c40ed8bf70c0e133a2ffc7990f2e1d7c209878d0daa026c33d8435085e19bc0c78b8d0f3635041a381450eca19a42148d1d08b604e45fb81df01421eea1a3c75f0ce619bc42b8347097a104e2279244868f215c3af87990f2e1e6c6a086d5086a10bc337818f171a0e5c04d867b0f1a171c395891b123a21b44618219016e10cc0af8877002a221414f885b0dde104c2ff834719720cb41288ce719160c2c1f58417078a0f0c5fb80b118f917fe05b87990f2e1e3423485371a2e34e428486230cb217fc2fd8bf70166342a42bc75f0f321e5c3cd8d410daa10d4217866f031e2e341cb809b0cf61e342e3872b123624744618219016e19a4214885702be127c43584691a2e1424377856d0a6e34e4006862300f219640ed85ff17ed21ae04d88570ebe127c0af87990cde1e6c33486610dde15b4006854110b301e42f848578ebe1e643cb879b1a821b5421a842f0cde063c5c68397013619ec3c685c70e56246c48e88f5016e1e7433986610842) (q (ReplayFast.packedGroup 6 0x326c633823518f903b63cc8797085219a421a809b002202840ef8bf7016e0434022879b1a8233d4033867d0532486c0fb40a1806602dc28b83170436017422e87990f2e1e6c6a08083023a1f943f0887511f2232c44c8801014233d433e85c3092d0286019805d008a015c3cc87970f36350405b878d086a19bc33486610842128425585751a3a16fc05080eb1bd23bbc753867f0a9e319c32c8061171a104c1cb85ff030103ae3cc87970f36350402b866f0cd215d468e80a10a9213ac7508ea30e3e454475540a19c1e37ec48b854522a2381204dc05d008a015c3cc8797086a19bc3348661085e063c5c6809b0106005404f8cf50142356c707803518ce03ac24f85751bf634742a28e05001a216429f40eb80ae1e643cb879b1a8210cc217891710b60a9a050c7990f2e020c04f8cf5086a10bc337818f171a043402e804500ae1e6c6a080b70cd203b45fb81391a3a15d424f81ef103d027e3cb8799086a10bc337818f171a015c3cd8d41016e00dc1a28d8309d6356a04dc7970f3210d4217866f031e2e341148057016e19a421481df01422fdc09c81371a3a326c2ba809b0116023463e8d0b046a112c63388770fb9026e21f87990f2e1e6c6a080b7085e10846a98345006a33d4633844b1b32073202ec7990f2e10d4339866f086610bc02e8133167a027c0c78b8d0142026c0e580eb0985072e04f87970f3219cc219843500ba04cc59e879b1a8202dc67a867d0396378c6bd810f1b59072e3cb87990ce610cc21a805d02662cf4075c7a501d502866c78d5b021e371204fc7990f2e027c5fb80830ce610cc21a805d02662cf43cd8d41016e19bc217818f171a02840f8843f068a33d4284803518ce07bc0e5450980ba355c6b6875f1b010d162e38517062e086c33e8037023a12643f28875113107c63cb8799086a10bc337818f171a015c3398669097a15d467a8d1d006e04e46ad40a180ae1e643cb86730cde005c00a84bd08d62f1c67a409f808a1e643cb81f11872027c050800c83e301143cc8797086a1984210820f0c62028600b80b30162194c63e409f8f2e1e643398433086a01740998b3d016e198404f80a109f231f46858d170d4616e20e5cdc51bfe1d7c70640ed886a19a421481f080bb01143cc87970f36350405b84350ce619bc33484290066017433d867d0cfe33d463380ed0976018402f8059171a2cf410c83970b8e145c1a2811d24ee1f8c3f287e1119221d447c8871119620040c081cb03de07c631881da83df015c3cc8797085e10a45fb8139026e347464d844b06aa08d406141cb8f321e5c3308421086a05141088c390f1a19a42148d8b03be07bc0f88bf7082e072c32c43458f2e1e6405b879b1a82017433e8cf50cfe319c02f8b3d068a0a0c0754345810602dc3cb87990f36350402e867d19ea19fc6338061171a19ec219842f0542026c13dc0570f321e5c3cd8d4110b6245a04dc0570f321e5c21a8669085e10a40ef835517ee04dc64d405d8f321e5c3cd8d4101361c9404d80ed0a1212d428987970f32017459e821b00660d1446487e3023604742a888fd10ea210447b88f9123e1e6c6a0878d04f6319c0308299171a171c235872a8aa3020c05b87990f2e1e3433986690d8e1b243af881b1d2909ee13d824701d50d163cb879900ba2cf404d850901da00cc3cd8d41107e03ac123828f18ce0e5413d405d8136142425a80ed0066015c3cc87970f36350421a8673086604c402f805d0106319c5c683950432171c1a286511a3a194c63e80ab17ee04e42a881830796200c64d88c9246620fc114827c8ca71e5c3cc8d0b00ae02dc3518ef51d4a13ac704465180ae19bc3348574868b1e643cb879b1a82171c04180570cde19a405780ad18fa2fdc1e783450aa304e430187be8a2700cc02b87990f2e1e6c6a080b7086a19cc33786690866194c32885170a1e2cf4685813100be017405780ad0106319c5c68c7d17ee0e541e787bf02720d12284c09b01da02dc3cc87970f1a19cc3308de31d761d7c28986c70a121542289c09b00ae3bbc07680330f321e5c3cd8d41085e10a447b88fd11f221d44208513171a0184633839504fa08a42bece0706aa0cfc64d45139002247c6a48ebb0f321e5c3cd8d410f1a19bc33083970b8e1ca40c086f90b0e05142be40ed816e1e643cb8315062e319c02f8b3c813700cc02b87990f2e1e6c6a080b70f1a33d428985c301362e340768eef1bc63aec70384eb0932225c46488fb0ebe1b1c893831718ce016c59e475f8f321e5c339866109da1542275c0570f321e5c3378669087e154c1a240ed8f2e1e6404d8b8d0f361e7434e828f00b62cf4075c6730cc210cc21080ea8137026c0a287990f2e1e6c6a08cf50b8602dc28980330f3a1e3410c83970302200c40288c910ea248444c872b093210fc076869d053211ae02b87990f2e1e6c6a0866f0cd210bc21483550aea072664d86db1a3903b63cc87970f3635043c6839719ea170c019809b028a08640c080b70a26201443a8899092e232c33986611bc603b432c84eb0aa103b605b87990f2e33d428980330f3635042e1814504320e5c0c0880510ea226424c843f0f1a200c46489210e56015c33786690a9a0d1204dc7990f2e33d40198057086a198421082111872499c5c680ed1dde378c04d8e2c81db1e5c3cc9267171a) (ReplayFast.packedGroup 6 0x221a43bc019048121ae113913a90b310ec8cd912a90af10ec8d0912a8ecb1e643cb87650d8e335c3a18cd4908b243c475415b8ce619a426f815b1db521068978878907f1dc43a8415b9dc23b643b8815a8ecb1e643cb8765199d1ea63a887a9125120de3ce879b19d634cc3418c5c903f10ec113824e8fc700943f1405580aa063a40dcefd0b0e38c2401c803103e3b1a401c81b1005207e75c85831c45206e2bf85871c5120662b686ee90230dd40b848058f7e1e743cd87250e8a3124670868319791c963ce879b0f321c92401ceeb0b0238d23dfc79b0f2e02dc68487bf0d0233ca3ffc751236e14d23f2c17516b91f8e0ff81708fc31e6c3cb80b71a5e19fc62d47dd887644fa3edc8d30a691f5e8b9824c8f7f1e6c3cb8d0918c91af63b886bc8f77161c71647b9804a07fc08547a7924e23a23c5cf011dd61edc75547659a461d14692476391ae19e23afd15b1ccd1d1e008800c8e4b34ec630868319dd1b2600e918e8d8f1d243a380448ca71e640ae8cc10e8632fa328cc6d0e8a31d22ffc6b50d6602da2dccb1916620364582457d844e46b2070cc05164901b60f180e1000a1e9c3eb406b80da001c0354551842e04e41c981828a270f8c0fb4509864604c2275c6390f15063635c867f0e09012e025818c898314ac1958132897f12fc33684c089c70f9c3b6446b8a3213e220ac1fb103224f43ed880f023210540e744138a42183433b43478f2a1b1a1a2c52902610bce37686150ed509ee3cc83a50dd21cf20fbc21f03bd07c60b8816d003e0e8c0c741ef87a61d8a0e6c0131a8507260b0839d00ad03b632d865f09bd03ae2e5863d0a3619da050c0250201027e1cb85c70cb2494c0bf40578b9e062a022c429085e19a433784350f2e1e6402b804501d601fc05080ed171a15d404f81c91a3a077c5fb813d19360d5400888f281db03b40e4c0450142007403f80eb00ae383c006801108d503b607580570f321e5c21a866f0cd210a42ba809f0391028607580570f321e5c3cd8d41086a19cc3378669086610a404f8135167a086c076814524962e341cb85c7014224743ff817f0aea07260ef81ee81db1e5c3cc8673086610d404f8135167a086c075879b1a821e34337842f031a2e341cb85c719d219ec050891d12361ffc39580ed19ea00dc6b484eb030503b63cb8799086a10bc337818d171a19cc219809f026a2cf40758ce90f361e7434b87970f3219cc2198435013e04d459e80eb085e19bc0c68b8d19d212f402280290f3635043c685c7072e19ec050891d12361cac03f81c901da00320e4c0290ce610cc21a813500fe1984217842908420a7c17e8101041a0efc0c0c2e1057d03b602b87990f2e1e6c6a0823922d20722050c7970f3219cc2198435013e04d459e80eb016e086c02280c50fbe02840af409f81da011403b91430f321e5c02b866f01d619a42ba8d1d01da011403b84350ce610bc0c78b8d013e2fdc09c800d1bf6356c01484bd1bfe120c67a409f80ae10bc3cb87990cde03ac33485751a3a1e6c6a081cd0db6326c21a818f171a0604076804500ee020c339800d00520bcc25e8cf5163e027c63e8b3d015a194a0e6c7970f3210d4217866f031e2e3402b80eb0cd215d468e80ed008a10a46c18e0f027205d45fb8e3303b6009431840ed81d6003c00a818081d70114076807f01d503b602b87990f2e1e6c6a084350ce619bc3348433085e10a400980170032077c09a8355031e2fdc59e8c9b171a04dc7078d5b0db600dc68e844f19e903ae00687970f3210d42178045004a19bc00e818d171a009c075805d15aa2b5c3ce879b084203b41ab83810d2e1a5440b826108f615dc0e681f10396387c0ba8d6483e3388c0ba8d6c839b37dc6ff81cb906e0932076c7970f3210d42178045004a19bc00e818d171a03ac02e879b197220443cd87970cde198438a85b081d71e643cb879b1a8202dc339866f01da072c075867d0cfe33d463384c3009e48ba075c1cd039603b402286730cde03ac00c8459001a007426141cd839601143cc8797039a03ac7038019001a007401292211af638b40ba8b8c839b072c07687990f2e1e6c6a080b70ce619bc33e867f19ea319c261844f009e0032076c0450f321e5c3cd8d41016e10d433484290052073467a867d01da4674006807d03ba07dc5fb40ed8026006407641ef9a3a04e45fb41cd8942011401480ed0032044a0e5c07f008903b63cc87970f36350405b8433085e0aa4633867f01d501763ce879b22e90116022805d01da072c255849f0303015c3cc8797086a19bc334842f08520d540c7846b0aea326c5c681811c1d072e076804500ba015c3cc87970f36350405b866f0cd210cc217842906aa03ac64d867f18ce0aa415084a100c209ec2ba8b8d030304ec68e40ed808a1e643cb879b1a8202dc67a867d068e03ae02b8eef1cda1e643cb842f085215f2050c0830f321e5c3398669243e138c5fb808d1a15026e1ca827c808b08a402e804500ae1e643cb879b1a8202dc3ce84350ce610cc04d8b3d026604c400880a119ea19f465380ed0d2a03aa076c457013a0032050c0570f321e5c3cd8d41016e1284255805f01d6319c33f8eee8137017402b87990f2e1e6c6a080b7086a19bc33484290136004405081df17ee03b425084ab0aea03ac68e8eef1c1e36e409e867f0116))) (q (ReplayFast.packedGroup 6 0x1ca20e7c217039d1df63c7877c8eff1e3c3bf477b8f1e1dea08bc21b022d110e21c8442888f10e4223444588721112393c7930e4d08be112822e88cb10ec2324231844a08c2116c2250459047610d811c8233086c08c41838432060a0bfc21902fd1d863c887608d8b1e54362484b90ea212a433c8c911492076464881c800b219c00247fb90ce1fea3f7c8670fdd1f4e43387d28f97219c3e547f9917a1fe23f6c8bd0fd91f2645e87c890a723e4429484791f2211a45ac91d1169224e48e889290bf247442f48659266219246cc8ed1205202e476880a8fd723b43f548d5921e23923e8c90f0fa1232e49388da8f87249c3e148c5924a23fa461c92511b119e646a86788cb3232c32c48c1918a196245fc8c30cb121c6460865890df22fc32c441790e2105a3d8c86f082d00163d880048a6310f42984535887a14d20fcc21503f107ee10a81fa8237086c08d424d844e0932124c2270491092e113824a88cf10ec23341fd842a07f2289c0b10a2511ae31b846a89d71e5c27542f38f320bca271c79909c514261118508868b088c1a240578442015a488c01908b1057e10d815e91eb00448b548eb844a482a459c02d242122862e891f690e70e84902486d802a46c23b7c7990edd17fe2ff91a6826b088c09a412f844604ba096c223025904ce11181328263088c09841d9843e07620ebc21f03ad077610f81dc84230874108420d843a0832368c79d0da11b3e3ce86ce8d9b1e74366418f8442063a0c4c2210311062e110818a8e831e6c3a0473f8f361cfa39ec79b0e791cee3cd873a8e731e6c39c420b843a082a107c21d041d1e263cb87888f0f1e5c3c347858f2e1e123c1c7970f051db63cc876c8ed71e643b547698f321da23b3c7990ecd130611184c0839308840e4486b882e21b441dc91d107521a620b865923ce21ca3dcc869082d1ea620b887510e51d960ff81028a0301dc08f80bc89f707fc90c4435844e45ba168c07d0f71056e33c913111d503a6280865f09f5015602a885b02b644b43cd80550f2e1c541ab80e90f3a39e4113869704c21f5a0efc2eb09da01b20adc05510b61e6c02a87970e2a0d5c07488170aee1e7434a869708f609840ef405581d2056c3d28765085e10a461082d100aa1edc48d415b8f2e19cc33084330842056c7618ecb1d8e39e43b8886b09ee376c18088a105d632120adc79b01d21e7434b86950cd21984219842f084221ac180815b0be202041df8335066e0afc1c08235123d056e3b2879b01d21e7434b82610d2a11ec2a0857702b60d5c0efce7f03b710ec3d4415b8cc210d43b281df0cde15042d8853f08661e6c074879d0d2e1a54334842f08520cdc19982bd056624a414f91f70472076c060815b1dc921ae3cd80e90f3a1a5c34a86690cc210cc217842100fe21ac2f883bf066a0cdc1c080251252003411c829e90d701fc3cd80e90f3a1a5c34a87650ce619bc33085410a7e16c40128929001a113c25e484d85e223c440dc93d109920463b88ee4900744dc41147659d6a200c3b247a9844e072a3b2c66f0cc216a476d8ee50eca3b842bf8ed281d33ad407487a910b639fa402c07f05fa009c08548038f361e5c337866112211efe276918c8f531ea477247bb805620423d4c0e90f523b6c339866109ee39fc337866900aa0cdc1ba85b10a8217c404087bf10d62014401881b0f763bc240dc6c110363bda435c8a11bbd200e3cc87971a1a33143a28d0e8f7f10d4339843305fa009c08282bf04b6003405380510269015621a866f0cd219842178421077e17c42a085b100560dd43f0825d04be083c15b80548f533b6c3df87a88fc30bf4013825e8f7f19bc33085a9086a1d94401802b06ea097c0b882fd244647fa3b2c6690cc217ac3cb8765077e3b8444a87711a491ea633786610b5203a4219842f1d0e3a3c45987710f521f8438f82a122b63a323d4c79b0f321e5c33486611a5a34bc3a2874319a634841df85ee849f1dc43d440e99dca24ac3cd87970cc21c54896867309ee0d5c11380e9077e3b6c3df8ebb11ea093c402c0b70f3a1e6458247bf8f3624ac3cb871506ae3b6c8968b190f361e5c389857710d503a64958edb1d6a1984896867309ee19bc3cd87970e261c541bc85ab048e1e64219842f12321bc43db915b065a12ec1508ed501d21efc357880492331e6c3cb871506ae2c6448c80e9234e3bb43aa8eee9633089c127c5ff049d03a633486610be21e7448c91a701d21ac43a18d10960b33243a28d12926301fc085492b9dca3b6c770877101d23b520efc081086a19a4219842f085210841df8337037e06f41c0816303fe003418082bf0162077a494c01f245d247e219842f08520a7c170801f00b218c248dc355066924663cd87970e2a1c4c1ab857710b11f6645e87d89043089441049178b0e119a488d1350e2901560b48055001923de011874680db01d403648f59d861b0475f481b9036161c3608e2e91e700848c748e98e3e1c1a46bc8ed122108ce112823291a723b449548cf81a2036458448b391663a3a466c01322f120de3cd88369143228476d4837906e317c33e8c50916739e42bf8e82914313b475a489b816207da231c43b08c5226605382e0904308cc33c92251041225e1128cfa912b3b4c2f18e48910f1e743cc80b71a6a1d1466c48858eaa1b04563487f908a) (q (ReplayFast.packedGroup 6 0x6a467082b318ed06a60fa8ed90d4a3a8c05b87430f3a19a433081a9032217c444382b318e506a676c867b08f63a8c26381f50d4a1a0c1c580b703521dcc77087550f361e6433786691bb63b748a8881883533b6433d847b1d46131c0fa86a50d060e2c7248d470b8614343ab878d10e206a48de81ac87171e7422b8c4b188630ea0d6c47b1d463b6405b81f50e861d5c3ac8683035a1d5433d879b0f323a742488ddb1dba35d437780231d1a11da0d6c4c70cf61e7441b8be71886073c2658e9c83533b640fa87570b861e34286886f2482231c3aa8ea3016e1d0c1c581f51db21a9475180b70e861e7433786690cc210bc2108391035a06a40d78c2b18e60fec0fc81451dc21bf437d8caf1a3e0e042d8802f0a2600321c8c683098e3b640fa87551d4602dc3a1874508f619ec3ce879b0f3231244438c431dc21bec6688e8d0dde33342208ea68717248433486610df21c9c1c583910ab63a942f5455b8f3a221c657832d192d07d676c8ea3016e11ec3ce879b0f321e5c3c686690cc22b1c69d8ac50b862ce42f58d350d8e189444a925919c6064447186a70d5214342fd81f50df217fc5f881a9186a156c38945ff842e0f3c04891e28ab71e34339866f0cc208541fd88c710de250c92091bf03f607e4062814509fa16ac2ad85ff1b7a321a0fac79d0f3219a433085eb1a6a17ec44a8191016e18943cd8d3b0f1a19bc77087750dfa1bec6598d290b5a05140b08165171230d410c81f903ea196259ccea30cf611ec3928ea500aa1e643ce80b70ce619a43308433085e31e415382a9005e11d427e807f001a005411b84df1b6a04d459c4c7980aa1e643ce80b70ce619a433084330852008c23a84fd105e4514028801105c2137c6da8b39967231e40478d028e071dc43814ea5a2a2015265accb50d59310e62184569d473b643608eda988710cc2178c428223008c0884ea184d2092a74ac28304813a3e19f823090b3139442c4e8d8cd2198429b85ea9d1709a41178e87a33e092a741c24b1cf31ecc4704e7186ae0ce41994e6f887a3b4c3db8edc9cdb10f47698ee10f6e1c7c76e4e5780464762727c2251c35393659d84669c6b07dc0dc4e33888a48dc1194e319116118a717c2c1045d36f62198421005200bc1804db59b6a1dc46de4e2d8aee243a3a8c8d30ea138ae175824a9c5301d43d64e23804611da70fc6d71c37489c223423b84760cd2709c0230019014e02981349c1f48fc43840a580fa06dc05281009c1b1ecc8954e0991ae458a703c22711a12476038891c9c0b040427e4dff845e37ee4118df7a25e09326f7d1ab1bd3232c3454de7a27a09326f2c7cb1119378e1418dd69bb73b5475a84811d39375e010825a9b9f495c2314dc9890248a26e2c39f0e7d37060058009026204bc19380689b73199432e85d50b9e47e26d7c60b0be136b600c84569b330c7c3684d93805e097a6c7c40b041d018603083a7031d362e2e885c908e1360e00b84589b031b0465a86aa9af737546eb86769adb11ec34c4d698216040c6b2c31d0269356e2bf84669aaf190c27b4d539c5a38ac21b4d4d8b9e063a6a5c761247e47aa6a4c5830a6133c614c84ab19e2090423a83251935350e1af824c9a8315dc69fc5430a7934f622d85430dc934e61ab912a9a6f08340854d3187ba0c6421b4d2f9c9a392c21b4d2d803233d419484571a4b148c8f84d238a8a3ffa690c5d50315347619286d09a37235c4194d1784060e0268ac52500cd344e1ab824c98f7160c63d4d118afe1192686c61309bd342e28e84749a130a1412d477fa3ba1dfa682c3a1054d33ee1a8833299eb00643698329064a0902679c015228133c614c84ab0d3133a6298847b19cf15dc23b4c61896a3182061c0c3001202fa672d14b045d337e1f0876a99af0e7c39e4cd589021112669c57708c933262b28458998b09bc1264cbd893e115a65cc56508b532de1d4873c991b126464688c0996b238c92c4cad8aca14f2653d18108893296445846699430a341b5825c993714743684c9991161192649c6c10d11322e144825a991341c42a48fe8990b15242984c838026019a63ec02f187131ee1af815498eb004c250845898cf126c23a4c65893e11d2631c267045d3186009845898bf146422b4c5d86be44aa62dc5dd09f5314647689129873127c23b4c379cae1192610c01708b2115c2e486130ced305e34c86950752303e2e6873c97ef11ec2a1845897e7099c2be4bed867209125f0c48108c92f56244846497170064160917d17152f1e1ab8bab84c209725c5c4c70d46115c23d868897030ce45a9c71f0dc52d36476867891eb23d4141835304b609742028436967b119459dd1890a612cce0ba81530fee1eaa598c8c1191a125a58fc52502650f9e30e83e703ed2c6613f825a960b135c22d493d880e0842499c47b08c924ae19c86f29253120c232492784e208ba492c8af1051247e23d84e508e9247608791550fa2025a48dc07922d924664858706921f15142984903918e250a47fc01908b523e621e800491db22bc29848e58032091246dc07d22992326250802300c9105610b84148fff10f43ff41d1862a074204fc219013d22f65a68b528aa317042a8404b874e012a324c0130c910446009811083df1e440f748a58742474243ac79b23ad112621c84488e571e4c39547298f26) (ReplayFast.packedGroup 6 0x226e1958134912b09bc3458e790499221e2e585d902dd216e1a78330902f176c0c54811805a169c23c47d789621a6a3dbc60d0f4b184c29f479d851a0db412e4045808a34c23cdc04511e91e660228c208827011420940eb808a03aa3cbc04523e91d9602288a48ebf011460c4677808a19da21bc045086d1bde8c084468d8f310c6174685832e2f4a339c0710f5919be91a89048cd300540604661915e2412329c447246e08c22ffc439229d170e26f84bb802e1362221c63307f647ea219c63307f621a20aec15d089110be8d588cb192510a65d08147168d10865ef8c1f032a32fa0facb8f1806067460041cba4a220520d4c8cb12161a2c5e3870682bb089491340b7844e1f5a058c26f04950176113858706be072a02acbf9188205245ad404580aa011433986690cc200bc05b8e9d00ba12843da847509be467427e405d9aea057476e8421016e3a743db81f500ba3b540d48045005e1e6c219842f10b6456c7708e67055209c412e80b110e11086112875e82bb07d476d8ed900ba3b5436080450f3a1e6c210815d158107d676d8ed900ba3b54360879d0f3607d456144219db63b6402e8ed50d8206a4022925911861a140aec71f10b63b8205bcedb1db2017476a86c103521e743cd87990ce619bc3348439087e13642108edd016e131467685c31c3e33ba05bc4211dba02dc73386730cd210fc26c8edb1db2017476a86c1008a0a0c22184cb02b9108605b875e82bb144c6d440b7816e3b74112843900ba3b540d48e1b0f321e6c2a186ee816f089421f84391db63b6402e8ed50d8206a436a867924b248d4461844719261a1436b82610975017602e8e9d087201143d28e67044a1e743cd869508f61a5c1308ed90f32057433c882b246a08bc1188445088e0ce435186a50a861bdc69d86db1db902c676980450f361e6438f8edd0dde150c5a6858317dd011602a8045005202dc1718e7f1db21e743cd84210d2a11d476a84e503523b6c3608c8114e202c2210c0551db21e743cd8edb08523b4c8a88ee1084210e474e805d1cde3b5438f86c1158510a621e8421816e3b6476d805505c639fc3ce879b1c0e23542be82610d2e3b548ac86c104de144c6ba8da90942004474e824109962ce207dc07d0ec902de02a8e7f044e1e743cd80b70d2e01741308e9d02ba1ecc68980fa82bb10e43b140fb9cfe01143cd879d016e1a5c130869508f6017474e84ab1aea03ec770807f00521f2c3d98043008209340b9810d06be0414713846902dd03ee21c82270ec61ecc1268357227102de76d8ed501f602dc6388ee0816f3b643608811016d03ee76a81a91cfe3b643ce87990cd2198421784211c4e03ec76d86c1016e33bc0ae838122a23b942f5874319d505763ce8c9f06be44e477040fb9c4e3b5473f8ed90f3a1e6c217842101f611a476d86c1016e205c770838106be32c437d8caa81f70114014807f020a00343398433242a014a058c8451c0d011602a8e7f0ce6198421784211dca01148a88ee11db613f43b888b31c4e0e0472840459dca015476c879d0f3219a433084290bd630c40168c3b01f602040de800d0f2e02c43638653008a1d0c67185ff113631ba058c7971db21e64443815d008a1a8c3288c4b01622e1c74e47978ce619a405984de81f730c461d8055005a3b4c21e86690cc217ac77287990f2e10841078e49112a30cc07d80f718861d1461a4c4399ba06545f54c3b9dca3b4c21e83ad077e225461acee500aa089c6388ee1049e3b6a619ced90f3a1e643398669185630bc34f87550d42307c76e8c0309be02d48ad8c58986319a433085eb1dca377c76c879d0f3210841088e2718620efc724889503c630ac61786a10566300a618c6690cc217ac77287990f2e2fc4724889503c630c4617874518212fc604081be97df0dd4713415d8f32057467f87450ca52e261ba81688a03003c2804b87899636a259cc2c10d55056e0ad86bc94eb15142234a69805e0972500ce090e0521c65008dee8e4b48d422344bb9daa3b7474e879d0f361e64339866f0cd234ec392871f09763b848a88ed30ad6151468c444388721e743cd88711a02315453f86d70d06489c22148718f3a1e6c3cc8d0318ae19fc68348378d0208ba40cc1e105c6042a403c8d50d55011605b869f00891ffe015825a8fb7089c8b991708f1b1dc43ff478b8b061f6a3bac01d24191d66010800c8eaf01d440345ff8d461a8466045c38f3a1e6453a8a6f0d3e29a22adc543088d118637d84608a5f00bc23b451385b20054120439186ae1f820fac43d08723b4c74e91511cd906be0108011050601a20d6c0111d2906a6772847b0f361e6475180b71db207d43a287430eae1d643aa81a9035a06bc1c886ef1db90e463ce86730cd213645408a7f24b2454c67e80b70f361e5c2a18e8d0e2633e437d84491d5506be1c881af1dba39bc3ce8ab722c622b42a1843f0f6e144c2bb852f1da5144e05b879d0f361e5c68f86fb0e2614cc3c541af887e19a433085eb0f6e06ba1c8c6730cd211641c5c453002e137a0d7c6690cc217ac29680b70f361e5c74687130f161dc477d41ad816e1e743cd86730cd219846998ce11a0217c40d781b509be13640c88bef1866020c00b891b08b20fec31981cf1d1a203c9108d2724822e1c0a481f883533b640fa8ea3016e1d143ce879b0d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x54731829f1bf2099c5d78bfb16ba064c0ba81391c7e388462781b903e605aa562c51f158925861d089608213124438f84471d2a1a2a083c10700160422773c5e30a693b961da84369dc301f40ff84fb1dbb06dc76dc61103ed3b66255802308e93b5603180690a521422769c06900c6172c29486768b670c5c28b83468b5f16cc32e85ae9d97172c2d44ec787360c6c12882a69d8b191c1084ec3803e05c275fc43921bd3aee75d83371d73471c200820f0b363ae275dc40718f2083c75cc63b0a813ad612f825d06660cdc1ff831b07420d3c21b4eab8ba2172423b4ea7805e17cc2f886370b2e11e2752c71b0e2a164c3a042df8cb6199c27e42dd85ba0b7c21b4ea38a623a768bf844685e70f841794e95a46a237a6f7c4691bde36b430989109d1b1b4c68591f098630c7c61886d31a3139fe2e687389cdf1f04020437b80560dec12f4e6d8b0214c2733c7ef1101394630e91fc9c9314743664345850600440108d09048606b412e8405073201120d7c021002234c41d18063068a06ba713c4c508ed387e157823e94df103c323820e9453101c21b49fd8c1e1db24e4c0070472096a4b8c281047e25861cc825c92ab25c44fe803914dd253e4aa89d71392253a4aaca2912aa03644b04a29819a27245144ac985a62b2270bc2fb086d33e614283a5073e33e41214ac985ae0a141558d0904b2001c1fe8243073210da562c31d01e204c2531ca6315921d145624a938e8a1d2455d4a319c2e387c51886b51525387e35886af1451385e54e8ac90d6628e2707c5d70ba6244252bcab10dfe295a704c6350cee172c2e489109bdf03ac31e89110b9219da209c635082537b636086aa9bbf19046c749c981a2033c4e44da9802a0b642898d271b5209126edc7550dc936f670787609b6b1afc34c4cf18022008c6784da987aa0c6c21b4d758c3607da6a5c879088d351e30b81f69a7709141d082409a6b004414a82409a6719845a94d3180220a541214d2989221112693c2d9002a144c1d082449a3f17242d84d19805e11d2680c01105063402683c75512ef286c4df808b12ed340e30986769a0309041ee824299ff169c0b74cfd850a090467cc00704b929fe017847889c30b5c0058007057e0f5412244dd89c2199c26e4a17942e29fc50786a1150d285e50b86a30d3e286a50bca170d4a2b12677c7150e3633b62e6874099d7190c3c44ce38f962202568c51909f902fe16d81d3017d2ab631c878894ab2954556870115a13386066897a99a30e9c0b44ccd80420a2c12b4cc182ea010a65fc71f18421a2a030c5d900c132ce1cd825a996308941138035072621ae4358276995f0a3c6eb4cab8a56327e19586d08827172c2094c9793ca1d144f44c878736315263cc40702ca31de320821098e703a401784070c8a03a427e82110a36059423b4c598056097a62bd1db0685315619083d7086d26d617e802704b5269e2a9844693070a1434d494b873a09724a3c02714251d1e3a3800b12962e24112822700fe020403d894718e2371c62b8982928f10b410e821f084e10c420f8225128e25fc6f98e391b9a365c0f181c3134d252e00580090cc6088c10e821f0cea08841138df500fe020403d8dd11c7a366c0e1894b134e043c0f180cf1ac638744da806502d6310623484f8930738646ae897f844608840108c408e8f088c10f822718963154436898318b225fc6388c5718e61d1c6b14c73844608845c48c411ab931c66cd8b891b21315e111821f044e043c4a589af171237b40e18e16935f38f40e18df492ff312c62a821f044621b44c18c590ce2087433a8221044e31c471e8df51b3638746e88c57038605ac081803312fe252c01b800d135e006423484bc98e330ec637cb891b8d316610f822310da0874110822718b238f46fa8d9b038625fc4d3817503c6315a62cc21f044621b41108c3b128e31060088c4098af089c6e88d63186b004441749838446087410f8221044e260c71e8df51b36070c4bf894b134e30d470e817503c6358c00e8dd0986b001c01291791ba2043c6b149838446087c013802b0042251c6e38ded1c2e36446ae81c3021e252a4a3c2230442260c6f88d5f1b9636540ba810f128d260e10f8221130636246aa8dc3038605d44bf4983843a087c0f189a7130635440e18d589307087411081e3130630d40ba8d8c98ab312c10e8221044a089c72f8df31c723154013802b0042373470c8d6103c605d44c14c55801a08946258e391be6089c72f842d043a087c2138431083e08840038c3b1b9a2e2470c81e3134e260c0e181751b2e003c6b04b89843a08845c44c4b843a087c624c3bf036d310614180629877088c10e8a12986b088c10e81e3021e253a509c2fd0201257e045895e92cb284c0478964986716048c5405d88760172618c51d063e47c2610c88b11bd306629386cc980719041054c0182aa119c5fcc7fb11192fbe00f86308f9f001c89b87c3225e1194021824d0aee05cc1ab816e812f025c02087c30f9d2f7e200863b036a083244cc32311312f4e1a883308a0301dc08f800f0a0202ec1f191fc978f1c3c66b4b878b9a1cfa5adc5c90a6e16b232bc64f0caa195c3a283ef1a952d1e2d0853c90eb0ea443a4ac18c7e2b0259cc109020a19040b2840700fa0832560c4090e221e1a47ac3e50ed922962ed83ab031d) (q (ReplayFast.packedGroup 6 0x3aa2124c221043e2d1410e816b02d207cc5bb813d065a2da20cfc221043a2d4410f8b45036e2dbc0ca8e3e822f088410e8b51043e2d140dc8b7b032e38fa064c239001e00546f38007043a08840648d6702ea00d4710816b02d20d5c5c485771ace05d47108671085a087c33584311cea0a7c0ed8baf1d2604e42cf856d189d03260048007047200540078249043a08843928035033e04e42238879225e045c6ae816906ae2c84064835b2256358a08bc2390012001c00a800f04921c9401a81171ac62c841adc223043a2d6c10e821f06b5045e0cf8009000e08e400a800f049204dc09c8447110220ac11983cf10f244bc3928313006a0e4c10e821f1642032408b835b80ea31246af41179a8a084c08b8115082e0d6c89540c98446087417180c9020235525b2c42d084e0ccc1aa8b1d8e5a1a6a0cfc009000e08e400a800f0e4a0c4c01a83930492379c216821d043e107c5cc8b1d033e35745b2814902ee358c1c08b2117b209a437c870f018e2f7408b872923ca1f7a0cfcb1d0ce2087410f866b044205ac2bb819f065a2ef409d8bd7088e15b443c859f226e11946b5419f843a087c5cc81b71792357c0cf8b2096cb087c10e8b9904462c840638b5b94263552590c4390e8e088c10f80050f3e329c4409161098e111c061813b058208ca58ec21f043a2e6411081691782051c6ae4725887209243a3842d043a087c21882211b5630ec5cc8baf053e1c9412881691782051c3cf80c70fc2371a392c21f043a2e641118101176e03346aa817518dd09262168223043a087c21882211ac205d401a8e1902d209245cc8baf053e094408082a1176d0926110821d1ac205d470c8169006a10b41118431026e092461e8c07053e09440808c7f054303346e64249844208740b4842d043e10c45c4832d053e06dc6228bfb032a38e211ccde7085a088c10e821f084e10c420f8d9d16b609245818b9916f22fec6c681371b56301c11c8d9684932d6c6f38d9d087200243a3842d0446087410f84270862107c6c68249075a2d940db8af30e4a36545bc8d51033e0044648879e849336345ad8223043e09245798b21175604dc58e832d163509266c68b5b1bce367421684270862107c61f8b7918e2366c1508eeb0e4a0d5c6a88249002220b4648cc3b1b2d31c65ad8b791b1a379c6ce842d0446109c218841f044231c46a8897f00d6365c6d58e9504a23baa638c2471b1a2d6c0038df89877454c8b08447027608c25bcc2230442098401a806b1aa12d6e110821f16b62d125b2c009043a087c1d68195036e36525adc2a1175608845b58ef5048e001c3318b8918e20ddc6dd8b7916b62d925bcc22116f211dc2c38da096cb088c11082a117562dac570821d16a230fc5b2825100d6379c6ce8b771b1a154c09e8db700352eae150800706ae2eac0038221043a0d5c0b48d9119220a846f38d9d18760a0c11c8d511b1a05d40218b690f8604f46a54c3b800e088410e835702d236441508de71b3a10e43a3842d0446109c218841f1b2e36346d58ae116a23bd40a68b7903e62ddc09e823110521eb40638c3b1b1136ae09c81370ca530ee00380091875324610e822117f6051c5ae42a18542363261fc0070012088c10e8eee8543088c11082a100d635446cd8de71b3a19c4216866b083e006c7768c3f1de22d741378dab1dee0e0434d872d19213bde7788ef50542088c110806b1bce006c6ce8007043a05ac0f98b770aa604f46dbcdb706a22da20f9c6710cd607ca77ac221043a2d44004821f03722dec0cb8d949de30a84111822100d635446cd8de700363bb40038671043a19ac09c813702ea36440b585771de200d462781db0ada167c6d04ef18ce2088c3358b2716360d442ba4c3f8446088461f8b6b006a2c72776cde71b3a001c338821d0cd608841ab81691b2205d41998351192315d46db855316ed0a866cd80070cc610b410e84270862107c1108d8d19220d5c0b48d9106be36ec199823905420d5439687890e29324613080070012088c10e822119222b845a88eed1ddf0b8c06681011b113bb66f38d9d085a109c218841f1dda35440088d97049220d4416923522c2111c09e82309ddb010c8cc8248992309846f38d9d000e19c4216821d084e19ac218841f044204e409b86531b2e004411c8d51192205d42b68d9102d615dc2cf81db1b411c960198de71b3a10b4111821f086208845798b45006a2ebc74a82e31dd60d5c128829f1b3608e41248d8d177a20d409d87249dd7088410f8b45043a2e6400381691782051c6c84e95843e08745cc822315e6001c00481011dda2eda6f3c013002e354420f8431085a109c00c8d971bce09841338e951b35379e00980171aa2363477581751bcd3bb60668d889bcf001c110821d002e36440b483570026006421f8747085a10c45c48c711b3e0a7c4f88de69dd7004c00b8d510032001c0048747085a088c10e8431044226445708b5d16a20a7c02187c30f46031c5098d889d2b005c20f8431085a109c00c8d97048e001c33a8e9504e236ac36886989d2b36341108b5d1bf305d46384d9f800e01bc216821d043e109c218841f0442367c00c80171b2e0a7c6c68d511b36099c5d78bfb16ba064c0ba81371b2a364461e81b7065a05a26cfc00700de19c4216821d043e109c3358431083e08846cf8e751ace) (ReplayFast.packedGroup 6 0x112c2b583370e221502300c3c70f22087410f8ba307da088c57b8461023619c421682130cea10c446080f71df223ec8f8873f0e823bcc5f386f90daa1b0418b877b127e251491f87a90ec20e3c3008bbf0dd62f8a47dc11b1df2087c1118af7043a2e8c47d8be70d3e1a842108bb511fa361c01b803517b61a4c5d848fd844619d4335822111fa240c34984b5234a018a481c223084e10c4110806b00ca0a6491548fd803a007c6f581e31c6d23ee10f822315ee08840bc868d176201ac01a8d869183198c20f8787043a087c5d1846102360884386870b178a05b40a38e368237198c20f878902351d2610e821f1826065c5e84685843a087c34246fb843a087c1108b43032e2d3a363c15f038605fa328c1950c1230ba230c21d043e08845ab81951691046e33584270eda088c10e821f0cea03dc3638c151646046c230830f062e194468e8cd888c3087c5e6866b084e1db466e860907a60874608863307f608845b8822316461e3c109867508621d2420b87a9128a248c8df86f9118233648f8867b08c2336c3468cbb0a2a17144344461843e2f3433584270eda3374304821d182218cc1108b7104462c8c530878f0e8e084c37d85c7199e231c39585150a161d5465d8461198e11a475e48c184261ea447e822116e2088c5918671085a145c2d988690cf6171c39f8cda8e930874608863307f608845b8822316461e3c338842d04260e4c1c48397071e311c64e8cdb191e05e466c85170e921cfc5bc86f90e1e332c8df8ccf0b6a240a3a4c67b0d260d1c65d88fb0b8a231a0bcc67508621a3c8f8411b8cd6109c3b6821d043e03dc3638c15179a337430483d3182218cc1fd822116e2088c591878f0cc6084c33a84310da2336418b85170d5e331c27b84fd018a1d24460886f10d24944920811b02f207f23a4c5bb0b8a333c2348cba8d8f087410f87490e8a1b1a60ac21d043e1d0c342c685182930de1cc8380980f15fc6424bdd96de22342314bd98c2247f25ebd06103c63ea25e0c3b506692ef65b58e26976f10ec2408c36975f0e8c2ea818e975716fc36b872696fb18440ee4b7b82ca19041064b79874a1bac3a04b77864604d25b9c075000915a62b385690ced2dbe113800496d711dc28d847891573b9c2f188aa96d31dac1ed8b65869a0cd25b1c01308a92d7630684de8977030c05c860d09752d6e465882296a312847114b458012485a597c6470f0d2cb630689110a423822595c3510de92ca617f82f7086d2c1600b8b04964f0cd41cc833696430ff41228c8704852c6e2ae84588a67151c2994ae18fd6209a0aec43902b9284e1b4834b0661205646888451901204e21e9176901f127c34c47bda32e22a2392c2c7045d1bde17186bc8ddb1bb403880751b291bb66c480731b9519361a882428a2315dc0b5441582d205b401685a886b70094081424988f6098434d4239a322118a0fdc6630cd601bc62585f083e7087411087bc839f1cb437841cb8eaa32d20cfc6710cc619d43358d7b0a8e3782064c6710446087410f866b044200240038de70472005400780c915e62b845818e01027204dc5938b1b0aea1bac37686d5165a2cbc1cb85c707a618240cf81f303722cac0cb81cf1c7e357c71c88131b564794138872a833f088c10e8b0304422b8410f8af3085a109c218841f02d62ca40a48e191aba38846d5826104e21a6c6a940fd81fa218a064c0c91c01045e331866b0bd5032611c800f1bce001c00486710cc6088c10e86750cd608840648b51022e031c0cf8d9f142635ea0cfc221043a03245a8821f168a379c11c811703260054004819f189238e20cfc221043a03245a8821f168a379c11c81170326003c004819f1896357a0cfc221043a03245a8821f168a379c11c81170326031c004819f037206dc0e58603027a2da41968b6b07e609241e7830f039e203c40a924124a207ec32681188493088410e80c916a22da411c8015065a2dac1f980071bce087c5a281170326031c20f8b63046602d44118b730f861444021841504c209c4133863316fa09742758b651d09072e223887911021f0c3f7804302820c4c1e5822b16c602d45b986070a22073c0e58118833f088410e80c916a2087c5a28de70472045c0c980c7000e00241118dcb033e092422388790f86010c1338a131c79092600382230012087411080c916a2087c5a28de70472045c0c980c71b9604040818603027a2da41968b6b07e609240e783cf05562d8a124c221043a2d4420f880f248207ec3198ceb16f9067e110821d16a2087c5a28b6f07da0f140cf85430c06151c0e78e4b101e14f4920833703f618cc5608b7c833f111c44087ef02820ce419a4117844208745a8821f168a26440078015000e002408b819f036e2dbc0ca8248833f00240038015001e045c110821d16a2087c5a28991033e06e45bd8197049338e43a386f706b5067e08b8221043e2d144c887470492067c37bc13d0ded067e216843104422da4196819f1c32357439282b923dd1c961108b5d04ce097470e419f84422dac4c887470f3e1f048b0819f04c20d6c6b0825d1cbe09bc1af8e6b16ca39ca1adc7470f3e4584111821f194e08cc26382c10185067e02182311ac1045e11089910e8e359c7318117033e0924710879f0f82010c13082671cea09741ab8b330aee11dc749858706ee))) (q (ReplayFast.packedGroup 6 0xa8a363c4b116351ae618c86d08d1b01fc4a34685877e2fc2025c221009519260118648868f00ac1a3465788062ab232ac40716f519462e98b7883e700b40f9440f881e2cba327c40f1d89192e21d8ebe868b25fc1a246258102312a304c5d710e918062e68bc68bfb14ac44d45f58756205a2f9c02b1941138e30e84e28b8f1514688857f167516ce24884468ad7097412f828104fe385a2a8c3b3069a0cc228ac51f026111861f284438c2a1db21a9c353047d10861ba842112c20cca210c375082f0ccc19b83d506a9104628d845687db0ecc59443e98bea196c2f943d38a92204a1c4c58708c90d1e1bf825e862f0de4199427d8c1e1daa0fac30b068d07be8ef87fc83db091c10e821f0862107c06282eb06022e420f5c251060107a68b287e70f3d079e46286e483cb0874110800702d506a638f81a8837716742a041a38ee21c220cec4bd0191060e396869482f31cb434b411b8a8603f619c86f481ef1e9c35c409b843e08740dd809b1c89027e17180290201026e07e821f0136027c0d18223043a0674574856b174a145c18b879504422cfc08d84270cea19ac0bc876b175217f41e3877f01ee0fbc77c869f1736060c2e085c5173e48e45cc4183843a088410f8b3f0ce2084c437886912760e241cb877d172a2e9c37c8cd682f303f410f809b013e068c111821d033a2ba42b58ba50a2e0c5c3ca8221167e046c10986d50ef62ea42fe83c70ec224dc46385c10b76171c5cf8ba1174e1bac0c18b9301ee0e3c32b40fd8136087c10e8663083e18943c480f6813f026c10e821f013e2e5c0cd89d10e8e453a04fc66b084e1db4111821f0136065c578856b179e145c18b821d0efe03dc3c7809f0c4e1bec08d82130d0a17f477c8eff0d421a7c3608bb317963bcc07e8749072e171c43488c70eba248439540fd8446087c57888fd1b0e00dc01a8bc90d262eb204fc21f043a0fec460409b813619d4218809f0da2336204fc22101362dc407e8cdb03de087c5e68223164608746088213084e19ac04f876d1885027e18b85c7072e0f4c04f81ed03d6079c20b811524c21b1a04fc3d30c12145c18b85c7072e21a432c81e903ca1ebc0af81c3013d03f60f7809b04422dc410f8bcd04462c8c10e8c11023619c42168213084e19ac20880fd07260e241c78c47193a323c0bc870d19b203dc28b863303ea1dac39e887518861be465d86090b8a110a0fac22116e2087c5e6821d1822084c36a86eb0dd2332c62186030b8236f20f7c11b1a9d03f604d8421082203f41108b71043e2f341118b23043a304408d8671085a084c213866b0862105c8f58863022a49841f4923f107632ec1f68c47006a154466581f50ed61d04621867b0d1a18240f7827d19b208a428b86a1023a31b404182e087db026c210841101fa088c591811b02f20fb428b8cd888430874608821f07f60fcc07b870d1939104610f809b179a087460884270cd60f2c1e98c8f0ef2310a1f6c22116e2087c5e682231646087460886710426105c8f59261247e0fa465d887503ea332c30185c1027221a40f3817e87d3498408a85c50a2907d636a86e7188618243b040fd84462c8c1898317188e05e466c409b8236088c10e8213043e11841f68195078a2c2c04d864b0caa193c2e085bb0b8a171c6138c29183630b407e818301ee07d41f487a906260c5c5ff872718550fa6338821d07260e3c5ff8c090dd621d20fac671085a08744a289390efa1be439e86d50dce1d6a0c1c663083e1c2c3c340fd843a087c1f483ef181a1c3407b409b843a0fb40ca822316160f14230842d0426087c213841117fe00d41898393084203dc2b58c2b0f2a145c07e83e9181a1c34616867f030649dc08e81370fbe30248f2883b0e56026c36a8b6c83070e4c1898035043a087c21384310106022c0e181f503060b844008229107a026a07ec393062600d420b80fd022a1c42210c4610726088c10e819516160c4c01a83c5042619d4218878f07de03f420b81c3022a047428b8420882308741f6819504462c2c230811b0426087c213866b0c021ca42088389072e0e3c6068c2d181205e461585170e1a03dc2d986f90e1e30a4315877d1286231c32887798dd21daa2d9c21d043e065438680f704462c2c28b83c50ce210b4109827b0e7e335c3288c2f0cf61b547818761126a24dc92188c70ef216ca386c663083e1c343c34729843a087c39483ef118303dc3bfc663083e1e223bdc4270cd61db2394c3ed032a088c10e8b0b0cea10c4394831708411d6e3b08c2e8e530fb40ca82130c020f143dc91c107da0f1408d83b08e4f19d4218869123e1145601b851503061c460e1811c8c0308743ca8793185605e461644218da230aa07ec035062603f40c143ed8cd6109c10f83ed0eda2faa1f6c21d043e2e8c1f68461078e18045f483970b8e1e4410f822315ee08745d1811b0cc6084c33a8431083e3be4210878701ee18cc388867b23e22f9c18b86c10efd1c4610e821f174618cc3c8822315ee084c2b58be7062e145c3d4886912461d6c395456b8cea10c436844218f22087c1118af7042619d437c84210cf61ca449187a9061e0c5c5da8d1d17cd108637c811b1df21e4410f822315ee19c410e82130cea19ac21891f11de62f9c36083170cfa1a7c3d48bdb08422514491877b0e4e2eac07b86d517c6) (q (ReplayFast.packedGroup 6 0x1b428b9c57f0a613fd60e18ff4a2df0ce40a14d5d887235728b6c72d0ddd45ae14789b4a2d3178c87d515f8b06245a8adc7710e95456611382252111416e113822520b532c68b08cb0a2a30c9c099514b8c7e1e0a8a1d1870a61450629484c49adb09846b6513f8aa62d4a6a5c4391a951aee35f86baa27b21e48979170a27744f48b8513982ea054a89ac285048144c61308cc0a25b01d47e74ce98a8a33a2894c2610a25449e2a2881297532ea411751258c7e1e22717ce2f057d15b63968f010de218542b6507180ea078c7d487aa8def139437b4735894e1cd434a500d86723c02405c07503c6202c3d54fff9fd21cb42348de79bce1c4a7f4c72d03061a6c1948c9a90c731742c1886292571c744954fa98fee0552781d16311ae068a4e8c43913a249626f1c97f1bc53c0639686f29dff05d419c814099c7124413785b319c63302476c58311d93bf616c82449df71cb43894ef98e5a091477bc6f308c21bc277ac4a30da13bce21b8b29077b0ef415f4ef1876e0b6c15f4eef83c63bb63b889e89bc734046f18283035a09741218319080a258421b4eeb92c20112772cd09050a0abc1204ec58dea1bbc75fc3a5170d33461138cd09d7b1d4c07e4729835a378c18c87289c5308941348e289d53070c04c4e9d8c8a13f241bc43909960b1c41b4d7b887235ea74ac4770c121c622adc47b0ab52b860ba8ae094c3154c19f822508722982741c175028139ce2488cc09ccf2d6c6494e378b3a11e2714d13d1c55389e27a84f30ced37e62d184f508f1152e1128df8891b12342a584469c4708942ff4b4f85ea2d3a710c0731e95311e0ba8c46969f0bec5a74e1d906a093270dc439099601c48c14e1985d63a82405c80b034d314662888e89c2f22bc48944a98b2612a423b4e09a46a22bc674cce9088d37ee2c1875a9bf310e46684de78e32373e2048cea9b93129c6e3c59308ed2476163891c9b7b12240ba826f008536de1cf87409b5710041064ce584d233926d4c8931139367e2a2875a9b3b10ec6e44d979116302260dcc1b02093656322820c8133132c16380989b23151473641e980e6089419f81e89af7132c8c24d5d80e600126a9c2c711d5353e2a48e6c99ab132c66a4d4b80e61eb23eac7d501b9077e21d81de9a8b20d48954cdd8d8209bc74186889997089421d8cca8f37154c19f879a99b7099c66ccdfb0461334603a914e999f10ec7144ccb99761d8a663c269046132ce659825e997710ec5b94cb1867208c2653c35702a932863f78c9d82e60502648c25b04be0e6c15448378cf2234492c923511aa458441b844497532ea43554c8f86fe0972353c8d50d4d24d63888934990f05d419f854904e22b860a08ae11d1d30364938c0d088931fe24189a698e320ac7474c6f890615146094c6d8906151c6094c4f8b9e0622625c48308c5312632d866709ed311e19f85530282399c2244bc597e2018a43dcbc51d1d201e403887a91f7120c47d4c45863a10da621c3770fc130fe2a38c3d84e205d424885b319c6010a41bc8370d5530be1bb8718985b12241388cc0985716042334c278a8a151c80647bd8b021ef47364c1b8206102c1064c158a8e1204609c44724ae3022608c48122c2454c461822f19aa30363518688981316042324bff877210da5f8c187031617640334bef8b9215b205ec0b9017a186c8fe4beb8c6e36ba5f4c57714fd2f9e2728d1897c7167c23b4bdb84d2099c7884b1f81722c7c0604bd1874a1d025e7c3a30b9e4722329c49104e2194a5e6c21f044602e2578c48115e12f261ea833697370f7c1ee8b9b17912f2e46c86e4979310941ef83dd026602e25e3c5c90ae92f163e4882894c3298492c4bbf8fce05025dac37704b12ece73684831d3910ce10a84329763149426c4bad8eaa1d3a5d5c2330d5a2ea646a8824974f10dc5d2c405066d2e8e24084391c352e864468464973f103438a4b9b8182149405c4b9987fa10da5cbc4a500c92e561fe83ff1b252e4e1ed8e5097230f6c3b54b7b8b0e3eba5bcc90716a50dae015836b19a209725a7c43706da2d3a5b8c65b0cba15d25b6c6670cda15d25abc02104b92d3e145825c969b00842694b499f961c7c7e34b43873a062a597c53d165e150259dc40b04212cbe305857496471634253852e963710343c44b0b8c1e1d9a578c4831e2129868b09153118a08c422386830dc527468a985b2928f0ddc199494587521d024a1c375066524fe1d683349277120c22349398afe1d6a49bc02d094e165423b4935905208c2491c26704992486134891786be093468d88e892071f2c47048fd82e6010a178c81b05e123ee6e78446918f0b8c12548c1888e226e92b8464912f003c8bc487589ca3b62438c4810b8d218e8e28530902f008c255847690030efc19a47fd8b4e15ce01684768ae315cc33285708fbf210422347af876610da3cdc2250872458c3b1815d11b220ac37286a504651dfe38587628efb09a424086528ef71c7438c47798906099c32947618bde026a330c6610dc51d76501887088671e3c219475b887a2d32210c02b08411d261fe8ee48e57086c65840a5800e0292394c0210f3507463c981d0835f0a0c0d7472787fe36a2388c2250f591c3621c889688231464208470b88762dba37dc00f17dd02fe03c80be8dcf0bec12d42a58876245a151c2a50856) (ReplayFast.packedGroup 6 0x14ac53e8ab70d661b1435181191429000651780b9000207e60fc8ab702af14ac3684001903623c442791e10172000408c81330262003c05780ab05b645e453e89b919562adc0ab83bf0379055e40d88f1109e21943a387950a1e1b1434f8abb0ed21db432d820b13ba055c5ff8a5f034b06541e283ae82af085c1c1834b0f720f2c52141198cce140c292852b14fa2adc362869f11ea2aea000c0b90e8e089450a9215057e0eb41d983b9086e0004098812d0cce14942958d350eda285c8564001844a00040418d270596418c85983d1079e24b40d240b9844e10741818425017204644b6832b06460c9c90a89fb03fa055c4ee82090ffe432a0abd215142a28bc1128227042a0fdc177884f02ae478404182cb07a20f3c55d823d89c626e20fec11912da0cac55b80b9145e07e635886b3157e2a4428f864309f9055e55b8795142a0894427881b23c204744dc83cf0f720b2c166838d072a02443508a43157229f455d86e90edd047650a822503ba186c30e8abb142e0f441664119817228bc2128303044e04744fd83210652285490a8ab70232277406683f705da215408a815f0106022c04789b914fa186c0ee411d8172107408e8157041208443278081242a2afc16a850a82af10ac08e81f904c202e45178225044e277406681571f42375c78441f9806a210c4cc4157817228bc113830313ba03341fb82ed10361a14130821b084a0b4c50a81631ba6055c52883870f021ee20b1c2d3234d055e50a80b9145e089c18189dd019a0fdc176881b023a098410d810d1ba6055c1968a4307920e343dc4157942a02e451789dd07ee297c15f83c30012002c189411d84c202e451784250606089411387ff02ae058c7d082d3142a485408c89dd1ba604720b1c0b9145e03440668a9113ba19140b2816309fa2dac0744157828a02e4517842b060608941138a5107e20e1c1b08861107a214c13b82ed006600d401c80cd133229ac4ee8157110e063a08ec7810239046605c8a2f083a3aec537820f157e187c322864110ce2a445548119137104760a2821b044e03341fb82ed0726215440d8999103a1ee40fe83870c5a29440b08aa88173107405c811d0f122afa08ec41d01720c6418e896d063627ec18f8ab70f2a047410789dd142a0bd4112822707f617d4004800b00f60adc52f83c3062605140fc8317047a20e684790910ee2422a0fcc425060607e43d8c1d713710c4e4b689fb062626642158bf08beb107405c8319063a25b418d89fb063e2adc3ca811d041e27741fd8a150f6205142fa8999028e0c4c52883c9078620e452145f58632107418e896d063627ec18f8ab70f2a02e408e821b142a10ac21283030f02210c42483950bea2ae2424c225044e21aa421c0330072472c53547b18c660fec4b6821b142a10941818225044e1e044218a43071a1ee43d89241107a211c0fe8277021e0b2a421c425142a0c0c4b683fb072626643c0842b03f226e48fe81d70cca02f4007818e83f318cc1fd821b044a022c165884323c249048f581f9070e06545288839865a297a3c0c3d1079e2aec72889b887270894113803507260c4c13b83c9078620e45218a5f24d60cb428bc36114a1047650a83bf0d0a297c108878907862afc19b83ef02b20c4c4cc40b98cb61e0432e865b063a25b418f8ab70a2e0c6c4fd831905ea10ac212811d23fa01ec4b68225044e21b405c800f12823c8a08ec65d0cb628544fd842b084a0c0c11281dd1372022c1e782cb1092045408e8033128300d40c7899889e325b4113886d09e226e2433c65b084a47f23c0d2170636020428992188a171094113865b0c3e19143208a910a822aa490c81dd1372046451782f5063e0c6455b8a150d5e13c60458f6a8233142c1818225044e03441fc86b505de2154429811510ce250408c84f10f02022c2bf8a1505a63e9a90cc425077e07dc0de5217844a089c17a9084a42b0efc04082bea4230cac098520b87721e1a903c00706a20ccc590cb21066930ee3e082671876010a902c53d000e47b2901c405063e10da35cc285048608fc00386b91a1147fe2eb8738a3f700b42ca818f02d12e8e1128ba297df182c29b8beea3ef182c2e486350ced47b68f68458a3eb0e641cf86f0a3db116c209853ea3d318f427e4d0388b2115c2e48d029a17128c6858694a3cf178c40551e5858e08ca89dc22700e244ea8f1c9fd0de902ce0598d74a3bb120c13381da9de701f4779491d844a2472373c0210dcd077e11381dea3b310ec3d64bdd88762f72395c5271b310c4e189872a9bc700846f14b9780462e5a0d7c42b035d2cb659688fe91f3089c47c4ef180f23bc26fcc0291bf1232600988c8971300ac5c451d7801e047c00e8066a3ab0e8414f51d18aee11ec23851c58bba06fa8e0c027022546fe1948e8ca37b014464851bb998a21042d951b984d237fa8dbc299236312ac34d51ad8a4e34728d3c23f139209028d2c5471ff1468676c881709560a3c31e869b0b9a16b25abc28f16ad467e14c80110485466e76c84ab1fd1465e23d8ea2a31f151c2a290169a031aec6804d6da13e3e948b58f249a0344dc89784631ada092a4bfc54516791b9e680897f050606b416986e6a31b120413481daa3131c1c8c2c47b23071c7434d5181842e086409f517f8a4645da373c6e7086d45f634d91778652)))) (q (q (ReplayFast.packedGroup 6 0x2e408ac225044e421205cc05b000201fc3a3822518860dbc1b282fd0f0a2afc05c8a5f057e26d43b28321086e07f41f282db13722a4c7b282251002086a05cc00105fa009c02d837506ca0dbc621807f0e8e08941df83b3086e02e481790b1022a1954080811d864e26d208ac2250a822aa42c190aa8173016c1b783650e8e0ecc21b83bf0002310c17e8785157e28bc1ba86b50d622a4455b832b1b2a1a3202dc0010fc207ac02d83310772045437c8227044a42448458785017104565288115145e0fc402d8a43070a0004062822706c6218442982ed060a0acc50a411580b60ae419840b98ee22afa02dc1eb14a200041128227022a0bf472e8e61066e00043a383b301720fb4155838307460d2c1d08a15133227ec02d830d24d61ee41e883cf157605644dc411580021f8400081eb030e0e84517811506060c14184829f142a25b41ee811f05c104560f582270002061c1d08a51145e0fc406282ed10aa213c08a91e102be04741dc8336823b0e84000807f0e8e08943b28a15242a0afc16583b3010610dc1948327023a25b404589b882bf07ac00080c50e8e089411383c1066e0ee462a8437142a0ca41939089156e25b4164815e830f294451783f1018a089411389fb060e0e1c17688511076217c13b836103f2061c1d18214830f05140198225044e061c10acfed02ea26620fcc02704ad07ae5288001018a1d1c112822703d60d341a48351165228bc1f881f905da2144427883b10be478410a89fb070e09dc13c836106c600cc33d81450df2061c39d89991572051c14a423d84f6277210ac0010e8e0d341a48b29145e07e403f8351044a08d450a82bf077210dc3b4832915762adc1e886a1059907e6183830513f608d450a41eb94a2000406287470aa20cc41dc80b9042a26640fc885103d628bc59482ab074e08fa0f5c747044e0bb40f58303086d07e610a899914a20cc405c8a43070a089c42f83630df208f41d581f915720a564ee86fd04f7103c55f423d94a20cc405c822714860e1442f8361028a08544cc83b90aa21d1c21b82d3047e0a440c3421594a20cc405c83b914860e142a88001018a1d1c1138219042a2ca421b8a2f06060b4c1768a15047e206c1e483290f721e5455b421594a20cc405c83bf14860e1400080c5044a016c430885d10a6476c0f58a2f0556285411f83c907520d041a18ab9026e1b644dc8b93157507ae215822705da0c1c185830913f62adc4b682970a5647c205cc3b907ea0fcc55f89dd0c8e1e2202dc3b9077e089c0fc836113ba05140a5820d0c822aa2000c05b03d615440f5833700b6000405c874707720aac21b8349047e0a041d3899901721d1c1dc843700b600041558349047e0a545218a15077e089c393812d12da075c4dc808b026e3d420f5c0b9000210143a3805b034a10dc0eec3490736387a0d2c405069a07ac70f4157844a0f3436c8c5723d5016e0ab80b90e8e08940d2805b06ca0ddc21b83b314be07741f08785157e2a4c85441dd8172055c3a381a500b60d9421b83b30669016e0d2815700b6000405c8747044a29440ee868513ba08541f9833707660aac21b8a15070607e4430885d24d620f442391db047a290c1e487b905960d0471d808303861ec211ec38307e6089411383a3074a0e844cc8ab913f6051c3c9827704f20e4c019867f12da130455b41dd83ba0cda10dcff520d107760ab8a51000202e43a38225077e0ecc8e38ddf1b1e29bc21b802b0be62aa432f8645157e05bc8f88a910e020eac55b87170d5e42c20d2c157000202e418041598c3a1daa0abc001044a089c1dc840b05f6103452f868513ba416c55f81951372138c54990908233185c8fe405b80b625b41878a15055e000202dc00101721d1c1138157156e0c4418a8a1513f60ab408c82d7046a08dc16c8a43026204b4333865f008e016c8bc82950506486c4cc820b086e07744ee84051372294409b81471fc9046600082ab0e8e046412882fb0eca0cc208cc001055a02e41128227023204b414f887301560e9c52189b9133204dc7f64119844a089c7d08001008e01448bc921b2052416c0f189dd08160822000ca2f00020c2c1848ab702ae25b2000ca2f023202e43a38225044e00044b6815913ba033417688511076217c0d283b3077210dc1c181f914a20e6c1ce89fb133200d413b41f98706089c1b08363029a051c37c8aa913320eac55c86fd157e18fc90541a5945e089c08c800112da05644ee80cd05da213c432881b043602e43a38a5f034a26e40fe84e315761e441e387b9070607e421b41fd87be0cd20fcc33714be28bc08c800112da05644ee80cd0d0a089c204836f157e3e747dc8195047a2a4a0acca2f023200044b6821b01721d1c0fc8159010206f490a83e3066e2c9c5144159844e29bc55f815905de1ac435a8ab71522147474e415994de2afc3c78a5f0e8e2144427881b10be21940fe8337080e0824107843702b20de432e83c113321ee41d88397071e2a4c55c827b148507f6113841b070608240a283670a2d07e608c80b90e8e089c1df83b30772471c21b820f028a0e0c1b3864514a22a441b080d110c2214c176411987f20fac1fb8abf14be27741df8a6e80030464517822700020bba0abc0b902ad046605c81f9145d000651780b9103623c4000807b0a2a04c454885030a4a) (q (ReplayFast.packedGroup 6 0x6ae81790b10b0e426207fc05b000218dc31c863b0c6a0aec164865d0cbe0ee41df83ad0e8e416c16680ff07da06aa07fc05b000218dc31c863b0c6a0aec164823d06660894113836706d20e7481480ff04f10b361128227059a0b6c7d08c9f129d0b6e64f8106847b0aec00086350a7a016c179832d0c6e18e431d82c9044a089c11e83a506960e8438b82db04b24244846908f14aa295c3aa908885b70ae402d423d80b6000431b86390c7618d415d82c90cba0ee41d983bf075a1d1c21b823d05b60fb417a81ab20b50b6e112822704b20b341958107129e3e82166c225044e28c4845423d8c7618dc18d83270652041c11e42c98cba0ee41d98747044e0b241a48351086e2cbc1698163042b0064120831b064e0ca4083821485930ee41d98747044e0ccc159823f073610dc18d83270652041c4a78a3104fe3ed215dc00100b60efc1f4416385ea058a10dc3770e3507c611289db151e2ad451686b501b23eaa0d5c225044e3e84845874705c60c0418f831d043640a40d582bb153a03fc18b837903e10aee1128227211613b4067908312f6204407f41ab93d206ac4eb421b83c61d5c4f481ab8d5e277a0d2cab1156a1d1452e40bf866e30dc19a405b8002016c0d581a5044a089c842805b05f60bd43a380bf086e0d9419b40bf866e016c17d8001017e06ac0d2822506ea0ddc275833507be0d3c1f082bb036e0bb417782c9059a0b6c10d42cd9f56078c81742c9844a0b341648ad485df325c4e742ed844a42a216dc225059a0b6c3aa8fad20623bbc85a42db844a40b48578bd71dd90b36830875520c90b26833877120c506963a382c905f60bd41668437034a1542166c34906ca0cc2164c335069a0d4413e82c9066d0b2e16590b9217a15247fb42cb8596348c7fd42cb8aa6151c86942c986920d343a38405240610dc022831b0a26090400c84dd142e056213cc9e91346052455a41ab80b602fc17e807f0e8e089411383350356424419b839916520f7c1a783e1211206dc846875520b6279410dca65032a26fa0d5c74716ca0d24594415f86ce0e8c0b440ff844a089c41c40bf80b600043a3815f017e2d9407f40bf8e8e02fc07fcb27165103be2d785ad0b9611d205fc3370846089411382fd211603bc07f807f081618ec3a3821b041a06ac19a9159008a0d3c1f0908d0f1242443aa897715aa2a647b086af017e12ec2918a62843718ec0ff81650435057e02d840b000218ec1088d8f015606ac1138301022a1094169831f063a0c6c436824113fa006426e8a17219102ae1ba833680b70004112822700b6057c19b80ab0c76101c13c821106ea421213cc15f242a000419a8747066e02ac203876500b6089411389b5210902ae90a833507ba2c9c19b808100b6089411381b7015609e43468101020e4224845801d005218dc27b88731e46147428d89550d321b0484340ab864602ac170427984f20894113840906de0dcc848908b1f42423c13dc771147233844f4427987ba1d1c21b82d51db5057e0af800084ef0894113894f1f563e8451883770f0d08f611282c882bf057c13b805b066a09e403f807b00160fa41128227056a08f42f887890cce183c30682df04f60b2c4a783272422096c50b908884f717c433381310da20a5211ec2250cbe18dc31c86350a7a0bcc11e81310da209ea11ec6390c6e197c165894f064e484412d823c859708941138fab1f4228c4194825a84f30cdc19a839902be09dc02d8747044a0afc1ee843706460c9413c8295059318dc31c827a852b08942f8878905be09ee4a78a311f5509e60808107005218dc62485f084ef0cdc31d865504370fa46d7853c82bf0cdc203841900b60894113833708120dbc1b9905b2122422c847877113d2299c0ca8bd91385016e10d805b01020cd41a4834d00f600240af8747044e10dc169824113fa0ca413f823d0f1217c430682df043108f611380ed0c6e18e410c421b883a106402d807b0102057c11382b5066e27f4204836f047a17c4333860d05be086a11ec2270cbe03b431b821b8da2086650b8a3121ad016e0af8747044e0afc5b282d305b2016c21b8edb04060fa475d833708120dbc10d85f10cbe18dc10c421b844e199c16f82198262347410ac94f14623ed2101c1b703bb101c19b415f8e8e01fc15f8b6505a60b6402d843702be080c76e415f80fe0afc11d82d907d20cdc203837306e230d4006802902be36bc2f8853d0cca16c20afc65f0c6e2ddc0834159844e432205cd0c10eaa42ea02dc34906690006000807f00b602e40ac81dd057e057c1a4839b0476090a0eec001017205645b2805b0e8e0774594415f82b2297c00080b900b601fc0628747145e0afc16982d7047610dc2048abf02be07ae11a833482bf0fac11389fb0c9a0c1c3b482ed15762a4c42783c710ca0ec20acc0b900b600043a383b3077207ac0ac815f165210dc0b1c27f02c507ae19683b907660efc03f874706f20da4594843705a608fc1228327000e061e0808d950209057e02d832d07720ecc1df80b9000201fc3a38159165210dc1c08a2f05a6009450a800d002a08fc3c281d706520c9c55f8ab70d6213c20acc2b9145e05641fc83f70479056602d839b13f60ae45178307073a266410c839f15721e4c1c1832d14860004062822705da055c40d8abb0f72138c1e589b88173) (ReplayFast.packedGroup 6 0x3fc08a82090a820144199833707660ee40d582271b2609641d084370652428c89280e91461089e028821585720cda0d5c0510fc20452028c2250002016c07f82090bba150429f85c9035604543a3822700fe0bf401389310d1a003431e82150a3e13dc33b89b508d2158c19380510c021a546484227844a03fc02d905f044a000402d80ff041217742a08ac1022a0ddc1ba81ab056a40ac7d281e313d2089c85142b5844a016c85442278ee2429a104d05f2152178c84e41ab822a03fc0d5822706de0dd4104422781fe04540d582b50c82089c17d82f5041200ac0b7874712860cdc1d187ae844f03fc08a81ab056a197c113822500b6428c5378a310596316410442cb883a1b4215ac20f1b1e0dec105422781d231cc3228d8f1b2506ae08a80ff00b60894621840f214606ac32287e104330dbc1ba820c842b14744da86d105121b320d5c02705fa01fc51881a5995604120acc02b02d1045602d811481ff089c112805b210a0efc00085dd010206f440083df02b21d1c3429223080e10dc02d822505ea0dd41bb9215081e0c8419289b509c6096c6398c79005e28c485981ab0349016e07f805b02b30efc593405b81fe0d240ac805b0de207ae1cf833280b703fc1a4805b02ae0e6c199405b81fe09f402d80010bba089c05c8541178e14fa0abc0190485016e0ac80ff06920e0c21180010bba089c02d81eb05b208542a0853f066a0ccc3db86011582075c2b082ab073619540ab8217a19242dc2658f66842b000411380b883d7085c0acc0ff0692108c3b68159043103fe3a380ff03d608541d983b9086e058c3b682198002177411386150431085607f82b50429086629f80b8842b2d943b441eb800217741df808109c606f207fc0010bba1d1c11380ff077e1a1404081bd16ca08549118407086e0b4c90a81eb1652480c18e831b18f2144c120854103ee35d400c8617142e0b2c7b4896514f508561df8b650e8e058c21b836f066d03fe17680ff042a08640b1833706de2d948f942198002089c05c821505da03fc32f80010bba150419b863d0c7e0bbc20e8405043234741138a312195086632f82bf00f61b440768218842b0bb407f80010e8e089c1d983b9086e058c05c80010bba14fc1dc8747076610dc0b182d30cba196c11385410c7a18fc32082150ae90bbe2a0859b0b320e02176c0010bba1d1c1138b2b06a21bc42e982b507660ee421b82d302c60aec14980b90e7e0ccc3878540856b0d4419a41eb86a20cd40f5874707660aac21b831b057507ae1dc840517a503fe3a380ff05a60b5c21b82af07720b4c00082b5047607ac176836f04b10bb62ee82270172432c2a0853f066e00342e483710c022b041b985b108de11b4518869b0d9d03fe07f82db87662d9207fc0ff0e8e058c21b83b905f60dbc15f800b0ad503fe00085dd0e8e089c02d80b90a8214fc10b85c90cee03fc28c85250a4647f443684dd00320904176807f1d760b6c4a782b705dd0bb612082270e8e432c17682b905df0c6c5d342ed857e28c408ec3b90f1103fe10b91fd044e03fc08e90d0842f00042ee8227017214fc3db86170ac203fc08e8f6f21b641b480190c10996070c4d8411d844e43247b38755061503fe03d86688173431486885e320d5016e11390cc80031d1c113800100b60efc1d983b901fe0474164830316fa0c2405c821705da10dc1698313062a3db486c90bd0996285c19582ee862b0c4c08e805b01fe0efc0008daf16550c4e02d80ff077e0004187c60f0be10bb6176805a842f0b246d788fe82af2a1c4d88a3d144a2a2c4f98a8313aa1e4410b83fb060e055a184c11d00b60ee41d9874702c610dc13ec34902b30d9419940b980b60ecc00086d504fa0efc1818b7d01fe0b24184815901720c2c3aa822721a10c2e4df8a870122286a05cc30902b20474000805b077e03fc16483b30daa09f41818b7d07721d1c1698437069236bc47f833301720e7c5238aa30db62b3205cc2270eaa02e426589b120da070c80143098606089c7b343058a3a3662181c00100b60efc07f82c9023a0ecc03d82d9002a2f6406042ef941e257c4d842ed823a0d24199839b056608fa16dc2271f723edc7d98d071e9108661138218859b0d241b48332859318342f842bb86a208fa14ac3790e3509ee5a385a106f20c5c13ccec304ef2ebc0b6411d844e089484280ff00b60ee41df8001023a2f7c10781f186ea1f8208ec27700b60ee41d9874703e21a3413c8365023a10da13cc2770fc207c213bc05b0cae00020f8c05b057203fc02d83b907660efc000874704f207c46c9802f06ca17c412d843705be0ca4193827684f303fc02d83b907660efc000874706ea00ac0b487ff074e09ea0f8c27903e203fc02d83b907660efc00087470b620ddc4a3871504b20e9413dc43706520c9c14a427981fe016c1df8001047b19942f841f181fe016c1df83ad044a1eec10d81f109ca13f428e851f0a3614bc13c81ab047a3ebc81990670eae078c4f486b113bd09e611289db156a28b455589690d6203347d5423d844a06ac11e8f8f04f640d211ec2250b0e417484d8eef1f4507c610d87bb044a29fc0f840ff80b60ee41d983bf00021d1c112865b0c6e18e431d863505760b2411e833301fe201475387bb04360d9421b82f503e307c40d58a311956253c7d18b7b1f1d))) (q (ReplayFast.packedGroup 6 0x21a251cc0750e15266603a8b6e90b303840ed826708ca223442c843b0c4a088c10f8a391b9a21b43768b6e81c3233c4b4845d12f603845c4821d044226646aa8d630a2300942888858933311745c4821d0442007c0b585771332003c51e8a251ba128f631288590dda25da4ccc221043a007c0b58577171220bc4cc8dd092f719c4331821d044216a44bd8d7681c308741108a390aee07942a0816b0a7a002c00f8d591712358c518807508ba10ec0708d510eae070c41a8bdd22560344171896c81c32e240628223043e10c420f80bb08d6228418080e09473119444688471461216610e8221004a01fc42c835702d128c63128e44919f25a422e8b890c4a19c43318223043a087c110852d0b5210540b58357004a007c5188e3d1abe372c72c857f1a22076c44682670f6638e4895886d119e1bb45ee4a3192d228c42bf8ede9463088410e867108ba198c4b4852d0b5205ac0128465111222344568a3c92d3189410e82210df20de40b683950aee28c444488ad1472357c4b48ee71b0d28e610e827b1462223447a80250c4a10b42138431083e28e469788471bc1290e13382309473087413d822106f205b42bb8a31111222b451c888322c244dc44688f5004a001c0058317067210ec3128a3d14861bb43d14a438c4a088c10f886d179a38e4116c2c1045928f677388471bd528e65c486251c7a3a047738e90946308741bc822119a605b2517c43b13f6092a516c223043e003c05d4a298446087410f8af5160e065c59a4a258cc619d403f84f706b5286e13389be942b37f40e18da08f0328543c08e84942f222446b88e8942b099c1378e6a93f71d5c41a422d84ce08b22dcc43d13f50246111821d043e02442dc8a1518d2022c5dc4a15819a034460e4a0f8eae351242cc0250446087405088590205280689b87ae93f726c429a49f3a2f6202440249e98aee11ec4bb49e58446087458780cf17f5277e1118221164a2dd401a8c4c8ec3088c110876093bb1e2438949db8cc619ac04085f093af06dc2f84977887625da4eac6630cd617c24e8c4510a7d273e1d68bac93870acc12249bf9bee1e8a27fcd5509da35fa0f6ce771d82198c111821f0cea10c420f8dd909fe0c0417581ed15da033c5dd49b9893e11624d8c0051161268e111821f021e070c577499984460884031806504c211ec0ed497b803e05aa4bbc005174125a66c285a11aed25060048663043a087c335809b036e17b247ac21d04422502048c223043a23d44b4896d01222bfc06c8b1292db088c10e821f15da03645744969843a087c04780cf011a2e3a47ac969011a23d24b4c223043e2c540488af492cb16042c38ee892bf35c40ba8e0092ab161c3d6494f850a09624a0c37902d1225638f8894927323a4496c8d70fb92166171885891eb087410f8bbb019a2e72478c463000a22323b0c01f00c90d8e21e8ece856310ec75840b58cc619ac15880810ec1028e05a80a2800300041b14673800219ca184c001061123460008938914700046cf488780023572439c0011e0521ae0008d4a8eff00043bf45ff800217fa433c00113a121960008dfa90c30004893478b80021e2a42fc00120e121760008d7a90ab000470d48538002339241bc001106d21460008b72909f00046ce484b80024522424c001199d211e0008cba908700048ec483d80022eda1e9c00107a5072e00081ca9077000465a48398002453a409c001102520560008814885f0004217475b80021d6a0adc00102b520760008a00903700046c0424f8002093a405c00116651e8e00087a28f3f00043cf4805800245523d5c0010f551d8e00087628fbb00048b147b9800249623d8c00111a119e600086788f5f00048d5400580020012036c00100d91eb600087dc86b7088c10e835a8f2b00044054791887e19d433584d88f0309c41378e5e8edf00048f340e184460874070475780021eb2070cc0501c22c5c06c8b0281c3088c10e80e08e8f13dc081473f8202041c01484f68e7700b467f466f8b6619bc5a9472786420a9a380c7710d6d1bf6250849f054d015e1d380568dd317540c446db8c2615ba36cc66709851b162a48c508cd318f42d6464f9c1e1cfa323c4890d163084232462d86a21bca191c01905220c8c035461f890223020eec40103b917d63f38e828ae30fa40c5456b958a01aa2a8c3771792251a28bc6390a81142e1bb83f289e31ffc12c825b06ee00bc2d844eb89a2251c328835119da14f2268c73f170e0fd62e9853c87e7097418d825e87e31da44fe83150ed90fb61d1833287d3173c2ea853c87c71c5410d83cd8b9a2f421e2c32702690f0e2e486150ced0ec620283ff066d082e203816f04150ebe1aa8dad0ae10e5e012816e872b007c0b44393a0e645a4877438d880a31121c3c3fd070102b629280ad0c36137a1c2c52b24210e0e03d82d9057d0dee169829104810d8e3398e1c86c30d445904323864609021a1c3df03ed0d061ef8d46862b158c29f4313873a328a167c4d11146212c167430b87322e62184c43d0f590c0e17c8b1885df0dfc015825c85db331413791991ce50b2e1bb8eb4856b154c671422786660cd4121824506ce0dc462a4225895a1a620d5c60b0c7219da08ac2671d0e08c207fc28904b1016e095829b096e01aa028d06f21c2178c8764001800217743a3822500b6) (q (ReplayFast.packedGroup 6 0x3840ca819d02ce00dc5a58987032626fa0cec223043e088457580371681065610e8221005a05a40f9800108f62e243128663085a088c33a866b08620a7c23a85ef01360cb48b38009057238120b3c09303e6038410e8221005a05a41ab86250cc6088c3358167032a17bc04d832d160204dc70041958c4a198c111866b0326065c12688350eae17bc4b74167844608741108949007a2b6c3e181930f45038600086250cc6088c10e821f0cd6088401c803b15b22b6c0cb85ef15c9024e00086250cc6088c10e821f0cd608840708093007209b401d826b15b22b6c0cb819515ca2b7c2f7827b24162b9c31983fb02ce39944368a1482cf1e3c0008213090e12140b3821d04f6385470587711c21059e0e381c510d1024e019800117121894331842d0446087410f8675086208840b3829f10da067401b81ed142a024c37682e9038628bc6c482e309f222f20f6c001033a00dc2188b89085a00cc0b3829f0446087c436847b0c4a08844c081ed0906024c37682e485d336340878dc285cb088410f821d167e2604517879f019a1f9c6e18dd5027e07ee2a1891083db06742188b89085a00cc0b3829f0446087c436821d1b4201cc08787571bb220d4012807f118e04020cec431171210b40198167053e088c10f886d000211ec0fd894d033a37f46d080730eae1e7c41a87cd0fce0254263824d1b5a0d5c7498333088245ba0cec431171210b40198167053e0a9c31286630cd606740f685ec8543131c6d6419d885a00cc5c4843102ce0a9c0ce829e83f710c45c4842d0066059c14f8223043e21b41538a1502fa06760ce81ed843a09ec111821f10da189404986ed0876000423d8671085a19d42188757106a09341ab833306a21cf40cfc6d10d290676111821f08622e242168033053e21b431280930dda0004331867509f23b3c514845f0e1622c47738ee282fb18944ea416781c218943318223043a087c33581670002088c10e821f044200dc5a08b4b032605f44368a15032628bc04980cd1b12070c6e1417d9cca28bc04982a082f707ec111821f15d6066c58840e18002099c2188b89085a00cc114829f0c4a198c111821d043e19ac070803702cf2bac57e81970be22c42070c6250cc6087410f866b04422d0405acb4b032e17c45b04093843a0884288409190d620d2000cb890c4a0874110809101c207cc016816b0aee000404986ed1bc2372c6e888f911623b9c6f5409381c200b403f80b50019000610e822101c200b40b4835702d615dc47a81f301222e2431280c50dda000471e8e4b1cb237c447c85b9116224542ee85310e0e026c2a185490e3a0cb43798e548003024431280c50dda088410e80e1005a05ac2bb81f30002380c2dc85e31c2900060488625018a1bb40708da500020874110802d02d205ac47a81f30c4a198c111821f0cd6043c0e1894d15d22b64579879f02f605f423487c10f9a2bd40208093012a141418685ed01362bdc905832d0bf62bec4d183c90865038604880e11b4237f407086251c82070c0b38a251bb1059e5c480e1018a07b2048c001006603845c486250446087c436807b0122390473b8e6504ce067c172819d001a00946ec807502ce0ba20cec0830ce219d400b819c82cf088c10f886d1cca01ec0068bcd02ce0b0419983390562212a174c0c50002088c10f886d01c239945c48e7704ce10c42168033053e01ec0f285410a7a02ec23588a113ca277a172cb891cee189472086710cc608741108eb70b5210540b58357004a09346ec8835045b01d4184419f8c4a390410e822106f209ec47a816d1d6e00942bb8dd91d92032603a85ba812301ec016800d002e088410e816b0aee07cc312809110b2392a048c07b04420874016816b01060034064846906b6005c0b483570aee07cc111821f10da00045c4842d084e10c420f80911b86473c701819f05c902460488dd51d3e39d4731819f80ea10f450d4091887202447348dcd0a8e14c403a89b0812310e4048819f0a8e01d47408c3b0f3d024621c8447110221f445685311d0226646f0400181c2000411681e5001e005c2bb8d6b1ab2359c0f982e91aed00060708b890446087411080911b4239dc6b5801f072a0d5c2738013105e018c1588dd904c20002273c0e11b42139c0708221043a0eb474984390ce2198c00f88f502d616a46fe88cf0a7e150c4b4c439088e250691a8678919f189472080730bba27ca273c6630c4a19ac2f8809a81231894111821d044207cc016816b0aee024405a86ed1ae22324767862509ce21666f882e91c7d139e27385bb8bc616e2273ce151d5a0ba62a38ea2816b002410e81f30446028415c89408123088410e802d02d607cc3128663044619d4335800d0bda01fc05a809b056e35c43b088c908d2136c6ee80911b4908b603d800d22f200b46b540e1946208b410e822101c20d5c0b6857708ca211c44642e58446087c6c6886d1be508b610e822101c20d5c0b48025000e0e546aa8b891ba205b42bb84651106458419983390016088c10f8a3d10da2f341168dcc81c32e2473e88cf0c4a198c10e866b044221642bb816b004a03846f085f10a81038642c80e1146225a451c888d08c613b470584e70c52088410e86630446084c20f8849106a44ac12682e305ca0ba406c80d104da25b456d8787038e07142dd8b0d0f1e) (ReplayFast.packedGroup 6 0x5ac0b880938baa024a39fc02503fe05aa13cc32d04f11ca613d85a1033e06d42a046ed805a2f8a33bc02d116644cc2cf89370c6e17bc5b585e7043919d631d86410a8119c6895866ba3520552331c2d505ea0afa07bc6c101ee1eba145c287051607b2319c5190c4b12b422b45ef8a7a2fac2a045bb8aca139a2d4c4570563135415845698956008c03345118b9216a2273c4e70a7913fe125919108cd089e19b8333172a0f540f6410984de0422000c001044d0d86000836089f3000490344e7800247b2243c0011dd50e36000838c890b000468143c380020f0a220c001240510de0009204835700040d54433800247da185c00106150b2e00082ca88630004394442d80023bca214c001169d109e0008e26883f00042b442dd80020b7220ac0010e91104e0008ed287f7000459443c98002104a1cac00116590d8e0008eb4861b00046f742e580022b22022c00100890ac6000879881d70004075426b80021e5a111c001241108860008764843f00043af421d800219da0f6c001086d067e1bc8336833702bc5bb419380fa08146b4414d887204de4a0844881770de4761409b82d6024e1ce818e80ab12845f140018c4a0002018c013105d000602a8eb11c8a198c33585f1006219c400080550b62026c2a0819312ca0eb415881ed026e015415886630cd617c40188671000216c420f809b0a820eb40f6819312ca10b4111821d043e08846ee868d0702024c2148bc28127015415886630cd617c40188671000216c420f809b0a820eb40f68ddd00fe024c00e8223043a1a3473e842d0702064c4b282210336065c05d8c0b16aa2c2401b835f1b0904de20f86630cd617c404d80310ce2000402a85b1032610b4111821d043e08845c28c2917ca051c6548381065a1a3464a81371b8502ee0c9896512ed015602a89d50135015605d80550032088411188c9006219c4216867508620acc472824106a21cf40a686fd033e0a9a0a6c05501760acc472832d0572364a02ac2210176088c4648031000219c4331842d0862107c17285ad061a0e0414f805504d605340c9430d8cc60004338803105ca16b4111821d0cea1a3427e8a7e80ab198c00086710b5a088405d8223119210b4218841f07020a7c02a826b861a127c61c826b0d36001c4dc835b8dd60cca186c7811af235841348d6280ab064c10e822100a90536186814d02964732186c193043a08845af814717f90b9605d82210446232401880010ce2198c21684270cea19ac218841f0da217c404d853f0a820ae42b2873d06aa45d419982a909e20e020f9c2c7124d045e0058064806300c408b83ad05720af41b182e503e50ba65008c2a8063198c20f89d50f12026c05d853f0aca0ba42a0859d0aee064c15982b9057a0ac4172803106ae377442f8e44806302ec000842d084e1c54199865106aa065400c803085d310b42138377128e0d541f182b9129d0b963318223043a19d439f426b800219c4331842d08621cf42d6869b102e14bc14f4213806e03720cac011113d02ee33a866b09b202ea0bec0730b71030e2c087ac8177198c111821d043e19ac0ca8e99042628c40c885f101363694061807b017605f415580070202198c33581910be2064c21c8ddd00ea078c0f687a30a821fcc2bb895f02a1084e312821300e63912109c6251c8a3a6431286630cd617c41098ee304d63b3c29f854310ba3b5a135c193043a08842f185b9183e05245bf421389963b5a0f9ce451bba07b676781930ede3b8a0f2c439000907162c185b8833b0ddc5ab4195875a026c4ed86630cd60eb404d821d043e275a08bc1170135064e0008e248177088c10f80ba82fb1e44516416790561d8a05dc7910175038619a8019138502d623d89108127198c111821d0cea1d1a000c0930c4a0874110800106f209ec47a873b02da0e546bb80251ad615dc6af8d870bc613fc8c54001816a000423d843b087a10e4070876100263a7c0f98e9281c310f421d80931ad607cc6bb40b58126000423d80b503ca1d846c3817d000211ec0f287610126088410e816b004a35540168d6b1b0a18946af82230a8225ec2f191a30afe30a40678b36816b024c3128577016a00b4012801f1ad6357c6aa807509fe1eb205ac577016a024c000847b0c4a088c10e822102d20d5c0b38e591b0a1d84035800f04c203846dd4167843a08840b4835702ce0874110816906ae024c000847b0c4a065441988d70346361c3b0800f032636fa0cac21d044205a41ab80b50126000423d8223049a45c4895826105c601ac6aa807f0201064e41a883311ae068c72d817b80e61d5a0b3c0b50126000423d8625044608847298d7f0ec201ac00782611b660386126807313f502d6049800108f62e2431282230442358c71e876100d6003c008801304c2366c72f8e7500e610e43ab8829045e0b1c744409380022e2431286630446087410f866b0442024c71e80b5007200ec56c8adb032e17c457240b5800210c45c4842d0066038414f819d0c4a024c71e8e5f044637d405a8037026e254c0bd8934816b00040ce8b890c4a38f4331821d0cd6088405a40e1971218940498e3d0066000423d8223043e21b46cd8df5135e01cc0ce81951cee10ec241879f1cea1f343f38dad1222131c2a18095006e04fa049ca310066000410e8221012607cc016816906ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc0098c0596a212845ff8a6b08e92ffe2088c6697fb09c411840a1804a0282478c43b11e109de13b833295d310ec574417f8b8205fa551c39b1545064e32f819287c70ddc1f14bfb88761f725f8c32124612dfe0098b7e8f0b106c3c2475f805e1d7a101c3bb040513ae13e84ea830b007c0c24beb8026378a331c07b0cc5015601180548607009c1814be58c6e0b221bdc01106f52f8e0088de297bf0f6c4fe4a7d8c1a29f247ac5d111e92e463078b908953008c254477f88761dfa5ebc72d0dde0f847804bd38e3218fc38a4bcd835615025e4c52900be45425e3cc3113452f0e0f682dd052621da52ac48904de29545ea4277803e009429e8ebb04ed2eee015837502dd2ee62c0883c936310f44d84bb788ae2bac0c1872d0cbe45f25d8cb2d08652e8689b8ba108c92eb60ba9006974f1cdc0f64ba1a25e1fcc0a9803b04992e761638c629733149426f84d9015211625cac51d09f92e4e2c9821c95c7151c4684add8a861d6a3c8c43d220d1e061ff804483df1e040f7879095b7183431a821c917b22f45718adb01b22b723c5c43d0f1517b630686370bd92e3e2ce8470971332645814b8795f62e162f4821c96ff12cc48885d500c92df61bc819f0b42195c38d4b09928e0ddc584423d8c6a08f42d84a87805a0de4543819e96f700b45b547178ffa169c016837f068e323c0b8869308161c5a1bec37d06da07b25bbc34b069e07b25bac00f22b92dce0148e3696c31b0423d8c1913fe10ba5afd235115e33a25adc7b90d8246ba057c1cd18c212d40ca919f053202bc0358b55874634825a7c5d312f52d2e440882b10f244bc5a3c24d1ce208c25a2c4811925066e0cd83c50a52115a4d1c02f04b51c5e40885a719d61c5a39ac49f0d2a1cd439885d3134521fe43f86bc95cb127c57242a188f60a8259fc43b1071156600485ba81f303e41c7c40b18ed07be13382711ff905fe09d838f0ab207bc0bf41178012045a59bc38911162c0a3c0cf1b0f023c523c7c40703d918ae3c783f90c5621a2059c3df01650ac61e4863505612cd60158b3386ea2c32596c65f0cda16aa595c33f16a609a463889068b53005c2d44b2989e600a424d8472964b12044d34b218652324256cc59f15b12c661348cd8962f001c00486370c76042a58ac72d03061a6c194829e962710f43dc4b1189da1ef2587c8110b4e2a645a391330e922b62174c43d05d12c361998b0995fa0cda583c5650a7d2c0e21d8678960333ec6e2862c95ff1c6438a840322492bf61f9825f12c2231a57dc5410a7e2bde2cb8af58ac20872579ca2516a527ce03989f295df23fc488852109bd2bb600c89b895d711640c18523083d2ba633c84ed19492b9e2408a3917c12b9623b84750c6629aa56fc4770cd211d256cc02d1d5619dc5de4ad58fee1f72566c52309092b262b2845313a211620c2c591030a05ba1ecc8f909f60f640fb48cf8bd2233a37dc3df06861bec8fe4ac5804a467255fc583228631ea55dc613043900fe23d803e9573098466c4ab78f821fc255ac7fb12292ac631a85f08edf12043b74aab86be19c2551c38104fe07b23c2c41d06de0a9a206caa3081a09f43c491250f0a19741bb8c2f19fa33ec3a0487f90fe119a554cc2710c92a8e206827d0556011419883770f092a761a4804481cb0a3c07247d580e2043c3ea87a29533001c549c59d15231504547c53d151711e45b586370c163aac10e4a8788f21c6c321811c8e77169c1bc8719114a1cea541c59d165d17662ec85d50cda199422c84da86170f54185458b90de22dc2c54a7d8c6e146410e4a7b8bae1cf2537c69b1dea1a5a535c63d0909299e009881718c21ed476c85c90c2618f4319821c93ab127c2ce847708e2001c4dc87490a8126c64d8853081cb375c01084b50026073403385250eb2039404e89d494cb15c42ea8b4307d9298e3ee88d3175902d600c88e504820ce41308e831982150c05a48ab80ea078c2c088aa94bf06fc0dc83d91ae9279638f8de90f5d121e4f2824a84ab09542434a5d864e04b2186cd190a5e14641864131864e04c252bcd8f02e1213e265884e94ab379402140a181421e640854a5189960b1c5d54937837224dc0de4a47892209c41188a3d96b61a2a51cc5771a7e111a518c4cb058e38ca516c7b7176128a63718a25918a1ee250dca15208e167c87c4a158b3a168481d49e581a20102394c47916d6088a13dc7291d7609ea4efc3751b25276e19a8b27008901262948049026510a6010842890b3172c234885893af002c00380c093ab0c7409849bf8c6e13f23c3c40d0f0d26be2b0853e934726e48ba880f000e0ea46078c389333151429891d1088d26062e5821c86c30d8467d46d386521b4a4bdc4b108b11b4e34886d292db0f844b2c3db0669257e0c7821d073a18f40b849378802084247ccb4511b523d630985db8a4208720cdc52503350eae2ed83ab0e79233e2cc8540918f0f541ff81ec914300ac1ba8362913f1b0464986ab11aa237244ec019005e096c53481570482121e202848690d7157410e48598a36130a425c43b1402344221bc565086d1e6628f83c48f2f109420c8301057d1d463a887dc8f233fb41378ff08f0309a478b476f9402118a3b2c5230d29082e105820e8ec322d444e475f94fe2dac31b821c8e9318dc305855d084e08741358c5e8e8f) (q (ReplayFast.packedGroup 6 0x10ec877850514ce3cc424f91012212169c81e900f00ae05d42c9802908ea2b947f484f3003244145d4909d0eaa0cfc39989a112da0d544c645938a0a10e46ae843b087a43bc24f85a30b52169c5338f311b2a29746cd4505887610f487790ff0a0a164c2368d77150b10f48839101150a44222c9c43d0a0a441c87f84391aba44048848593220a39fc3aa871f159e1d9c30a87691222108c5b145938a0a10f421c8d5d087643bc2c98da51b6618f42378d9d0b5a367c27986650b920e2a6d9c43d087643bc23a8d19000e0d841514d9d887a3cc421c8d5d087643bc31e846f1b3e36745618d9a9b4b098421e90ff0a0a441c21c8d5d220210ec8779109005a169423a8d9f09ca005c00c8f75213a1c9441187a722061c0636087008b2710e46ae843d087643bc011801318ea17242c985a51b3d2a16881914b0d821dc45654593887a10ec56f90ee8a0b10e46ae843b087a43bc2d385a30b26141454284a10026367a542c43b087a43bc2d385a30b26141481e90ff22023cc480780572206317c0ba8a849b431864377871d0d16237c3e48cc1201d367e5ff84849b3b2974193801717fe04ca6cdc43d207a403c4d5c0571355141621c8d5d087a40f421d90ef000e008c23680290096121422b8f310a4a1354282900e96c718643b48b63084a0aa2561c4391aba005c0098d9494e3199c3368a7094e739e43444a718ade34da4ecc9d9158629cc3408a0293b327644f8867d13fd2766341867f14e11b5e4ec80cf12ea1b5c4bc49d993c61b5c4f3495183c627644a880d1139522f67f58f9f117a3c7a69bc49b08b2114c0038d369acb0e946074d378a32319a627d10b213e0b1c7bb4b938b462e4a5d4c49f15592d0621d82c700f63dca569c45b07921162550c4af043926a621d907320163dcc0ec81c313512a5e24f8ac8826b306c09a8d65083a34da45ec17511792a16360899c947b0b1c1348ba8937b1dc44d243ed96860fb40c549978ee219ec38f873915a5264e21c835706be42dc53483f3184e089a3b0c97d0b831dc487345059b2a26aa266c5f7189e114c21c843d23fe21ec80b901920221c7c54b8a851542267c28285c1099a1d842ab487b88a647fc627845b002e11ec47f808f132621ec138910f207e0cfc0ba8997133e263436b8b411341264e79d8f391e661c7c550899f027226f4308853e811f023c7928f3b1e72264c799408f811e21ee852909f2056429c38f8175133d023e43d808f208a40fc4c9ca3d1d1d023e0ba8cc11326261c3e183c5104625241178e8f011e3df243dc43b1436447c43d8cc0936740440e19076935705d44a4408d9356022c0468a10935726cc04789aa9b2b10f47ba8f31021e3f3a51ec71f147936364d0874313492e460a98ab50e0d2d061f088ff06aa14fc1cc8b91066d014e46d807d05a2040c18e805287cf150c19c813d02761bcc37a88a507ce2d025fbc75b17ee212a0f3c55303ce1ee26c4c351057609141cd80110f0a0e026c3cb0309da38c26c2c1ff00fa13ec0db832f07be3b6a6c0c53d184330842a04d7fa272461c6424d6b96d635ac23b4d7b83761674610853c9af3461c89c4d778d2246fa222c4cb0889201e19b83d5066511164038444898b197431a84c508e1346e1af8d431a361c226b8c55302991a2613786889ad7129c10e4181880a0ff420e8419030109fe13f828103d9339e660817508f6339c0a94d698c020e7c53d84769acf0d443168cfb066a3c0439b83869ac7116436d84569ac30ee40f64d5f98122fdc7364215842a364a6aec43d21c1048e0f683fb024535661348d348247007403f8123030d355617a8d51876607b2487c77101ed19862a28661121d30860178c20942f285c5f04d4b8aee187a53ac00508f6220453a4d458aee15ca69ac4390f721d8c8b08b478f662d1a697c335066e02fc1cc8d2388320d52690cbfd1007200c5ea464784e2191a32bc5370437195c10d4ce1a25613946704d078e660d52681c3a506a933fe19c893499db243c70b88e899cb01bc4214ce185c60b42669c269199f0d7c66c4cbb8812150265ac6391df62dc2654c57f160622bc7734ca5805248321a0c53f066a0d040de4ca38afe15244d84185830a2cba64fc01709aa115263dc4751659231e1d088c68b170e8c0c7445f8c52117c2db858a984f0e6c1d0833298030e6c613412f8a4a04ba507c5f3051a1ccc38c8bd30d3616ae2e585aa8ce3107463d40d988760364338815518021fdc06b87aa81b310ec64f888d08ce036406a8a0e993f1ecc38580d3225524b638f892d0e09327627682a4993312044784c978abe163c29c4c95893a163423b491f84ba097c13082e3123d1c4603a87108c932d442bb8648991f1fb47414c7b864e061a324c549067e321449288a704c21f9c64e8648924b3a3c4928c8498ef12746e3494b874e252a48fc815123e10ba638c27116c131a626b845498bf306472484748cd7078c3354c5980e21eaa62bc5770ef531562a4875a98a31eac3f58e82989b1a6c8bf8694988b09bc7154aada2fa1a52204c72d1df61c642048aac8ba71bc437a85d31b89310601691fb02e130de2e881aa986314646148a6a9857183407685f0985318f462045ed8c6e23d429e85ec984f0c6c128829e9843182c755875e983f0a1453449c393860cd260ec72d02f21a6c29384bc9817) (ReplayFast.packedGroup 6 0x41bc2f38415037d18c621c810f175a25222e0c38f011e10e4282864b0b3a43ac0278f711f7a43b4872914b21ce45dc2e087711596043c3608f2d1db2438a1c7c08f08721414325859d21d6167c81c804f1ee23ef4130838f1e5a297408785c1887243ac876914b0ec10e3e21c90ed21ca192c2bb8023094a02cc28f8993172e439c00881a3212624248b087248167192c21c8d190b81023e28280b30b1a167c0478af700ae0e3c46485250f690e3e05985050b1a023c57b849b0b3e015c2b285610ece0e3c0278a5d0d8e18c44a88991132e22940ba868f1cfe176c4cf871f22461d5488b468f89361a3a4cbc9a1006e29da4c8c49b12b21a3e60b868f0a46342c4c6c00708ad256679e8f350eaa3cec73f898d1e6525464bc8949114a05d479e87551e692296820875520911b1e7eb8f391efa1a4c0878948811f1414363808f10b30f2429f4631a026406c7aa8f191f0e1d54318408f871e02cc363849f0a0a165c2c6849b043a1b5c8ff804f18ea11ec2cf826111fe015c8a5808f2036404480c9017132e405236bcec50c1e2c1a363c0b30a0a116422980070b2e1b1c5688c648d8f02cc2828c7508a624442cb82a315a23462349d0451e7205d480b45dba226442c3aa910e87432684567897914ee2b1c01b867d1e6502ce28286c70bb61b1c21d804f1ee63f0c87990fb071e3cbc52e810f12ce0e844bc875521ee1bd4377900b1d7e2294349894908b2114c09c80b312990e864b3843b09c62534805813d027225644a483a11a991b1e21d804f1ee63f0c87990fb071e14142b2856121ee1d9c3aa846d1e5e2974318c10f12f111b621d90f321f614142b290f70eaa15843b3846d0c1310ec87b90f9096a47fc363446d802610ec87990fb0a0a159487b87552016370c22b8299098e425c163833f17550e3e282843b0b3a16642d0858f142a43ec8798fc308da15942b0821321ee08743b380130eaa12bc22b8c310a4a2a6c4bc80cf01a20e3c4f3446d8a0a11b42edc01309cd133e1ee8a48892b070c4e0446d8876013c282859d1ee63f0c50a85a11e5e297408789ab2015013e28284390876013c2ce85990b42163c50a90fb21be43cc7e1805f21ee1d540bb82131b9a199c3b38aa5193e12b442c8bc90c122a6c4bc86d701a20e3e1c78a36842710ec79790f321f643dc3aa843921be158437487671b66402a0bbc43b0a0a167487990fb0b32163c21c90df00be43dc3aa8a150b42020c01982130a6e158410e87672016015c28184d5095e2af44d08a8914ee05dc2fd84951b52133a109c43b0872437c00b8da51542116202fc0170aca32e46d285db08b1013e282843b042611b4007804f00be164c84b86310b3616442dd866b8cd63732363c98d21e119ae26a84af039a370a318c43b21f243cc87d8505207618c42e584b50b6243c432d8635160e47fc6df46318a0a332421d90f904c2370c87b828f2186402c1af833f19b1164e2c6859f0b2e12844c8821d0252015c464405f842611b4007850504c210e42bb864b21d643947de859f004640e402f90b7169a0a3c1438c0320de438c74681e313c21b04873405f8872017a027c21308da003c2828261087215dc141804f0c9643ac7de90b70b3e008c81c805f8c620d7c6a1866b20dd013e109846d05320a0c0078505087615dc6d285930b961284257805f009e03ac7e190f92186087431886410b3641cc81d81e312a20b8c5554593922236b42e485650a6e135457d8dc288db141421c843b1e5e3cb42c685971ba22644236821d09aa36b2236c5970b262732109c50500661b1c6e5858d0b2e11b41098991043a13546d689cd854600bc3fa4991802e158463447f5802e330a109c46d0a0a1b1c6e5859f006610e42bb90eb2072438c1098007002a0a8c803805702ea264c4c88b91131e19f41288b211339084e363843921da14146e5859f207243ac1308577042600bc2e0d0b70b82346a109c6c70872438c7de85051b96167c81c90eb006611b42c682610aee18c4601906f03c6084c15190b7122e0d84874421393a600cc00185771a32264c27289cd02aa0c4c3fa89852386084a236c5050d8e372c2cf8261087215dc23d846d1ba243ac6ce90389ba3165c2c6849b1b9b369410e4dcb8066141421c843b21f6437c87990f921e2005c6e385cb0986199c26a8cb91cfe36fe87b87671b7d371e21d843921be14142dd8dc3887643c487c90f30872437c87d8e7f21ee1d5438f8acf0ece185430c84529b7f1d544c6c71f159d1b1e28284390876263487d90df21e6005c6d286c70b5211642cd900b00ae159481d81750ece43dc3aa89a08d8f10e421d90df0d8e43cc87d8033095a087431a859b207614fc2b286e91b771d9c87b900b0eaa36ce0ba89a09b4b1584582498d8a0a098421c85770b3e165c2c990eb2072263423d846d1b3b264c6cdd007156f44e455b8cc0931b14142cb859313192d8e48987f92271263621c90ed0a0a167c81c90eb0b2e163401982610aee452c873877114f2346c85b8d19051a13f48e4851f134a25b601b897c8b27127c2d4450584c210e421e843b0aee44248778d5d0a0a299c24f8f312206164c883914b0ee225b44c680170b522b942d2802f207a346c862498d9b2a29744be496d893e29e45338029233a11d43cc84f312fa2ea401b88a51349164e21e84391aba))) (q (ReplayFast.packedGroup 6 0x7421b85c109b7023405088588153149421c843b09b6437c054915c8b93150429e85e910d5170e3db85c28b8b004c3ba45c1814214f22d2c21d0b9a0fd22c4c6b50d662b2a049c53d175e024c1994557930a033c4ca4505804611ca267c43d087618a42c44495988a09bc909449392c625cc357897c88db26744d286b1131510ce6c6899a87cb25cc4ae867d12e90e9e61c8ba9000e2d3a1c5c007187106e60f189e682a7054c56341a99342051c52c40fd811a03f421d844b079210f429f90ee81fb023422583c90a7e0234234844b18ea11ec025843d01fa20445c986191e6243fc8849101207a04f45028da10eaa441209ec27104de427444e90c481fb10f487f86cd15090236025843d01fa172421984510c260874535808d027a2bdc68c8b930b4a43fc8629107207a0d7c36689d91b8a294c526868113dd04f621e843b21de2b242cc8dc28167007c034408d81fa184c2e4821d0c7e11445358433098e012c2bb813d15ee3464533880f1726169434d86bf19561c7421e9109220243147989107207a0d7c5c887070166023448687430d4d04f607e86130b920874320845114d610cc025843d087604f487790fb21e62b242cd80a10ece43dc81d91d70eaa3f0c54d89e7019e078c4bc9073015a02740dc413d9a1a03f6263843d0876244407e81a908b2001c00b85c318ca2d747b9900b0c361864877909721f643cc163813d062a1d5487b41a981fa244426381a91a32360c5ae853f07150e3e0038484871710f484e910121fe43147ba8a3d050f1b0488141a99b0610ec21e90ef0f6e137a07ec1a90c7a2444263804b087a10ec84e90ef220211bc1438d9f002e170c7ba8619058e03f4119882511aa1aac35f880f22061b0487f413d93822a9409e8baa850f06a421e91012212244484e863d009644143aa8287043a1d9c2e687d7140a29dc567868321fd0a1e263843d09ae3dd41638bab067e403a0d4c7b70351089e80982c71ea9084e854902b1e4a42947f7817513421d5485041a98b8611620bbc5c915e9054e56b86af153502ce4b7803714d902364b68a7880bf1a7c50c405982ea2622027c0cf1555012e02f864b087214142ce90eb0b3e40e40258029009e264c6bb846921da09842bb914b21ce1dc468d8a9f14b62b2c85b86b304a228ea027c04f00be10e4282864b0b3a43ac2cf90390096165c2c690ed21ca09842bb80b32296439c27984270ee20f0c8bb861315962b5c34f8a8c809f017c21c85050c961674875859f207243b4872804f0096098421e843b0aee02342fb866700b2452c87391770ee2346c4d28a79154e2b2c85b85c50d82438c14786c309263cb4448817523be155a02cc5050096017c21c864b0b3a167c2bb847b02a63cb402c882e82a7192c21c90eb207200a44c982611b35023621c864b0b3a43ac2cf90390052165c2c690ed0aee109c10e80b308f612946ce8f2c80bf017c332866d0b9617241c5850500be16342c785c90b9625ec6e3405f8a0a054c2b0821300be054c33385051b4a012c0bb80290cb6023423481a9089a329403f8134835314140a9856102ee167424f86d708d211ec6d2804b0052199c046805f04c215dc47f887b099a0a8c8088fef20323d5480b87250352208a0bbc50502a61584333865b011a017c130843b21e63cbc81d8dcd1ee605dc84b872510461f0c2b0843b2016330423d82138f6e114a0bbc01909cd054e109804b011a10ec282805f02a605dc81d8f2f21e643ec0278dbb002e2b4c5834213811a10ec282804b00be054c0bb903b1e5e43cc02782610aee3dcc57790970e4a208c3e187f30426087411384370ab2402c0ba8cc1007a054423d810d03c2114c28c8102844f10ec8798dbb21f5084e31a853e82ef165c014842718ce08720a9c08d00be013c025850504c215dc2b287670142167457b8427093634640148c65054625146d68d2d0a4a0e842ed8113026204ee349911f2242452c4de9118826304c43aa9123122e4342098d117122e4322089c8a52089028621d82132075023602585050876167c01290fb21e602342b285370ac243dc3b3900b0eaa46747b983d920e6076424a408d809600940468667233a10ec282859f21e643ec02780a121ee1d9c3aa89a1154a402c09c813b13820d0c52440a180960094282859b00be013c2ac84e7160e00642f881ff02d23004050408d8876017c282859f1e5e43ec2d0859b0096373410e808f0032402c04690f70dae2c1c3db860f23a6114a046c43b21e609847b990970e4a209446a88230f860b1c3aa833f0d5a131c229847b0082023419082e107ca133a046c08d0c3a2872047c0250225017e018804a80af004c00e84af024a0192027c5050b9e0e9c027808f031e05dc2c980570b36017c335408f874e173c0c7850500ae168421d804f011e3dcc009846d09cd023e2cf8056809f05cc0258505087215dc32590ed0b3e1674014903921d6439c4c981a3156a054a025c50504c210e42bb804f011e192c8728f710b1a167c2ce903921d604c40b9804b074e47244c981530fe21fdc8b088330e4a350c8498283216d04c6027838f02621414047864b0b2e16341c7821d08721674875859f2072013c7b88fbd21ca09842bb85c108de11a44c986311e5a019408b801121261c9416388231bfe1fcc85b8c2702aa0a1c0f081e3044e) (q (ReplayFast.packedGroup 6 0x10f487f8095012e02b426b9101019e0a8c86280591f9e440c17586c114660c6c69382a6819f0984046843d00b200e47e7843b21de013c2978a7f08f6087c5e484e50c8a440c64986c111ba25cc4f08845019a3202056c039087a013c8808f31087643bc09e828713fd025e04586cc812b10f401c8f3121fe01640978d95012e02541948d24812f10f421d803921de02b4027409580b204bc04680391b2a25ac02780cf0896259c2da844d08f625cc21e8f751e6243fc7e78ed11d9a10ec87784c70872000c1308041012e1f143e483110fa2470c46f80950d16180c1e780fd14fe139413580dd01be25bc31383f7032e179445d88b90f5222d4391855481fb00e421e90ff08f63cc402c8d951f9e431424a9102819f016409780391b2a25cc21e90ff011a10ec877804f0a5e25741f2868112a60a8c1d4801912220a9c32883210489022e046843d087600e487785190115023621e843b007243bc02780590096023426a85230a4a203c08890ff1e623654056c13d12a500e602780ad019e00e4290849f01fa06ca01cc039019e013c02c81b90096167404684d50a461494407811103b23f5c7be8e7f038d07662b28d36838f443c79c810f07c900e606780ad009e00e40d981b88073012c01c41b9819e02b402783950a7a15745c380cf0a3211c20d9c3950a42112c24e8b850a7500e636a80cf009e167404680390a42148c4078e7f13b2176a01cc6d5019e013c2ce81b3011a199c29085230a4a31d43b38a77101e25e401c8958811b013c07e849f011906ce067859f0b1a1674027861308962bdc3b385230a4a203c0888e7f0dd20e82067c04f0876033c58390f70366012c87990fb0eaa14fc3db844b0ece023453b8a050a462b1c340822521e106ce2a080cf80b210ec7e180ad009e183423585e921f606e487b81c70b9214f426a852508a243cc5858f730eaa2a6c4bc810f01a2033c7978a3713ce2cec0d99178838f10ec0dc90f721f61834027804b079214dc8798b0b011a1d54291852514ee2b1c50285c30d023cbc63090f0837310ec30680591f8602b40278cad0aca0ac4273804b07923dcc26f8013173219b4797810f12ba254c01d89490626488a056c433009e13642198541009e10cc65681d90372155c31d843b21f6016423590f720e63f0c7598eaf087a402c8798b0b0eaa29dc5598a9b13ce141c06781e308be25e40e380ad1381155e306861d23f107660dc843b009e13547b985250a32197c333907300b23f0c80581d9038626dc4a680cf01a226a46c789ac8867016421d81b91f86013c02585c121e643ec219808d0cce197c29285f1160e1d9c87b85c30eaa3cbc4bc8a9b1906033c00f8c0313cd10ce027844b10b106e602785570372148424f80fc8373016402784330aae300c2ce85970096023433385230be2203c5648e7f0ece27647e89077207e176c0dc45c1809e016428c8c290119052631881490e3e17020a4c149155d18c679981752021186e823903f0e3e41122abc5570a3201642f6c9bf0a81155e2ab84708b833cec0ba90188aaf013c26cc44b0a79054e3aa8152886722cc2cf8573089617b429d404f809e146402c82df09b1013e0278439087a4384219839509b1136e0078cc2886710e4027843b21be022e2908470809f10e421e90e10876437c2cf90390b3a43ac025857700b23ef4803808b0a3214842928d19216e013c63c81c900d63cb40ba85571291013e1af8a4f12b60344027408b887210f4870843b21be163426c8adb0f49016621c843b00b2146404584db21be170402584690b3a16342cf84dd09b243b48eb914b15b640e430c8f2d03122eb421945c189b610e404580590876437c27a85c111ea14f22e0c4390876136c86f802908ed136e04580590a32136c228844b0aba29ac30d44db89b6022c02c851909ee18f42e044db89b6016428c8029093e023461c461d8c2621aa26dc0590a3203f404584db0aba186e53e85408b8318dc29c44db80b2022c28c80fd0a79022e02c8519087210f421d90ef1aba00a4045808d08ed05260a489e2811710f402c843b21de440c21c8d5d0a32131c24e84a1093e109c79890ff09ae186c88086cd1eea1b044dd808b04c204f2045c6c108f62d8444f8799011625ca02cc439087a10ec02c90ef1aba00a463284db0a4203f423c44db8872357421e843b21de319423984db0b4e10f487f84391aba03f42918a8489b710e46ae843d087643bc632847318f603f2205d10f1e7244548668cdd223103ee01280fa872b1834309853a81532764320409382ea261a02cc43900b210ec86f80290f6e1364290847480b302a42e0807d09b6148402c8b291a322dcc0148ca50b3e041408189d1081606d405f40598b82171402c853d195a024c39f80a080b3170426d84d508763dcc87985c51e5e1484336807d01521edc2e18b070aca10dc1ca900b020a040c84b840b03fe06d4163903b07da276c02c45c3887643ec02590f321ee1d9c3aa863089b7171403e87b70b861724006914d194a10dc26d45c180fe1704054807f0c96148426a865f0f6e17c456489d10a7e18748a6801d0141192e32f8b290052167c60d46418bb60e8230ec7b7087643dc879861d009643ec3b380670eaa3cbc318c97914ee00e601c8a048c3b30ac2a040a980fe14943db80a90b83170c006914d0052) (ReplayFast.packedGroup 6 0x1ac43608a41149643c46ab8287895a114a135ca3f148a1a7c3b38a488447033421d90f2840f065c06e8097009e081c2a0853d0ac2157410e81ab0c6e162454a4207832e037402786b30d62081c54f85410a7a15740d54207819a037427b86370a810766066843b21e6033421d80dd032e00e400c8cb921ee23fc2b08dad012e013c87d87670eaa2b1c35986b115362b5c28d8d5681bb033421e843b21dd017e01c8a1d00be2842066c197012e033440782e3134600e40ec809b0f6a03746d6845708a62a642b085650e722764863910b1e66427c133876713fe27d434f8a0481bb00e40cb81d9012e033440782e308f61ed424d80dd0a7a113c2a08039032e076404d8097009e1d240d58589153e1ac454a41efa18e404484f8f33207e024e133809283b3065c01c87b5032e025c066880f009e10f406890ff1e62071e09e89fe81a310f487f86c12201033602580d105c6364c53f8dcf087a00e40cb804b0f6a033479880d10a5e0b8c04b804f00c2403c236817513be40f2066c04b01a229fc06681970a5e127421381b98ac214f2066c0d105c6364c025852f14fe00bc5b58197093a033401c87b5012e013c21e89bf05be13f47e78f0f044614e403081111f0e11b40ba8f94819b013c0628c7317920b7c11181b90d6225f406689ea8373025c4b980cd13c10346027843d038e00a40dc81970072012c3da80d1197a0a8c6d6847b038e013c01482e309c223fc0168261012e32b42b0876b03b20bac7eb8fd11fa622147ed41d99e5240dc86390c91ff2324c4818cc0838f013c21e81c703b24314175807f1f9d07660e381970072012c3da8c39054636b424e849b11fe025c02782e3195a1584030821d022207647948ff9206e05d4394846c83b3025c02782eb00fe3f4c3b38fd71fb622147e841c78072065c02587b501a200320dcd0c505d63f3a068c007003230e4151409781a2065c0dc8009000e005c00985fd012e149c0e3804f05c610ec86182eb1f8604140ec8100838f065c0e3809783de06e4003847503de034421e851d040e26fc27e80970c7a15048624097832e013c01c843d05d63f3c229809b15ee025a103c1b9000e07bc64d83250856109428e81970032005c01c843d09ea1b3461c845302ee107c84e910522023dd480783af067e0b1c50541ef832e06e400980170bfa001c00480d1009e0b8c21d90c305d63f0c08281010a3a076632284f68373065c01c8457032e06e40e3c49f183106e601c819708b6174429380d1087a10ec87790c30ac208740dc81cd183106e621d804f05d63f0c0cb843d21de1594050859b004a081c3a340d1832e0b8c01c81b9009603420dcc039032e0b8c0dc80d181a2116c003825a81a30b8c4d1825b0876402c013802100563f0c0748f2f098240ec3748175132a03444a441b9832e00e421e843b04c21b4c6d6852f212e43bc65690f720160cfc74788290fda114c22b854300260504797817503672cd481d4197809e0b8c21c843d0876437c87081970aee012c2ce859f21ca43b44d190eb20721dc485b835f05d61c247de8913121a00a43fc884502aa078449884e508d21c0435b8db521c5065e21c843d21c210ec86f804f05c6065c4d190b705d63ef4014807f03662a6400641b38872013c171843b21be065c4d190b705d63ef401481b3081e24c427a8782836710e4875804f05c610ec86f8197134642dc1758fbd00fe00a421e90e10a8214f4006860b21da2c5c2f887711ad648541df8a0721c608ec1349092832f10e402782e3032e42dc1758fbd00fe10e421d90df005210f487085410a7a309c006860b162e35ac2f8921517e220020cbc439087a438421d8d8121bd013e21c804f21cd03f632f84c4812b17442e5853c8117196c32e856e809f013c21d90f480b300e4009845a809f013c04a84a1093611ec01c809b05c6016406e8cad025e03f447f8561043a04442a0875f03561c4c886911922363cdc865808b208503f61718059012a11ec24d84a101ba03f40b8cd81054503f601c82e300b2025423d849b0942037409780fd221904be656849b013647fc3a08a99073e116c5e6871a81fb268c01c805908f6126c25080dd195a026c07e8561043a04bc28b8712825f150c85191192236405459590ca822300b43a3863b226503f602c853d01bb00e404d804b0b2e16742cf81771346087447f86d710f639fc8089019202e07bc38f875c812b00e404d809500b236b43da845308ae159454c8739019e276488640cf809614bc15140ad8ac22bdc5c385ef08e1026e2ae849d08a5025e4c68476812b013c171809700b2025459486cc812f016401c8c5f005a008c01784c1012e33d46d64097a21a3cdc865826f1faa0a8c4a980cd01a227144fb864503ba084204ac059221a00e42bb804b0b3a167c60c86cd1346076488d90431b5a432c88c89212145023604d817081170d7c44a40598072127c2298457000e319461c8eab0096203c28e8af7009f10f48814039887a10ec02c804f007243bc7e7808d012a31f4862808b05d6440a045c43d0072440c21e843b007243bc04a804f011a30e400389b90c26022c8d9805909fa197432180970f223bec2b74097811a013c21e843b007243bc04a91b3093e15cc81e8c7d218a139462e8831108a1af48844095811a10f401c843b21de013c5a8804f0072)))) (q (q (ReplayFast.packedGroup 6 0x3463b38b0b135d0136030843b006e43cc87d90f70eaa033c50a85a1009e00e41ab880706661da451b804d1342051c07c89e6809b001c5aa8bcf009a115204dc061087600dc87d90f3019e163c50a85990b42012c58489470aa213c41bb84370042009c3b490f7179e2cec3aa81a913cd00de01b80cf195a150429e855d0356026c054c7131b6e1c6a04dc061019e150401b853d0aba06ac01c8cad039a0a5405080ce806f033c29e80370a86018421d8039019e402c65690f7009e12b422b8dad002e425c7b9833f013609847478823104e44bc46c824b0dc6430c38e8c2e81370cfc21d869b0e3a1b8c87989071056354a01bc5430cda140c0678cad00c210ec87880370a3612bc797809b01a2018421d8039019e402c65690f70df23acc757804f185e430c13780b113ea280c4fc89f7106a20b43908629099e1fb48b088b71d1e21bc84b860722de055a04dc47b087643c4336900b009e09844a28c2f218602c441a87c9198240ec1bc8718806f018421d90f10a8619b401c80cf201632b487b804f1b5a425c19f80d1006e09847478823225e3a8461790c2806f018421d80391b5a425c02789d90a5600dc0b981410fd21fac89788271d422ff48618f2f002600840334037887601ac797827112a627c401b898680c3033c01c809b0f6a01844ea859d15322c3c65680a909362e3c22a817101a31d0432881ea8153033c0308a990b3a275401c845b08ae04bc0a440618072033c03087b50136054c05481970b2e034457b821d11fe114c24f86d7099a21ec80a8f191fde31c480840d18152126c68c80391b5a199c0cb8577019e026c03087b502a6062422b8453000e1594632813b0ece1ce40f789590426034413881311409065e0548197093611c20cbc039019e026c65681a50e7201843da815303121b340cb81b910ee055c1558ba5153906e601c80cf00c21ed40a9809b031206946568739015229fc366819703720ae405f41b98832106c20283550665065e02789ed146a28cc4c5861b0cfe18c2054c0cf0152158429e80a90072033c2b0846908a502a601c80cf013601843da8153031203340cb859708d21d9c10e851f0a3a203c39c80a8832f00e406780cd0136109c0a981a50e7217b40b8c039034a033c04d80610f6a062424d851d1b5a14bc4ec81ee82a700e406787b50136167c016808d116619140a98b6b0439054e067859f037102362cf802d011904f60c78189073a4652030c0610072033c02581a50f6a05c2030c0cf0072026c02581a5195a25146d688ff093615840a4813d0f6a0874088847b009e01848209043206e40fc66e8f1c82931c4c61b854080c300e46d6847b009606943da80cf195a04f4027840b027a00e46d6849b019e026c47f8561043a018402581a5195a25143da804f184e19d437e81490636262a09ec039019e012c61088fe81a3186c0898ace819f054c09e80cf0da62f2406840cf807210f421d90ef0872357402581a50f6a36b406740d1887a00e421d90ef0872357409e804b034a43fc3da8f312206054c02780d1158636543d0819705820b64862909d220229fc49384e510461e9c64040d1887a00e421d90ef0872357409e804b034a440c0688972827b10f40ec8f312206054c21c8d5d087643bc0278039038e130409e8cbd000e2b0c632830512ad04f621e9103038e10e46ae843b21de013c87f86cf027a0c7c4f641c78872357421e843b21de203c87f80d1038d076621c8d5d087a10ec87780390f6906961c58cbc832f013c01c843d0f420b0416c8e8b2139054e21e843b21de00a421c8d5d009e440c0cb81531872319402584e50d76203a0a9c43d21fe440c21c8d5d087643bc0278039220203443da8f31034a0bdc17e8153218a09bc66e89ff08f636b415141a5887a10ec87790ff032e440c02791011902139403f8029034a07620cbc43d220610ec87788e711de45843d9819703b2081c0148c5e840f10f421d90ef005210e46ae8039093e30e46328dad08a6467431e900f09e6427420f8f752202354c88241d9887a10ec8778029087235740278a3301a2127c61c804b0d31065e21c8d5d087a10ec877804f00720bdc17e90c5049609840a9880f21fe04f47508f31213a12846d64153887a10ec8778029087235746cc84f318ca1b3a075cf2b1e7e09a479340dd87b6110a066c565195a03ac22940c18072017c04b86a10d4a2a0204bc03915121a8c5634059802e0302027c1d901ba033404b81970876425c11180590ac2159480590f7067e054c66f804f002e3dcc163805f07ba0d5421582e082a700e4135404f819a10ec06e819700b2159487b855d0ac2088c04b804f0072337c22b82b1040e0874075863f02a643ea158c47b019a076421d9097032e037402c900b0aca43dc19f8223009e12bc2568f2f21e209c47338bfc80b3065c01c82b100b2116a158c0cd0876402c06e853f03b2425c19a82b117be0cfc37a90f680b303340ec843b212e088c0cb80171ee60b1c06e90fb0a7e177404b804f067208cc41291b500b243dc5858755158e1ac43a54059819a076421d90970446065c00b8f73058e0ce411988231216037429e90fb201615dc17180591e5e025c0278039069e114c1f880950dde017c2c5871d05c21c0c20e8a1b224a05d423642b18446033404b8197009e00e421d8a450d66) (q (ReplayFast.packedGroup 6 0x99c78f8817210215dc4394207a10221cc83d41efa0ea360483a907d0cee409c21f803d20be14f42a084f9151507660018678838f199432e85f1192d031e0018762807b000c7f5817520d641bc83a8267038e1fac3fb81d9029e248c41a882d0f921d5c61d803d0906031c8398f9f03d714f42a08029151507661ab853d0666150c77f41c7a0d6099c11480331066209c3e38d431d1e290c6608e7320fe41f419c847b20ee0ccc1b48b14838315945838cad0dea18d418741ab9fd600cc19c8baf0356409c74187eb104e290a0dcc56520dd06ae83a81ab20fa159483786530ef241dc33b907283573fac13390751d1e208c89781ab001a06e403f8eba8373344c0b441ab84ce3a3c411912f004a3e7c715907a81e7000c2a181ab00662ebc83e8feb067241d482f80f3204e3a0c62887eb00de209c00688eb004e0b047cf80711ebe2e6c1aa811908562c7a079c02b0ffe0dd40ac800d01e63aea0d5c03320be3fac19c8261184e08c41aa8829084a201c3f6829f06ea3a0c81341a98df200cc0d2c35119f6174c3c2837512ca2a8a0c5c00320d6409c1af8e431c8e3fac2a9818b20ee33c433c87631e3e1fb43fc92350f6605d47419139134e112462e824d029e0cf419d857b0b0a122c264830707ee21a20c5c0030aa6338c78f80110316384a0cbc003031701bc41c417f892233720b8c0030fb9054e2598aa0828f2bf4199413b877e067a09cc24d106a1f243fc8ce68263093424087de825f146455d410d83da0a241c040f99fa24434070c4ed21e1037e31a898081b707fc08040d1800615f2067c66d0315030676e81be81431634213409b8c861e0a049c47b00c3000c727405f841605aa027c489047202c2026c0031071012e001881b054210ba01cc3bf1b0900d60018034806f129410e40358a8a28a2001c037058210e421d803521be033c02780030096002c014802d005e3ef481c90b7009a44ac41a87d90072037c06d84e503c2078c8379223077e2c9c90a879721ce110434285e916360e342494039887200d421d90df00463cb40148fbd000e00dc1608039021a043c3d08f70809710e421d803521be033c02590b700be2a42025c0cf006e10e421d803521be00e46c08b09042a012c8758ac106ca0dbc87290ed1346355417a90e7066a07b43b883e1151a1a9456b4037887210ec01a90df019e00dc85b802f1b022c2410a804b21d62b041b2836f21da268c6aa90e7066a1dc412a8a1e806f024c21c803500c240e401b9093013600441bd836706e200041a681ec813710e401a80612072017c21c8035019e10ec86f8ad90a79024e026804f14460abc5064061887200d401b9093009e01340308a23141a0ab40498439006a3cb40a280cf200e05d44c7809787d20622049c439087600d447b90de806f017c0278439006a0134895882d22c210ec86f80371d16318c87184ab1e59018602f80cf0a7a150c0278439006a0134895882d118a4584876806110020ce4119909306a243946ed90e880c310e401a80cf00be150429e843b21be41bc2f78daf0cea11e40278439006a0134895882d22c2091c21d90df0052008c7de8f2d03c6318c4e589c721261014169830080bf013c21c8035009a44ac41988d70876437c06785770b3a43b487581a321cd013621c843b006a437c067804d0b3a167c875835f207101361ab8439087600d486f80cf009a43ac1af9039232a14f42a0922300b319d46d7404d86ae033c024c71b0a7a150491180458c7236ba01bc439087600d486f804f0a5e42dc7458c6321c6205c796403580c210ec879803700c210ec01a90fa806f018421d80cf008a159487b900b06720cfc0709096806b033c02285610aca1d9c0278061087643dc3aa8a372016150c01b80390dca292448289070fda20ac0a081430382013484b80191b5a182479780a100b2287411a8319055a28140068035004a01244bc40598072018421d80450a86033c2b290f70eaa1b94483882b201624143f681430382013484b8dad1202232c2b0876715120b045c5809710ee1a44878404d80c210ec06780450aca43dc80580390466354c1608b4100b23dca022c0cf0a7e013402283e113f9011602680610876033c29e90f321f6024c02f83370732101402280c1063e11045bb83df21ee402c0e4875513422a9409c89c08127018421d90f3009e00e45138a370d4a1a7c5048a33235a114a02fc0610876033c29e90f30a7e18d41df82ab0be203043338d98809b01340278a2105720cd2026c0610876033c29e90f30a7e18d487d8037009e10f419c8333066a2f7c400804d047a17c45158a37028a05842fb875502fe262a026c0cf0a7e14f419c833517be0ccc0268061087600e447f9097045643cc01b880107660aac11e805f06ce1102026c0610876033c29e853f0c6a012c87d803721f2013c4f68787140e1dc487a403780c210ec04d90c3019e00dc2c78a150b42012c01c804d0aca32e447f801320160fb484b80931e5d0136030843b0136430c01b90fb21e6012c067803921ee1d540688a05009a23fc07c90970026099c797404d809a033c01b85990b42012c0308561014229940098412809b00dc030843b21e643ec87b8755019e026c86185990b42013c01c8007009a44ac41688c501f2150c0bb80a10dca402c257833f1b5a425a07cc03908b5) (ReplayFast.packedGroup 6 0x15dc240889b1649045e4a7878119f903ce83a833306720cdc40380e30aee02b4839905f022e41bc0a380f320ee348478f80130eb20d5415b8ccc81e741d419980e51e3e2c3400380f309cd051e21b8362822f417c19b83330672038c2bb80ad20e6045c83b8d211e3e00840a3411781c615dc056907316ae3c7c24180ad171241ca071c0e3022e41dc056907320d615dc83a814920fe16842c78599204e0ab482f815305c241bc2738feb07da05dc0d58f1f00ae03647cf42e1815a41cc0a9836120fa12045f0888322a6269c7f542ada0ea15dc835811720ee038c056907304d2463421a81db20de20b424491611e3e004c2dd8225a0fa057e7478fea829341d405690730292417c0a9836120fa285c474906f1212231427389c30a862e020a9c01100323c7c837849104de076a0a4d075015a41cc134918d086a076c83788330912235c78f88e9002616ec83e40e3822e41dc056907320d615dc83a83570666201c19b814920de038c00c834909ce3fac2b0855d02be41fc2d08599204e0fb40d58f1f02a60c8c6b041ab82ea29520afc003022e41dc83a906b06ae038c67d907d015a41cc2bb8333029241bc00c81ab09cd038e83a80e320fe166408b835720d60ccc2bb9077015a41cc0a4906f20be09a411283cd0559035e06b8f9e81c715dc08b907706ae41d483580ad20e60ccc0a4906f20be09a4112907d100e248438f90270c8e3c7c0099179003e0d5461383a302be018c0718eba844b41d41998339015a41cc2b284e7002608c44018f1e82930ce45f0888322c2454c663905f19f641f45928fea822f41ac0a4811720dd060e7418ba10fd1045e83a8183022e02b4839857705ee417c00c89c309ce0d341a482e10b42166481381770c6612b46d685230a4a089434a82930c0203640f683371f3e07741ff810685c341d40569073022e060c17b905f0032270c2bb8d6505c10bde7f5907d067e336c66c8f1f04c231840e684b50d321a6c291860102ee0ccc2cc8d648307045c83a83570666201c19b81830b42163c2cc902707da36ac156873306aa006427381770c6612b46d685230a4a089414c8293118e041c45e418386ae41d41998807022e41fc6b2835f204e166c83a8577030600642738177095a1d946d64183815a41cc1aa8c2716061a6c4458932829341ac0c18148856341fc2d0902683070ac408b8577015a41cc0c1860105c1092689b824885c3000c58187af11160926897846504920932158c3570307045c83e907506663fac2a98339015a41cc0c18599055a0a7e38e81b9800628a20c1c5771aca230423d84830d360a6478f4149a0d6045c83e905f1fd61e6c83c4125803a3e7a08bc11720be15dc056907306a20d8467d919f066a00641ab8f1f20de120c0ed826105660aea08bd075029241fc2d090270e5a16642c78577015a41cc14f856314ca087415683570caa06e48ee80d91e3e3e7c25b805b003a04940c181171936040a156c337023a1c5214fd16d061e14fa0a4c14920de41d42ac8437001a005c7af856518c23c7c133829f06ae09344169161173a41e214fc0030aca14fc2ee8337052b0eb4840824f20f5052637c9075015a41cc2bb8149204e0d7c11e853f0a860a7c4604149815a41cc2bb81490a86230423d8d35052a09841ab835b0d35052683a859b015a41cc2bb853f02922e2414fc47b052b000c3ee8d3511ae069613091830e0d052600185dd015a41cc7218e4706ae0d641ae8333066e0ce41d690810be22e243a885f70f721f7469a847d08fe1dcc32c916111a6098c3d4823307a21d3a056d075029236040a481a520de02b483b90750aee1674111907d000641fc0178b0d06ae24e212ac003003214f44e181ab8a860ce45794149a0ea02b40d2906f20d606ac001801904aa32b483e90770a7a15044e185430aba1d2419c8bd108e22bcc24d814920fd06ae0569075034a41bc835825516a2417c1519075034a41bc0568255195a41f483b8b511e3e09bc29e85410316150c2ae8a8b204e3fac0c4800702ea0cfc0d58b5884ab000c2ce907f0b3e409c1af857720ee0954111c59d0b2e16342b286d71a6e08720d2c0ad20ea10fc1118295005e06942978be3177a174429e41a5852a088c05690750006167483f8577005e41dc586835704aa09f41a88431034a387c4d14295815a41d48358295053d0a8600189fb22e10a7e83b853d0a82062c2a18a8b204e008c78f8ce31fd50a5683a8223015a000c2ce907f20d6167c813835f0b1a15dc83b825506a233ec5808d8908c2174a058c5b3108202c2135c0a108e908e65958fea844741d482f82230471095649c907c847302b483b8d5920d5062e2cf802d151e44ca056d075031641bc4ea849f04722bb400c8dad0aca157405685230c66305c2384239800619dc8138feb14ce3c7c4ea907f20be08e48358d81005e15dc586835715aa44e211cc35f04ce350c09c882d086e4584747907c831741d40c5822320d508d64da8f9e844700bc5868d811af6000c1ab907f042715dc103420b8d961a72049c5430125062e21f9075031616740dd853d196a36ba0c5c18b20f507be5b88dae8317000c83a8677204e41fc105905f048e0d7c6788f1f210241e4439818b0aee07ba105d0750cee409c123843f041641fc2ce8817007a3c7a105d07b000619dc813835f1a6a))) (q (ReplayFast.packedGroup 6 0x31bc8398feb000615143b186790fde2d7c74180070672270a0e7cf1f1fd6073c0af9072839f00047f583330672151478f873b204e3a0c3f587ed0fce21f448288a713321b8c674846f0ef506160c28357032b000c13380b6830b00042a283330672290c4148827115e2364371871d1c5a1c620c1c0351e3e0004837906b0a5a05241a884f919f60c5c1ab90271fd6151c1768bb320ee41cc6e4856c829341ac78f803d20bd04de0848000806b3c7c835803520fd04c62bf8483167a04262a38fea81c738243ad802d0b06409a01ad06f01c641f401a800301c641f40008545021241dc72187af0cf244bc48587ed246a22bc895824d088e1124183826104da00ec23d848f09161a6c7f5871d07a604fc64281410e0a17ec1e5862a806b41bc1ab800106660ce445186ff0069038e01e905f000233ec1ab8feb0a8e46ec83b80e306ce409c2c18d791a91038e1a8833519f60ff407182bb07ae0b4c0f640e3852602b616d81ec8147000c2658136807b000c13387af0f7244bc8b0824d1ce2290a000c03d01c641d4000801101460b34024837313860d341bd81ec814700f4000907f029241ac5f5907f015a41cc09890270b0e41d4051907701c614f42a1861f20dd052605690730262409c2c380a320ee0d7c0a44131800200f4098906b04fa0dd44a18153066d04c601e9075000200441b0907d014641dc071825520ea038c01e8001014641dc00883610a7a15043058543015a41cc83781850aea0254098826104f1028e01e9075000200441b080e30a7a15043058299014629940c18b7116da15d42d284b90d35060e14c81cd096a02bc076861d0a4a01aa051c299032a00441b0853d003e060c0e684b5014603b468a861c8307150414a8278800341d4071853d0a8202b48398f1f000204940248207204e0d5c835818320ee331441a87c91b7a3faa0c1c00120ea038c0248373007a0b3429e8541030607bc01e801913860d340f6829305a621da0c1c54106a20cd45ef81ce8003038c83a8541007a41fc0009077016641f40c1906b000602b48398f1f20ee122459a902714020e220c1c0ad20e63c7c24482e1112902ce1a88cfb066a2f7c2e94001815a41cc78f803d1fd60004142805920fa057c8378157067202ca02cc28506a213e415d833505563422000d07f20d6016483e82e120ea00f47f580ad20e63c7c071853d0a86057c83780190002270c81383390b0e060a000c00320ea00f405690731e3e41fc7f5906b00b241f40af906f0032038c29e854300020ce483c87b9118a1b943aa908082bf000c4a08c7e80b30b8478f80e3015a41cc83a8cad1fd641bc2418059204e161c1c48bf92271016601e907509f2038c2a0853d00b21d1a033c01f02dd00f6033905f01c641d429e8541040e41ac105907d00920d5c01e907704d210d4416916102bd00f683a80e300ce01241ab905f041641f401e853d0a82081c8358543044a41bc25a8feb067e3364130829f0d35089683a80e3041614f42a0843f03dd082e83a806701c614f42a0820720d6150c82f80ad20e632b48378cbb041504965be8540807b41d403380e30a7a1504103905f1e3e049401e9026840f0ddc32b8336807b41d4071853d0a8641ac133803d20fa3fac19f8ae0807b038c83a8cad0079049629e831706f209dc15b409389060182033c06720fe417c07180ad20e641d429e8543012641f40928f1f040e41bc072801320ee1d647f5806f067e2d4c4218904840f41fc049907d20ea038c29e8543015a41cc10390770902111c43c887d226e23641c48b53204e0ce44a14207800641fc0928f1f015a41cc5ab8b3506ae081a092c09320fa3fac19f80b3a0ea038c29e8feb0a8602b48398b35204e323c5814093800641d4071853d0a8602b48398cad0abe41bc04980b306ea409c2c388c108f6120483b828f0d361c7483d881d210102ce0108b0c812741d4071853d0a8602b48398f1f090623042c390271776162c4a14067a0be41fc83580e320ea14f42a1809320fa019c11c907680cf417c83f906b012641f483a80e30a7a0894180906f0aba004c0e684b51fd60cfc0338261053a33641ab841680cf41fc0498225015a41cc033902707da0d7c2c3806901b20492033c01f22f202cc03383ab013a1a744178384860341ac83f80930601081e8138587040d0c0621f80e320ea0bde2a081ef0a790a5604a8b2e84f3007c0348db9165d0616071907506ae0d7c0c29026812741d4071853d0a8602b48398cad20de024c105d07704d212045a5844681270894105809304c20a7414d8cd906720ccc19a83fd1aa1024e001907501c615042ee853d01261a6c37582950669024e83a80e3195a41bc049853c841741d4071853d0abe1504305835706be0ccc19b90270dd609e4200867516ee087414d84b70415089678f826705c2093441a882d246a458407180ad20e641d429e8543127641bc2b2822485c3038c83a835706be409c13b853d06660ade5d7816e8427004c2dd41478c8e24ac69040f3847a14fa071c0e301e60ddc001907f028e084a158c285129e1cb434d872b02f10ab641e9076828f0d5c079c0e30aee02b4839907506660cdc19c80f304fa33ec83e8feb022e41dc0a3906f0032139c2a181531e3e2f5444187e7118a3a0c5a982b082a70a0c01081ad0f02095a0a3c0ad20e6) (q (ReplayFast.packedGroup 6 0x150c806823080970ddc534403ba0be41e483f803b20f6000c00080350f7219e4461888b009641cc2bf81a5168a2ba478f907722d63e7a025c003000219e47f5854701c500ee83d803b1e3e012c840403b84c241ec01d90808357000c4d18a6905c60d5c0ad887309ca2fa20d2c57f125106365bb83348097000c00080350ee21f743d888d7108a012c83b814920e604245d1414984c2268c53482e306ae0632025c003006a00045ab835710e615dc2bf881720e500ee0018001006a1ec4422803b0aee160c2bf902720e61ffc37b920e8077000c33c888b006a21cc494835714d241ca01ac0011fd600d401d81ab01ae41cc840804b20fa1524589875b118a160481390790eaa1b9419c83168097000c8358001006a00ec0a481ab03f6069483b90790afa0b8c05b83571626230c83d804b0d820bac16086871f3e1c7403f8aff057d06960a48299034907ee001803502920064130815710ee0ce4160908103f641f43ee88d9030641e20fdc149006a098400c864c8357000478f81ab03f641dc58987c10fce41ec00190791fd6052401d8035009610bc160847b091202d483987fd204d07ee00180011e3e06ac840867b20f241ac7f58e4320f607ec83e85490eaa1f7405b857d0eb6236417386e50dbe0cf490041fb807600d40a4801906a23be20d5d06b04c209bc83b9081000641e40a4803510ee0b040ab83390032069483e8a250305069601d8035029221dc0cbc1790e5a46b434d41838006072c3aa84c71a7905260018035029200ec0008183204e035c839819708f6280460441978306409c00080350076052406b90730b02004c56e845881af004c250802301ad060e001803b20d6417c0c1907704d200d40a4801322f20c5c0378cfe8307000c0a4803514ce41cc6308543007600040c1907d0cf222bc7369027033e0c5c1bc8339053e2bfa0c1c03b006a0524533907318c2150c25a81cd002600043968aeb17a60de481385810eb503d62c081aa81af11dc5ff85a3090902be3968b150d360e6c57f8a12813b2bfc3968d0680bb169c543403b80ba00ec83f803520d6000429680d7204e160c1af8feb013a41dc05786c520f902be00983510c9a34c4130864f1a8618b441a854311d902768cf81cd18c202bc1a886130db619b426f401f803e004c2508c750f6a358c2ca8b7f0baa141404e832302d603d428a405da0be41fc835805d20ee09a406b902706be02da06bc03b006a004c0cb917880bb00ec000907f20d600d425a8c6114ce150c839857f22e622a4458912f12160174813835f034a350a02ec035002641ac8bc806f0e1500ee83f8149030641f478f906b000200ec83b826f00ba457c813405d80023c7c0c1907d007641dc835826f01ae41cc016805c81af15fc2448cbf17a9017678f818320fa00ec83b8035003241ac006806f00ba055c4728321054e0e6c069d167065d0176001800106723fac2a48b6f16f100ee8358001006a034c839857f0076035c813835f17420174454847b03f614c206bc03b01a641cc01a80191fd600042bf906b0a92301c6518e4d115201bc897914d01ae092a01dc0d320e600042bf803504c2055c7f583390a92301c59e88a700762efa069c035003241ac0008aed15ca06142a18029204e218c55f8f9f0b06034c4d84185805a2b920c1c03500320d820aac4ed05d613fa06cc00302ce2e7201ad06b006a060c8378feb02aa00441b0907d030a41cc10580d9204e007c006806f0bfd082e000818520e600441b0907d0a8e0d5c1998339041641dc60a8b250c3e409c4408577003e32840b7420b86720d5c14c820b0aee0a7c38c420b92fe4614330418580060004008836120fa008c5af867882ab0004837905f030a41cc112907d0a8a3fac19f877d20ee05542bb8581204e0de419988071a0e1c620aac0010a8a0cfc3be9077041625fa06cc0010a8a36442c080d90f7a22a44588f9f09ca1fcc897870b003a0554895806f103108960008feb0a8e08941ab8379204e30542c090770e5a09244548e6c844b00047f5854706660cdc19c877d20ee1cb438c87150aee100c5bb829b232e1a6a0c2d06f044a061483e4225804600042a28feb16be20a44828e8f067e331c371826120ee1c748d8420b88f6082a0c2c003004641bc000852d030a0d5c1b98feb0a8e08e483b8435237220d491a8757089201bc0448224847312a439684ab0ada1a6c14d8b76830b000c011800106660cdc19c8feb0a8e061483b8269198e1c3441487ed028624d40378087044b00340078f5e830b1cb457f4183a0fe00d4837906b0002060c83e8225030a41dc11c887120e508e6000906f20fe41f40c2907704aa08e481342558b060d7c6764239a0de000c000801100460034037907d14ea00040088023001a01bc2a28d4513610616000907d0a8a41fc8cf8349030a205c60791b6844b060c83e907f20be0894000906f20be41dc835854504710896837818320fa41fc11290731fd600042e3847b0afe082a112d06f20fa00d440b84ab0aee3fac105c001067e2494330820784c2460a0c1c0350306417c0f7c01106c1060e835818320ee073e13480b700060d5c199833902ce331a0c1d07f006a41bc0008feb0a8e060c0c2c8d120e5060e40b85770eb502de00180b6806b00d48378f1f20d600040c1907d030a417c0e78379204e) (ReplayFast.packedGroup 6 0x130e03a8e20898339bc16444b989121a22259c41b041d12be134872489531244183432980ea0ca2252c075054112761e7824c83d3154c0f44495858e0a9a249c267079e38aa247c35f0649122e1f28336890b0ce4153447f87ee3a3a23bc52500f63702237c07b247911b617586bc88530fb462541a586ee11ac010825f04ba069417d84290572216c198894507c619743c4446b86ee2c2419983db000e194422c845b0a42175c261446192960aa222fc02f136a0bf403f824b1922277c33844578b022ba222ac02b0be60dd412f845185f6355419b444f8e7a335c1d28332889b26d43f084f3078a1954346444b8e5a0692221c02b161109e62a183ca81cf0cfc153406984f2088a032c02f161a360464a8013094200345a18d1900ca01a419380e70b26145221ec535087722b40b842f9804e0be464544398a8e16ca219c24f055e0eb48b08e2e88630ddc2a8833707b60ee4399828983da35541448bb4885f1cb41aa44218d1a0bf403f89b5064e46f400641218242306a20cc28f2361029e05383b3057d105e48c82aa882715dc205c3570675100e10e84a30211100601683ff9c1207621fbc82b018d0fb689b82aa808b088c2ce81bb008a14f21f4c2eb01a10f961ab80b6808b01142ae80a887c3299c24f80ae87b72bfc19b409d862e067c1bc83d50139048e1d9812287af454c15740fd8b3a06ec2f780fd0a790f3e0d4883481fb2a2c6d7802301f90f362ce84090375079e1348cc71ce202da001c00303cd0f2e0018af28793000c3b743af8006243a1d5c0030e210e8e0018c588743000c49a439f800624b21cec00317e50e56001891e871f000c628438d800624e21c5c00316b50e1600189f286ff000c531437d80061f521aec0030ea10d6e00187da81ef000c07b417b800605ea1acc0030ce50d1e0018794867b000c89d433b800621ca194c0031c510c96001885e8647000c668431980062472189c00310a50c46001885083d3000c0f441cb8006072a187c00310750c360018814860f000c217415b8006056a182c0031c0d0c06001881c85cf000c40d424f8006093a170c00316dd0b36001880a8597000c3d142c980061e7a15bc00310090ac600187aa855f000c3dc42ad80061ec2155c0030f5d0016001800480db000c03642a780062082092c5a102490a7e1ab8248853b168465d429b8f4e340214cd12b05c60afa14ac565159232b42298635059109e624f84370aca2a5c6328be508a509de40791750e6a32da136c57f0b7109ae2b28cad160e1b5c55842558b0e024a125c01300463012111c223195908e603d8e56846b01ec44b41a980061d5a0b7c2671a6904de2bb847b171104c619c893e82371d4c08d4109805209ac23b403b8672336a01ac1691bbe05ba000c035021200ec09b8beb1e3e00040989073047241f40d4835706fe409c2c08d7f1fd506a6001813120e600d4084803b026e2fac78f81a904c20a1483b8489046908e609b803506ee000c09b813120e600d4084803b17d63c7c1589077091206a413082358f7219e4461888b0d16315c5ea41a9806a042401d8877055e0962098c035026e0ddc0984137a0fe04dc0d49072844b122442541a9800200ec084801902cd04de001907f021200ec01a889d04c20a1483b813720fa279423d819d861a36b209bc035007604245f18f1f113a0a140d4907e8263000c01a8109007622741429077005e067483c4109a0de000c01d8131021241cc09b9077006a2f8c78f848300022ee441e8763204e15dc3e5820b85de00ac1bf816f04c223f209bc03517c63c7c2418001050a04dc1778c13204d04c6000907f00760424839857f055a00d4000834502623c7a084c0030076000401a8be31e3e082c83b84910f72454c0848446841700d401d802f00023b9400a8feb1ebe151c051907880c3160c049403b8006000401a803b00c2082c1129073046a41f43ee88ad084208e48134235a0f600ec030820b000200d411290731142409c2c08ae91f3e009c165422586ee00bc534850b18160aa44b083a915fe0cc2105c00320be00ec030820b20fa089483980350fba22b41258235204d092e00082399a9e3faa11ac2ef068e0c5c0cf8289118d089601a80e51e3e000463e87170aee409c7f5833f190a15242fa88a684170004296803500c200ec025872d06ee22846178bd3165a16ac55641a58e2a1c645e98b1b068e097c59685ab071d012e396802f18fa012c685879d0b460a24112841f17ad067648f907a82cf15fc5fb4061800641fc0309073000215fc01d905f006a41e43b1883917ee20ac00b8f5f0e4a01c4130823481272d8c0d14061800600ec83f905f006a302c78f806120ee09c43d8884520f2420483d86c1085e1dc423d8be70d6d01860018035005e2b9400b8f5f0096098483c81670e49012e0178c6513460c14407403ba0be00d4000906f0076012c83e8545034a41cc5d1907700c2409c177828f01263c7a030c1a520e600042a280351766067478f404b800641bc83c804b047241cc030907718221ee2030c04b006a01841054239806a00bc165422586fa07b45cf8d92809700d4000826105de409c025907304162ee483b420b806a0bbc81380010e5a1a6c23d8109182507ee6cb8b02809700d4130804a834b00d4071c02f161101861478f1f0906000c3b180611056))))) (q (q (q (ReplayFast.packedGroup 6 0xbc6c08b0d143631e41b285c10002169427140658df200ec03281d18afa1472032c0650076033437c813c819b14ec00040658df200ec066803b1b0200bc5868c7906ca1be42718223005e2c341ab8b3500ca36042bb86f9000201d42e085d7059906ee02290a6832b01c47c04111a296145c3c140b1a2260e34890403b831600ec8518fa52056424c088908505d6156c853859d152614f401185431e4a02c41e6909e822342a4851802f161236045868413214d00ee10f803b02223f647d88a930046045601e8f0e822300ec0ca81110376446a088c03b043e065408a9047206e2a4c175802302223c7208ac195043e00ec08a81d103770f342ce853d0b9606ea0e8d223100202041f08357067208e466d8f3a822b065410f803b022a433c2ce8a9300463ca41e6853d0a86172208ad0eb216e2a4c17580231e5a044625981148077087c0ca86f900763f547ca8fb11fb60d7c19d84d3007a15dc40b8f0e80771be4301803b2086432c1af88010672080c11c8cdb1e6d00ee01d90370c0e412201dc03b0ee2156c0ec82ad02e239ec91a8845236a235c911835706761c142bb85410a7a044454885dd0bd2150c27284fd0016093c8ad844902b61adc28183eb078e0b8c34f81d1086500ee86882eb06be44ac41a87f90bfa444c15088171e7a00ec40042a18aee0a8419e806f1f02395c79e9139203517f666984b38672200210fc1951b02165c0178b0d127a087c0178b0d06ca360458484e2894b439c19d90ec832b00040ca90a31f4a40ac2e090850966429c2ce804906ae1292259d02b0b8242141af84a4832b00042fe81950c123ef47ec859d07ae12ca304c0010c12000422e860d2086411c50d9037009212cc1ab913c8c1b01d418888810966167488d90cf09260bac1948f3b00da21d4888460980ea439c87590b71526124c0118f2c832b17f429d8fbd1f2a3ec41af81951c463c3c0378e570985181e1758d35007a056c1348f1d09ca3b6481f4603a1ce40e42ad90b68bfb11740178b091b0217f47ec85c1143517f66c0802f161a0d5c2bb85fd1faa0cec7ed45fd9b0200bc58683570aee0c94821833b2091174691a89a71ff117268638c3d1ff1167e53d86968b2b01c4026455b86be0d6a29dc311018d13360178b0d113a0dbc13f425b8cce2db42f8853e81532dac12d404593aa01142ce8cad13aa062c54981bb0a7a002c2f4855d0a7602a424d8b8f0f12379c20d8740884733ec1a8833507fa0e0421183f123e911de12187270489062654c83610b9213320b5c02309421ed446484770019017e2cf853d165e1744376405580aa00b42cf8b7b1166017c64a82df0c8a06240b544cd8b3a011429e84cd0ab615746f380a90e82106c67544d386be051412380b717b6008c26985948bdf2c9c1aa459581020f82259c5ef022104f60c58594811b15f4111405f91661bb4016859f00aa3254046805f027a12cc0c745f785d6056a28ec5a504ee0e9c8d9851d0b4517d6332865d0b1a35aa2f9d0550676414a2f6c02f161a17961b78365015b058c05645db877e020434282db1db9175e1c69057067641622eacb6503d909e6273833904f1156e2a0853d08e2182c2f48d8b043a126c59741118a7a156c23840fd8b3e14f48998daf00aa0442022c04501f916561df88012446080c05f8b27080a0e0c2ca45cb8bd22004911865106e62772101c3bf100202041f080bf06820d3476d820287c30efc9118181017d096e5de865d09f901661428b23005e307c12d8ee51532016413e83e11a161a5c35c834d088117264ea85c795320d8426645c3802a0d822e0c02f1b022c342bb83570649014e0128052872b00bc1ca45898cb61622086c39b02190e9e33683a68223167c088436d86da283a2c5c31b0ce10f0e32d83c287c3162c39c404b80960f822dac2fb1aa916ae2ae8af68a6f14dc5d8418992be06222d3c5851522100e2c684028b4b27542be82770b2e16922bec4370af916962d28007172a31922d2c49f159a32f22d1c2771752326c215873c8b432754066459b86aa0f743cb45958316088c69180be89c70efc04088010d0a06dc29b84e307be3b141aa43cd879a1332251c3572445087e0178b0d1b0231e42cb8b231af619dc2ca821d0946087a2cac5e70d09087e68c84fd0a3a087c60b45898bce162429f43c38c1e0f0c29f421f86de0d9410f42cd8b2a166c19d90511e8e0b34812459ba09e408c1668f448b2b41347a182cd203d164e5c385e715f5087e34c810d069e2f02046c02d00aa32540468645043d033601780cc8b171cf466b828d14d114ee10e85e70a76162630b89368b0b179c18a421f843e179c4d7457d987231942b285971a6e13f2066cc7d18ca165c16f8ad109fa1474066827689e713cc633457ba282165c60d457580a603ba2b9cf77228a3cca2b7c7cf059515a687a8b751ef5155e87c8f3b16ea3dfa201c5970805155647c861707b1014e0ff80528a7300a461c452f80e63dc2295c47b231e3a8a28fc01715c9146e2a388128a3312d40098bb68a2b01c47b944ff80e23dc2278c2e301a113860f091c489b30fdc11844d7908620d21e7c3cf1a85133e87a8677208513362ce81bb150614f433689bf1b1513262ee8346891f15dc24744c584d20fa2093c12701790a6e27682eb053504a60078ed9102e15a431e812909f9) (q (ReplayFast.packedGroup 6 0xff404640b1814200ec22e803303de07ac01b83210002433c2ab90a7222201cc18982c7222d028601d8029024233cc0e8824700fe30d40f5858d0b2e080c09a803b0052048416d8cf303a2091c10181d703d6165c2c685770342108c39c825b043a0f0c05880a1022600047f3861b03862fd2058c03b03d604840e88247084615dc61a835f03aa02c405b833b04de44320bfc47b02fd02867ad8f4f1eba02842a98e71079507460d0803b00520484679807f186a07ac2c6859702a2080c10a81358806199c15081d1026908560ec9235218e3ca410b8d2882a3165c01d8c35005233cc17e821502a2113410c89308543158c6b3424f840604d421181d188d2113c55641bb9f520ac20d0c33d0242068485b803b00523604586857721da40e487390071e5a0d5c04941a197c642da0a8c02904fa2c34181841506de1752090c03b03d615dc0e8840301e20004090815103420e3401e8f1d06be07520d0c1bb034240aa0ddc033018e1f4c0d081bb20823f9c0398ea8834312ac0bf4151824207ac0e8803b080603c400086670b2e15dc12780a71e524214868903721960424063833b1c461fec1ab8337075a3fe41ae817503420542127c03b16ea01647b390851ff24324111c0730386031c3e98098824307ac2bb82e103d6165c0e8803b0806199c11180f1014e42da078c03b077e200407881210bdd029e01d802900fe003417e8215136a0864080836f021a029c1e2422383d607442bb805905c242da0f5c1eb007507461508577044607441c6824f05da00f478e42ed86be075419d910d05da4052127d1131e7a41241348491049e406a0e8c223048e0c840008577054207441c6d0a32152072481541d180762dd4019857708ba0e340e881bb207e20dc820438f86960cca0e8c35f067615a40e8910c871b444c8248f8103a309a40e8422385420e341669085007601fc150838d059a0c8411182a30222431c0848f2904e235f2111c46904450e3601b908500762dd48638f67106e4322150c2a1067b00ec0148a910aee0b82190c3bf017e2c9c0ee84e285c340e41af84a4854300ec0148a91054242dc166c03b00520bf410a89b50842324432a832124290a861508d81216d0a8601b90b6851705ec0004037807600a410a89b5084200dc1b7828b02421952148c35f0125093e1af8ab683ab3cf419d8f36824301f42f383b503aa06f2050cf5b071a3d7203bc03b00ee00a42c685970142048410e4223807600a42c6857a83930d7c19d405989563b6440b803b00522c341478caf03920162103c33f0005074603983ce831309bc068417f818e1ecc1af8d43040e105a0b5c0151df901a601d80290bea017c2c98069007600a42fa805f0b463192084d0cb0ee2434204dd14b013611e207ec291232500de01d8029006d03c601d80290b4d00de01b8a90815b0d5c1ca40a984c211ec183405f805213ca01bc5970b1a00ec01b810880b303c4035405585c2031a022c073009900ee01d80ad00b2006402a804509ce16ec4e18f951f0e3f640e8854314ca3f5c19c8fd116a605ac4828c8f1e1d0166056803b1f7a3f6c02f8cf100b2171c33b8f0f012e3f647ca8fd308463e1c7ea811102ea3f5c3b885530eaa2e345c1861516d1017e056803b02fe02a402f8f94815302b401d817f1fb202a47c38fb11fa23ef41af82ed1e1e008c00884db24360d847a5800105ee3f5c443857701f905fe0c4803a815b00ec056801900aa05fc2dd89c3008a139c8228339208e07442a183cb207d05fe01d80ad00aa00644e184e706720d345aa8543099a05ac111804503a23cec80c838f027a05fa111c03b015a00644e1834d099a1be40e8813d019902b6111803b015a016422e824f0316171c26790391fce108c089904506b639c4001424f844600ec2e3824f22360d7c0ec80b706b209842898f7a849f0bac2ad81d906b203448948f7e844700ec0568059044619dc81b4223807602b402c90b719e23ca40a285c71ff205d421181d9219a01343f6855300ea050410fc4b3000105fe03a80008167005416c8bec815b117410f80b3143602b40c59039207e2a4c29e80230a86219c78e40ad843e02b488d803b07d20764130851306b23dfa059c145043e02b401d818921d6444488d82eb0076091c80c9117084605fc88f8f3b0aa6008c26d88551efd017e89980b300bd087e111803b043e031c15787b3118a093c1ab833319f60ce402f9045207e44fc7f3424f815a00ec8b8910d2086331402f81ef1e6d088e056835f018e07643d99171221a331479b83590046136c7bd421f815a438c87390ed05d60ebc87241bb9e3a08e47ac40fd922a23a2056c03b0152076406381a9062201bc038800124463d9c1df8e5707063b1c28940a98bda00ea046c27d0159019601780a914fd00ee032803b1f4a03f44ea8a67011a01547ec8f0f1fae3e547c3833f03763ec41338cce837700ec2d080fd80ca03f401d80451fb23e947e88fb104d2031c3d98d4300aa3e5207ec065007603f40228fd881fb019401d82231fae3f447ea871f00ca3f6c18085771b01019607e803b00ca06ea07ec21f0076011407e81d1222209a41f4911a81fb00ec02281d10076087c0228247049e04f407e424f849e410c262903e849f088c123813d048e000469783ad091e13242a0421f807611740328045219e) (ReplayFast.packedGroup 6 0xdd419b9223100e3ae43dd836b02b216441aa8213031d04fe00b85ba80a701fc01286c904ae11740188053205601340f490a91e4a42147f790a702ea42840a78017040a16ec2738001214a150c0bb875503b20c142a087ed236a177409f81990e9d053e0128299077e488c400834106ae179c1a181b703c2053c3fc81d883d301fc36490a903d23c92029cac500a60c84026405388ba01fc029800084af01fc3648c4303e2095c1ab8255a1523c948538fef04aa40aa12bc02705fa01fc9118257184e162c8f742d1809a0a66190800084930b8479242238b0e2ba2102c01709ce15740bb85410bd237340e4c4d50c4905de2cc81770b51009601290a282fb128c0004025804a427207dc42b06ce096a012c0fb004a05f40e4820910c20814619902a840b11741c6902b214a310c2c08031210a14d4396829911510726911835706ee11748158031210a160415588a304921cb4852417da0561604853817d04121e2a0bec3bf2152102c19b40fb804a117407d844302f903ee0e4820501f6000485491a3214d03ee03f83bf03fe13ec0db85dd0c2221842f5863701f64292102c4e52152429c2bf88a3214a03ec00082091dce1e3445483ad1216088c19b40fba446200407d82d106e20c745bb41c99f4a0f3c5744025a146424c012909c8127161c0e4402581260c4c03f86c9004a024c2c090851e4a10f4104922306ae0f1a0f4d085040a3fba049c0250126310c1bb838d244608246194093804a07a403f809283d311740a285af214e1604074838d067a42a42ee82090ee21a142078d0e812723cc79290a70b0242a47f78391012500968158025060607a2189c45d076a00c20f4c45d02fb02740184025860640ac012807f0625009601290a680a70efc56281ff00a606dc3088343066900960f4857f119a2b1485487711ec63fbc842817d004a3154852417d800208240be43038606110c8154303a0560c0c037835c860700ac006801703e20c0c1e7c57f214d0f361f68bd4878f2e8415543c5810223ca1dac3b521090ede14d82ca876b0aac14d8fa4871f01c4421438d89da3e921aec07f214e15fc1ae430386060d761278fa4867b1efc7d2432180e63d8a189d0a703d315fc7d290a903d24212181cfa500e23d8a176c48105990b8624182cd855644dc2328d4112d10a7e0138c43214e161c494888911ae0a7a15ac53f1a3e1502150c3df036d0a7e0d1835716190a6614f83da85230084584425b96ee0cca127c4ed0f59088e1ab81fa8433120c0a842158a4a29f407d4177895a05da102c5870521080e58489470aa20ddc21b8d0307b5014e2aa81ff00fa297c1ec84530cce312402941fb8afe068a0b7c33302de0f6a0f5c013096a073428c8c4d0e62358a012c02506ae1c24489891511161ecc6708466804b00940ff83330fc605a41a58d4c83d313b4175887e83af13b423641d189da356a0c5c073056105be19c871d0dc1015e0388308809f178c1e94031a10a00c484b90a302de14b402790930412015c409404fa14605bc000909f009e3c94009818b105e3e920c5c16f01eb0c8c000404f891209bc0278fa500fe062c07a8fee831740ac562914d1ec601cc2b7416fa13e05bc84984811096429c1df819f03f640aa0b7d09f010205bc7928013105e23347d28457205505be244826f060e42820adc4ed00ea23c20a8c54712d100c68428031212e427c85180971f4a01f40a8909309020efc91190a106ae1b040ad8f25228a3d8c66a844510f20b04897829882b729cc662415180fa1b24792848904de488c8508357192639e4662409789460d6a018d085212e428c84e800100623e9427682eb03be40ac13d90a702b642a2018d0970002428c84f8031212612040a882a3097e3c9413790a9012e40ac09290a70222062a04bcf2504de12040a28f25012e3fba0a8c481228a05bc7b140318002428c84f80311e4a05447b18ac520563c9415581d11fdd0546039815083a31f0c6de4097812e1f920d0c48112d1062e3b88c5282df01cc09e404f89da0bac027416186d20e3a0a8c26f09121c2c5ee8a2f11c21acc344413d859225dc8a98a38826b12246c341298fde3a0a090c3b71c69029e1db82be8077029c01d4113a2c22c4a081d0931fde03c62a383fe81df151c70440b181022332053c81716ae1c3c20c40a180fa00dc07d847902060814077407789860132034c43b1dcd016686491a50145015e2a38fee807700dc40b84ab1db246845ab828f195e0584094856a806f062c01d8029152600ec0148037233a015c034807f001a006402c813d000201340398f671ec600f47824059859a360202bc03b005200dc63a84a10ac21574532842700ae16ac2394037807600a401b85f51522165c201866700fe016403b8cf302a2093a03bc059007600dc0148a910806199c2cb80a101e2029c8758f3b219e05bc8534059807601fc01b80a108ba00cc6788b7500b20f8400090eb214e40642ab8223222d00de089803700ee028405890ea822700dc0f580770142044c0a890ce822707ac166908f200242fc86a8a6121b900de01d802900fe00340f5807701422dd400880370642000487590a7223e40640f48f7e81633cec8889047223e0ad480c4077807600a4058807f03d6003408982cd00360c8403b86670ac60f0c7624113884602361a8833519f6))) (q (ReplayFast.packedGroup 6 0xac00980e5004200d422e921b034a000429d8fd919523f6a065cfd10c8e3c3a015c03508ba00ac020c377034a0db419b880707720a22015c035008200ac7ec409b8b2a3dfa015d11b15d201341e3807100561fd47bf4041806a010404d88d10a8615fc425847b1fb63f5422983010e3a313204dc03501960764026888b00e2074202bcae91e6d010601a80571fb23cec02680412221015e01a80571fa2089478740578afe032c02b80711e0a01047bb4057849e25dc1d18f36806b015c7e180571f7a038c15c8057006a3f3c7ca80e31fb2038c12b802f0136160c0b888ad0a6a17747ed8ee700023f4c7e88fd50d0a1b041ca877118f234aa056c63b0421015e05690ef00ae02b412483772446000403a90fb21be0ddc91183930896001419b892f21ee273c8794249a1ea43ec124833188aa40ea124d0f90ee2160c3c5824909460e4a181c58321ee31548054057815a015c0d290de80af02b486f80ad21de02b4181805721f10c0e06380210026486c188800080af02b487d80c71056076487a90f11e5e015c138892700f643cc16083af05c610cc90a839280af015c7b940ad805e2c2405682b921c20c0c81c81d9015608b40004303a1d643b42c190e7094a06ac1ab828d08a2364a15cc02f18ca127c63e83030c7a2b4408788a10b5902b6056837714d2364c017850b05f60ae4198896116ee3a948928e94815b0edc05690e087c30b8c1ecc2c1242902b687580ad21ce439487183d9207102b62c190e721ca438c05684a4876f00bc1db83e107d7440c88481ab055e031c1309161062208c4117800106720b0490e825124290ede01783b707c3013403a80710002246c7bf43b7805e0f8402680750002246c1db43e1806a0f841f54035805e277c055837505ea00d45348c0b08c10fae063882b03b200bc1f5801724360eac00043eba09206ac13090410e4a3d621f0c0c7005e160c188804d000201c448d8f811eee3de4056833a87b30dd41ca43d79102223457341d19ef607447bf43cf858e11121e3c5810afe411a1dbc0711ef50ed639686ef17ae0fc21d1c48922190e46127911c871b410c0e890468417120c0ec888b0f920dac6048465208615dc1054389909607640268483111601c40e88f7b21ce032e00b81668083076444587c904e2122402080cb08c50df6276911886d713b462540c389da030a1b3c48904e20c1a1b1cf3d090643b21aec07506b90d7e12f80351296063c32e85cf14ad0d76127911a867b163c60e432187ee2ff218ecf73058e43ca18cc51503510c4e138849103b2031c15792351056230c6064303805e00dc63e8c6514e247a2012c0251fe50b46265831883ff07fc0db429f87ae34a214cc02521450926384890b055508868208f59106e40fa104c025215507c601290948227044c5fe41c5804a42ca0ddc2c1054d05660f8815900fe0bf401387e1136a32cc1b7858b03da0ecc19a83dd057d047e5ab90fe80c7047c0078062832f0d8c1b78365027105262c39189071104e620a818c8243167c34c411997de1022087c56708a5040e336873109622ab202ac1190a7d0096012824900aa427204bc583037613840e2405580aa025c000853b1f49015604b82090442040c04b80c50412000401490a91fde0154815810f214e37e463b805f043a0f4c852841f160a0b42087c35f0b060a7c7734055958a0a6402a4103818a040c8428c4305fa277c0904103812e0314842802901c60bf422f805f13be14e45d48c650b9a19a204bc10f012e04e40628029020504e6062810f0272025e04b8fa4827342a4014919d0292171404083bf1e4a3fbc8158303214e0cd402f9223164e0d5c0c0813904de427c29c8ba9032e1802181c35f00c1052604083bf03fe3b840db83df1781043e062810f210a00bc58480ab02433fbc84990a705be40aa087c10f210902ae1df80aa821f03140178b0902b242a404088f312363e9479290a71ec61dc4038810f0746048446b814885bf151c432429f9c2e068a102c5e30409095e01791bf178d09562a38866849300dc84b42219fde146c8494205a2f6203441f41bf818e0b8c70641778a863a0a090c4e505be0df40f081210c6e17aa090c081024206fa0a4c2cb0f4e00bc68c8c6508f6427c0a484c0818b014c84b40a58c2217aa029c0252145000e3aa8002806301fc8a683bf100207fc59384fb036e179c1a183df07f60292012c45d018a00c41da845d018a00c40298025212642a40bb8205167e088414c91450491088685083bf2446200459383730672065c852875500063fba0cbc34f07f648541108196840b40ac8428093214d05de012817705c2031c79291450532079207dc41b01f505de03f83bf100207fc27d81b70bce1bec12440c580a603141028fa500ea05dc00090a704470ddc911420580a60314849838d1f4a05dc85384311932427a0bbcb35044640aa062c0c51886429c84990a9166a40ac2c3829f107a35b20acc2fd2446200490a836f044226d2029c05302b200940bb8fa500ea01c40008f63027e06620bbc02500de23cc22e8177029e09547d2835700ea07a69118000833302041df8801164e166a0acc45d02b200c40299085076e3e920acc45d02b205de218829108d505660298159071a429c4aa902a82b300940928053029e42a4842838d1f4a17dc853414f9286) (q (ReplayFast.packedGroup 6 0xd2402a82d900f6144c3fa886d008e0c9c0f68b1f07720bfc1c14203802a05ac16c807b069a003405e8055145a275a02acbd900a902ae29f8b71015507a67f183cb1fc103f60f682dd01f9078e5a481b883ab1d545e5817083a30eec19b41b38aa61b920d7c49f176d06ae00c85ba834b1fac8b2417f81020ef20bbc11f0efd053e0638149823e001209cc2d304820c6c15f411f8986000208ecf4b00763f42087c5731fa1043616e824081ff01fc8ab40f9a1fa0fa47e240eb86660e1c19a40e38556038c0b840e587ca0cba071c8ad226e357a06ac24304820ce41608182814300a405040cd809203aa065c03714e1032601b8ade818719b410a40ab806e0ad2031c01d00c5026e33383c2812f06bc005404982b2002a01dc88707ad00ae42383d68037161c0bf8b3680170a64015837700160cdc57f804900361c742bb8291006e3f0c21880ca8057025c055801b0016025c01d8f971f3200ac7cd403b8016006c01d8fbd028a026c7ec80370b0e2c0c445817105c220f415288d71e1e03e41478b5706ae052204dc00b0036025c01b8fcb1f923f34015d223082600aa04bc00b000200ec00d8097009a130c7de846f05c23c3a01dc03b0036002c0a78f948077051400d800b012e3f647e98fd50b0e3f6c3b8833b055a0d5c8da833724460eb401d874d0eaa3f5a04bc0371f8501b6336809509be043a01dc0370075006e03680ab003500d61ba83370a8206d43dd401b806a410c00d800b00da2ba42bb802b8a8217a429e860b077e488c4008081012e0dbc49e8b77005606da04bc3bf244620040408b27127a0a841aa403b960e08f465640358036002c01a8377007607a4024857706ee0cdc1d6829100ea0d1c188824f0bba220429f854312763cda01dc035044600ea024c377066e086c2a0403b801600d41bb801b0002012403a85990aee0ddc19b8b09000e251c218811d07c616ec0714035828a006c005809701360efc911880101022c9c1b78589006a15dc2a085e9127a00ec0db409b801600dc074809700363aec000835d0aee14f42a085dd0222078c1a383ad066a0bcc891911b09da30943a28c22812f006c2c3806d167e2c0c44587f9054a488c06a8ca680db006c665800080cb31e4342403b87be07b4015c6630685006e00580370366006c0058037005643e44a3855106ee0a441ed83391e5e1c741d28a47085e43c2015c00b006e43d487d82af018e4584188800103b21fb401b880124460ce41ab823306760c742bb846f0a7a402c0bb8f2e8037006c005803721be053c81d401b801600dc00d90df040643e200dc00b006e437c87a90fb006e076406387ed062200044009223078a0ce41ab8f2f0676402c2bb8d3f1d05002e00d800b1f9d006e00d800b0056110c81e402b801600ec883401b801600ac00d803b220e440c1bb84ed2446000403a806d193223c417190ff090632bc798403b803600ac005803b207a440c1ba84ed08520f2408f8f308077006c00580e48037002c877800b003600bc58491068037002c1f590ee801700ec0058fdb00363e542218fd90156074200dc03b001600ac00d8fd905223c3c6368f868037002c00d802a8077002c01d8fc31f2a00bc599403b801600ac7e1802f16123f6400dc2df1f0d002e005802b0036110c148803b04163c7201dc02b0016006c1bb8337052210fc1d6803b1156015e1df8000807744741b1922302b6000200dc00b003600ac01d90470156152c000403b8b0200d6574911a8037006c00586f9006a000405582ab226e0e3201ac57f0069006e015800b0afe006c02b80210076019465782f5032e0ba4451837c80cb15fc574910d182a405201dc57f000200d603a80c90721006e1c4800b8016006c148846f0135006e005801b006a40ec22190f8806b00bc5848065208d006e005801b21f20ddc19b9223075a00041c983468037006c017802b161208441b2836f1e7603341df911705a23dfc33181ed031a3bc46b480c2803700ac0178b091e7600bc58491110626445a005c00b0056006c01d8b57195e0dd41b2836f05ea16d40c68aa92075006e005802b003600ac23780211666088200dc46f0b0601343ad80710a8e3d52005c00b003600d41984065805e0dd4055835e806b084437c836f06ea4124821904103560abc130810d04a24584392822f07663d64160807b057d006e005802b00363cbc879831321e1006e015843f005e01942bb801b14d20fcc1548961243a033200dc35706ea17cc0ea8313207d002e01a802b0b060894181801b0016025c1998337100e0d2c2da83b901fe07b204bc58306ae0dbc1b2832500020efc09c80970cc6145200dc43f034a0d5c1928001077e006c90d41a584ba069412f42258b0610fc017821106ae0c9400083bf2436089400dc1970cc6006a112c5830df235a4685852b155908466c98a69034b0a3422840c384a229ba01ac583005600d4017875b0a8e402a01ac583161a0d5c192800110020ce40ea80c70eb620ac2a38bfd202100ae01590e100563ef40d2802b006a0ddc2219223000201d487380c3207107466548000834b00d401581d1034a02ac81c41d180a2000403a826d21d506962c08ae921cd038e12790e6808315dc617402b805600d47e7845d0082038c0d280ab2079069688380e583b2222c64e910281c70004896804c8057) (ReplayFast.packedGroup 6 0x1e6c528854d046608c416082c5058609947c284652256119c28382e30d6a18bc15f886900f636c20d4c543020d069619c81d4833b002c1428fd100160984141830709123c3a0cdc8771f79045e13e8b0906ee251c5da84f9066e103408b83e280f301e46354189833a01220c3d0cd218e42dc86788712185061613490fe812f0a0c37380110486025c1cc82fd03f1033e5e28ed5019e14220c1cc071ff104e60bb81391fb6444c262911c82ef299c79e803d027105b613b8ba90da210ac39e8c0f074d052e86390cd0a92052a027c019009d055e79782352075052e19f8d33180d02c600980b101c640da061c56502f60e3c0008fb10b0a030a0a1d16103cd04e600281c4826709a45984131867a32ea048c0911e3104be24e8e710741043613384831696111c2a1853d0aee47744948357110632c4199410b84d20f5c4158b46818718d410e85b101860a1a083c33f03a9040e19b83350e1e0d3c1f886ee81fb0ce406840f98e5e157c37740ed87f6042a072c03700322bb424f8185197a159c0768aeb0b5a04bc8d940dd920612e2069c0a321e503462a181d4816702cc0ea40bd8206127c6b1409f802a0432048d1451f0d013e1a8864d009e0912002c005012200ee01d835119f60cd41dc83b303da47d439b80dd0c5902460028351100205ac27c836119f60cd4004835707720ecc048831702c207b416982bb04c2162c08f849c81230d4419a8cfb0ba603743b686651601022e00c88e502ae013e23b83a91ded010e32d863b03ee068a015c20301150016002804300a200ac047804f0001023e06388870001010e0288090800b010c0a180050a260b6c13080fd077213c41c14005808600ac002808b86f6023c2ed40438086014603d82db05b200546938513040602f419381ed07722e941c140438086022c01580c70f66027c02880d105c634e491140d1877e08ec90a409f8056027c028c05103b206a4409852f1911027e1df80810bb604e4047c2db077e488c593878e811700ac123801901160b6403d851302d6349c16d814b040606245e18293017a04cc1dc83fb0705022e00c80d310ee239469d8261069a022c14981ed0772122a045c02b0032022c06988e510ee091c682831b064e1074055834d008e068c1308d3b013e02dc1ab80d1011e083c62040d181ca013204fc02b0032022c06988e5048e21dc682841d06361e2419380ab069a011c0d18d3b01a2098405b835701f2041c047820f02da33bc04f4107841a0134083811e81f3104427b40e580de047c014818681a700ac00c808b01560b5c02381a3000b031c002800100e6013a068cbaf031e176422d409f9d96144422c40438056438401580190086027c098818902ee00ac08e90ee813f091c04f814b02d5027e01580430032091c04580e502ae239423b82610336106c1cd90ef013e00b4069409fa43a08340a780d100fe027a072c02b0032010c072818310ee098405b8357066e0af4006914d005a03e20c1c34d01ca0d240c141a3877e068a072c02b0086091c07288771a0a0c6c90a90ef029e01fc014858a834702040de40e580563cc487f8349069a0b4c0f683b9018e1ecc6628357066d010e00c802b008604c40c480e502ef05ac28982d900f60d345e18203077202f41c182ff22a1039600c8043026205dc0ab88e505260b5c0f683b904c203920c4c66d095a358a0c1c2d3056607b41b8833682ef0d3402180190262060c43b829303da0ee419b8407080a176c15f807f02ed060e015801906720b040b888d9220a44040c19108808700ac021414b869a006428982d900f6341419382030179010e79890ff055644dc15788c3018e1ecc3e5848904de062466284b917aa118c02183570aee121c359817302963f741cb904a8317178c0004143869234c2098c349052e090a08ec0cb00322bb46868cbc809f3dd47c08f7d009e3d52055cb670bd5022e04580ed08b5011e6a38d7508b500ae023802b012302441df85db24462c9c0ee835703da0b4c0df921481230d345e0402b800200ac00c89c306720d84023809109ce150c08e4091805600644e18339008e024400c84e70a86270c19c80aa8123139c2a181d50121047680b80451ef902ae80d80451f0102467bc9013008b06940c5403b85a60a4c15d402b800200ac0238045006e3dca015c03b008e02441088011105e07bc87480ab1f1600ac81040aba1d202ac0a18481221d02ae7c1802b1e99024604881ef0155024601d811d0386068c80b80910261070e02390091ea604c403984d6823b00ec08e81a3028605ec241883502623ce20d1c0471efa3e047828f7b06a204c419a883510620eb444591b5125215dc2a08cbb0bba20fc7bf413199f60d441ab833505b609341dc826105760b4c5d38ef6823b011c297870b05960ac448a87eb21d243b47b890e71e5a33ec09883570aee2e840d19039053a43aa01dc0470422082c36a80ab0386082c2a980470422004441786d50156047410a88550076442a055c037233e0dec1a6834903da0ee419b837106e60bdc11e80aa8387070c7aa421585ee352c7bb42118416011c02282e11e09082e02380451ee1070e01d9010828701cc0c589770fd615dc098c1c30a7a15042a185dd028604c41c24047808e080e03c8015077e0b6c6939223070604e420281ec808f005410189c3069a)))) (q (q (ReplayFast.packedGroup 6 0x4467d880711ece432c8a28fb1006e430c074903702be0bb457490c70aee161c084ccbb219d03a608b8235024a433c063845d087e3d9c44380010062432c07481090222085c26e8fb109da33da0afd0cd1ff21e6c8644117822e00fc862411785c23ca201fc03f1e510456794815f1ff102ee8d280ba820f469443240bb804610fc0a684db042d02d62a3840080bb02d47b3401f803e012c866805d000e30e47fc857718a9017600f852d0179007e02e90371e52431c00f81172191007e868852d2192041c8654011a18e004400c8115009e0d848bc90c5219a007c0b888ad0306433c0cf8ff902ea32140008577036202ea0c1d0c303064312008d0c7216e061c866836100223fe479481a904aa43120d4d0b7006e0b848614187a16e431c0c390c5006e430c58184810ba1061e36a90b7218e15140d483170802061a0d4c3390796433c02e81a12185045600c8361219a049408a41a5a18e00d40264175a19a06440a990c501720f4a0a9c06d2191022e8648547216e150c04181430116421416381530026116c22c852109be186424286f482a742148638f29054609c41f382a681170d440f7808a828f2344867875b0b0240dc1bc831719f6051a0a1c153219a15240a14153809a00ee86480730002200401d8147867212548424143a1922cfc039800121a2069440041378b2a3ec2093c05d206d03f61b981d081a3034481b90c31f6201c47b391a5219608d427688fb1e5102ce05990c881a33ec486191a51622432a001c06d216e00dc861855300060ce419f908502be25a47948481233e431a001c06d000642da036d0d100da00641b080fd219901b684290d1026e01b48668ff9067e0a9c0ea82c70a86049a061c0d118c101b601b90c30aca2c1c6568213027e16142bb8f291ece01b40a390c7076a030c5814137806e430c0a190cd195a04dc14a41439ff20cfc86880c703aa20ac2a18d53024f139c00b8f6681fb00644e180fd09cd045e7b38b13009a458401a81f32109041e7fc8017210a431408b8106817b06bc05e411781c6023486181af2199041e00b90851e52431c19081d906ce0ce4861880122ba00041d58fb0809f431c02790cd020e432a08ac9c304f2433a083d0c9055a235415588cb0d8243443aa838b17161aa205ad1451f6100fe10c8ff8806b3d9c0398001006a431401f802b1e5100d67b380711f6201cc0008035216e00dc17690c2806b00dc8618c351e52122486880190356236c7fc90cd219240dc5fd81d911b21f248988034807f3d9c039800100e23ec408390b70032236c864903702e20ab40ec87eb11aa1f248658ff902ea02d41608ded098e021401f8dac820f12448d28968815b06f405681b681ab430c05bc4ed2195025620281d0811b1524083403580320352007c037006a023413d80b71f62001414c80951fae1cb41ed83b519760dcc2a185630abe159453285990a6e31e410e868500023ef47e9885d1f863d2c0868f0f001e016c0c640959fa63f6c01a808d012a02dc7d88005053200f47878c6103523e1a04ac035011a025405bc00b050a045a04ac0350cf63ec40e18005066a0ccc14c83ad06ae3f6c3aa81bf055e0ab415580b711c646d4897826304561d3489581cb0d520fe428786b1109a07d2046cfd5006a025408a8fb1011a00dc7ed8fd91f8608d40498f94811b023401a8095022a3ec400281d91e9606641454115868a002a046c09503de0a640468fd31e96076415782c702f6458406fc21f0465023604a81ef0532023403d8235001e0cd405f83390762033e0dd82be801f003c03d83b307720efc1f880cf05aa049a067c1ed23ea096a04ac095019e3ec204dc565195a2c1c25686ef0136037a04ac035006e002c13e808d050a048408a8983012a149c25e8d1d10ed045660783f50e79033e00281150531010640081c0806b01047d88035013f001414c803d055e050c7884035813e01047d88005053200d41098fd7055e458474781e71f11027e0208fb1000a0a641348fd08083002c275804106ee0f6a020c00b006a00644e1834d0672139c2a1808d1fae09f401b81e300820dd41b7827f013e033c0d64041801600d400c89c309ce0cdc13e8153008106b600580350032270c2738041975e150c19c808d1fae07a40ea82af1fbe23143f38b531e263e341e68e830aee2eec7cc4035835a3ec4005827d011a3f5c0e281dd06660cdc0a9803515e20b844b485531e0d00d60d68fb103ba0cdc005827d0666054c0e284eb1f7e3c2c1e68041006907760d68fb10bca002a0e2c1ad1f6202347eb80371f763f347e381c506ae0ddc7e5839f0ee23f220e2c08d1fae002c13e803706660cdc0a983391e1a3e142488553134e19bc4408fcb0fde110c7418f92811b023400541ad806e001414c81ad1f7635647e341ad800a0a647e8810b1f79040e6568565077e040a067c27d0506008406781ac806b3f047df8489079a2cdc2bb8f91006a3aec3dd41c386723f6c0dfc0371f62001414c875503b2075415780c7055a00f44458543118a1ecc8da853f0a7a1b842ee85770b7e0dfc3a583ad07de0cdc1ab81bf1f761194126912b086a119c283849904c61ad4178888e837f07542a1853d0a7e17741bf83ad066e0d5c3aa82ad236a1d2c1f782af118a1b842df87930aee031c3d9916103b2222c01b80050532) (q (ReplayFast.packedGroup 6 0xfa201ac003005e0bac0028025073a3c62017c00f00f61b24013cf19000600140128021807a000a00cc003000a073c012401581e614f2006c3150ac6478a001c04d00060124001816300de00843738019002a144c0b591c1001a2e6c12981ed07720e0a00cc0030032056408f40218032000c1408d27136a047a00cc00302c601bc00c82850a26008416b82e5004e07b417d8259080e0302013c03519f246b44c140218006006414289b502c601bc11f805919fa44d443b89c906160e640f6835307be06dc05681bd040231e417781211b32199c3368b2f0bd50066001816300de00fc0138019000e00840178b1f03a6016469381ec80b30bec0bf402f8032000c010802f007e009c02c80711ef63ddc78281351ee501667e88f4b1fa63f547e1819d109e066a00cc003007e25c4001806f17c600fc013816300f2003400c805905c60bec0f683c100da0abc8a9805d00e23f447e98f0f1f7a132c14f405d9b4e3dec7bc8f4b1eee368c7828f551ee20c3407b848d0b6612a427484ef0eee153c13a827310d1016602e817f03d9009e0b1802705fa01744b8842c807f000c02c803f046e26d202cc00305b2025c0b186cf05ae0b04096805880db06547ed405980da01c47bd8f791eee3c1417381d9098e222c02c84ff06d60c6401b802f1eea03bc7aa40599b5a016423d8d871ee501b67e88f4b1fa63f5436082e70996021c0428fbd15f200640234041877e010427d806109ea029201ac281006901a603e80da80bb020402e4067802e0722030c07d03fd002e005819880bb0b5c0534059831202a444e405181ba30b2027c58100d1010601480370142064c23a84790a5215d201fc027241900ee0028354806b33e434b402b87ba0f543cb401f803e040c01a401f8056007a01ac02b0aca14fc29e8635042600dc13582950be2071c36c402b8aca01041a7853d005619942e6876d0ddd00ae01a802b00820d2c2b2853f0bba14f431a8577027e084c21b80370b62063c01f833702d20eb40f081b5052a000423d8b890076069c40482b6807f010421b85650a7a00d4015853f0c6a00dc2d8834b027e0d3c76d8559065a05940db80010be200dc62480ed00ed00ee0398f72806b06ac2b2853f0a7a10dc01b8b0900160be44508197047900ae0d58213015e1cb404d401f8aca00dc29e853f0c6a3b1401585b101f6134400f402b8aca14f42e6801f8de60d3c1f84011a42a110434c40038022431401b90c3003e42dc01d90850006431c0158115219a170c01a85fe805700448628037218600ec8428003003e42dc86384810056000402e813c80770044862801f016e42da00fc01102a64312008c03b216e3fe400f90850006006400880d5206e43342a480e321861d6c2c190cf01ae013a00fc03b216e3fe400f90c3007e431c02880b902863d9a028c01f21863fe48668549067e234486781b90eb61c742bb85810e320de481b403f803e430c7fc867b007e43340a58549067e433c063875b0fde20ac2bb858102822ff481b81731e520de4033403f803e430c01d90b71ff202e47b3808b028e432200fc03b216e3fe400f90c7007e0cfc86680b901623d9c7948271055e458439290c8807f007c863803b216e00fc86680b102263ca201fc01f218e00ec85b8ff90a9219241e58f29219e321c093401f845200ec85b8a67003e433c01f851f18723d9c2bb8051092a4322028c3390666432c20590d0807f00ec85b8a670452007c8678f291ff2001c0168029137240dc2a1858300c226c201dc059000642148d2803b007e43347fc833f00a201b47948e83188e1fac3f68827120a08cc0d986a5219101b605d803a807f00ec8d2805900064214074803f021100ee026805900064214861815f022e03448a2803b1ecd016686381d9246a3fe42a3843900b23ca4861802307fd01660d090c680a302d481b4003800643140368f6700a2016485b405180da3d9c02880e5218501460368f670006041c86240038006054c85b400380060144866406d80da044485b406d8172432403690cd218a3fe42a480b901664332088c0030b864332028c037218606ac85b81ef022d000e7fc8051218a432400190d08213100481b410782863fe2028cff92192151c02880a31ecd039604180e5023903560d280b9820e431c05c80d4820f054c86285c30172430c00b816701c6433c04e903681ab430c0a990c5002e02c4794848901c60aac81b9137158a118c06a8fb0817302c47948ff9006e431400b915d0b86007c867804d00c33ec401b90c500de01d40068001005a488c86890cb206e0d5c03040b1817202c411c90c28173004c2dd90c50172430c0ec80e3206e339446640b99ece004c2dd90c509421ed463a86130a86159c3ad85770a0a109c09b40b182a6431400980b10002432c05c854308b211ec0ad882f1f6102e686280b9102503a601b80bb218902ce05990d0807f0514083803f01d1041e81b8107219d03a68618037218a05847948229087e3fe42a38c3f218e2c5423d84a7088e15b4440833902510176039807500b902de01b90c3022e00dc86190cb016e45147b380e9218e120486486c1079d03a605b8037218603a40af91451ece01fc114843f011e488c1df8181164e0d041c08119076902de01b90c301d240dc0af90cb1f6202dc0888c99049e255486385770211) (ReplayFast.packedGroup 6 0x3cba00ec00b21de007400181d921be00c401b8035115e1fb400c81510a8e14cc8c090fb1d66055c87a8fc302ba1d6c2ef85e10af20fa42868132806f00748a28f2f006b000c01e8031800a425a00ed0df00160074877401f9ee60d647e1401d9ee6402c2a380d28037000c00ac01500163cc4877800b000a427403f86c921c245147ba9107011e073c1df90ff003640f403081fd1dc10056002801d003e00c486f90931d363a5c00a403180fe00143648f2f1ae635bc792801583b2073c00a401f803a007c0ec88af006200641df85470a6635242ee84fb207500c600581d9115e0e4c299900a803f2b8c00c401d9e7601fc8a286c921d643e47bf90190a8e023c3ad8813077e316c1e340158afe222c4578d1108ce45cc29a85bd0a0e188c2fc8c8c801f2004911833906ae08cc1f0881e801b3af4187400b8072000c0028053002a008400e800b1e7a3cb478c833f01ce3cd416381d51e0a150c00b84e6801700740059007002a039c00a801d0006002c876817111b2007c01c90e7012643ac87282c70eaa3dc40b7914506ae0d6c007400b801a000c0028013105e003c00580f4803f007c017c1cf0005007e00e8021000600e400f8f3d1e5a3c7409282ab03b23cdc79d87a703ae003c562803105163c1200fc01d002a00340018005006a0cfc017801f000200c4005402fa09240e481f80c32081007e01c8003046a0c8c3bf800f00de1b24297401d803a00542a9833f000600e408580051a6a0b3407382070f3605340dc826104c611ec23e83d10c0a1c7416780830d36313a00ec035002b000c0068005002a2004911833906ae445466d8f390016451424a8f7c802b000c000800d002a00f479c4015801a00e40ec884902f6003c8a28f7c801b000c01c801f018e076401e882b03ce00348768f3d222634d4166802f04c211ec7c08037051500360018039018e20ac0f382ab0f4e00f40ec800d202200748888015001e075c886401580fe15cc022817b00ad003615587a7000600f40ec801f0072006400e800d21ce43ac796809303ae40e4007823500620a2c7b8400d800600e469a82cd04c211ec00687370d35003600180391a6a0984166847b006e0004191800f018e079403780450766221c00a82ab121600f41f8804906661bc400686f506ae1c742a18705029a1dc42638f370a023dea024c003007234d413082cd08f600dc0008323001e031c0f2806f008a0ecc1dc81ed00aa221c00a8339054e0b0434d86990e3a1bac365832b0a7a14fc25d857706023dea022c335164e0ce41a783fb019d00de1df880124462c9c19c834f054e00461608010802b006400e8003007a0aac01c911b1e7600dc00083bf05362c9c0078031002900de06380030646221c00791451efd005600e80030072007c875810b2222446c0868f3b048e03ac2b88339002a000c911804906ae2ae200ad047006e000400a81df001e150c8a280451efd01260018005048e0efc0409223017e02540c0921500c60b0400782330536208a00ec01f000600e409281610ae2007400083bf1002488c2c280fd119e063419c834f06ae0fc458c8cd919b603e4130821d00921b2c0bc4049806e4434871910b1e6604ac035847b1462043c17580e110ad0076092801f0072000c0c8801d025e01cc03a800f009201640288573021a438a028c10b21ce40e479690e50d82014202cc075001e01cc0199145021e042c297404982c2000c00282470e5a32ec1ed857706ae0dcc0ed8cd908f60ce458a81230669007601b8003003e09841348267009201cc03a800f021e04c43968b1d02f232ec00e83db096e1b4418f832b0b3213dc59c40498006099c1348261024a00e416487cd00b2443481f8f330092077c8a2800e80b32c744f48cba8093064400f90e31eee26cc04c910a807300dc0018005212e43d401c803d1e5e4514007832302fa0d6a01cc03721e63dcc01b8003000a425c163900b018e039c3e9882b21ee08cc00f833921be20042659147000100be001852d21da442401b90fb005e0aac176911305364472017d1451fb5009e2a3818b102500961d68204803300bc01380190006001401290112036405415782ab22c2008478c8049201600e414d9019012207ac7aa8227200e08cc259808e8093406c0b888ad055e458440b82390aee089c77380de8073000c0b888d7060a211404981d7195207ec7f38f8700020d5c11a8038807f0da439983da805f403c013c027006a00bc00c90111e32405c80c8cbb053a1cb40b083b50b32163c1ed85710ac608741b9805b03da0ecc0c64027806a00bc0138003000a009480d9015200e00dc80582ad108a000c0eb901701223d5480982270996028c153811b061d00d601b900b004e401c80a8003000a009436a802f202600d478c8f55228a08d4048800b1fce077c0004035855e458416384cb014608cc36e830e805f000c002802504ce009c01b802f1a6a4012017c02705c2401a013d0150006009c009803e804f00bc00f8003006e001401a8027105e12d40e68c610c26137c291869904c2003c0058c2b0a8215dc0aa900a807f00140128003007a3c6201ac003003200140128f57055e458401a807f0d923c6c5ce901c806b00640ec8f5706b23e22017c019202200bc00f8003000a009401a81cd18c2406c2638543202e404c0e581d50456))) (q (ReplayFast.packedGroup 5 0xc12380090fea005c01680150006001414c8021018e3ccc7878f370f66386200ac00b175202f44dc816d0dd61cdc07540138006001414c824b004200ca004c0150012001c0a78003048e0efc4008013005613f4060847918f2488a00ac00b0006091c0a780811002004c055802b008e068a009c003048e02041df88010056010c0604011801e004c000800b2446200419c83bf164e000c00282090032092c00a834f003e127c15784d922c209840088232803f002c002803d019a136200ac00b000a08241258247019600ec21286d123aa203c01e80148027004c007401b8e1e201c01d8332802b002c066847f1e81004e009800b01fe005c03f86c9000600141048f311eea036488040138016000c7e7800b000a0824881800b00ea0ca424990ff14ce3cc2007c00b0006001400980150532003c00d8001225a00bc00f8027065243fa017c00b1f9d009e165829b003f002c881401b9002488c19c83570006001400f8298801f000c00282990026006c0178fd1001e3f6c0138ca91fb1009e0018fdb000a027401a401b802614ec007c00f0001005600a8003002600140108052802b004c00a807f0d92000c00680050036200491181f106720d5c00fc003018e207c41582e307b208ca00dc003228a01fc364800d000214bc3bf40158036002c0018013000a091c7988f251e7a3c6479a802f011a3ccc0ec8f39015e0274445847b18123c72006c01d003e00540138013001a008c018400d8026002c00c802309b63dd401b86d5001900de0059105009a35c404480e6804f005422e8037228a006c01c8027001604ec001800500023dd4039809d030a04ba013c13b004e023c7c04027804e023c7aa4039802a00dc8a28039001e00040478f59009e3e0201cc00b002a00dc8a28f75001e023a01bc00f007200dc00040398016003c000912d1c4500de06381d9108e0c2408f8fdb046a00d60278f94802b002c7988003000a0a640ec82af246a22bc8b0801508ba35bc6b98f190a8e054429984490eb616dc28685fb0c4222fc44981e7092d003e1579161001d00560098003000a005414c82af22c2031c0078001108e3c3a007c00f000500ce1579161000a0a640f381d9013e08b47904015802a00a4018c0f10031005600180050026014c00180150026000c01781d9115e001400c85471e6639b404e8f1c801b002c15791611eea441488080a30a86003200fc003000a0a6200ec003000a008414c400d89960b1c00691e48027000c00280c5003a00c4009882f006600d40ec8003003e055c7e190f90ab643d201ac00b003a00c4009882f000607ac87a8fc3098a43c2018c003007a) (q (ReplayFast.packedGroup 3 0x1a40808fff1a2d002600e8007001e00347de8f2d0046136c27f804c800f002c007800300220024333865f0bd6001c3fa805f16d604e42bb801303460d0c4004013823e062c2dc40078016005432f86670bd6126c0038029082211c4009806524450056005866d0cbe000c00280cb00960054003802d0c6616b48d940159a6e150c03380cb00be2dac68585770dd614c440081491161002600780110496000c002800901fe00a400b8015093e05dc61c85771752173400f803f0096006a00fc00b00520324020818b087900560078009001e000c002829901fe005c12580030042031c7998f051e6a20ac25740098496) (ReplayFast.packedGroup 2 0x2c0038001001a4382000c007001a43940068007001e0024014800321ce001484990ed007a3cb426d8f710032031c415808d0e4a0b1c87482690466438c19c919b00220cd487580250001004601480ff00fe000c0028247077e20049118b27069e0fec90a8899020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43452 : (runProg 6 (evenMask 217) (s43452,get4 s43452 0) p43452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h73 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s43452 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3436,(R Z7225 u74 74),(R u1 Z13 1)⟩,⟨Z763,Z4301,Z763,Z763⟩,⟨(R u96 Z1601 96),Z5211,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3641,(R (R (R Z7467 u37 37) u101 101) u125 125),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1017,Z4607,Z1017,Z1017⟩,⟨Z1821,Z5543,Z1821,Z1821⟩,⟨Z2647,Z6422,Z2647,Z2647⟩⟩,⟨⟨Z347,Z3843,(R (R (R Z7798 u37 37) u101 101) u118 118),Z347⟩,⟨(R Z1199 u119 119),Z4771,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5811,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3018,Z6704,Z3018,Z3018⟩⟩,⟨⟨Z590,Z4051,Z590,Z590⟩,⟨Z1411,Z5028,Z1411,Z1411⟩,⟨Z2204,(R Z6016 u119 119),Z2204,Z2204⟩,⟨Z3236,(R (R (R Z7015 u37 37) u101 101) u125 125),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z7280 u74 74),(R u65 Z117 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4371,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5284,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6254,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z282,Z3677,(R (R (R Z7541 u37 37) u101 101) u118 118),Z282⟩,⟨Z1037,Z4663,Z1037,Z1037⟩,⟨Z1848,Z5671,Z1848,Z1848⟩,⟨Z2749,Z6544,Z2749,Z2749⟩⟩,⟨⟨Z383,Z3863,(R (R (R Z7816 u37 37) u101 101) u125 125),Z383⟩,⟨(R u96 Z1238 96),Z4849,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z5854,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3066,Z6787,Z3066,Z3066⟩⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,⟨(R u96 Z1450 96),Z5067,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,Z6066,Z2231,Z2231⟩,⟨Z3318,Z7082,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3515,(R (R (R Z7372 u37 37) u101 101) u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z932 u81 81) u114 114),Z4439,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1723,Z5357,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6314,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z298,Z3759,(R Z7596 u125 125),Z298⟩,⟨Z1095,Z4709,Z1095,Z1095⟩,⟨Z1868,Z5723,Z1868,Z1868⟩,⟨Z2841,(R Z6586 u119 119),Z2841,Z2841⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3884,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1328 u25 25),Z4905,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5872,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3104,Z6866,Z3104,Z3104⟩⟩,⟨⟨Z671,Z4183,Z671,Z671⟩,⟨Z1519,Z5128,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R Z6100 u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3351,Z7135,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z187,Z3577,(R Z7406 u118 118),Z187⟩,⟨Z989,Z4535,Z989,Z989⟩,⟨(R Z1786 u51 51),Z5413,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2475 112),Z6351,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3800,(R (R Z7741 u37 37) u101 101),(R Z326 u3 3)⟩,⟨(R Z1147 u118 118),Z4741,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5747,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6624 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z4017,Z548,Z548⟩,⟨(R Z1381 u25 25),Z4947,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2167,Z5974,Z2167,Z2167⟩,⟨Z3181,Z6946,Z3181,Z3181⟩⟩,⟨⟨Z724,Z4239,Z724,Z724⟩,⟨(R u96 Z1558 96),Z5164,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2307,Z6142,Z2307,Z2307⟩,⟨Z3395,(R Z7162 u125 125),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R Z7254 u74 74),(R u65 Z20 65)⟩,⟨Z771,Z4315,Z771,Z771⟩,⟨(R u96 Z1605 96),Z5242,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z257,Z3647,(R Z7496 u118 118),Z257⟩,⟨Z1022,Z4615,Z1022,Z1022⟩,⟨Z1828,Z5583,Z1828,Z1828⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6430 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z351,Z3850,(R (R (R Z7802 u37 37) u101 101) u125 125),Z351⟩,⟨(R u32 Z1209 32),Z4778,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z5815,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6734,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4063,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1419 32),Z5052,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7047 u74 74),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z7307,(R u65 Z127 65)⟩,⟨Z883,Z4389,Z883,Z883⟩,⟨(R u96 Z1651 96),Z5298,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6268,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z286,Z3699,(R (R (R Z7545 u37 37) u101 101) u125 125),Z286⟩,⟨Z1041,Z4673,Z1041,Z1041⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R (R Z2756 u50 50) u53 53),Z6562,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z3869,Z392,Z392⟩,⟨(R u96 Z1245 96),Z4862,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5858,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3077,(R (R Z6810 u37 37) u101 101),Z3077,Z3077⟩⟩,⟨⟨Z647,Z4123,Z647,Z647⟩,⟨(R u96 Z1457 96),Z5071,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2236,(R (R Z6072 u37 37) u101 101),Z2236,Z2236⟩,⟨Z3322,(R Z7090 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z174,Z3533,(R (R (R Z7376 u37 37) u101 101) u125 125),Z174⟩,⟨(R Z958 u51 51),Z4463,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5369,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2456 48),(R (R Z6320 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z303,Z3763,(R (R (R Z7607 u37 37) u101 101) u118 118),Z303⟩,⟨Z1115,Z4717,Z1115,Z1115⟩,⟨Z1941,Z5728,Z1941,Z1941⟩,⟨Z2866,(R Z6598 u125 125),Z2866,Z2866⟩⟩,⟨⟨Z519,Z3975,Z519,Z519⟩,⟨(R u89 Z1335 89),Z4916,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2146,Z5930,Z2146,Z2146⟩,⟨Z3121,Z6888,Z3121,Z3121⟩⟩,⟨⟨Z689,Z4197,Z689,Z689⟩,⟨(R u32 Z1530 32),Z5138,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z6108,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3357,(R Z7141 u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z191,Z3614,(R Z7410 u125 125),Z191⟩,⟨Z993,Z4553,Z993,Z993⟩,⟨Z1796,Z5422,Z1796,Z1796⟩,⟨(R u112 Z2479 112),Z6374,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z331,Z3820,(R (R Z7745 u37 37) u101 101),Z331⟩,⟨Z1165,Z4751,Z1165,Z1165⟩,⟨Z1987,Z5760,Z1987,Z1987⟩,⟨Z2985,Z6646,Z2985,Z2985⟩⟩,⟨⟨(R Z559 u73 73),Z4025,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u89 Z1390 89),Z4981,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2179,Z5992,Z2179,Z2179⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z6966 u118 118),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z738,Z4249,Z738,Z738⟩,⟨(R u32 Z1573 32),Z5184,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,Z6160,Z2334,Z2334⟩,⟨Z3413,(R Z7192 u74 74),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3452,(R (R (R Z7266 u37 37) u74 74) u101 101),(R u65 Z64 65)⟩,⟨Z775,Z4335,Z775,Z775⟩,⟨(R u32 Z1628 32),Z5263,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z6226 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z267,Z3653,(R Z7500 u125 125),Z267⟩,⟨Z1027,Z4629,Z1027,Z1027⟩,⟨Z1834,Z5610,Z1834,Z1834⟩,⟨Z2673,(R Z6446 u125 125),Z2673,Z2673⟩⟩,⟨⟨Z356,Z3855,(R (R Z7806 u37 37) u101 101),Z356⟩,⟨(R u32 Z1216 32),Z4794,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z5828,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3044,Z6742,Z3044,Z3044⟩⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,⟨(R u32 Z1426 32),Z5059,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,Z6038,Z2219,Z2219⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7058,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z139,Z3501,Z7317,Z139⟩,⟨(R (R Z907 u2 2) u50 50),Z4405,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z5306,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R Z6280 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z290,Z3706,(R Z7562 u119 119),Z290⟩,⟨(R u85 Z1076 85),Z4685,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1858,Z5702,Z1858,Z1858⟩,⟨Z2796,(R (R Z6570 u37 37) u101 101),Z2796,Z2796⟩⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4868,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5862,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3086,(R (R Z6856 u37 37) u101 101),Z3086,Z3086⟩⟩,⟨⟨Z658,Z4153,Z658,Z658⟩,⟨(R (R Z1488 u21 21) u25 25),Z5083,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2240,(R Z6085 u119 119),Z2240,Z2240⟩,⟨Z3327,(R (R Z7099 u37 37) u101 101),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z179,Z3539,(R Z7387 u125 125),Z179⟩,⟨Z967,Z4493,Z967,Z967⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨(R u48 Z2462 48),(R Z6332 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z310,Z3769,(R (R (R Z7611 u37 37) u101 101) u125 125),Z310⟩,⟨Z1121,Z4725,Z1121,Z1121⟩,⟨(R Z1948 u37 37),Z5739,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6603 u37 37) u101 101),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3983,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1342 89),Z4927,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2155,Z5954,Z2155,Z2155⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6904 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z4211,Z697,Z697⟩,⟨(R u32 Z1534 32),Z5145,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6118,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3375,(R (R Z7146 u37 37) u101 101),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3618,Z7450,(R u1 Z195 1)⟩,⟨Z1005,Z4575,Z1005,Z1005⟩,⟨(R (R Z1812 u97 97) u115 115),Z5480,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),Z6392,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z336,Z3826,(R (R Z7770 u37 37) u101 101),Z336⟩,⟨(R Z1172 u21 21),Z4757,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2002,Z5785,Z2002,Z2002⟩,⟨(R (R Z2994 u114 114) u121 121),Z6668,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z564 u73 73),Z4033,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1398 89),Z5007,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2186 u74 74),(R (R Z5998 u37 37) u101 101),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3222,(R (R Z6993 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z742,Z4275,Z742,Z742⟩,⟨(R u32 Z1577 32),Z5188,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z6174 u74 74),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3422,(R Z7209 u74 74),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3460,(R (R (R Z7270 u37 37) u74 74) u101 101),(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4355,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5269,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z6238,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3660,(R Z7535 u119 119),(R Z272 u2 2)⟩,⟨Z1031,Z4641,Z1031,Z1031⟩,⟨Z1844,Z5649,Z1844,Z1844⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6538 u37 37) u101 101),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z377,Z3859,(R (R (R Z7812 u37 37) u101 101) u119 119),Z377⟩,⟨(R u96 Z1229 96),Z4817,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5848,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z626,Z4101,Z626,Z626⟩,⟨(R u96 Z1440 96),Z5063,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z6048,Z2227,Z2227⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7066,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3508,(R (R Z7354 u37 37) u101 101),Z160⟩,⟨Z923,Z4417,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5312,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2430 112),Z6294,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z294,Z3737,Z7590,Z294⟩,⟨(R u117 (R u85 Z1083 85) 117),Z4697,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨Z1864,Z5707,Z1864,Z1864⟩,⟨(R (R Z2809 u51 51) u53 53),Z6576,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨Z1307,Z4899,Z1307,Z1307⟩,⟨(R (R Z2130 u97 97) u121 121),Z5868,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3099,(R (R Z6860 u37 37) u101 101),Z3099,Z3099⟩⟩,⟨⟨(R Z666 u73 73),Z4169,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5106,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2248 48),Z6092,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3335,(R Z7106 u125 125),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z183,Z3566,(R Z7396 u125 125),Z183⟩,⟨(R (R Z984 u81 81) u115 115),Z4507,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5389,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),Z6342,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z320,Z3793,(R Z7624 u118 118),Z320⟩,⟨(R u85 Z1127 85),Z4733,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5743,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2959,(R (R (R Z6612 u37 37) u101 101) u118 118),Z2959,Z2959⟩⟩,⟨⟨Z544,Z3999,Z544,Z544⟩,⟨Z1369,Z4939,Z1369,Z1369⟩,⟨Z2159,(R Z5962 u74 74),Z2159,Z2159⟩,⟨Z3167,(R (R Z6924 u37 37) u101 101),Z3167,Z3167⟩⟩,⟨⟨(R Z719 u74 74),Z4223,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1548 96),Z5151,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6134,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3388,(R (R Z7150 u37 37) u101 101),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3633,(R (R (R Z7463 u37 37) u101 101) u118 118),(R u65 Z225 65)⟩,⟨Z1011,Z4587,Z1011,Z1011⟩,⟨(R (R Z1817 u97 97) u115 115),Z5504,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z6416,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z343,Z3830,(R (R Z7774 u37 37) u101 101),Z343⟩,⟨Z1180,Z4764,Z1180,Z1180⟩,⟨(R Z2025 u101 101),Z5803,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2999,(R (R Z6686 u118 118) u125 125),Z2999,Z2999⟩⟩,⟨⟨Z573,Z4043,Z573,Z573⟩,⟨(R u89 Z1402 89),Z5015,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2193,Z6006,Z2193,Z2193⟩,⟨Z3228,(R (R (R Z7011 u37 37) u101 101) u118 118),Z3228,Z3228⟩⟩,⟨⟨Z747,Z4291,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5196,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R Z6194 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,(R (R (R Z7219 u37 37) u74 74) u101 101),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3437,(R (R Z7226 u74 74) u125 125),(R u1 Z14 1)⟩,⟨Z764,Z4303,Z764,Z764⟩,⟨(R u96 Z1602 96),Z5217,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R Z6206 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z247,Z3642,Z7492,Z247⟩,⟨Z1018,Z4609,Z1018,Z1018⟩,⟨Z1822,Z5558,Z1822,Z1822⟩,⟨Z2648,Z6424,Z2648,Z2648⟩⟩,⟨⟨Z348,Z3847,(R (R (R Z7799 u37 37) u101 101) u119 119),Z348⟩,⟨Z1201,Z4774,Z1201,Z1201⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6710 u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z4053,Z591,Z591⟩,⟨Z1413,Z5041,Z1413,Z1413⟩,⟨Z2205,Z6020,Z2205,Z2205⟩,⟨(R (R Z3258 u119 119) u125 125),Z7024,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R Z7281 u74 74),(R u65 Z118 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4375,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5290,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6260,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z283,Z3679,(R (R (R Z7542 u37 37) u101 101) u119 119),Z283⟩,⟨Z1038,Z4665,Z1038,Z1038⟩,⟨Z1850,Z5679,Z1850,Z1850⟩,⟨Z2750,Z6548,Z2750,Z2750⟩⟩,⟨⟨Z385,Z3864,(R (R (R Z7817 u37 37) u101 101) u125 125),Z385⟩,⟨(R u96 Z1241 96),Z4854,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z5855,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3067,Z6793,Z3067,Z3067⟩⟩,⟨⟨Z634,Z4117,Z634,Z634⟩,⟨(R u96 Z1451 96),Z5068,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,(R (R Z6069 u37 37) u101 101),Z2232,Z2232⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3527,(R (R (R Z7373 u37 37) u101 101) u119 119),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z933 u81 81) u114 114),Z4449,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1734 u2 2),Z5362,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2435 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z299,Z3760,(R (R Z7597 u37 37) u101 101),Z299⟩,⟨Z1108,Z4711,Z1108,Z1108⟩,⟨Z1869,Z5724,Z1869,Z1869⟩,⟨Z2843,(R Z6588 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3885,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1329 u25 25),Z4910,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2136,Z5874,Z2136,Z2136⟩,⟨Z3108,(R Z6870 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z676,Z4185,Z676,Z676⟩,⟨(R u32 Z1521 32),Z5132,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),(R Z6102 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3352,(R (R Z7137 u37 37) u101 101),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z188,Z3589,(R Z7407 u119 119),Z188⟩,⟨Z990,Z4537,Z990,Z990⟩,⟨(R (R Z1788 u3 3) u51 51),Z5414,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),Z6362,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z328,Z3810,(R (R Z7742 u37 37) u101 101),Z328⟩,⟨Z1148,Z4743,Z1148,Z1148⟩,⟨(R Z1976 u118 118),Z5748,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6626 u37 37) u101 101) u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z555,Z4019,Z555,Z555⟩,⟨(R Z1382 u25 25),Z4956,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2168,Z5978,Z2168,Z2168⟩,⟨Z3182,(R (R Z6951 u37 37) u101 101),Z3182,Z3182⟩⟩,⟨⟨Z735,Z4243,Z735,Z735⟩,⟨(R u96 Z1559 96),Z5173,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z6148,Z2314,Z2314⟩,⟨Z3397,(R Z7172 u125 125),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,(R (R (R Z7257 u37 37) u74 74) u101 101),(R u65 Z24 65)⟩,⟨Z772,Z4319,Z772,Z772⟩,⟨(R u96 Z1606 96),Z5252,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R (R Z6218 u74 74) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z261,Z3649,(R Z7497 u119 119),Z261⟩,⟨Z1023,Z4617,Z1023,Z1023⟩,⟨Z1831,Z5586,Z1831,Z1831⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6432 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z352,Z3852,(R (R (R Z7803 u37 37) u101 101) u118 118),Z352⟩,⟨(R u32 Z1210 32),Z4779,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5816,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3031,Z6738,Z3031,Z3031⟩⟩,⟨⟨(R Z614 u74 74),Z4067,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1420 32),Z5053,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2211,Z6032,Z2211,Z2211⟩,⟨(R Z3262 u119 119),(R Z7050 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R (R Z7312 u37 37) u101 101),(R u65 Z128 65)⟩,⟨Z894,Z4395,Z894,Z894⟩,⟨(R u96 Z1652 96),Z5303,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6270,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z287,Z3701,(R Z7548 u119 119),Z287⟩,⟨(R u85 Z1070 85),Z4677,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1854,Z5694,Z1854,Z1854⟩,⟨(R (R Z2757 u50 50) u53 53),Z6564,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z398,Z3870,Z398,Z398⟩,⟨(R u96 Z1247 96),Z4863,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z5859,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3078,Z6811,Z3078,Z3078⟩⟩,⟨⟨Z648,Z4131,Z648,Z648⟩,⟨(R u96 Z1458 96),Z5072,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨Z3323,(R Z7091 u119 119),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z175,Z3534,(R Z7379 u119 119),Z175⟩,⟨(R (R Z959 u3 3) u51 51),Z4467,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1749,Z5370,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6322,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z304,Z3764,(R (R (R Z7608 u37 37) u101 101) u119 119),Z304⟩,⟨(R Z1116 u21 21),Z4719,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨Z2885,(R Z6600 u125 125),Z2885,Z2885⟩⟩,⟨⟨Z522,Z3977,Z522,Z522⟩,⟨(R u89 Z1337 89),Z4921,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2151,(R Z5934 u118 118),Z2151,Z2151⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6893 u37 37) u101 101),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z690,Z4199,Z690,Z690⟩,⟨(R u32 Z1531 32),Z5139,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6110,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3359,Z7143,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z192,Z3615,(R (R Z7415 u37 37) u101 101),Z192⟩,⟨Z995,Z4569,Z995,Z995⟩,⟨Z1798,Z5453,Z1798,Z1798⟩,⟨(R u112 Z2480 112),Z6378,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z332,Z3821,(R (R Z7746 u37 37) u101 101),Z332⟩,⟨Z1167,Z4752,Z1167,Z1167⟩,⟨Z1995,Z5779,Z1995,Z1995⟩,⟨Z2988,Z6648,Z2988,Z2988⟩⟩,⟨⟨(R Z560 u73 73),Z4027,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1394,Z4992,Z1394,Z1394⟩,⟨Z2183,Z5994,Z2183,Z2183⟩,⟨(R Z3207 u125 125),(R Z6967 u119 119),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z739,Z4251,Z739,Z739⟩,⟨(R u32 Z1574 32),Z5185,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6166 u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3417,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3454,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R u65 Z65 65)⟩,⟨Z777,Z4341,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5265,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z6228 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3654,(R (R Z7523 u37 37) u101 101),(R Z268 u2 2)⟩,⟨Z1028,Z4633,Z1028,Z1028⟩,⟨Z1839,Z5624,Z1839,Z1839⟩,⟨Z2674,Z6534,Z2674,Z2674⟩⟩,⟨⟨Z357,Z3856,(R (R (R Z7807 u37 37) u101 101) u125 125),Z357⟩,⟨(R u32 Z1218 32),Z4799,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z5833,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6746,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z620,Z4087,Z620,Z620⟩,⟨(R u32 Z1430 32),Z5060,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z6040,Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7059,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7318,Z141⟩,⟨(R (R Z908 u2 2) u50 50),Z4407,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z5307,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z6284,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z291,Z3708,(R (R Z7563 u119 119) u125 125),Z291⟩,⟨(R u117 (R u85 Z1077 85) 117),Z4687,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨Z1859,Z5703,Z1859,Z1859⟩,⟨Z2797,(R (R Z6571 u37 37) u101 101),Z2797,Z2797⟩⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4875,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5863,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3087,(R (R Z6857 u37 37) u101 101),Z3087,Z3087⟩⟩,⟨⟨Z659,Z4155,Z659,Z659⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5091,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2241,(R Z6086 u119 119),Z2241,Z2241⟩,⟨Z3328,(R Z7102 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z180,Z3540,(R (R Z7388 u118 118) u119 119),Z180⟩,⟨Z968,Z4499,Z968,Z968⟩,⟨(R (R Z1759 u97 97) u114 114),Z5381,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2465 48),(R Z6334 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z314,Z3771,Z7615,Z314⟩,⟨(R u85 Z1122 85),Z4727,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1950,Z5740,Z1950,Z1950⟩,⟨(R Z2892 u118 118),(R (R Z6604 u37 37) u101 101),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3987,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1351,Z4929,Z1351,Z1351⟩,⟨Z2156,Z5956,Z2156,Z2156⟩,⟨Z3158,(R Z6907 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z705,Z4215,Z705,Z705⟩,⟨(R u32 Z1535 32),Z5146,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6119,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3380,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3619,(R (R Z7453 u37 37) u101 101),(R u1 Z199 1)⟩,⟨Z1008,Z4579,Z1008,Z1008⟩,⟨(R Z1813 u97 97),Z5499,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2484 112),Z6394,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z340,Z3827,(R (R (R Z7771 u37 37) u101 101) u118 118),Z340⟩,⟨Z1173,Z4758,Z1173,Z1173⟩,⟨Z2010,Z5787,Z2010,Z2010⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6670 u125 125),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z565,Z4035,Z565,Z565⟩,⟨(R u89 Z1399 89),Z5012,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2187 u74 74),(R (R Z5999 u37 37) u101 101),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3223,(R (R Z7001 u37 37) u101 101),Z3223,Z3223⟩⟩,⟨⟨Z743,Z4277,Z743,Z743⟩,⟨(R u32 Z1578 32),Z5189,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z6178 u74 74),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3424,(R (R Z7211 u74 74) u119 119),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3462,(R (R (R (R Z7271 u37 37) u74 74) u101 101) u125 125),(R Z87 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4361,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5272,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6240,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z276,Z3672,(R Z7538 u125 125),Z276⟩,⟨Z1034,Z4643,Z1034,Z1034⟩,⟨Z1845,Z5652,Z1845,Z1845⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6539 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z378,Z3860,(R (R (R Z7813 u37 37) u101 101) u119 119),Z378⟩,⟨(R u96 Z1232 96),Z4828,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z5849,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6758 u74 74),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z627,Z4103,Z627,Z627⟩,⟨(R u96 Z1444 96),Z5064,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z6050,Z2228,Z2228⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7067 u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3510,(R (R Z7362 u37 37) u101 101),Z161⟩,⟨Z926,Z4419,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5323,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2431 112),Z6295,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z295,Z3741,(R Z7592 u118 118),Z295⟩,⟨(R u117 (R u85 Z1084 85) 117),Z4701,(R u117 (R u85 Z1084 85) 117),(R u117 (R u85 Z1084 85) 117)⟩,⟨Z1865,Z5712,Z1865,Z1865⟩,⟨(R (R Z2810 u51 51) u53 53),Z6580,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1323,Z4900,Z1323,Z1323⟩,⟨(R (R Z2131 u73 73) u97 97),Z5869,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3100,(R (R Z6861 u37 37) u101 101),Z3100,Z3100⟩⟩,⟨⟨(R Z667 u73 73),Z4175,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1504 89),Z5107,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2249 48),Z6094,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3337,Z7128,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z184,Z3572,Z7398,Z184⟩,⟨(R (R Z985 u81 81) u115 115),Z4511,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5407,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2472 112),(R Z6346 u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3794,(R (R Z7626 u118 118) u125 125),(R Z321 u3 3)⟩,⟨(R u85 Z1129 85),Z4734,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1972 u101 101),Z5744,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2962,(R (R (R Z6616 u37 37) u101 101) u119 119),Z2962,Z2962⟩⟩,⟨⟨Z545,Z4003,Z545,Z545⟩,⟨Z1377,Z4940,Z1377,Z1377⟩,⟨Z2162,(R Z5964 u74 74),Z2162,Z2162⟩,⟨Z3175,Z6926,Z3175,Z3175⟩⟩,⟨⟨(R Z720 u74 74),Z4229,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1549 96),Z5152,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6136,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3392,(R (R (R Z7151 u37 37) u101 101) u125 125),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3635,(R (R (R Z7464 u37 37) u101 101) u119 119),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1014,Z4593,Z1014,Z1014⟩,⟨Z1818,Z5505,Z1818,Z1818⟩,⟨Z2628,(R (R Z6417 u37 37) u101 101),Z2628,Z2628⟩⟩,⟨⟨Z344,Z3831,(R (R (R Z7775 u37 37) u101 101) u125 125),Z344⟩,⟨(R u85 Z1185 85),Z4767,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2026 u101 101) u119 119),Z5806,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3005,(R Z6692 u119 119),Z3005,Z3005⟩⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,⟨Z1403,Z5016,Z1403,Z1403⟩,⟨Z2199,Z6008,Z2199,Z2199⟩,⟨Z3233,(R (R (R Z7012 u37 37) u101 101) u119 119),Z3233,Z3233⟩⟩,⟨⟨Z748,Z4293,Z748,Z748⟩,⟨(R u32 Z1582 32),Z5198,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z6196 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,(R Z7220 u74 74),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3439,(R Z7248 u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z765,Z4307,Z765,Z765⟩,⟨(R u96 Z1603 96),Z5225,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z6208 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z251,Z3644,(R (R Z7493 u37 37) u101 101),Z251⟩,⟨Z1019,Z4611,Z1019,Z1019⟩,⟨Z1825,Z5565,Z1825,Z1825⟩,⟨(R (R Z2649 u50 50) u51 51),Z6426,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z349,Z3848,(R (R Z7800 u37 37) u101 101),Z349⟩,⟨(R u32 Z1203 32),Z4775,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z5813,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6723 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z600,Z4055,Z600,Z600⟩,⟨(R u32 Z1414 32),Z5042,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2208,Z6022,Z2208,Z2208⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7044 u74 74),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R (R Z7282 u74 74) u125 125),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4385,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1649 96),Z5291,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R (R Z6262 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z284,Z3686,(R (R Z7543 u37 37) u101 101),Z284⟩,⟨Z1039,Z4667,Z1039,Z1039⟩,⟨Z1851,Z5686,Z1851,Z1851⟩,⟨Z2754,(R Z6552 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨(R u96 Z1242 96),Z4860,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z5856,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3074,(R (R Z6798 u37 37) u101 101),Z3074,Z3074⟩⟩,⟨⟨(R Z643 u9 9),Z4119,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1452 96),Z5069,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,(R (R Z6070 u37 37) u101 101),Z2233,Z2233⟩,⟨Z3320,(R (R Z7087 u37 37) u101 101),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z172,Z3528,(R (R Z7374 u37 37) u101 101),Z172⟩,⟨(R (R Z934 u81 81) u114 114),Z4455,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5363,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z300,Z3761,(R (R Z7605 u37 37) u101 101),Z300⟩,⟨Z1113,Z4713,Z1113,Z1113⟩,⟨Z1870,Z5726,Z1870,Z1870⟩,⟨Z2864,Z6592,Z2864,Z2864⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨(R Z1330 u25 25),Z4911,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2144,Z5875,Z2144,Z2144⟩,⟨Z3109,Z6872,Z3109,Z3109⟩⟩,⟨⟨Z677,Z4191,Z677,Z677⟩,⟨(R u32 Z1522 32),Z5133,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),(R Z6104 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3353,Z7138,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z189,Z3591,Z7408,Z189⟩,⟨Z991,Z4545,Z991,Z991⟩,⟨(R (R Z1789 u3 3) u51 51),Z5416,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2477 112),Z6366,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z329,Z3813,(R (R (R Z7743 u37 37) u101 101) u118 118),Z329⟩,⟨Z1154,Z4746,Z1154,Z1154⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6628 u37 37) u101 101) u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,⟨(R u89 Z1388 89),Z4969,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2170,Z5980,Z2170,Z2170⟩,⟨Z3184,(R Z6958 u125 125),Z3184,Z3184⟩⟩,⟨⟨Z736,Z4245,Z736,Z736⟩,⟨(R u96 Z1560 96),Z5178,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2317 u37 37),(R Z6152 u118 118),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3399,(R Z7175 u74 74),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3447,(R Z7262 u74 74),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z773,Z4323,Z773,Z773⟩,⟨(R u96 Z1607 96),Z5253,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R (R Z6220 u74 74) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z262,Z3651,Z7498,Z262⟩,⟨Z1024,Z4619,Z1024,Z1024⟩,⟨Z1832,Z5597,Z1832,Z1832⟩,⟨Z2671,Z6440,Z2671,Z2671⟩⟩,⟨⟨Z353,Z3853,(R (R (R Z7804 u37 37) u101 101) u119 119),Z353⟩,⟨(R u32 Z1212 32),Z4783,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z5826,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3032,Z6739,Z3032,Z3032⟩⟩,⟨⟨Z616,Z4071,Z616,Z616⟩,⟨(R u32 Z1424 32),Z5056,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R Z6034 u74 74),Z2217,Z2217⟩,⟨Z3264,(R Z7051 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,(R Z7315 u118 118),(R u65 Z129 65)⟩,⟨(R Z905 u50 50),Z4397,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1653 96),Z5304,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6272,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z288,Z3703,(R (R Z7557 u118 118) u119 119),Z288⟩,⟨(R u85 Z1071 85),Z4681,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1856,Z5697,Z1856,Z1856⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6566 u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z400,Z3871,Z400,Z400⟩,⟨(R u89 Z1281 89),Z4865,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨Z3080,(R (R Z6840 u37 37) u101 101),Z3080,Z3080⟩⟩,⟨⟨Z652,Z4135,Z652,Z652⟩,⟨Z1466,Z5077,Z1466,Z1466⟩,⟨Z2238,Z6080,Z2238,Z2238⟩,⟨Z3325,Z7092,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z176,Z3536,(R Z7384 u119 119),Z176⟩,⟨(R (R Z960 u3 3) u51 51),Z4475,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1751,Z5374,Z1751,Z1751⟩,⟨(R u48 Z2458 48),Z6324,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z308,Z3765,(R (R Z7609 u37 37) u101 101),Z308⟩,⟨(R Z1117 u21 21),Z4721,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1945 u37 37),Z5734,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6601 u37 37) u101 101),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z531,Z3979,Z531,Z531⟩,⟨(R u89 Z1338 89),Z4923,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2153,Z5942,Z2153,Z2153⟩,⟨(R (R Z3127 u53 53) u57 57),Z6898,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z694,Z4207,Z694,Z694⟩,⟨(R u32 Z1532 32),Z5143,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6114,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3372,(R Z7144 u125 125),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z193,Z3616,(R Z7422 u125 125),Z193⟩,⟨Z997,Z4571,Z997,Z997⟩,⟨Z1800,Z5459,Z1800,Z1800⟩,⟨(R u112 Z2481 112),Z6380,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z333,Z3823,(R (R (R Z7747 u37 37) u101 101) u125 125),Z333⟩,⟨(R Z1169 u21 21),Z4754,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1996,Z5783,Z1996,Z1996⟩,⟨Z2991,(R Z6656 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z561 u73 73),Z4029,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1395,Z5001,Z1395,Z1395⟩,⟨(R Z2184 u74 74),Z5996,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3208 u118 118) u125 125),Z6968,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z740,Z4259,Z740,Z740⟩,⟨(R u32 Z1575 32),Z5186,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u101 101),(R Z6170 u74 74),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3418,(R Z7202 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3455,(R (R (R (R Z7268 u37 37) u74 74) u101 101) u119 119),(R u65 Z67 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4349,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1633 32),Z5266,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),(R (R Z6230 u74 74) u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3656,(R Z7527 u119 119),(R Z269 u2 2)⟩,⟨Z1029,Z4635,Z1029,Z1029⟩,⟨Z1840,Z5638,Z1840,Z1840⟩,⟨(R (R Z2675 u114 114) u115 115),Z6536,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z359,Z3857,(R (R (R Z7809 u37 37) u101 101) u118 118),Z359⟩,⟨(R u32 Z1219 32),Z4805,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z5834,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6750 u74 74),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,⟨(R u32 Z1431 32),Z5061,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z6042,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7060 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3505,(R Z7319 u125 125),Z158⟩,⟨Z920,Z4411,Z920,Z920⟩,⟨(R u96 Z1657 96),Z5308,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z6288,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z292,Z3710,Z7564,Z292⟩,⟨(R u117 (R u85 Z1078 85) 117),Z4689,(R u117 (R u85 Z1078 85) 117),(R u117 (R u85 Z1078 85) 117)⟩,⟨Z1860,Z5704,Z1860,Z1860⟩,⟨Z2807,(R (R Z6572 u37 37) u101 101),Z2807,Z2807⟩⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4878,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5864,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3092,(R (R (R Z6858 u37 37) u101 101) u118 118),Z3092,Z3092⟩⟩,⟨⟨Z660,Z4157,Z660,Z660⟩,⟨(R u89 Z1498 89),Z5097,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2243 48),(R Z6088 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,(R Z7103 u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z181,Z3542,(R (R Z7391 u118 118) u125 125),Z181⟩,⟨Z979,Z4501,Z979,Z979⟩,⟨(R Z1760 u97 97),Z5386,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2466 48),Z6338,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z315,Z3773,Z7621,Z315⟩,⟨(R u85 Z1124 85),Z4729,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨Z2946,(R (R Z6608 u37 37) u101 101),Z2946,Z2946⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3993,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1359 u74 74),Z4931,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2157,Z5958,Z2157,Z2157⟩,⟨Z3163,(R (R (R Z6909 u37 37) u74 74) u101 101),Z3163,Z3163⟩⟩,⟨⟨Z707,Z4217,Z707,Z707⟩,⟨(R u96 Z1546 96),Z5147,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6130,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3384,(R (R (R Z7148 u37 37) u101 101) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3620,(R (R Z7461 u37 37) u101 101),(R u1 Z205 1)⟩,⟨Z1009,Z4581,Z1009,Z1009⟩,⟨(R (R Z1814 u97 97) u115 115),Z5501,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),Z6410,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z341,Z3828,(R (R (R Z7772 u37 37) u101 101) u119 119),Z341⟩,⟨(R u85 Z1175 85),Z4760,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2021,Z5788,Z2021,Z2021⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6680 u118 118),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z567,Z4039,Z567,Z567⟩,⟨(R u89 Z1400 89),Z5013,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2188 u74 74),(R (R Z6000 u37 37) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3224,(R (R Z7009 u37 37) u101 101),Z3224,Z3224⟩⟩,⟨⟨Z745,Z4279,Z745,Z745⟩,⟨(R u32 Z1579 32),Z5190,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z6182 u74 74),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3425,(R (R Z7214 u74 74) u125 125),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3465,(R (R Z7278 u74 74) u118 118),(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4363,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5277,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6242,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z277,Z3674,(R (R Z7539 u37 37) u101 101),Z277⟩,⟨Z1035,Z4645,Z1035,Z1035⟩,⟨Z1846,Z5658,Z1846,Z1846⟩,⟨(R Z2680 u114 114),(R (R Z6540 u37 37) u101 101),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z379,Z3861,(R (R (R (R Z7814 u37 37) u101 101) u119 119) u125 125),Z379⟩,⟨(R u96 Z1235 96),Z4839,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z5852,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3052,(R (R Z6771 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z628,Z4107,Z628,Z628⟩,⟨(R u96 Z1445 96),Z5065,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z6062,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7069,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3512,(R (R Z7370 u37 37) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z930 u81 81),Z4433,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5342,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2432 112),Z6298,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z296,Z3756,Z7594,Z296⟩,⟨(R u117 (R u85 Z1088 85) 117),Z4703,(R u117 (R u85 Z1088 85) 117),(R u117 (R u85 Z1088 85) 117)⟩,⟨Z1866,Z5713,Z1866,Z1866⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6582 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨Z1326,Z4903,Z1326,Z1326⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5870,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3101,(R (R (R Z6862 u37 37) u101 101) u125 125),Z3101,Z3101⟩⟩,⟨⟨(R Z669 u73 73),Z4179,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u85 Z1506 85),Z5117,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2253 48),Z6096,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3339,(R (R Z7129 u37 37) u101 101),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z185,Z3574,Z7402,Z185⟩,⟨(R (R Z986 u81 81) u115 115),Z4529,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1765,Z5408,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z6349,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3795,Z7630,(R Z322 u3 3)⟩,⟨Z1133,Z4737,Z1133,Z1133⟩,⟨(R (R Z1973 u101 101) u118 118),Z5745,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2965,(R (R Z6620 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z546,Z4011,Z546,Z546⟩,⟨Z1378,Z4942,Z1378,Z1378⟩,⟨Z2164,Z5966,Z2164,Z2164⟩,⟨Z3176,Z6929,Z3176,Z3176⟩⟩,⟨⟨Z721,Z4233,Z721,Z721⟩,⟨(R u96 Z1556 96),Z5154,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R (R Z6138 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3393,(R Z7154 u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3637,(R (R Z7465 u37 37) u101 101),(R u65 Z231 65)⟩,⟨Z1015,Z4601,Z1015,Z1015⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨Z2645,(R (R Z6418 u37 37) u101 101),Z2645,Z2645⟩⟩,⟨⟨Z345,Z3832,(R Z7778 u119 119),Z345⟩,⟨(R u85 Z1186 85),Z4768,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5807,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3006,(R Z6696 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z580,Z4047,Z580,Z580⟩,⟨Z1404,Z5020,Z1404,Z1404⟩,⟨Z2202,(R Z6012 u118 118),Z2202,Z2202⟩,⟨Z3234,(R (R Z7013 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z749,Z4297,Z749,Z749⟩,⟨(R u96 Z1599 96),Z5202,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),(R Z6198 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,(R Z7221 u74 74),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R (R (R Z7249 u37 37) u74 74) u101 101),(R u65 Z19 65)⟩,⟨Z768,Z4311,Z768,Z768⟩,⟨(R u96 Z1604 96),Z5237,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z6212 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z256,Z3645,Z7495,Z256⟩,⟨Z1021,Z4613,Z1021,Z1021⟩,⟨Z1827,Z5582,Z1827,Z1827⟩,⟨(R (R Z2650 u50 50) u51 51),Z6428,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z350,Z3849,(R (R Z7801 u37 37) u101 101),Z350⟩,⟨(R u32 Z1206 32),Z4776,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5814,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6731 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4059,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1418 32),Z5051,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,(R Z6026 u125 125),Z2209,Z2209⟩,⟨(R Z3260 u125 125),(R (R (R Z7045 u37 37) u74 74) u101 101),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R (R Z7299 u37 37) u101 101),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4387,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1650 96),Z5293,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R (R Z6264 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z285,Z3697,(R (R Z7544 u37 37) u101 101),Z285⟩,⟨Z1040,Z4671,Z1040,Z1040⟩,⟨Z1852,Z5692,Z1852,Z1852⟩,⟨(R (R Z2755 u50 50) u53 53),Z6560,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,⟨(R u96 Z1244 96),Z4861,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5857,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,Z6799,Z3075,Z3075⟩⟩,⟨⟨(R Z644 u9 9),Z4121,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1456 96),Z5070,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,(R (R Z6071 u37 37) u101 101),Z2235,Z2235⟩,⟨Z3321,Z7088,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z173,Z3531,(R (R Z7375 u37 37) u101 101),Z173⟩,⟨Z936,Z4461,Z936,Z936⟩,⟨(R (R Z1736 u2 2) u50 50),Z5368,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z6319 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z302,Z3762,(R (R Z7606 u37 37) u101 101),Z302⟩,⟨Z1114,Z4715,Z1114,Z1114⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨Z2865,Z6596,Z2865,Z2865⟩⟩,⟨⟨Z518,Z3973,Z518,Z518⟩,⟨Z1333,Z4915,Z1333,Z1333⟩,⟨Z2145,(R (R Z5922 u37 37) u101 101),Z2145,Z2145⟩,⟨Z3115,(R Z6873 u125 125),Z3115,Z3115⟩⟩,⟨⟨Z678,Z4195,Z678,Z678⟩,⟨(R u32 Z1523 32),Z5137,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6106,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3355,Z7139,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z190,Z3613,Z7409,Z190⟩,⟨Z992,Z4549,Z992,Z992⟩,⟨(R (R Z1791 u3 3) u51 51),Z5417,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2478 112),(R (R Z6372 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z330,Z3818,(R (R (R Z7744 u37 37) u101 101) u119 119),Z330⟩,⟨Z1155,Z4750,Z1155,Z1155⟩,⟨Z1984,Z5752,Z1984,Z1984⟩,⟨Z2984,Z6632,Z2984,Z2984⟩⟩,⟨⟨Z558,Z4023,Z558,Z558⟩,⟨(R u89 Z1389 89),Z4971,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨(R (R Z3205 u118 118) u125 125),(R (R Z6963 u37 37) u101 101),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z737,Z4247,Z737,Z737⟩,⟨(R u96 Z1561 96),Z5183,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,(R Z6156 u119 119),Z2328,Z2328⟩,⟨Z3412,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3451,(R (R (R Z7265 u37 37) u74 74) u101 101),(R u65 Z62 65)⟩,⟨Z774,Z4333,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5257,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R Z6224 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z263,Z3652,Z7499,Z263⟩,⟨Z1025,Z4625,Z1025,Z1025⟩,⟨Z1833,Z5603,Z1833,Z1833⟩,⟨Z2672,Z6444,Z2672,Z2672⟩⟩,⟨⟨Z354,Z3854,(R (R Z7805 u37 37) u101 101),Z354⟩,⟨(R u32 Z1215 32),Z4789,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5827,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3035,(R (R Z6740 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨(R Z617 u74 74),Z4075,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1425 32),Z5058,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R Z6036 u74 74),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7054,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R Z7316 u119 119),(R u65 Z130 65)⟩,⟨(R (R Z906 u2 2) u50 50),Z4401,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1654 96),Z5305,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),(R Z6276 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z289,Z3704,(R Z7559 u118 118),Z289⟩,⟨(R u117 (R u85 Z1072 85) 117),Z4683,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1857,Z5698,Z1857,Z1857⟩,⟨Z2795,(R (R Z6569 u37 37) u101 101),Z2795,Z2795⟩⟩,⟨⟨Z401,Z3872,Z401,Z401⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4866,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2105 u9 9),Z5861,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3081,(R (R Z6848 u37 37) u101 101),Z3081,Z3081⟩⟩,⟨⟨Z654,Z4149,Z654,Z654⟩,⟨(R (R Z1487 u21 21) u25 25),Z5078,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2239,(R Z6084 u118 118),Z2239,Z2239⟩,⟨Z3326,Z7093,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,Z3538,Z7386,Z177⟩,⟨(R (R Z962 u3 3) u51 51),Z4483,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1753,Z5375,Z1753,Z1753⟩,⟨(R u48 Z2461 48),Z6328,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z309,Z3767,(R (R Z7610 u37 37) u101 101),Z309⟩,⟨(R Z1119 u21 21),Z4723,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1946 u37 37),Z5738,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6602 u37 37) u101 101),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3981,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1340 89),Z4926,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2154,(R Z5951 u125 125),Z2154,Z2154⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6901 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4209,Z695,Z695⟩,⟨(R u32 Z1533 32),Z5144,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6116,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3373,(R (R Z7145 u37 37) u101 101),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3617,(R (R Z7445 u37 37) u101 101),Z194⟩,⟨Z999,Z4573,Z999,Z999⟩,⟨Z1809,Z5462,Z1809,Z1809⟩,⟨(R u112 Z2482 112),(R Z6384 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z334,Z3825,(R (R Z7769 u37 37) u101 101),Z334⟩,⟨(R Z1170 u21 21),Z4755,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1997,Z5784,Z1997,Z1997⟩,⟨(R (R Z2993 u114 114) u121 121),Z6664,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z562 u73 73),Z4031,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1397 89),Z5002,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2185 u74 74),(R (R Z5997 u37 37) u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3210 u118 118),(R Z6970 u125 125),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z741,Z4267,Z741,Z741⟩,⟨(R u32 Z1576 32),Z5187,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u125 125),(R Z6172 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3420,(R (R (R Z7207 u37 37) u74 74) u101 101),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3456,(R (R (R Z7269 u37 37) u74 74) u101 101),(R u65 Z68 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4353,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5267,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6234,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3658,(R (R Z7531 u37 37) u101 101),(R Z270 u2 2)⟩,⟨Z1030,Z4639,Z1030,Z1030⟩,⟨Z1843,Z5643,Z1843,Z1843⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6537 u37 37) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z374,Z3858,(R (R (R Z7810 u37 37) u101 101) u118 118),Z374⟩,⟨(R u32 Z1221 32),Z4816,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z5837,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3048 u121 121),(R Z6751 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z622,Z4095,Z622,Z622⟩,⟨(R u32 Z1432 32),Z5062,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z6046,Z2226,Z2226⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7064 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3506,(R (R Z7324 u37 37) u101 101),Z159⟩,⟨Z921,Z4415,Z921,Z921⟩,⟨(R u96 Z1658 96),Z5309,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R Z6290 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z293,Z3716,(R (R Z7589 u37 37) u101 101),Z293⟩,⟨(R u85 Z1082 85),Z4693,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1863,Z5706,Z1863,Z1863⟩,⟨(R (R Z2808 u51 51) u53 53),Z6574,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4889,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z5865,Z2110,Z2110⟩,⟨Z3093,(R (R (R Z6859 u37 37) u101 101) u119 119),Z3093,Z3093⟩⟩,⟨⟨(R Z665 u73 73),Z4159,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u85 Z1500 85),Z5105,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2247 48),Z6090,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3333,Z7104,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z182,Z3564,(R Z7392 u119 119),Z182⟩,⟨(R Z983 u81 81),Z4505,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5388,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2467 48),Z6340,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z316,Z3774,(R (R Z7623 u118 118) u119 119),Z316⟩,⟨(R u85 Z1126 85),Z4731,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1968,Z5742,Z1968,Z1968⟩,⟨Z2958,(R (R (R Z6610 u37 37) u101 101) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z543,Z3995,Z543,Z543⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨Z2158,Z5960,Z2158,Z2158⟩,⟨Z3166,(R Z6911 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R Z718 u74 74),Z4221,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1547 96),Z5150,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6132,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,(R (R Z7149 u37 37) u101 101),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3632,(R (R Z7462 u37 37) u101 101),(R u65 Z221 65)⟩,⟨Z1010,Z4583,Z1010,Z1010⟩,⟨(R (R Z1815 u97 97) u115 115),Z5503,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),Z6414,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z342,Z3829,(R (R Z7773 u37 37) u101 101),Z342⟩,⟨(R u85 Z1177 85),Z4763,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5795,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R Z2998 u114 114),(R Z6684 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z569,Z4041,Z569,Z569⟩,⟨(R u89 Z1401 89),Z5014,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨Z3226,(R (R Z7010 u37 37) u101 101),Z3226,Z3226⟩⟩,⟨⟨Z746,Z4283,Z746,Z746⟩,⟨(R u32 Z1580 32),Z5192,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R Z6184 u74 74),Z2348,Z2348⟩,⟨Z3427,(R Z7217 u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3467,(R (R Z7279 u74 74) u119 119),(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4367,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5280,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6244,Z2401,Z2401⟩⟩,⟨⟨Z281,Z3675,(R (R Z7540 u37 37) u101 101),Z281⟩,⟨Z1036,Z4647,Z1036,Z1036⟩,⟨Z1847,Z5668,Z1847,Z1847⟩,⟨Z2748,Z6542,Z2748,Z2748⟩⟩,⟨⟨Z380,Z3862,(R (R Z7815 u37 37) u101 101),Z380⟩,⟨(R u96 Z1236 96),Z4848,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z5853,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3054,(R (R Z6785 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z632,Z4111,Z632,Z632⟩,⟨(R u96 Z1446 96),Z5066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z6064,Z2230,Z2230⟩,⟨Z3317,(R (R Z7074 u37 37) u101 101),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3514,(R (R Z7371 u37 37) u101 101),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z931 u81 81) u114 114),Z4435,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1712,Z5353,Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z6310,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z297,Z3758,Z7595,Z297⟩,⟨(R u85 (R Z1089 u81 81) 85),Z4705,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1867,Z5720,Z1867,Z1867⟩,⟨Z2840,(R Z6584 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3882,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1327,Z4904,Z1327,Z1327⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5871,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3103,Z6863,Z3103,Z3103⟩⟩,⟨⟨(R Z670 u73 73),Z4181,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5122,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u48 Z2254 48),(R Z6098 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,Z7131,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z186,Z3575,(R (R Z7403 u37 37) u101 101),Z186⟩,⟨(R (R Z988 u81 81) u115 115),Z4533,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1770,Z5409,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z6350,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3799,(R (R Z7733 u37 37) u101 101),(R Z323 u3 3)⟩,⟨Z1138,Z4740,Z1138,Z1138⟩,⟨(R (R Z1974 u101 101) u118 118),Z5746,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6622 u37 37) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z547,Z4013,Z547,Z547⟩,⟨Z1380,Z4946,Z1380,Z1380⟩,⟨Z2165,Z5970,Z2165,Z2165⟩,⟨Z3177,(R (R Z6938 u37 37) u101 101),Z3177,Z3177⟩⟩,⟨⟨(R Z723 u74 74),Z4237,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1557 96),Z5160,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2301,(R (R Z6140 u37 37) u101 101),Z2301,Z2301⟩,⟨Z3394,(R Z7158 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3639,(R (R Z7466 u37 37) u101 101),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1016,Z4605,Z1016,Z1016⟩,⟨Z1820,Z5511,Z1820,Z1820⟩,⟨Z2646,(R (R Z6420 u37 37) u101 101),Z2646,Z2646⟩⟩,⟨⟨Z346,Z3842,(R (R Z7797 u37 37) u101 101),Z346⟩,⟨(R u85 Z1188 85),Z4769,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2028 u119 119),Z5809,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3009,(R (R Z6698 u119 119) u125 125),Z3009,Z3009⟩⟩,⟨⟨Z588,Z4049,Z588,Z588⟩,⟨Z1406,Z5024,Z1406,Z1406⟩,⟨Z2203,(R Z6014 u119 119),Z2203,Z2203⟩,⟨Z3235,(R (R Z7014 u37 37) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z761,Z4299,Z761,Z761⟩,⟨(R u96 Z1600 96),Z5203,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),(R Z6200 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,(R Z7224 u74 74),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43452 ok43452)
