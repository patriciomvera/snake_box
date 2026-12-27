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
private def s15594 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 141303753916498) (lf 286731) (lf 286731)) (lf 12416622745) (lf 136355549880520) (lf 3539325)) (node (node (lf 1243039680132513813) (lf 884756) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 2105521) (lf 9445854497302812229816) (lf 1135026961187029027)) (node (node (lf 1368103) (lf 134151559610406) (lf 1368103) (lf 1368103)) (lf 7583965263) (lf 3244303) (lf 8043681222930297585694)) (node (lf 1450033) (lf 14899970267) (lf 3457357) (lf 141296371859464))) (node (node (node (lf 109962438246537) (lf 9127804936) (lf 109962438246537) (lf 109962438246537)) (lf 4094074925) (lf 1648386740367253582) (lf 702645107102547992)) (node (node (lf 972878685320454280) (lf 15570108438) (lf 972878685320454280) (lf 972878685320454280)) (lf 1630279) (lf 1153060609204125884) (lf 8043492068447412797464)) (node (node (lf 89464347826477860678565896) (lf 134153707094086) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1522263958689046594) (lf 3277083) (lf 9298140892434703007788)) (node (lf 11879686289) (lf 16980353181) (lf 3490145) (lf 738678859104550926))) (node (node (node (lf 94568470151309) (lf 9529622542) (lf 94568470151309) (lf 94568470151309)) (lf 4228341791) (lf 1675407238955171892) (lf 981877083783626787)) (node (node (lf 34636696870935) (lf 671770) (lf 34636696870935) (lf 34636696870935)) (lf 114912455614661) (lf 1056889) (lf 9297870667660967264284)) (node (node (lf 8560118005452542083208) (lf 999532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 134155184283844) (lf 3375405) (lf 8043708259921224646714)) (node (lf 16443187381) (lf 761945) (lf 3211631) (lf 141303753916438))) (node (node (node (lf 1187857) (lf 90162369576980) (lf 1187857) (lf 1187857)) (lf 17114325151) (lf 140204444672215) (lf 1080966172666970147)) (node (node (lf 270353) (lf 11006525476) (lf 270353) (lf 270353)) (lf 100344827939109294114897932) (lf 3350935) (lf 8043735265026314502172)) (node (lf 11611185293) (lf 5973401625) (lf 3350935) (lf 9371927891819419615318)) (node (lf 1107989974287311014) (lf 2105553) (lf 3277175) (lf 141300398391364)))) (node (node (node (node (lf 22541666230281) (lf 141303619682412) (lf 22541666230281) (lf 22541666230281)) (lf 16711622809) (lf 68727060930637) (lf 3473791)) (node (node (lf 47832447049751) (lf 999444) (lf 47832447049751) (lf 47832447049751)) (lf 581699) (lf 69827377979451) (lf 1144046255204073507)) (node (node (lf 100067236446375) (lf 13154009156) (lf 100067236446375) (lf 100067236446375)) (lf 7583965201) (lf 3490065) (lf 8855419026968287068190)) (node (lf 7583703087) (lf 8389369947) (lf 3277139) (lf 88520081440780))) (node (node (node (lf 1812062219) (lf 9395421196) (lf 1812062219) (lf 1812062219)) (lf 8389107741) (lf 111225898279995991998988336) (lf 1080947480969109528)) (node (node (lf 50031738724379) (lf 16509747222) (lf 50031738724379) (lf 50031738724379)) (lf 1468220762757849154) (lf 69826975227999) (lf 9372026936926361485336)) (node (node (lf 128104447402149) (lf 884818) (lf 128104447402149) (lf 128104447402149)) (lf 64327135158341) (lf 3178789) (lf 8043618185729653817398)) (node (lf 16174686353) (lf 8523604055) (lf 3195235) (lf 10804707348))) (node (node (node (lf 1171471) (lf 6125057700878335901710) (lf 1171471) (lf 1171471)) (lf 8523341879) (lf 138555110105300) (lf 1134999473396146216)) (node (node (lf 52231030431771) (lf 16375513114) (lf 52231030431771) (lf 52231030431771)) (lf 128107132035271) (lf 2105593) (lf 8043555121041219354652)) (node (node (lf 1433773) (lf 135256305746036) (lf 1433773) (lf 1433773)) (lf 47834326425623) (lf 3359023) (lf 9150566947541339553850)) (node (lf 1098981675520925860) (lf 1827037) (lf 3375473) (lf 91270269943834))) (node (node (node (lf 82209907429036952849055752) (lf 8187461652) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1564857) (lf 139654621749430) (lf 1080973869248479299)) (node (node (lf 1319057) (lf 11006853156) (lf 1319057) (lf 1319057)) (lf 120960239378572) (lf 3514795) (lf 9371927859933582409756)) (node (lf 846773498580074636) (lf 8120901657) (lf 3473729) (lf 9372063014101892137072)) (node (lf 3825655833) (lf 1908841) (lf 3449251) (lf 671777)))) (node (node (node (node (lf 1188972293469110281) (lf 135250735743094) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 1414197357364871227) (lf 1639378441600868428) (lf 702640709056036880)) (node (node (lf 31337759301641) (lf 11006148630) (lf 31337759301641) (lf 31337759301641)) (lf 11953868503918762827842) (lf 2072701) (lf 8043483056850111528976)) (node (node (lf 12215238823) (lf 134153572876356) (lf 12215238823) (lf 12215238823)) (lf 14027448465) (lf 3293461) (lf 9372026940224896368670)) (node (lf 3288670225) (lf 8389369885) (lf 3424597) (lf 1157515273583230988))) (node (node (node (lf 42334217707533) (lf 107761535320076) (lf 42334217707533) (lf 42334217707533)) (lf 16980091067) (lf 140753663492272) (lf 963856087935901724)) (node (node (lf 10404369013426501148682) (lf 11006148634) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 13826064583) (lf 115457138711701987074490430) (lf 6862900449926877265948)) (node (node (lf 128104447402121) (lf 999506) (lf 128104447402121) (lf 128104447402121)) (lf 102762974726248130400632900) (lf 3326245) (lf 9371900852629469298742)) (node (lf 1532087) (lf 14967070927) (lf 3342691) (lf 141303619682324))) (node (node (node (lf 9961593105863934074890) (lf 747675611656667150) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 12819325111) (lf 1135043461982617780) (lf 1135001672419213347)) (node (node (lf 104464343359630) (lf 747687703600218148) (lf 104464343359630) (lf 104464343359630)) (lf 128107668906181) (lf 3195139) (lf 7379535384781250838556)) (node (node (lf 1417261) (lf 135247849947218) (lf 1417261) (lf 1417261)) (lf 135804653068487) (lf 3506479) (lf 9150666034429723279432)) (node (lf 11437512784544570728486) (lf 1826977) (lf 3482023) (lf 141303619682330))) (node (node (node (lf 7674566190327676371080) (lf 747687700647411732) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548473) (lf 66528440393833) (lf 1080976068271767619)) (node (node (lf 1315075283132653602) (lf 1107975676206366756) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 100949364644900102929432590) (lf 3227913) (lf 8043555122140730982430)) (node (lf 11142112670088899641358) (lf 14564384921) (lf 3178821) (lf 725156514947497992)) (node (lf 3825541145) (lf 1621361844068098120) (lf 3187075) (lf 17248878696)))) (node (node (node (node (lf 110512261177481) (lf 91268592222216) (lf 110512261177481) (lf 110512261177481)) (lf 4094124085) (lf 69826572574799) (lf 963849490866397200)) (node (node (lf 101165808427144) (lf 1107993268392067094) (lf 101165808427144) (lf 101165808427144)) (lf 117111747322053) (lf 114852675792889672658288700) (lf 5829873772398985314328)) (node (node (lf 57727112241161) (lf 13288226886) (lf 57727112241161) (lf 57727112241161)) (lf 16174948553) (lf 3293463) (lf 9298077839840896450600)) (node (lf 11879702697) (lf 16980353237) (lf 3375457) (lf 1157559254048997388))) (node (node (node (lf 9887797121271134789642) (lf 9396142092) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992669) (lf 68727597867093) (lf 954849988058570782)) (node (node (lf 103364831715468) (lf 91266847391770) (lf 103364831715468) (lf 103364831715468)) (lf 57729259987013) (lf 140754602934462) (lf 7895918118056491204636)) (node (node (lf 128105521160357) (lf 15570255976) (lf 128105521160357) (lf 128105521160357)) (lf 1098999269854716100) (lf 3326247) (lf 9372062982216054931510)) (node (lf 64324987297813) (lf 17114587343) (lf 3309929) (lf 91270269943830))) (node (node (node (lf 95668115996815) (lf 127552879132686) (lf 95668115996815) (lf 95668115996815)) (lf 12819292319) (lf 66528440148023) (lf 981884780365135907)) (node (node (lf 1318945) (lf 747687706284572708) (lf 1318945) (lf 1318945)) (lf 8560262142083443753096) (lf 3260675) (lf 9297996768450533867548)) (node (lf 11068532865974057410596) (lf 135254427492550) (lf 3424567) (lf 9298239989218691383372)) (node (lf 12819292327) (lf 1810593) (lf 3277173) (lf 17248321572))) (node (node (node (lf 29139004497941) (lf 13153894420) (lf 29139004497941) (lf 29139004497941)) (lf 1515697) (lf 113643749955257345633878072) (lf 1080980466318344227)) (node (node (lf 98967590600869) (lf 11140743206) (lf 98967590600869) (lf 98967590600869)) (lf 999913480378695822) (lf 3195149) (lf 8043618172535514284062)) (node (lf 12819226791) (lf 14564270233) (lf 3211591) (lf 88519813054472)) (node (lf 12416639145) (lf 136905372803273) (lf 3391869) (lf 17248977012))))) (node (node (node (node (node (lf 548875) (lf 141302814310504) (lf 548875) (lf 548875)) (lf 16711622837) (lf 136355549880488) (lf 3359103)) (node (node (lf 30238650343447) (lf 901140) (lf 30238650343447) (lf 30238650343447)) (lf 2105505) (lf 9445854497302006923448) (lf 1144034160575987747)) (node (node (lf 1324083581899038754) (lf 135251071254566) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 5436465169) (lf 3408145) (lf 8043699237328807100446)) (node (lf 3288719405) (lf 14899970267) (lf 3490127) (lf 1157559253780561928))) (node (node (node (lf 109962438312073) (lf 78074720927756) (lf 109962438312073) (lf 109962438312073)) (lf 4094074909) (lf 1648379043718479918) (lf 711652306357305368)) (node (node (lf 32437673631771) (lf 884758) (lf 32437673631771) (lf 32437673631771)) (lf 12027664488512367419458) (lf 140754468700348) (lf 8855193843688383250456)) (node (node (lf 97318121824421) (lf 135253218738246) (lf 97318121824421) (lf 97318121824421)) (lf 1522266157712302146) (lf 3293467) (lf 9371765743541136310324)) (node (lf 16174686381) (lf 1826911) (lf 3514795) (lf 747686058359308302))) (node (node (node (lf 112160656195725) (lf 9529638926) (lf 112160656195725) (lf 112160656195725)) (lf 8523341883) (lf 139104933028053) (lf 1080956277062393896)) (node (node (lf 52228882915351) (lf 15570108442) (lf 52228882915351) (lf 52228882915351)) (lf 119310502125765) (lf 1056881) (lf 9371657643955939688476)) (node (node (lf 8560118009301034123400) (lf 16375513198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1098999269854716100) (lf 3391789) (lf 8043735281518988918842)) (node (lf 12685058213) (lf 1056857) (lf 3244399) (lf 10805526550))) (node (node (node (lf 9346855575561) (lf 91262015422484) (lf 9346855575561) (lf 9346855575561)) (lf 516153) (lf 140204444672183) (lf 918844280247222307)) (node (node (lf 1319071) (lf 11006754852) (lf 1319071) (lf 1319071)) (lf 114912724033677) (lf 3416479) (lf 8855419025868775440412)) (node (lf 12684992653) (lf 8120901717) (lf 3375425) (lf 9150666044325327929434)) (node (lf 1515577) (lf 1712289) (lf 3309943) (lf 17248600134)))) (node (node (node (node (lf 40133852274697) (lf 10805526636) (lf 40133852274697) (lf 40133852274697)) (lf 1531963) (lf 68727060930605) (lf 3506559)) (node (node (lf 1252047979033067543) (lf 90162369609750) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 680003) (lf 69827243499579) (lf 1144046255204073539)) (node (node (lf 100067236446375) (lf 127556503011396) (lf 100067236446375) (lf 100067236446375)) (lf 14027448525) (lf 3522833) (lf 9150566932148176764958)) (node (lf 3288703017) (lf 8389369941) (lf 3293523) (lf 88520081457164))) (node (node (node (lf 1155085) (lf 90169349013516) (lf 1155085) (lf 1155085)) (lf 12685107381) (lf 111225898279995991730552880) (lf 1080947480969371672)) (node (node (lf 50029859659787) (lf 999446) (lf 50029859659787) (lf 50029859659787)) (lf 118211393167559) (lf 115457138711704186634747966) (lf 6346391615862070296604)) (node (node (lf 128104984289447) (lf 901202) (lf 128104984289447) (lf 128104984289447)) (lf 46734814781461) (lf 3195173) (lf 9371846809433940754486)) (node (lf 12550856885) (lf 8523604047) (lf 3228003) (lf 10804740116))) (node (node (node (lf 25840603766799) (lf 90169483231246) (lf 25840603766799) (lf 25840603766799)) (lf 4228243487) (lf 138555110105268) (lf 918828887084204067)) (node (node (lf 52231030431767) (lf 16509747226) (lf 52231030431767) (lf 52231030431767)) (lf 128107668906183) (lf 2105585) (lf 8043591149838238384156)) (node (node (lf 1532077) (lf 16375562356) (lf 1532077) (lf 1532077)) (lf 65426781003799) (lf 3408175) (lf 9298140900131284402234)) (node (lf 1499191) (lf 1827033) (lf 3408241) (lf 270362))) (node (node (node (lf 79724190736521) (lf 90162369609748) (lf 79724190736521) (lf 79724190736521)) (lf 1564849) (lf 136356019486902) (lf 1135017065582231587)) (node (node (lf 303139) (lf 90167336124452) (lf 303139) (lf 303139)) (lf 990906280989720716) (lf 3547567) (lf 9372026939125384740892)) (node (lf 1433647) (lf 14564384981) (lf 3506497) (lf 9372081028500401651824)) (node (lf 8120639543) (lf 66528037642313) (lf 3473785) (lf 1318994)))) (node (node (node (node (lf 1188989886728896521) (lf 9126969352) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1548475) (lf 1639378441600868396) (lf 711647908310794256)) (node (node (lf 84628054252200188107210772) (lf 90167335747606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1459208065542299714) (lf 68727732084845) (lf 8043492064049366286352)) (node (node (lf 1384489) (lf 135253084520516) (lf 1384489) (lf 1384489)) (lf 14027432137) (lf 3326229) (lf 9371765736944066543656)) (node (lf 7583703081) (lf 14832853205) (lf 3440987) (lf 747686058225090572))) (node (node (node (lf 42334217805837) (lf 108861046964236) (lf 42334217805837) (lf 42334217805837)) (lf 12685058221) (lf 140753663295664) (lf 981870486713819164)) (node (node (lf 1286173) (lf 90167335747610) (lf 1286173) (lf 1286173)) (lf 14362935495) (lf 140754603131102) (lf 7379409283991684235292)) (node (node (lf 97318121808009) (lf 15570157672) (lf 97318121808009) (lf 97318121808009)) (lf 102762974726248130400518164) (lf 3211559) (lf 8855401025763917086774)) (node (lf 12483739828) (lf 14967038159) (lf 3178857) (lf 10804740118))) (node (node (node (lf 9961593105864873598986) (lf 107761669537806) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12819325103) (lf 2023543) (lf 981880382318559267)) (node (node (lf 122056529404046) (lf 747687705345048612) (lf 122056529404046) (lf 122056529404046)) (lf 128106595131529) (lf 3219847) (lf 8043618171436002656284)) (node (node (lf 59926403915789) (lf 135247849963602) (lf 59926403915789) (lf 59926403915789)) (lf 1108007568621101254) (lf 3391797) (lf 9298239987019668127816)) (node (lf 12416639143) (lf 1810649) (lf 3506545) (lf 747687700647411745))) (node (node (node (lf 7674638256168252850316) (lf 11006148628) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548465) (lf 66528306077753) (lf 1135019264605519907)) (node (node (lf 1315079681179164706) (lf 90168141660196) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 114912858267791) (lf 3293449) (lf 8043591150937750011934)) (node (lf 11142328850567662002214) (lf 16711885013) (lf 3293509) (lf 725157614459142152)) (node (lf 8120639529) (lf 1621361844068098088) (lf 3219847) (lf 2105452)))) (node (node (node (node (lf 110512261243017) (lf 747672310437429256) (lf 110512261243017) (lf 110512261243017)) (lf 4094124077) (lf 69826572574767) (lf 981863889644052496)) (node (node (lf 118757994471560) (lf 107760327360534) (lf 118757994471560) (lf 118757994471560)) (lf 13691846853) (lf 114852675792889672121417788) (lf 6862891440528599253016)) (node (node (lf 57727112224777) (lf 127556637229126) (lf 57727112224777) (lf 57727112224777)) (lf 14027399313) (lf 3424537) (lf 9371765739143089799212)) (node (lf 11879702673) (lf 14832803997) (lf 3408225) (lf 88520215658510))) (node (node (node (lf 95118293082253) (lf 134149814779916) (lf 95118293082253) (lf 95118293082253)) (lf 16980091053) (lf 68727597867061) (lf 981871586225446942)) (node (node (lf 120958896832669) (lf 13153894426) (lf 120958896832669) (lf 120958896832669)) (lf 40136939708425) (lf 2105473) (lf 8043492070646436053020)) (node (node (lf 128104447385737) (lf 901228) (lf 128104447385737) (lf 128104447385737)) (lf 120960776315076) (lf 3375401) (lf 9372080996614564446262)) (node (lf 11363464596172608667668) (lf 14966972575) (lf 3342697) (lf 1318934))) (node (node (node (lf 113260302041231) (lf 9530343438) (lf 113260302041231) (lf 113260302041231)) (lf 17114325175) (lf 69826975031351) (lf 1144014369366499382)) (node (node (lf 270367) (lf 107763145932836) (lf 270367) (lf 270367)) (lf 1679437) (lf 3293443) (lf 9371783744745506291740)) (node (lf 11068532865974057410572) (lf 135254830145734) (lf 3473719) (lf 9298276018015710412876)) (node (lf 16577454263) (lf 1777873) (lf 3309941) (lf 11141390374))) (node (node (node (lf 46731190542357) (lf 13288128532) (lf 46731190542357) (lf 46731190542357)) (lf 1515681) (lf 136905775554793) (lf 981902372551442467)) (node (node (lf 11544101029) (lf 127554489745446) (lf 11544101029) (lf 11544101029)) (lf 122059751022734) (lf 3244301) (lf 9150422816960100646942)) (node (lf 11745419407) (lf 16711884953) (lf 3293511) (lf 738678858701897736)) (node (lf 12416639129) (lf 136905372803241) (lf 3416479) (lf 17248993398))))) (node (node (node (node (node (lf 141841429446666) (lf 1157559260223012968) (lf 141841429446666) (lf 141841429446666)) (lf 12416524441) (lf 131957033337000) (lf 3383707)) (node (node (lf 47830836387863) (lf 16375513108) (lf 47830836387863) (lf 47830836387863)) (lf 9445588753034933305504) (lf 9445854496202495295672) (lf 1117024657037197347)) (node (node (lf 1324087979945549858) (lf 11141070886) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 7583965261) (lf 3440913) (lf 8043735266125826129950)) (node (lf 3288719401) (lf 1802459) (lf 3162451) (lf 88519813840904))) (node (node (node (lf 900812294652559497) (lf 747674506507747340) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094009373) (lf 1974385) (lf 783709902542848024)) (node (node (lf 50029859676187) (lf 901142) (lf 50029859676187) (lf 50029859676187)) (lf 1468216364308684866) (lf 1153060609204125884) (lf 9371765728147973521432)) (node (node (lf 101716168335525) (lf 13288554566) (lf 101716168335525) (lf 101716168335525)) (lf 1522266157846519874) (lf 3391773) (lf 8043618184630142189620)) (node (lf 11879653521) (lf 8523604059) (lf 3539297) (lf 10805690382))) (node (node (node (lf 112161729937549) (lf 747675606019424270) (lf 112161729937549) (lf 112161729937549)) (lf 4228309039) (lf 139104933028021) (lf 1116985074618007587)) (node (node (lf 34636696870927) (lf 884762) (lf 34636696870927) (lf 34636696870927)) (lf 128106595147973) (lf 2105599) (lf 6862945485923151052828)) (node (node (lf 8560118009301034107016) (lf 16509747310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1761367) (lf 3457325) (lf 8043744288718243676218)) (node (lf 16443220149) (lf 729121) (lf 3285391) (lf 90170758299674))) (node (node (node (lf 82209907429036952849072140) (lf 108856348950548) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 499761) (lf 136905775308983) (lf 981894675969933347)) (node (node (lf 1319069) (lf 134151425392676) (lf 1319069) (lf 1319069)) (lf 121509793800333) (lf 3449251) (lf 9150566931048665137180)) (node (lf 97318390243469) (lf 5973385241) (lf 3408193) (lf 9298239996915272777818)) (node (lf 3825655861) (lf 9445732885817342951584) (lf 3408249) (lf 108862456561734)))) (node (node (node (node (lf 40134926016521) (lf 141303619682414) (lf 40134926016521) (lf 40134926016521)) (lf 67624059232283) (lf 62129722466349) (lf 3539327)) (node (node (lf 1252047979033116695) (lf 213014) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1613893) (lf 1702428837122097210) (lf 5829873768000938803216)) (node (node (lf 11678318759) (lf 13154222148) (lf 11678318759) (lf 11678318759)) (lf 14027448521) (lf 3178773) (lf 9298140884738121613342)) (node (lf 3288702993) (lf 6241820701) (lf 3342675) (lf 88520081489932))) (node (node (node (lf 24740957921293) (lf 738667312890281996) (lf 24740957921293) (lf 24740957921293)) (lf 12685107373) (lf 111225898279994892218925104) (lf 1143997876692082712)) (node (node (lf 50031738740763) (lf 134148203888662) (lf 50031738740763) (lf 50031738740763)) (lf 117661570236615) (lf 115457138711704186634616894) (lf 6641539521041959993372)) (node (node (lf 101716168335497) (lf 16375513170) (lf 101716168335497) (lf 101716168335497)) (lf 64327135158293) (lf 3260709) (lf 9371864823832450269238)) (node (lf 1499317) (lf 6375989279) (lf 3260771) (lf 90170758299668))) (node (node (node (lf 43433863553039) (lf 738668409717555214) (lf 43433863553039) (lf 43433863553039)) (lf 8523341871) (lf 136355885252788) (lf 981879282806915107)) (node (node (lf 86441664369572614550798358) (lf 999450) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 128106595147913) (lf 3162371) (lf 8043600157037493141532)) (node (node (lf 1532079) (lf 16509780086) (lf 1532079) (lf 1532079)) (lf 65426780905495) (lf 3440943) (lf 9371927876426256826426)) (node (lf 65424633159703) (lf 1827025) (lf 3441009) (lf 1318938))) (node (node (node (lf 97316511015049) (lf 107756703137812) (lf 97316511015049) (lf 97316511015049)) (lf 1564833) (lf 139654554370230) (lf 981896874993221667)) (node (node (lf 319523) (lf 90167336337444) (lf 319523) (lf 319523)) (lf 1695823) (lf 3178761) (lf 8043537107742221467678)) (node (lf 61026184060967) (lf 14564384969) (lf 3522881) (lf 17247862817)) (node (lf 3825639465) (lf 66528037642281) (lf 3506553) (lf 1056850)))) (node (node (node (node (lf 1188989886728962057) (lf 9126985736) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1564859) (lf 1639371844329504812) (lf 756683906732064784)) (node (node (lf 84628054252200188107210760) (lf 11140382742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1459212463588810818) (lf 68727329366109) (lf 9371765723749927010320)) (node (node (lf 22542605918217) (lf 13154336836) (lf 22542605918217) (lf 22542605918217)) (lf 16174948557) (lf 3211543) (lf 8043618178033072422952)) (node (lf 7583703057) (lf 14832853197) (lf 3539291) (lf 17248124940))) (node (node (node (lf 9887797112474236461066) (lf 9395912716) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 12685058205) (lf 1153054011328954544) (lf 1080949679992627228)) (node (node (lf 15944730714125) (lf 90168141053978) (lf 15944730714125) (lf 15944730714125)) (lf 14362984647) (lf 140754603131070) (lf 7526983236581629083676)) (node (node (lf 128104984289445) (lf 134155988795496) (lf 128104984289445) (lf 128104984289445)) (lf 134704738771141) (lf 3260711) (lf 9150666024534118629430)) (node (lf 1482805) (lf 17114587351) (lf 3211625) (lf 90170758299670))) (node (node (node (lf 96217938927759) (lf 108861181181966) (lf 96217938927759) (lf 96217938927759)) (lf 17114325179) (lf 69827109511255) (lf 1080959575597277230)) (node (node (lf 122058542678175) (lf 747687705479266340) (lf 122058542678175) (lf 122058542678175)) (lf 128107668906121) (lf 3227907) (lf 8855274910680699322396)) (node (lf 59927477723149) (lf 122060287959238) (lf 3359031) (lf 8855419052257054507084)) (node (lf 16577405111) (lf 1810641) (lf 3539313) (lf 747687708901818404))) (node (node (node (lf 7674638256168252850312) (lf 90168141053972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548449) (lf 113643749955258445950812216) (lf 981897974504865827)) (node (node (lf 1315079681447600162) (lf 107763280150566) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 122609439662223) (lf 3326217) (lf 8043600158137004769310)) (node (lf 11879702695) (lf 14564368537) (lf 3342661) (lf 88519813005320)) (node (lf 8120639513) (lf 1621357445551554600) (lf 3244411) (lf 1319022)))) (node (node (node (node (lf 92369178460297) (lf 9127477256) (lf 92369178460297) (lf 92369178460297)) (lf 4094124061) (lf 62129856700463) (lf 981863889644314640)) (node (node (lf 118759605141657) (lf 13288128534) (lf 118759605141657) (lf 118759605141657)) (lf 14228717765) (lf 114852675792886373586534460) (lf 8043483061248158040088)) (node (node (lf 89462576903014139050622984) (lf 13288439878) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 16174948497) (lf 3473689) (lf 8043618180232095678508)) (node (lf 16174686383) (lf 16980353229) (lf 3440993) (lf 88520215674894))) (node (node (node (lf 112711552868493) (lf 9396240396) (lf 112711552868493) (lf 112711552868493)) (lf 16980091037) (lf 66528305913909) (lf 1080950779504255006)) (node (node (lf 990895282853224588) (lf 1098986069003108378) (lf 990895282853224588) (lf 990895282853224588)) (lf 57729259986953) (lf 1056895) (lf 8855148809891132719132)) (node (node (lf 6789194545579406164104) (lf 16375513196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 134155184308437) (lf 3424553) (lf 8043681238323460374586)) (node (lf 11363716799950966136868) (lf 17114587295) (lf 3178861) (lf 2105366))) (node (node (node (lf 113261375783055) (lf 135249460641806) (lf 113261375783055) (lf 113261375783055)) (lf 12819226783) (lf 1684412239320891446) (lf 981886979388424227)) (node (node (lf 270365) (lf 882795694300626980) (lf 270365) (lf 270365)) (lf 59928551661581) (lf 3318163) (lf 8043681221830785957916)) (node (lf 11879686309) (lf 5973401685) (lf 3359035) (lf 9298239993616737894484)) (node (lf 16577388711) (lf 2105561) (lf 3211639) (lf 17248337958))) (node (node (node (lf 46732801155093) (lf 671764) (lf 46732801155093) (lf 46732801155093)) (lf 2105529) (lf 136905775456473) (lf 1080983764853276707)) (node (node (lf 12080971941) (lf 11140956198) (lf 12080971941) (lf 12080971941)) (lf 999913480378695822) (lf 3326221) (lf 9297996769550045495326)) (node (lf 12819226767) (lf 67626072694811) (lf 3342663) (lf 747686057956655112)) (node (lf 16711622839) (lf 132506789159081) (lf 3473789) (lf 1319034))))) (node (node (node (node (node (lf 1122313) (lf 127554154348648) (lf 1122313) (lf 1122313)) (lf 16711622825) (lf 136355079848104) (lf 3408255)) (node (node (lf 47832447000599) (lf 16509747220) (lf 47832447000599) (lf 47832447000599)) (lf 565315) (lf 69827377979483) (lf 1135039055815114787)) (node (node (lf 100617059377319) (lf 108864805060676) (lf 100617059377319) (lf 100617059377319)) (lf 5436416017) (lf 3457297) (lf 8043744273325080887326)) (node (lf 3288719377) (lf 1818843) (lf 3195219) (lf 725157614727577612))) (node (node (node (lf 1812045835) (lf 9395404812) (lf 1812045835) (lf 1812045835)) (lf 8389107757) (lf 62129856946281) (lf 981868287690563608)) (node (node (lf 50029725442059) (lf 16375513110) (lf 50029725442059) (lf 50029725442059)) (lf 1468220762355195970) (lf 69827243729007) (lf 8043618169236979400728)) (node (node (lf 92919941079177) (lf 15570108498) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 3359007) (lf 9372026952319524274228)) (node (lf 16174686377) (lf 6376087583) (lf 3162467) (lf 17248141326))) (node (node (node (lf 112161730035853) (lf 9529671694) (lf 112161730035853) (lf 112161730035853)) (lf 4228309023) (lf 136905641074869) (lf 1116985074618228776)) (node (node (lf 52228882915343) (lf 901146) (lf 52228882915343) (lf 52228882915343)) (lf 110514274869385) (lf 2105597) (lf 8043537106642709839900)) (node (node (lf 12550791341) (lf 999534) (lf 12550791341) (lf 12550791341)) (lf 65426781003847) (lf 3506477) (lf 8855419042361449857082)) (node (lf 16443154597) (lf 106390194915959185433296928) (lf 3342703) (lf 90168610816026))) (node (node (node (lf 82209907429036952849072136) (lf 180244) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96718788214909369626001440) (lf 139654621749462) (lf 1080973869248479267)) (node (node (lf 1319065) (lf 135250937036836) (lf 1319065) (lf 1319065)) (lf 120960239378628) (lf 3482023) (lf 9298140883638609985564)) (node (lf 103915460010125) (lf 5973286937) (lf 3440961) (lf 9298276037806919712880)) (node (lf 3825655849) (lf 23757078562) (lf 3424633) (lf 141300532609094)))) (node (node (node (node (lf 40134926082057) (lf 10805526638) (lf 40134926082057) (lf 40134926082057)) (lf 1414164371881811994) (lf 68726792233005) (lf 684626310546522128)) (node (node (lf 13745439023113) (lf 747687700647411734) (lf 13745439023113) (lf 13745439023113)) (lf 46734412161093) (lf 1702429936633724986) (lf 6862891436130552741904)) (node (node (lf 12215189671) (lf 13154238532) (lf 12215189671) (lf 12215189671)) (lf 16174948559) (lf 3277077) (lf 9371927861033094037534)) (node (lf 7583703085) (lf 8389369933) (lf 3391829) (lf 738678858970333196))) (node (node (node (lf 42333143965709) (lf 91268860657676) (lf 42333143965709) (lf 42333143965709)) (lf 12685107357) (lf 140753663492304) (lf 711654505380560924)) (node (node (lf 10404369013426366930954) (lf 747687700647411738) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 117661570236615) (lf 115457138711704186097745982) (lf 6715326497336932417564)) (node (node (lf 128105521160359) (lf 16509747282) (lf 128105521160359) (lf 128105521160359)) (lf 64327135043605) (lf 3309861) (lf 9371873831031705026614)) (node (lf 1532085) (lf 8523603999) (lf 3309923) (lf 91270269943828))) (node (node (node (lf 9961593097067841052682) (lf 91268994875406) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 8523341855) (lf 138554908508340) (lf 1080958476085461027)) (node (node (lf 86441664369572614550765582) (lf 91270471270436) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 128107132035269) (lf 3187075) (lf 9371765730346996776988)) (node (node (lf 12483674284) (lf 1108013059601662034) (lf 12483674284) (lf 12483674284)) (lf 135804250415303) (lf 3457327) (lf 8855419050058031251528)) (node (lf 11437260579666835849238) (lf 2105567) (lf 3457393) (lf 2105370))) (node (node (node (lf 6493974569610265067656) (lf 213012) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2105535) (lf 2039929) (lf 1080976068271767587)) (node (node (lf 1351717) (lf 1098968476817408036) (lf 1351717) (lf 1351717)) (lf 61028197523471) (lf 3211529) (lf 6862963501421172195358)) (node (lf 61026049777679) (lf 16711885015) (lf 3547567) (lf 10805583994)) (node (lf 3825639449) (lf 66527500509225) (lf 3539321) (lf 2105426)))) (node (node (node (node (lf 92919001391241) (lf 9127018504) (lf 92919001391241) (lf 92919001391241)) (lf 1548349) (lf 1639378441399271468) (lf 954842291477438480)) (node (node (lf 84628054252200188107194376) (lf 13153894422) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1459212463857246274) (lf 68727329366077) (lf 8043618164838932889616)) (node (node (lf 57727112241189) (lf 1107993268660912196) (lf 57727112241189) (lf 57727112241189)) (lf 14027432081) (lf 3277079) (lf 8855355982071061905448)) (node (lf 11879702701) (lf 14832804045) (lf 3318163) (lf 141296640294924))) (node (node (node (lf 9887797121270329483274) (lf 127552744914956) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16980091061) (lf 2007157) (lf 837756396606275614)) (node (node (lf 85837127663781805736280076) (lf 11140382746) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1646665) (lf 1153061708849987774) (lf 7822131141761518780444)) (node (node (lf 101716168319113) (lf 135255500439656) (lf 101716168319113) (lf 101716168319113)) (lf 134705007206597) (lf 3309863) (lf 9372026953419035902006)) (node (lf 64325524299797) (lf 14967038111) (lf 3228009) (lf 90168610816022))) (node (node (node (lf 113811198713999) (lf 9530130446) (lf 113811198713999) (lf 113811198713999)) (lf 12819292335) (lf 69827109511223) (lf 981883680853491747)) (node (node (lf 999903581619609742) (lf 9002758795676143108132) (lf 999903581619609742) (lf 999903581619609742)) (lf 8560262142083443769480) (lf 3252619) (lf 9150422815860589019164)) (node (lf 11068316686594672459788) (lf 135254830153943) (lf 3408183) (lf 9150666036628746534988)) (node (lf 135802102669479) (lf 2105565) (lf 3178869) (lf 747687706754334756))) (node (node (node (lf 7674638256168252833928) (lf 11140382740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2105533) (lf 113643749955258445145505848) (lf 981901273039798307)) (node (node (lf 99517413531813) (lf 108862791794726) (lf 99517413531813) (lf 99517413531813)) (lf 122059751022790) (lf 3178765) (lf 9371765731446508404766)) (node (lf 11879702671) (lf 16711885001) (lf 3162439) (lf 88519813021704)) (node (lf 12416639157) (lf 1621361843598065704) (lf 3309947) (lf 2105454)))) (node (node (node (node (lf 109961364504713) (lf 9127706632) (lf 109961364504713) (lf 109961364504713)) (lf 8389107771) (lf 69826438094895) (lf 1080943082922860560)) (node (node (lf 972878685320454280) (lf 671766) (lf 972878685320454280) (lf 972878685320454280)) (lf 14228750533) (lf 140754468896956) (lf 6862900447727854010392)) (node (node (lf 89464347826477860678582308) (lf 13288456262) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12470404365078758056002) (lf 3490073) (lf 8855419034664868462636)) (node (lf 11879686313) (lf 14832738461) (lf 3473761) (lf 88520215707662))) (node (node (node (lf 112711552966797) (lf 738668406630416398) (lf 112711552966797) (lf 112711552966797)) (lf 4228341815) (lf 1675407239156768852) (lf 783718698635870248)) (node (node (lf 17044242358287) (lf 13288128538) (lf 17044242358287) (lf 17044242358287)) (lf 57729259970569) (lf 1056893) (lf 9150296715071022415900)) (node (node (lf 8560081976655523119240) (lf 16509747308) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 134154915848388) (lf 3457321) (lf 8043699252721969889338)) (node (lf 12416622757) (lf 778329) (lf 3244397) (lf 17247649814))) (node (node (node (lf 113261375897743) (lf 9530458126) (lf 113261375897743) (lf 113261375897743)) (lf 17114325167) (lf 1684415537855774774) (lf 981886979388497978)) (node (node (lf 270361) (lf 108862657576996) (lf 270361) (lf 270361)) (lf 12249124504285802504204) (lf 3326211) (lf 8043699236229295472668)) (node (lf 12684992677) (lf 8120901719) (lf 3391803) (lf 8855419057754612645974)) (node (lf 135802505322663) (lf 1777825) (lf 3252619) (lf 17248583748))) (node (node (node (lf 1243039680132481045) (lf 15570108436) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1450145) (lf 9445854497302812360888) (lf 1117012562409111587)) (node (node (lf 12081004709) (lf 11140972582) (lf 12081004709) (lf 12081004709)) (lf 1712209) (lf 3211535) (lf 9371783745845017919518)) (node (lf 855780697969049742) (lf 12765570287955625000986) (lf 3391821) (lf 17248092168)) (node (lf 12416622761) (lf 136904835670185) (lf 3506557) (lf 2105466))))))
set_option maxRecDepth 524288 in
private def p15594 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2dc14684c509961cdc263873b007e1cb4204876d060a0e3c04a800709921ce425d828104fa0b1440183ed0e2605140a18111019600ac17082df0afe138c2cd83c700ae05840224057898a0f84141828100ea015c02a83ac8197131401f872d012a001c1f08283050201dc0658694816f0f741eb833a807f025400384cb09920f841ee803f016e0a6420182d8816f13142658737007e1c4c04a8007098e1cec1ee828304fa02dc20589a30e3502de26384c50e76132439c873108720bf4404403f807e02dc40482eb05fb1324263844885d70f841eb815b85320b9a05bc4c509921ce4263873b07ba0f5c21b84390e62028614c8342807f025400384c509961cdc263873b07c20f741eb840b0b9a1c6c4cf869501420bac16c802b007e0fa4367815b0e620b7c18080b685bf025400384c509921ce41ee828304fa0da44d040b7898e131439d82290722132c39b8309032a0384264873909760a0c05b415b898e131439d82290722132c39b8309032a0384264873909760a0c21c8363016f11e42f285e709c6139429285050b3a02dc03283c7018e01244cb86f6814313142658737098e1cec205871b0b9a025400384c90e7212ec1ee83d7050609f413b828d05321cc421c83630716056c1f484790bca138c2c7833301421a9403d89a482b7131c262873b05321cc426487390872132c39b8095000e102c38d828104fa051407b8451100a109c4064095898a132439c84cb0e6e131c39d83e107ba0a0413e82fd07d20fb438980950f020b640a2840b08121c6c39680f705321c8c228843b0f05025626284cb0e6e132439c82fd07da1c4c263873b135a006c00c86a50d2a037c18480950e5a0e3c20480cb005601a428184e30afe0b7a065c4c509961cdc263873b08121e5c017835e812b1314265873709921ce417e83ed0e26006434a801b0d4a26bc4d683e107ae025417582990196056c38d802d06bf1f44367415b898a132c39b84c90e720fb438984c7050209dc0b4857901ee1142065c4c7098a1cec26487390e6210e42658737050209dc3cb87990816114438d80f702d1025626284cb0e6e0c24264873906d2037c263873b005601a428185050a0e138c27284e70a86146c2b4859f012a032c367803f0e36102c113815a8197131c262873b09760f3c141826f072208a41e382670196035437b42fd898a132c39b84c70e760f841eb82fd08121cb42e6835f13560b9a2e6c4c509921ce41ee828304fa07d44d789a086bf131426487390e62131c39d843906be11243c1435f898a132439c873106c6131c39d8439097611e42f584e70a7e179c272850509961cdc17e84090e5a102c38d83e107ae0a0413b89ad06be0bac0b482d301de2014090845101ee1c4a1afc02b007a1a5407089a885fb1314264873909961cdc263873b09761e0440182cd05a626b417e85cd09ca179c4d7835f0e6210e41b1847886bf131426487390f0226bc40182cd05a61f843f382b70cb60c9c397835f054e0a542bbc9690aed26be0f981f50e26006c352472f8f02200c16682d3098a132c39b89ad05fa173427285e709921ce425d83dd07ae11e4180c43706850bf626284cb0e6e12ec1f083d7079e10b4182830106121cb4397869505d601ac17e49ad8326065438980190d2926ae26284cb0e6e131c39d82990e5a10243c082d3100526a61848068934f0a6419d49a58d9e00fc05e45f98bf617e24d1c99f0d2a00244d0c0a10d49267e1f08283050200f403b45738b2e15ca4cec99d0e4515e626384c50e76132439c8731087215e24cec0f703910eb639783ad0ded15c61f385710be2169a2bcc799098a1f442bc86ce8fa30f5c1418277017915e63e880b50f6113b62f884ec8a7314e42bc82a6933706e407a499986be13040f5824508b2099c23b898d0acd265e13783cf01ad265607280ba87630f1c25686030b310e4e1d8839305f110d6265831908690e56265843487270e4c1ca829e8acb15941334993884e108a17cc30d05f20f924c5c98b04cd264607b814485f30b0c17c498f89d616924c6c4e50bcd16862fd854289d313a42d083c69317158c301c6050c0514562f985148aa717ec2a9479187fe12123c7c7910f1e0a124bdc233033e0a1204cc0e70131034607180d0894b0e7425245f792f6145204fc0e706f2027a291c0e7013d123624685230b2e17da2aec5df0a0112c6302855c875712f41d584b0931312f42584987858a0ab24c2c161008116f62f885bc899f133c2de8410930714cc08145a98b520f9a4c0c5350a2f171428b457b8b2e15ea270c4e10a7115e6270857c89a7134c1448579055125fe145897e89ff17cc27f44d989b200124bfc2a9064a25f62bc897b8be6161a4bcc027052e15c426784cd899a0012298c4e10a610c8e145832292ef25a42c24963804e258a286c5f10a1925d608980fa8b17165c2c545ad8b5a0f9a4b9c3e7064616b62d685898b8a16224b8c2c5080114ce1f385330be616a24b7c5ad07cd14a62f8852889ef17c427b44d58bbe13524b6c4c9098e071c225496b8fb2045c3f849698be215c226ec3e70b5e136e26e84db0009259e0798965800a14a42f884cc92c702d401c49618552257e2bc84d309a31344002495d8b52256e2f9857889af135c2d5c5ab07cd25661aa846692af17cc299495583ba11a218fc28b063d) (q (ReplayFast.packedGroup 6 0x259401f8711090e0e0c2ce831f09960f841eb82e70b4e1d5218fc29d0b4e2564265867d12de1624193871f068a0c7c3f7471f807e132c26484c50ebe115423383231001167626584c90b4e1d8a1c1c7110fe6103c4b2803f090e132c1eb83cf070616740a5871e8e23259426584c707ae0f3c1c085b10ec9105e388841692cb1fcc21387f692c3049c07d495f837203ca4aec10309c216ea3b0c1130ec1256614587ee92ab0544078472d8e5a0a5245ec43910db15c414a456b8bf215aa406c0ed0b5520262d488058b4a0fda401c4f50af91f9e093810c83fb07f424147e3833a10ca00dc01b040a148a3f0c3350fa30b0c14e47c1884e1c4420a47bf80be016c3d8c19b00ed17460b585d08f330ee417b4797893217e42b24791839a04123c1c29f064e11023c0c0d500bd1db6119819705091dae18a83948ed30dd404e41a3834610ca3b0c1b501f914d62e185348db70d2c36d474d868e0a9a39dc39705d11ce618782b08e6f04a408644af931612ba398c1ff02851cbe190872d856e0d14159472b88de1122393c2d305391c8e4b280f08e4307f4240471b82320412389c2c505351c462de81c8855315ec15446ff861e10ca37bc42707e91bae45e832d10d91ba619683208db7073404646cf858e0a72361c2c105611aa616282b08d4b045407846958b46178a32dc2c50565181614e829b06d60e5c1f245fb856e17d6193829c8be706d407f45f1857a0a9a2f5c15112ea0b6c206829b056e0fd22f4c5a307cd179e153897d0641179609280fc8bc30c5c03a45df824604322ecc2e5053d175e08d80f08ba3072c08845c5856e16fe17682b08b6b13a430545a38b160c821a1c0df068514e61b28538893712fc24d459783fe25ea2c1c4c90f210a5e143829688f3130423c4477898211da256c4bd095912be25e84ae895712f42554291850e0a4214ac28705290a4e143829288eb130423a40f181d603c2153c289054d03ce07580f280d30384034406581c2019204bc0df012d024e06f8092893312fc24c4429898610a22b0c5a30b0500162b080048a27158428944fd8ac213f227ac56109e914662cb85188a23165c28844f38b2e13ca2a7c5d10a9d15162e885448b2317a42c845598bd215622afc5fb0abd16ce2e285d88a431714290450f8b8a143a2d7c5df0b7d13ee2ef84fa8b4b17cc2da44ef8be613ba2cfc5f10bad166e2f885b287cf16bc1f343c78b4a0f1a2ccc59f078d15ae2cd83c68ad316641e342678ad6099a26fc56904cd001626f800486430a2c190432585160c92066c0db0199019e0708066820b03b4082410381da040a154c2890551033e06d80ce8a4b131c292450981ce1422272c0e109c9173e075899a894b131c252407781d201da038c0e900e101be074806e80eb03a403a407381d201ca05cc0e50171035607180d48867132c2194431899610c2217c4cb085d026e073809a813b039c04e448589921212241c4c909051206264848088ff132423f40d381c6034a06bc0e301ad12e626284b8896f131425b44b5898a12d2259c4c50965128e26384a28943131c250449f898e127a293c0e90a4d159e13385670a7b17a429e456d84ce0f1c4c7856c8ac7158c133456f84ce15bc2b645cd80d601122c7c16f05de13522a4c6050a910d4e3f185cd07ba0f3c1a987f70ffe163c2e745dd82f604422e7c3d7079e0e0426287fb0b62129c3b0448f894e123a2e6c3cf07ba13242628958854b257c15244d5805213522e5c47108b9170e2e285e081eb03ac07a45c185120a922d8c7ef06fa1f3a2d3c3d7079e0e0a2cec4cb098e00fc3b284890e8d135e2ef85c2891f123c26b85f48b1f163c1a3834d0f7d163e40083490f81160614489608aff16b419245338a6604122bcc5f30b8115562d883e68a8725b43ec453f8e3a1224390450181da260a26ac0bf00a6001426a85008a73037403d81f1012d149e18e81a900e9149611e84a28857130c215451f898e080c2228480817b039405e449b8452126a28dc3c9079a0ba2285c36d07660c341f2434383ea0da41e38343012514261b8809c8a0f14e40824503899613244b844eb83e60482273c5a30a1113960ca830900c9138e26484c508cd12ee163829a885b10b437486db015a1b0a216c42d0dfe02943a6449d858e0082216c0a901461c3a16bc4c9098a2552141c5d10a7d09de2f4851a8177159c133403f898a132c04a86a90f7a131c3b584c90ed20f5c1418277007e1c9c21d82d70f6201e405d86ea85af02543de84c509961aa416b803f899613141e7828304de06b401f80d501061c421d6c0df012e01a428d85e90a090e3e302855486bf168c28f43438a3617a42ce433389ce141a180c6050a4d0bf62f985dc85d71324262846885c30b4c14d42df89d6142a151c2a312ba0f9a16bc4c9098e112a132c4cb099204a420141c98b4e0f9a065c4e70b9d02de07781c880af04ec07d403f8996132401f840100ad02561ee828304fa027202bc4c509961cdc2648739007e1cac1f587f0807f1314264873909961cdc263873b007e1cb420480570e6210e4224880880af0f8404a800707ba015c16b83e9016e0a3426284cb0e6e00fc3968305098e1cec204838f09921ce425d827d04ee032c01582e10afe160427184e70b9617f42168265031e064c24e871b0e2610dc21d899c80af) (ReplayFast.packedGroup 6 0xf4406c83e304fe10cc3a38195061210643a082f705f6012424485990ad215b4199830100ce0244067448986c20d9c3a282ab0e790ce607180e50916122419c448781c60394243831f863e1bf2333c3470dd1198615882b5056e0d1433044398cce21821b1c363087211d238bc3b701a91c46101844709091c3e0d080768e0700a40024337866a0cdc1d846f181da0012377c2c705651b7e1de84b68db3071c22746ab82fa05dc142452d8a1e14b2137c28704dd07560ea81c103651a262d584d713251a1e14589728d0b0b1420244d389a6161a339c15301e119be0e380fc882f124c20b427784ee02ea1c0c3d107b20e02311c1ff0c4519ae1be83248cd30b341584667907e02fc435435b832a0c24215435986b60f2c1ac466386fa0c8a0b3c3c907aa0bea0b2c16502ce0a12330c32112ee0a52328c2f305ea0f5c1d882c305650f5e15583d705360e5c14e464f886a1ce41ca464b86920c82322c3a1132907de187842e807f043c12b81f7007d18c60a480f88c5f09841de80d68c4707dc087462182f20a12309c48909161a02308c37706e60a721ebc3d707660a741b583b0845705841c185cd045603fa2b5c56b093108ae11581990509183e1cf80bc8c0b04dc07d45db826e03f22e6c161070607fc07f45a7824e03ec11980fc881b1034337864b081619ca206c5a7081a102432845a78c9e103c343459d877212e2117c22f0081165e27a857486f3023c00a401b86f2006a2c1c23b050915c607580ed001207c42b3c5670239150e098810c8a170c740d484328a0f19f4344848b0cc108b60cf822d050902160bd810c80870f7c1e880e901c6039407380eb01da010c3e487af0faa1ee44c28793016a1884317808f010a02fc3be86310f46007c1aa82ab00b5010e1ef827b01d2038c072827507b209fc13680e701d6142c2a185710a0e1eb43e287a10ef602fc00f862f0c4602d403d878f0c72269c02145718f6a14cc3bb45438a1603a407280eb0a861ed43d987a90f3a26142b8878a8a87142c07180e701d6141c3d687c50a861e82299c0e901ce14ca283c0e501d22614073850b0a66141a2b8c0b500c61842283c0e901ce141c3d587790f3e1e3404780630c1d141e07280e70a0e1e1c3b9879b016a023c310450781c6039405f862f0a0e1dc405a87748a0f038c07380bf0c46141c04787888a8702fc04786228a67049c00e450b81d2038c281450781d2038c05f80630c25140e0bd805889f30d244bf409585120252271c319085d132e1db80d2806f00dc00984ef09f111664ab895b054e116408244c9838e06ca263c06b0b9a010c11c8994878b0f041e183c50912090c3cb44c5840e160a21ec23f03ca15921f2c23b09450f860e281b286f70dec04e412f825e075c087403f807e1db21eec03f0c090f5e01f850a872700fc1c943cf807e165a17cc03f05f10ec601f83e4850b00fc1424353846a265219cc5b10e190c7e05286d885d71104191858b0bb50b661d7824f076109be137829685af16a42d286f685231b7c38180a30e7d0a0635586f101521bba13ec06b003d09be075857084cb03b429941e18232040a04ac0ed069a0734283403f86a60f841eb83cf04de1f7c01f82c709760ac417482fb00d6025400f403f8efe0a443fc82d912b209943f8831f007e1324140827d05ae25b43fd87d9028a046c0f083ee85b303ac2a1429192b21fdc3f982650fe2109c01f84cb09920b64148868485b31fdc3f982650fe2109c18f803f0392166c1f8829188e20b5c3fd426f8fee1fcc13287f1084e0c7c26584c9098e0f841ee83d7050e0a3417383390ff209bc16c87510b3a22f43a9426f86721fe413787d907c20f5c14682e70fee1fcc13287f1084e00fc093829105ba0baa19cc26f0a850bae1c1879484df09bc3fc80eb050e09943f8831f10da131c2648327089109be075828d050e1fdc3f982650fe2109c18f843707ce07242b9859b052a0fc421c833884cb140c3ef8287007e09943ec80eb0996132420082b70806044c3f984c704de0f9c298857301e203cc1498295036a1034207832708a21d9c21e87f883c31fbc26484c708e21fe422483270bd20d2c3de403f86a600fc0b587dd0fe6132c26481e108020ac43f882ed063e1fdc21389930cd219120f0c7ef051600fc3f987f706a605ac3ee84cb099220342d785010226100c3f8896b084e04641c1877f0f2a0b1c3ef80fb05ba169a01fc3530fba03b401f85030fbe0784137c2870aa907863ee84c9099600fc20181130a061f7c0f087fb09c204140e687bc83c30a1c076855509c204140e582ea807f1fc418f87f30996131c1eb83cf03c21fdc213803f0ea61ffc1c084870e9d07863de87f10fba1fcc26584c904fa09bc26282ab0fee109c01f84e30ff607840e6873508aa1cca262c4c5079e09bc3c0464589ae20322d8c74b01461b9a262c3d7079e0e043ff87a70fe6132c263826f01ae1ef426287cf0b6202fc384870d0816052c37844c587ae0f3c1c087ff098e13143e785b1017e1c3c38684890df1169e0a8841487df191440443398ff21f7c26584c707ba0f5c3f7833906521d72148c287099613242d387570e2e19bc21c83ef0ae20a422d3c4cb0992131c3ac871907da1d6a2bfc34b0afd167626584c70cd6199c204866285471154151438382c203ea18fc7ff056e))) (q (ReplayFast.packedGroup 6 0x17fc274836506c20da435b86b90d7e111c05b86ad085a07bc1e2401d803e039407183d104da0e9425c842c8017007c07180e500161ac4053863700861372005c3d904ea128c07480e5003e029434782910daa0c240ca80e308ee10b425e807b074e0fec03380d9063e0e24405880f084e201c005841903ea0da42b684e9092e17b423c400b81d20394347801d0f0a002c00486d107fe1b1203dc0e501c6093c243401f803e0f8c13f807b08661d1a03dc0e7003e1a9c03d8749012e039436980e90d2e038c37c80d904ea0f6404884a30b6102460ca836903ea08a404880c9018e030c13384e706be0ce2048c22907220c240ca836903ea15b41e380c501820b7c27280b5068501ee04b801f01ce1a9c07286d301d21a5c07186f900ce0f7c13d80d904ea0f64049807b03e207a40f787150e521c9404884630e8e10b418483af0142128424084c50b62114c39e839106ce0b62050c0e70d4e039436980e30df2036421b8447088a1d0c2d8838d06ca15aa04bc0670edd01ee00f82630126025c07386a701ca1b4c074869701c61be403383df04f6036413a83d904fe099c2b280bb09ce0d7c06585f90a7a1cf403d8715001214e43a180a1094212142d883e907f20e4424d81210e8e03bc184840b00d21c74015816880f7007c1318093012e03a434b8067012201ec184874684c7038c37c80e5049e091c21684630e51024e072801f0da6038c37c827507b2088c114872506b616c203dc0e70d4e039436980e90d2e038c37c83df01b2099c2b2835f0bf2032c39e84c501421d0c1c6836500f615b4061809281970d7c2738367060d028621b84430b620e4424c409781d21a5c0c881950e2a02443a3401f80ce03a407180d901ca0a8c00f80a3043a1a4c04b83bf07860f041b2836106ce0da438287070e021c2c05080b7085a032c131856f0322065437683eb0e11098e1ef80e303e207bc37686f3088e1312065c3df04f6038c3068601095a114c24084370886115205bc3d104da118425b40a181c6039411f82430dea118c216409781c6007c05180e90d260874151827b01b2039413a80cb0dda00240c881f104c610b4148870909860c24050823f0dea118c38583ed012e0eb403480790a0a1bcc4c6853d08f213ac21b80b6812f07c40c8800901c6039413a827f005600b405a8281012e05a428e80ef050613aa050c1f10322002413380a109ce0e2a131c2a303e203a407180a30d260644004821d01b20f8c13f84bd0486028413380b509ce01a418482768197038c00f80a301d21a4c151806701b2039413a83d906c610ac13181e903ea07bc37a870b0de60244384830908c610b4065845308ca1c1c1d484ad0c1613a4199835b888a1282065c0e301ca028c231842d01d21a4c184821d07be09ec06c851f09061c84199870d07d210dc40884990bfa17fc06584e909520d6a231c3d104da118c25b442b81c603942158243090f10b423bc3d104da12e223ac27507b2128a215c01f014603a4071869307c609fc215819504ed115624c870c8857007c05180d906c608742b184b1003e0874033821087d70f8c13f83fd07290c1e0058307012e0e2e05a806886c7038c26184c10e120244385427788661c22050c009032209dc04b401f87b209d4072801f09461b9a00fc0e301ca1aec12082a3043e007c37281f506d212fc07280e90d22038c35d806707a203641f1827f04da202c05084b7085a0ebc1b183e9072a1b8c0ca8427095d0d8e07180e50d760ebc25f80e90d22036414886e3032a0c242b7856d0bde125423c429187c609fc21940a1897e0394074869101b20f8c22980a107d211dc2f7856f031a065436481a30dc502862298067101612fc07280e90d220f7c07180d907c60f6413f8395100e1b8c0ca83eb081215bc36e82910bde11d41b1843701421b8200fc21f097e038c07286bb048203a434882a300ce0f7c13d80d907c609fc215842d1016007c1ca8483090a201c3718453086e109c0ca84ab0c0e18342fc856f093207bc1c586cb088e1b8200fc06701ca03a4348801d0f0a002c00486dd07fe1b1a00ec0e901ce007c1ff801c803f03a4073801e88570f4413684b701c6039435d82a300ce118c36680830f85019e1e8826d0972019a20cc0e301ca1bec05286d6863f038c072831e87f7038c07280e70d36029434f433989ca02d4049433381460e4438642a381c6039407386a101461a72033c3d904ea128c07480e301ca0f8c2168339090e1a5c03382a3031a065429f81a30e8d0a8e07286d307b209d4251874b072208a407186f9075e093c07386a701d21a5c25e80d907c609fc19982670ade18342f7898908a60fec3a3839507d20a8c3a483f90e7a0c1c1b3856c8547039436983d904ea128c3a5839101c61be41d780e70d4e03a434b865f097a010c06c845506d21d142748479060e0c0c249873d05461d0415587e487f703642b785d501ce1a9c074869707be09ec184835b0ada0fa41b484830e910cce07186f9075e093c07386a701d21a5c25e83df04f603640f881e903ea07bc38a87290e921c94048874706120ccc241871108a611943a189890e8a0d742da433387d20ffc215873d0ba60d9c274409187c609fc1fd839480cf0f6413a84a301c603942168339090e1b4c3a5839104521be41d7824f01ce1a9c0748697097a) (q (ReplayFast.packedGroup 6 0x31443f426f90de21f401f80eb050e219c444837d0afe221c0ee810f02221774089814d108206cc01481b512cd02ae05586da835f03ac08b828e818b01fc15a40b1805202fc05884d8818700fc07583d880ff01fc23d82ab078a119a03fc47b00ce101c0d386fe80a725bc2e1807a807f0e4401f805300fe030c0b38447111a219c40a88ab11420cac06289770cc5030e44a807f818601fc44140c380fe030c09081af0652111c4378889110a21fc04b864f06fa19bc213867d087906be0b38121088e21bc4448813012e21fc327837d084e19f4143826f0391059e2998450818721dc03fc0c302ce0cac0d7807f088e230a03fc32b0fea11441e8881f0a26023c1a1876100fd06be22389470cc616144b487f512661144062881e82cf23fc061c167035e111c232832b02421bfc22c8043118611442138817018619e404781d30ed218a20d7c8b702cf059c223832b051a04843278295127206bc213843708b208ac33c4295812e0cac146837d0cc616144b48297052a0adc15984590cee19f4151840907321a020d7c4470ffa24e44a584510cde2084089834282cf11943ed832b051a0a1c48286630b0a16344b48297052a0b7415b882f056606bc0b3884f05460fe4381405391c622444588873072200fc467832b11d2198c23285870b0a0bb417e8969052a0adc159834508ea1774425802900a511d60e581dd00f6239a232c32b0cc110b623d844c872300fc1c8846110dd0ffe15b837887a30cac1e84391885a00fc1ff80ed08ca0ca41c8894710720df424981610be60baa232c3ff01da11941ff888288cb0cac1c88943038e03fc0b0883888c70d2c2d143ff81da118414383e70b1622241af866b064e0ca41a28885056619bc0e3844d056e044c1ff82d710fd1186076845888bf058407f442d885a21ca22cc32b07b30a1c1ec442d916200fc19580ed06be23a201fc8e1085a00fa22ac10f035a03f2166c47b01fe02b622680ad089500fe46082cd01da249c3f5803f11f10b3614387eb011a137442b8027035e20d213ec243059a09f2228c5a70fce049c4b0810f01fa065c12b8623050900fe39b812901fa00fc07d44478e6e04a40a480fa888711ac23383c3056910f61438113024e0b5c15f8812885b10b4460437189221caa13ec37104f910b649583e9084e10b407688e111f204843278931012e030c0ee81b103b212d428340c38086030a216c287039215544b485bd11c21c0c42b87eb126206bc41a82dd08220a5c2488493064e1b6449641af82c2173407f81af03861aac0a7442b87760bea1c8c2870721008640e802110691066047807e881f0bd417983b088070d4417a82b486e30dc4010412d82ea04b21fdc027104504b60bc812c87f3012405f86390776034a1f7c2e700410fae2cd82b706ed02c629080b087c71a542e543df8b16178a1ecc1c903ea25a439643d18b1a15d43978294878f0d2c0fa428f864e0a1c0e485bd0b3614a421382d707e603cc147846f036a10442488450815702ac19243c588d60f0e12d859c85970b2c1e0c34f05650b9e1e983db05ce131a1dfc32d06450eb608b8722845f08bc14043a98af60b7a18fc31f00b90e961dd80d480730b740a9803881870304061439185ba25e21c5c02700090e26196864a870f0a242c74385892623621bdc427023225741fa432f865e06e407a408d80521372029c0bf09fe145402985d101190d9e1a4836705bd0dde08b86f686d3043408881f902890ce608a86a50672004a1b3c97d06490d960dc832d00fe14b44af40b790060b7a010c06b04fa02dc0104363811e1a8a1b0c1170236206a1afc37d0d0d0d6e0ee85dc8687023c15f80c50b2e00521a0c1dd08d50cfe15e811b06f10ce60a8806100890cce1a484d30c950c7e02d825d01a90c1e19582b9052a15dc16fc349054d0b6610a828485470dac19d429187920f4c1aa4281808201141cf8994808f01042f0804684ff080c242427b8b66110213bc50d00fd094e12f846884a309441298110846308c4322412d850a075c096810e813b07ec04e427584be12e2137c9690189008e098802284db081c2424267839a041429a85ca84c713d42dd4243859a0aca115c34107a60cfa07ac0eb050e25bc2aa826f0b6614c4220840f01e905060a08554845311bc23540b3865e06e4143896f0aaa09bc287853105b602042e780b302a2011a10cc64707dd07d614585e883df03842b84195843210f20bfc2530455056e075896e81530c2c054414185121bc209fc179021904860ba85de81df050413c813e81cf096438b40e584c21b7a06cc3770989032e104837a81930e8429240c788b20fda062c2bf0529030e0878111024a048c31040c18426070c0d940b7840a0272056c23b0732128a054c30d0535028610986aa812f0e1c1e4838481270cb43434091820e05fa03dc4a708bd019e23d8400803f11ec201400b80161f3200ec16b00b1002e00e80e5003e002c05680e901c602a434682910d7a0c240ca84c301ce1a64033827507c60f6403d84a10d820e2410f8477085a090c40584090d6a02441b283670d6e056c359409181c6039c072869907be03642b4856d0c0607a40fa84ad0d5e1afc229872080f70074072801f001602b407480e301521a3414886bd0612065426180e70d32019c06c843708ea1b041c4821f0932) (ReplayFast.packedGroup 6 0x18bc341865901a6132c1dd867b0cea116c20f83aa8067093412586830c5e18ea000c0330ca603b40008172806300340184033801a00cc32940018ca600340008033809a19f4018c31d086500062a485c90a9616840068001006201cc01e803b02c619b4319850b0cfa15242e4854b0abe010c261830508521024340849f09460f24069863b00660b6432e806581460874107403381ba078c0e085630446195a018c3d505fe0c5c18e866d0cfa10a420483e50d010006006804301d619340a7820b04260854142800100e601bc1ea8317063a1814251840d11d900060758001005617340ab88b311e6089c112848d015d0036135818104e60034018861b035206840d2864100ca0b9c326865301d603b406d824b02e6152c01985a10056055c11382250d0201a6064863280cb00c430d81a90cfa0034329804d88361074341867506220ee417d40338cfa130c32680eb0a9615242d0804d0c6608942b1815702b207b40f980330816195c33f866d0d021114252404d8c9a03ac05e839f07421a04206822702b100c6006865304e6060407680650c82067c0d3864d0cfa013431d804b049605c42a884e709ca00ac01680310c66183c336406584d60344089800d0ca603ac076863b00960194086884880cb044c0ae80fa809b0034329826b0c5e035c34183a307760edc03286750cf60134319400d84d601a400684b90d05027e05c8632801b09ac03481970336186c0cc8641033a19f426180d70c76093c32680cd001a189c04181910cb2088410d81ab0cad00360cb819b0c360664320819d0cfa130c070864d04f209cc0c08303001a027c0f980cb0cfd027e07580ed0acd0036003800d013e1992066c3af049e186c070864d04e6060407580ed0606033432b81ed0ac6137c18082830a8a033c08e806302ad0336139864d0302186c18180cd0c660a0405c40cd875e093c07080eb005a055c2a085a10602159406681e7014619640d5c1ab0cb90c0e113822505e31a04322863283e303ac076800903e2064408e8221043614ec32b865d071e06ac0e7865880d30f240cd861b033a19f41848199032e09cc0348995008101a61e583c90c9a190413c8273030203ac05e8633005a08940ab854709ce01a400380090a46189a032c3c904e62652026c303030203ac076804d049a107c0b985510a9e139c2b0860900ca0bc41d5802d068e19340ae884c8687085425b42a5857a0a92164c2c90e721002058c37d01610c66076838683df0c643f14191832207ba19dc1a70c9d068e18c81a286670cac43b41318262043a194c13b01f900fe213803f07e10c1e237840685470c5415142bf880e0a8e0d38432851b0d1c190422b816a21d20bac287071503d623d8448811b03d4437808d01ea0afc14388891106219c1be834909f20d0c17780ed10820d6c43b408d81ea023443d40f5857e03d4183832b118e22341a4833303ea0bbc42380ed06b622da07ac2bf06560c1c07a808d051a025c0ba80ed120a22541be83490cee19ec14882a282eb07d41a4833a81eb025c14681dd06b604440a6817502f2002c0d980d1036a188c14280c1038a08d4115832906fa252c47480f512810cee1af88aa86531c143a180a30dc10c1e04688bf06560234194830701da23da194c32b012e0afc046828703ba043c0888113029a05d40bc800b036606d4311828501820ca407588de86531554343853106fa03cc474430786be249215fc08d06b20afc4548887012e0e4446542bf811a0d64143837106560afc0468329111a22fc1a5830703ea03ac461844711610ca61958097057e02341ac8329068e0cec0fa830701d619ec1be8939088e23a21c8c32b07220d244a681f506fa19ea1c8c08d12450dc6437809710ce0d2c1b8867b06fa22221b8c34b11120d0e2d6866a867707d433d837d11550ca6195808d06520d2c1e3867b06730df44924329811a227215fc2bf10ee21bc44380ed011a0a1c4b783e70b120ca44328869068e19aa194c0ed050e02aa15fc08d06560ca419c82bf11510ce607681f5068e0d2c44e4329865602341ac8903012e22541a581f50cf60bd6482837d116d0afe076832b011a248c1a481f484cf0d2c13340ab8156136a14ac0ed01d622ba046c08d0652025c15f8021050e0f4414a82f510b624fc4a080bf0e060d2c1be863b099619ea17ac4650656008417a84b3127e250449d837d094e1a0c1e3432980420a1c04b8295011a0cac15f894106fa198c2c6832908c223f2194c1dd0bba044442d8179017e1c0c173c0d10c750afe01088a2852b0084462429383b6132213ec1a500e909be1da84b281570d2c28c858b0155056e2128422818b023c04540c3804224a2059c02910ad02360108880807f0dc42084021852a09bc062803f01d60a3414380c311f2227c495815b09ba02342aa83e70392145c013885709ea14c42b9859b106a02cc496827d056e0acc15883450042023c15f808b124e073403f892e804320d440e82e7004109f601f83770526249c16d827d0672207214ac03f01d609bc062828708b2155429882950e06215a155c3b509710a562ee808502f606c4089828f92aa053a137c0c3118106be23d842d08960e6419d40c3818a0cac06140c590fa219c437826f007e03ac1438883111221dc1be857f01860f9c44383290b16221433581af068a)))) (q (q (ReplayFast.packedGroup 6 0x7640e9817b096a1a0c004865d029e02140cf8285015e08ec0b186330c2620b4075804c801300040bd800703a607641ad804301d6084c1428009112623c400680e700b20694042400d81d619ec1a588ea8013001c0ec81d30086084c142800106b605ec25a86830ca6107c20d86750cfa06a41d28502800f00042ee8017000e06cc10a800d08a603b407588d911aa12d4004400d8cb200343298245000e195c0f28001009203b40e8855b0a9e05c40c1814b0c990036003814d036500262538682800f005c32c800101d603b4003817b0fa61f5c004865d047e234401881ff001a1902018c659000e005c07680eb000205ec3e987d70012010c35583e1046e235c46983850d01003607580ed000205ec3eb81b50402070431388d710e20cb41758323043e16140c8850d0c36020402a863b01460a52004c0010086084c00680a1028e078c10081c103fe193431386410012062c1c78563044e0894340803b0c65001e00085dd0002005c00381ff0ca600c40c08183030e04f4326861b046601ac0b4403181d6005c07687d70fa6000400381ff0cb2194c122804902e215442a484e700d2005c0008049008603ac07682170062085411682850c9a069c0d288d30cfa186c0aa84e4806303b4075801711b2197410688ae800f19643298245009203ac0768641030a079c0b8854d0a7a156408e81cf0212001c1008030800f001c07580ed013200c6438808f0c4d005e32c80010092010c07580ed002e070c0df81c70d56194c122803102e215342a5853d0ab21684032864103ce047408f81cf03a2001c1f48453013211fc313867f010601ba032c0010086070c0df86ab0ca600c40e380eb01ee19340a78215050a127c0d386810cfa089c2058158806306140c1864101ee193200bc6590002012402180c10366085400680310c4e01942a680170ca61aac0a3820501f1005e02180ed02e2005c0c0828480cb00c431386590366003432b81e501da15640e8845300ca0824066867f00df18ec22b80e50d0501960d980310c4e08540608043050a057407c8133013100c632c81b3001a085432b81e501820004024804301da037c01886ab050a194c0c0815d02e2193407c85490442069c2b184c30cf900c632c81b3001a195c0f28001009203ac004855b0aae153c2a980170ca6051c32680f90442081c0dd81bd0cfe01e421d863304621a0200bc27901da05c40c28189030e190433e861b02720c741ca400d842a092412386830c760ef425c4009842a03b406681cf0c76021c06a83b70cf500060048031018200c432c8009002e0004006804301da01bc32e823f00e606fc142825d04be18ec34180db097a01f431381e9010601940e7407d897a036c32c865d047e03b4065867f03d6115c0e880658aae0e3c2af856300ca087c1784073806206cc037c009000200340218215028e0a140df80f9024a0814313800d0086085414280090002051c0df80f9026e195c32680ed02fe01bc30d80b90c6600b403c8824806300340008257008600240188285006706fc0fc86308063095c0e180910c61002600480eb10950026019800d008603ac004803103a6077414282130cba01cc11b84b50d06184c4744073801a00cc02180090062074c1428001020e19040ee80170cae07b406882130cba085c075863b01b6090403985650abe01941088633047a12d4309868280e71f1c05f87b6806300cc00b8001001a010c075865900e618ec06d82470062084c0a382850c9a078c066855b0aae0e3c14185450aa601f432b82210ac6055c0dd87c7005602d404f407d83c6091c07580ed0402080c0ff86270cfe190404184c1023a047c0f8800707da186c293867c806300240398033002e0034021807d050a00c4087407d8cba18ec32c80eb00fa1a0c0d982350c6612e405183b51116022433d407d842e197431d824701b603b425e807d0cae07940ca80bb0abe156410780bf039d01f632e863b01d608d411b86330c26028c45a407380660342026c22b116900ee1d084a08067000407580ed042a09740bc825f0cba18ec14a8683014618cc064861311b100c6075826904e208140ff86270cae034431d843900f201f431986770736265200bc0170c36063432681490001005e000800d008603b4018867d031e064c32686410066057c07b81610cae01cc03783d5079a005c09b81270c4e034c14280bd0c76095c319865900f2020c43140338002051c0218009020e05e41e781b2801303ac07688490002223c14a80bf0c76097406840018ca600040c481870cfa00c430d40018ca600cc006804301d603b4000861b007618ec02581710a9a14f42ac804d0426085414281e3019a19640fc81fb0c82189c004811c819b078c07681cf03a2022404184530cf6189c104867f08ae1a0c1da8342809b194c07680330002186c01d863b009605c42a5855f0a92038400680430cba019431980af01921a0425f821f0ac6078c0268284815f08e40a7404d8ca600cc01d863b01da000430d804b02e2152c2af865d00ca18cc2a480e1009a196432e80c90d0212fc10f80698ac607ac0f4867f0196189a026c65d0ca600cc000861b007618ec02580ed04b60764341884510a2028c03486128077194c01980ed0c5e1a0c01d81730836107c33e8675061e10aa01dc03b04b2034201dc54f0c12) (q (ReplayFast.packedGroup 6 0x18520c9c17303d20b140c9418386260ab20b9c287041100b6101830b050e0a2c1448919041200b40c982b2805b0a2c1018289123224ac143820906160b6c16182c7058a05cc40e892705ca0e7c494842f106a109c31a802d0226089a016c427056e015c0c1817f005a187a101c28705160a2448c82090d52080c18981e90569080e143820905160a2448c86a9055e080c0f442178c5618b420d862483d308a40c982990d9e0adc050828b042e07a41ce881d124e24c4494889f044e192411184931259089e08d811911c2115447c42178516249c21782168327064c113422985160a2448c4221884e24aa017c61f005e18d2108c5e30a320312050c28b050e08241448919013a0a241458919124e02841108211042f0a2c4978929042e24c2110c221044f0a2c14482b112310886145828704120a2448c83b30441085e495826f084e129c34540a1850e0824144828b12320d4405082c704410286144828b1232227c4938929103a21f4050892b014e023c10b4223873a112423783f70b7213cc1bc887c844302a40ab421f87aa0f6c19e82c1053907a61a881e8843b25444a98427129d086e16281f480ef0c7c03b87b104d61e0210bc4270c55018e1458835103a018c42b418181ba17ec0c04213818a17dc374421187fa0cea107c11907e9083614e809f05350826145890880db01f40b1806d002d08161a381bd0b1619aa02ac0550d49080e15881d080e30c5c038420186da0d520fec26b03f907fe15c812681c3043c088811302d603820fec1a5002d07de16183c081c303842e280de814f138c0fb82b081030d1411440018372257c29785110b160cb41df8081014e00020fdc407054610020fac2bf080107ce225844f06e607f2063c2bd0232169406341f18dde0b1c0548193056102a605486c281e7046c07941278512049a0cdc2890335001e0ee8006833f07fc0cf411d851204720f6c47b089208dc21641e788d60ed423440198636006413e41a980fa059409a80fa802b0af408c80150be1019e14d81a100ce11ec1e682be80b7017c02d81a903ce1ec2045c95b01160a9a0f5c46d08d20a440e883b706de04920d4c1a90f7d022e4ab85150116003c08241e9869e04920f3c3170535077e19380dc833f067c4c841078516041a0ebc1df03ae01f20f2c1930565015e21382b709c6190c06f403d8196109c267402585c21c9c1698057065204ec01e802504021da20f1c06b002d038e071807906360a6a091c28902450276162809c82ab0adc0aa41d38512039a0e8c3cd07b60d520e7c2f305820aba09ec47b00ce101c0d3813c83930a2c06541bd851203020ddc46b08d2095415541ab858204920d4c30d0636016a0d0c29d00ce0c540b8419b81820bbc154409d85660ac404e8192832f0acc04b82b0832b0e5c09241938766055a0c8c2430e4e12ec334836b072e0ecc04e812480470b4c0118726831b03fc07d81b5022610642fd8378831711c440280be83130ac4159830b02b100564018014830f167c0654185834e0ff421a40e3862e038a0c1c4270dee10542d785b683030a240a1874c82ff0c4403c4175877a098425c409d86160b3c14d400b80160272096c00b025905ce005840e82e3002c19b4169801619420b2c00b02c9058e00586aa82b3002c1eb415780160f720a5c00b072504c600582f8824b002c1d8407d80160a12011c13100fa008a071c03d0e1d02c60a582968017002c105814d024a038c05840e9884e0d8a071c0e901c6016205dc349017502c63e687a50fd61eec05887fc80170e0400540ab851602aa0aac2db0535052e2b980c0828f0a2408180b90a6d04de14581368287256c05f4137826e0c920a0c2c5053904de002858c826704a408541278b8200142be412585161faa02ac0b90a5d0006000805482470004152411f800205d2029c00100a502ae00080aa823b00040a0410980020f1a083c0010afd03e600083ac81db000438140938002024a075c001082d039e00084dc81cb000434340e180021a2206fc00105ad037600081f481b700043e040d78002123a069c00109a1034600084cc819f00042aa40cd800225ba065c0010391032600085aa818300041f340bf800216a2002c001000902f600084d4817700042c040b1800202c205cc00109b502be0cf814281470b1c162814281430814284409f872e0cf204ec0fd01fe048c2c14099865a0f8a04bc3b306ad024630884828113071c22640878a1a1062041c1dd021e0664088407d86ea0272003c469000e0dbc13f4079834a01da039c8bf06722462037c161029d01a60ae8065826603ea02ac28b09b5013645d803392120df448a4001800203ac0198049916223a41be88e08087142c02e40338066012401dc1bf0bc900ce021804d02ba057c1428149042a0004076803b01ee00cc0d9403b80760764085403383b200ca026c0310092010c0908285042a05e40a74049800200ee076803385ea23e2006c30f0fc500260e380f8800f07742364001812e001c0048001001a06fc0fc80fc800300040048031000e010c01986aa8063057c0e180fe801b003432e80010012001c02180ed0ca6053c0ae815f02c20a1412c825b03b218ec341805f01721bfc319867d0146106c45c401780b20e9402e400d8362001a004c00901d603b44674009800e000402180eb06b6) (ReplayFast.packedGroup 6 0x230c04c88c4801b014400f800d1182003c04388bf111a00561a480dd0bf60052043c1dd021e020c0f88023828a188c10381bb0365003600188b100a200344648023117e03342c4888d11820e244374023801e008c40b88c10cb60d14446886f03721ba419680870b090036007801f00a2003404fc47b03ba0d040f381d1040207d200cc46903ce09d4088400d88f6196c00682c9025e0d44095801902e207b204cc0e1118d02561a38180803f232c00f8091917e23041a3818100a10226108807a803f000c02888cb116207c440b809d1186046c06484d7118a2334463842701be129c15b85bf08410036354810d001a1a1200cc1d700fa094c0884015875206f2007c8c110de01440078091004a22fc00a88c9065a03741a4888c802b000c45b88c100a2003c0488089002a230c462850102d601e40e581c90b36231c00c842702a20fcc23781bb029d005600a813b003d02260018051002a044c07e80fb036a05444668095119203342d980891189025600a81130cdd024646088170122025446181c909da143446388c510de0054028801902a2063444640958006230440b8091119a0fa446288b710de1f2c463809511920cb424980cd00f2140406e85b302da110421f81b7133102560078015038e0b32048c8b70226046446188cd0006231400a805101f6054407e81b5003e23240c38088803f003c00a80fb003e11ec0d184068113000c075849305b61e0a00ac00300a2005400788c1111a009445f8089056e050c16f4089911a2304028800f002a009445f834903be0a72012c2c700950056458888d004a230c40b88b7118221bc04488bf06920052044c86f00a222dc08a800f1182072427683ff00970acc054835102ad009644688b71162205c08a800f00a22304437808f06ca232401282b7058a0de405b88be804b11ec09e840703f206ec0ea400f8096003c4658051116e2304446834b039a21bc01288c3011202644644089838e19bc2ed811301221e440448537064e118a012c32905c21c9c01281c7072e027c1ed82e8809722c446588b70096230c08b888d0117073403c404b801e230446588b700a20b4c3938191064e22fc1a3828d0b0e255c17e888d039a012c3c8400f9196028c05088c9102e22dc460800f11860464133888c801f22dc4608051014a22fc1a3800f111a073404580950b0e0adc2fa8320801f029445f88c1068e044c07e886f036a0cb433385e70b0a003c13b40a5813a0142050c817116e2304337886f111a044c05040a3916e205c46588c111620454437888d01430d2c0e680c513021e4203cc00304c901c616581ae80a3014445d406380060b740584051811a2302027c129026611ec20381ef003d005604780148097044c183845c808b000c06040438006033a005c03b038e230404688bb0122112c00581d904a2132201ac003019900be1858194805b000c280401b8006039a00cc00301b6055406f4003805a010c00d81850032000a00dc28b051200d448c40038516000c1448919050e082402180a10e26249c25d881d125600b400d802f00c601140a8816111c224a415a85d705da14ac2bc8992805f0a2c001828912320a1c1048713125600bc30f40438516010c40e828704120a2448c80030e260a2c495804b0036249c2188227033a18fa025c28704120a2c14489190d0a249c017804e80870a1c104828b0512246400184ba805b0a2c1448919050e082400d892b005a010c32d86a901420bb40ad868480870a2c493892b050e082414489190036000c49484bb103a010c0bd88f906f60adc14d40438516249c016892b003624a44c982ed0086012a016c28b12560a2448c85c709c200b402580a705160a2448c8287013a0822025c28b0512246414382090036195401782c50cb60284202402d850e082414582891232006c001817702f623e40818113005a1a14493822709762072016c28b0512246414382090fc60bcc3548430803708a40b98003097605cc025801b0d0a00b4145802f124e2074027c2270c8500be1458927084e24a200dc0a1005e05ac08882b507860a2c0018173014212ec40e82b302d6012c016801b10fa085c047889e805f05cc00180a10976196c077829b058200bc0d280790b9a028a017c0a1056a05cc00180a10976196c077828b11f200b40b78173051600bc0b48856805f000c0168173053e012c145839b124e24a44c28427106a00bc338404b82e6000c14d817304520b14271403787920f2c19e403581420aca016c28b1255000e14582891232000c0b981930cb5000e0c9828b051224640b986ef02e60a2c4938003006a00dc17289290226064c145802d10ae0a2448c817305660ad415b813100320bb41dd892b0dee109c2db861f0c7a135c0258992806f0a2c494881d044e08843214035830610ba001c28b103a249c016807100c600d400181a70ed500d614581e8800700b4038819300c618640b982030532185c1ae82b70c3e0a2c41a881d124e215c3f687e90512246416d82870006044c009803709e213cc0c784fb0aba16e401a83f7071a089415a82ed0296013c028861d074e092c052837f0b2a164c2b7859108e60cc2101c28b03260a2415989188307064c145828912320c2c0c1419385160a2448c8173005a02840c982e3062a0c5c342849d124e207403181e9844e))) (q (q (ReplayFast.packedGroup 6 0x5444a4023858e012c14e80231205005e00b890480bb023447c405b80b6006a02ac0dd06922252028c055003500f602a81d2802f005c47e400991f6002448088ff11fa01e42d780510b4a109c4828493007a17ac209405b905e0156013800a809b21e402680931221013e00280cc8033001400c402f82820b1438983350a3606841ab802f130d011e201817101e100de13180b6802702644ab809909de0af408c812303c20174009401d804e02444b1401781be027a004c1c7002d001600281c7003a0ca4004845f006219bc060811300fa085426481cb04b2095c02a80e1009d0076002801d038e01a406280ff02be02b403e80d9042a0a4c241401d800a071c080801781fe03f40578207015900160028017018a00da00bc017003a011c059800a808f010c08f800a802f005c0628005006f0e0c018811300ca0854064806e805b098402f805906221e6200bc017003b00c40b0845f0b9a0e0c14081a500fa0854037817d008e01d41ea8352802f005c00e804d008a003c07280d10dd50076080800502c20e0c22f85cd006203b40638102800b010c002800b004e02ca00bc909002e007406080c7020a02ec48c401d82020074076845e803b040401b805b01fa03fc057811301c609a406a8073003a00b202dc10100b603ec39880d700e5016e40e89270232067c06d8037002e010c04084e10b361c6c0e5801b009e016c48c80b900ee079415b820f0432087423881cd1159016e234846b02ea03e402d821f02b1005e00b80c1018e021c082c45f070605840e1810383520854140806f02fa09f2043c017010e031e1ed82cf0419021e01b82a105ee01dc04340178202031c22f80fd01fe02bc08980e304d200b40b5801b002e013a063c2a10202036c0768037010201442cd81ad103a03e42358927018e087405b40f983a208040ab40ed83860e0c0b08731034a0a0206dc61104fd03661e9837309461b62069c37d001503160df85da818306fc09c80fc8177087c0a0873b0e2502ce41a883d107603ac4134037806e146c14f400982ba04d4004406580fa0594032409f892609ec01a4087809e0472039c043000a013e062800a8093009c08e400780e6001a00cc04911dd001e003801910ad001e0038019113d001e00c8007010e24ac177800b0052013c0ff812702d6249c15d85431039021e00c8919000e030c00cc08d000f001c484800710a6001c043800b0052243c05d8896800f001c00580b30035001e04382a101820774003809f0031030604380c110ba2514069819a81830254043c0db10aa036c42980db10ae210c043885d069600d42c4885f0cd6002a00cc019017e0302069c349068e22a205dc2ef01750216279804481070124471407380e6033c0bd85dd010a06c40898083029d033e02488ea80e70234039817b010a044c1ad8097009a033c48780a11225033e48b81071135025e02488dc80e7025c03940bd817a03ca066c04911e501ce0468073120e0d6c04680730016033c05a891480e70d6c0668073113a041c49140cd86b6002c0668015040a22a2066c35b012a253205fc3db08fa0b440fa40498092238205cc3cd07b60d5c0e740498092002c06c884a8093012406680bf0172012400588e910e6224403d88e7080607dc0698125012623940b885d901d901ee0e6834b00f619aa05fc0bf119e0d6c07c40bf8172233c04bc087017e034c32d821b0d520dbc04b40f990e6236c47388910656042203dc3df00f5033643980cd11b503d62ec80f503da128a078c29d0fa2176420181aa81db006c076800a80a70d3402940ed804e20aa044c34d0111032e16982e1019607ec23e820c81d70df404940b991c2237c448834901710176176806100b902f629481c88173012405e40b5817219aa031c8fd0666018a01cc027016a010c27e8038811307340444053839a014a073c119005900360e6800c81c3017c0bf80588147228c05188a481bf05842f940db801603660528042815f03f405780fe812313dc048405787d2015a06bc19903f9034e17986c2811f01ac1174011811e0042041c151010503460138830819f0d1c1a48898819b0cac07240cb85a6019a064c16b0059031601483fa816f0af4107405d82d60172041c0b701e1015602a810480470c9c084400783ba008c088810f003205e4096814d07c206cc1368007079612e2011c1dd0106008c08740c183ba043c06c820c817f02140bd81f103fa0da2043c09d010d02f619280b98b1200d2050c0a10102082c294828e816f14c402140b1822e0fda02ac00f0a6d000e0018054807b000c01e40538006014a053c00301f1029600180ec8147000c06f40a18006035a04cc00301a5024600180d08103000c065407980060322028c003017d00160018004809f000c05e401f864e0392007c0030171003608b80788017003c0068167102e230400f88bf009e232400581cb111a0d24109886e8017000c00f88bf001e00340058167102e0144089812911860af4040404f8016003c0ee80030016007c45f800f001a059c40b804f11860af402881130103032c060859b0af60fdc04085f080a3003c00680fb0292042a00fc00f0016077400f400b9196024400188cb00a200340078455022604a4461800b1192062c15b81890535002e007800d08aa04a4005401f8006003c00684550252) (ReplayFast.packedGroup 5 0x3605f806704190026000800b1232249c495831910ae00340138835022e21f40048929084e004c40e80c9001d004e01b833e801f01ac0f1805903b600b40f5400d822e000400780a70026051c2978151103a05ac494814f011e19cc41a400980020032001c001019e000c004800d925e00344934009800202740618908800700040678007125221f44958021121202a404e81f103ee10bc49380ef01360d84074881c8003001c0048017009e005c005801900360004013815311120074053800305b624e417088208003005c0058019000220f40218045002a029449280ab10be02a4023894c8037250400bc0050106002c1be801900020144011801f003600a40e48017006a03942cd85bd0b120c9c335829f053a0d1416d82b70056110c23780b1106e03c442c402b9236247c01f891c803f027403382b706ce20cc00f80f4804700040058019004600ac3f0809d032e072402282b70b3602ac4a28377126d00ae0058017008a02ac4914023927601ec49f40198016023400c8023122601ec48740238032023401789168033023448a8001003211ec005808d0066008c221807100fe0d141a881ad026e11a4014817504ea017c4294023802e241a00cc0050016023404b80190392005c01a859b0b1219ac1a2890705660adc485890f06ee243200cc08d12290006000808d009900060128023000a00640058083005600c4000811501d620840658938806324d404e8015124100ae015802f81560112015c94d01d62522011c01910fe027400a887a803300640118025008614c40028083022e022c4af8886804b001c0084023800e002400a80430a6200141f480070106045c4af888310f600944404019802a008c00389010032045c00283e91242250c49e8025804a012c07780568047001c4808019022e022c4a44007800e048401d803100fa08540ec8179027e06cc07b814e802f0d2405a401191f2002604688f510ee0044467801700822254480832d002a23dc06e834b120600940044011804623dc43b801112020cb402a4011804623dc04688f5002200ba011c08d11ea21dc01588fb007a06e44808011004620bc40c811b010214a433988fc807b00ac47d808d11ea008c05e88188057023404e88f4802f23e400b882f0056018c47a402b802e20bc01e802b11ed00f600b802f807a20ba00bc01700ba23d200bc011120223e443b832d0022005c480402b805600bc05d404180b6004603288f7013a23ec44a8877004620640048043119e13d4298811b01e6175c0088379036a054403082b705020104117804b047a07cc0d940238046019447b402391f2008c44a406591f2)) (q (ReplayFast.packedGroup 3 0x45c0008009064e0a7415b80a28013001400080e501a622aa003c003004a00040038005011a22a445288ab112e034c04e88a1022e0284072816b064e039c3678814800f000c0128005011a000445288a3112e027402581c907d62282002c001113d000e0418005004900060038001000a0042000c0070022002c00080cf0006002448c887d12560c6442b800f103a004c497800d05aa0b4c4948909065e24b423d81af038207140d6806d02c600b423440138002014c498400d800221f4005800d121224a41f780391069003e000892b126221f448c8009022a0224497800f056e0aec0068908801f000443e808506f1) (ReplayFast.packedGroup 1 0x4002808d112e001401280010006002c0038095001201240068867064e0cb441480f5114d001e00380011139003600088a8800700044508003004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15594 : (runProg 6 (evenMask 217) (s15594,get4 s15594 0) p15594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h73 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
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
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s15594 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6648 u105 105),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u96 Z1451 96),(R (R Z2675 u114 114) u115 115),Z3879⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1656 96),Z3101,Z4701⟩,⟨⟨Z936,(R (R Z7609 u37 37) u101 101),Z936,Z936⟩,(R u48 Z2038 48),Z3385,Z5272⟩,⟨Z1201,(R (R (R Z2342 u101 101) u105 105) u125 125),Z3675,(R Z6012 u118 118)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z6862 u37 37) u101 101) u125 125),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1530 32),(R (R Z2808 u51 51) u53 53),Z4049⟩,⟨⟨(R Z617 u74 74),(R (R (R Z7371 u37 37) u75 75) u101 101),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1765,(R Z3207 u125 125),Z4932⟩,⟨⟨Z1015,(R (R Z7773 u37 37) u101 101),Z1015,Z1015⟩,(R (R Z2107 u9 9) u57 57),Z3446,Z5501⟩,⟨(R u96 Z1241 96),(R u112 Z2390 112),Z3762,Z6114⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z7045 u37 37) u74 74) u101 101),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1575 32),(R (R Z2971 u50 50) u57 57),Z4293⟩,⟨⟨Z736,(R (R (R (R Z7461 u37 37) u77 77) u101 101) u105 105),Z736,Z736⟩,Z1845,(R u48 (R u32 Z3283 32) 48),Z5071⟩,⟨⟨Z1039,(R (R (R (R Z7811 u37 37) u101 101) u118 118) u125 125),Z1039,Z1039⟩,(R (R Z2187 u74 74) u105 105),Z3527,Z5727⟩,⟨(R u89 Z1337 89),(R u48 Z2461 48),Z3820,(R Z6288 u75 75)⟩⟩,⟨⟨⟨Z353,(R (R Z7174 u74 74) u75 75),Z353,Z353⟩,(R u96 Z1608 96),Z3031,Z4537⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7539 u37 37) u101 101) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1950,Z3328,Z5173⟩,⟨(R u85 Z1127 85),(R u48 Z2249 48),Z3613,Z5856⟩,⟨(R Z1411 u75 75),(R u112 Z2484 112),Z3855,(R Z6552 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6680 u118 118),Z158,Z158⟩,(R u96 Z1458 96),Z2748,Z3884⟩,⟨⟨Z531,(R (R (R (R Z7271 u37 37) u74 74) u101 101) u125 125),Z531,Z531⟩,(R u49 (R u1 Z1675 1) 49),Z3109,Z4717⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R (R Z7741 u37 37) u101 101) u105 105),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u48 Z2050 48),Z3397,Z5303⟩,⟨(R u32 Z1210 32),(R u48 Z2351 48),Z3703,(R Z6034 u74 74)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z6924 u37 37) u75 75) u101 101),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1535 32),Z2864,Z4105⟩,⟨⟨Z628,(R (R (R Z7375 u37 37) u75 75) u101 101),Z628,Z628⟩,(R (R Z1791 u3 3) u51 51),Z3228,Z5053⟩,⟨⟨Z1019,(R (R (R (R Z7798 u37 37) u101 101) u105 105) u118 118),Z1019,Z1019⟩,Z2144,Z3488,Z5658⟩,⟨(R u96 Z1247 96),(R u48 Z2407 48),Z3767,(R (R Z6170 u74 74) u75 75)⟩⟩,⟨⟨⟨Z300,Z7082,Z300,Z300⟩,(R u32 Z1579 32),(R (R Z2993 u114 114) u121 121),Z4307⟩,⟨⟨Z740,(R (R (R Z7465 u37 37) u77 77) u101 101),Z740,Z740⟩,Z1850,(R u112 (R u96 Z3309 96) 112),Z5097⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R (R Z7815 u37 37) u101 101),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,Z2204,Z3536,Z5744⟩,⟨(R Z1359 u74 74),(R u112 Z2472 112),Z3826,(R Z6298 u77 77)⟩⟩,⟨⟨⟨Z379,(R (R (R Z7187 u74 74) u75 75) u125 125),Z379,Z379⟩,(R u96 Z1644 96),(R (R Z3047 u115 115) u121 121),Z4575⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7545 u37 37) u101 101) u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z1974 u101 101) u118 118),Z3337,Z5186⟩,⟨(R Z1147 u118 118),(R u48 Z2261 48),Z3617,Z5870⟩,⟨(R u32 Z1419 32),Z2628,Z3861,(R (R (R Z6601 u37 37) u101 101) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6710 u125 125),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R Z1488 u21 21) u25 25),(R (R Z2755 u50 50) u53 53),Z3977⟩,⟨⟨Z573,(R (R (R Z7312 u37 37) u75 75) u101 101),Z573,Z573⟩,(R Z1734 u2 2),Z3158,Z4763⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7745 u37 37) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2065 112),Z3418,Z5309⟩,⟨(R u32 Z1218 32),(R u48 Z2364 48),Z3710,Z6048⟩⟩,⟨⟨⟨Z263,(R (R Z6993 u37 37) u101 101),Z263,Z263⟩,(R u96 Z1549 96),(R (R Z2888 u118 118) u119 119),Z4165⟩,⟨⟨(R Z644 u9 9),(R (R (R Z7403 u37 37) u77 77) u101 101),(R Z644 u9 9),(R Z644 u9 9)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3236,Z5062⟩,⟨⟨Z1025,(R (R (R (R Z7802 u37 37) u101 101) u105 105) u125 125),Z1025,Z1025⟩,Z2157,Z3496,Z5692⟩,⟨(R u89 (R u73 Z1292 73) 89),(R u112 Z2429 112),Z3774,(R Z6224 u74 74)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z7106 u125 125),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1599 96),(R Z2998 u114 114),Z4361⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z7494 u105 105),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,Z1858,Z3319,Z5138⟩,⟨⟨Z1095,(R (R Z7825 u105 105) u118 118),Z1095,Z1095⟩,Z2232,Z3542,Z5783⟩,⟨(R Z1382 u25 25),(R u112 Z2476 112),Z3830,(R Z6340 u77 77)⟩⟩,⟨⟨⟨Z401,(R Z7202 u74 74),Z401,Z401⟩,(R u96 Z1648 96),Z3054,Z4607⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z7562 u119 119),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z2002,Z3353,Z5217⟩,⟨(R Z1169 u21 21),(R u112 Z2275 112),Z3632,Z5954⟩,⟨(R u32 Z1430 32),(R (R Z2649 u50 50) u51 51),Z3866,(R (R Z6608 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z6810 u37 37) u101 101),Z186,Z186⟩,(R u32 Z1520 32),Z2795,Z4027⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z7360 u75 75),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,Z1749,Z3181,Z4904⟩,⟨⟨Z999,(R (R (R Z7769 u37 37) u101 101) u105 105),Z999,Z999⟩,(R u112 Z2073 112),Z3428,Z5388⟩,⟨(R u96 Z1232 96),(R u112 Z2386 112),Z3758,Z6092⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R (R Z7012 u37 37) u101 101) u119 119),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1559 96),Z2958,Z4225⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R (R Z7419 u77 77) u119 119),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,Z1821,(R (R Z3261 u119 119) u125 125),Z5067⟩,⟨⟨Z1030,(R (R (R Z7807 u37 37) u101 101) u125 125),Z1030,Z1030⟩,(R Z2183 u105 105),Z3506,Z5706⟩,⟨Z1327,(R u112 Z2435 112),Z3799,(R Z6242 u75 75)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7146 u37 37) u101 101),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1604 96),Z3009,Z4493⟩,⟨⟨Z777,(R Z7500 u125 125),Z777,Z777⟩,Z1870,Z3323,Z5146⟩,⟨(R Z1117 u21 21),(R (R Z2239 u75 75) u105 105),Z3575,Z5812⟩,⟨(R u89 Z1397 89),(R u112 Z2480 112),Z3847,(R (R Z6372 u37 37) u101 101)⟩⟩,⟨⟨⟨Z471,(R (R (R Z7249 u37 37) u74 74) u101 101),Z471,Z471⟩,(R u96 Z1652 96),Z3078,Z4657⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z7605 u37 37) u101 101) u105 105),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R Z2025 u101 101),Z3373,Z5263⟩,⟨(R u85 Z1185 85),(R u112 Z2286 112),Z3644,(R Z5970 u77 77)⟩,⟨(R u96 Z1444 96),Z2671,Z3874,(R (R Z6620 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6656 u118 118),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1452 96),(R (R Z2676 u114 114) u115 115),Z3880⟩,⟨⟨Z518,(R (R (R (R Z7268 u37 37) u74 74) u101 101) u119 119),Z518,Z518⟩,(R u96 Z1657 96),Z3103,Z4705⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7610 u37 37) u101 101),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u48 Z2039 48),Z3393,Z5280⟩,⟨(R u32 Z1203 32),(R (R (R Z2345 u77 77) u101 101) u125 125),Z3686,Z6020⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6893 u37 37) u101 101),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1531 32),(R (R Z2810 u51 51) u53 53),Z4053⟩,⟨⟨Z621,(R (R (R (R Z7372 u37 37) u75 75) u101 101) u118 118),Z621,Z621⟩,(R Z1786 u51 51),(R (R Z3208 u118 118) u125 125),Z4948⟩,⟨⟨Z1016,(R (R Z7774 u37 37) u101 101),Z1016,Z1016⟩,(R (R Z2108 u9 9) u57 57),Z3447,Z5597⟩,⟨(R u96 Z1242 96),Z2401,Z3763,Z6118⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z7060 u37 37) u75 75) u101 101),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1576 32),Z2984,Z4299⟩,⟨⟨Z737,(R (R (R Z7462 u37 37) u77 77) u101 101),Z737,Z737⟩,Z1846,(R u48 (R u32 Z3284 32) 48),Z5072⟩,⟨⟨Z1040,(R (R (R Z7812 u37 37) u101 101) u119 119),Z1040,Z1040⟩,(R Z2188 u74 74),Z3528,Z5733⟩,⟨(R u89 Z1338 89),(R u48 Z2466 48),Z3821,(R (R Z6290 u75 75) u125 125)⟩⟩,⟨⟨⟨Z354,(R (R Z7175 u74 74) u75 75),Z354,Z354⟩,(R u32 Z1628 32),Z3032,Z4553⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7542 u37 37) u101 101) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1963,Z3331,Z5183⟩,⟨(R u85 Z1129 85),(R u48 Z2254 48),Z3614,Z5863⟩,⟨Z1413,(R u112 Z2485 112),Z3856,(R (R Z6572 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6686 u118 118) u125 125),Z159,Z159⟩,Z1466,Z2749,Z3885⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7293 u75 75) u77 77),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u49 (R u1 Z1679 1) 49),Z3121,Z4719⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7742 u37 37) u101 101),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2058 112),Z3399,Z5304⟩,⟨(R u32 Z1212 32),(R u48 Z2360 48),Z3704,(R Z6038 u75 75)⟩⟩,⟨⟨⟨Z247,(R (R Z6951 u37 37) u101 101),Z247,Z247⟩,(R u96 Z1546 96),Z2865,Z4107⟩,⟨⟨Z633,(R (R (R (R Z7376 u37 37) u75 75) u101 101) u125 125),Z633,Z633⟩,Z1796,Z3233,Z5058⟩,⟨⟨Z1022,(R (R (R (R Z7799 u37 37) u101 101) u105 105) u119 119),Z1022,Z1022⟩,Z2145,Z3489,Z5671⟩,⟨(R u89 Z1281 89),(R u48 Z2409 48),Z3769,(R (R Z6174 u74 74) u77 77)⟩⟩,⟨⟨⟨Z308,(R (R Z7087 u37 37) u101 101),Z308,Z308⟩,(R u32 Z1580 32),(R (R Z2994 u114 114) u121 121),Z4333⟩,⟨⟨Z743,(R (R (R Z7466 u37 37) u77 77) u101 101),Z743,Z743⟩,Z1852,(R u112 (R u96 Z3310 96) 112),Z5122⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R (R (R Z7816 u37 37) u101 101) u125 125),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,Z2205,Z3538,Z5745⟩,⟨Z1360,(R u112 Z2473 112),Z3827,(R (R (R Z6317 u37 37) u77 77) u101 101)⟩⟩,⟨⟨⟨Z380,(R (R Z7188 u74 74) u77 77),Z380,Z380⟩,(R u96 Z1645 96),(R (R Z3049 u115 115) u121 121),Z4581⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7548 u105 105) u119 119),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1976 u118 118),Z3339,Z5189⟩,⟨Z1148,(R u112 Z2269 112),Z3618,Z5871⟩,⟨(R u32 Z1420 32),Z2645,Z3862,(R (R (R Z6602 u37 37) u101 101) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u89 (R u85 Z1497 85) 89),(R (R Z2756 u50 50) u53 53),Z3981⟩,⟨⟨Z588,(R (R Z7316 u75 75) u119 119),Z588,Z588⟩,(R (R Z1735 u2 2) u50 50),Z3163,Z4779⟩,⟨⟨Z989,(R (R Z7746 u37 37) u101 101),Z989,Z989⟩,(R u112 Z2067 112),Z3420,Z5362⟩,⟨(R u32 Z1219 32),(R u112 Z2375 112),Z3737,Z6050⟩⟩,⟨⟨⟨Z267,(R (R Z7001 u37 37) u101 101),Z267,Z267⟩,(R u96 Z1556 96),(R (R Z2890 u118 118) u119 119),Z4169⟩,⟨⟨Z671,(R (R Z7407 u77 77) u119 119),Z671,Z671⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z3258 u119 119) u125 125),Z5063⟩,⟨⟨Z1027,(R (R (R Z7804 u37 37) u101 101) u119 119),Z1027,Z1027⟩,Z2162,Z3500,Z5694⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R u112 Z2432 112),Z3793,(R (R Z6234 u75 75) u77 77)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7129 u37 37) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1600 96),Z2999,Z4401⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z7496 u118 118),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,Z1860,Z3320,Z5143⟩,⟨⟨Z1114,(R (R Z7828 u105 105) u119 119),Z1114,Z1114⟩,(R Z2236 u105 105),Z3564,Z5784⟩,⟨(R u89 Z1388 89),(R u112 Z2477 112),Z3831,Z6349⟩⟩,⟨⟨⟨Z403,(R (R (R Z7207 u37 37) u74 74) u101 101),Z403,Z403⟩,(R u96 Z1649 96),Z3067,Z4613⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z7563 u119 119) u125 125),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z2010,Z3357,Z5242⟩,⟨(R Z1170 u21 21),(R u112 Z2280 112),Z3639,Z5958⟩,⟨(R u32 Z1431 32),(R (R Z2650 u50 50) u51 51),Z3868,(R (R (R Z6612 u37 37) u101 101) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6811 u105 105),Z187,Z187⟩,(R u32 Z1521 32),Z2796,Z4029⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R (R Z7361 u75 75) u125 125),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3182,Z4910⟩,⟨⟨Z1005,(R (R Z7770 u37 37) u101 101),Z1005,Z1005⟩,(R u112 Z2074 112),Z3434,Z5453⟩,⟨(R u96 Z1235 96),(R u112 Z2387 112),Z3759,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z287,(R (R Z7013 u37 37) u101 101),Z287,Z287⟩,(R u96 Z1560 96),Z2959,Z4233⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R (R Z7445 u37 37) u77 77) u101 101),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z1822,Z3264,Z5068⟩,⟨⟨Z1031,(R (R (R (R Z7808 u37 37) u101 101) u118 118) u119 119),Z1031,Z1031⟩,(R (R Z2184 u74 74) u105 105),Z3508,Z5707⟩,⟨(R Z1328 u25 25),(R u112 Z2436 112),Z3800,(R (R (R Z6262 u37 37) u75 75) u101 101)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z7147 u37 37) u101 101) u118 118),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1605 96),Z3018,Z4511⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7523 u37 37) u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1924,Z3325,Z5147⟩,⟨(R Z1119 u21 21),(R (R Z2241 u75 75) u105 105),Z3577,Z5814⟩,⟨(R u89 Z1399 89),(R u112 Z2481 112),Z3848,(R (R Z6418 u37 37) u101 101)⟩⟩,⟨⟨⟨Z472,(R (R (R Z7257 u37 37) u74 74) u101 101),Z472,Z472⟩,(R u96 Z1653 96),Z3080,Z4673⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7606 u37 37) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R (R Z2027 u101 101) u119 119),Z3375,Z5265⟩,⟨(R u85 Z1186 85),(R u112 Z2287 112),Z3649,Z5974⟩,⟨(R u96 Z1445 96),Z2672,Z3875,(R (R Z6624 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z6664,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,(R u96 Z1456 96),(R (R Z2677 u114 114) u115 115),Z3881⟩,⟨⟨Z519,(R (R (R Z7269 u37 37) u74 74) u101 101),Z519,Z519⟩,(R u96 Z1658 96),Z3104,Z4709⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R (R Z7611 u37 37) u101 101) u125 125),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u48 Z2044 48),Z3394,Z5293⟩,⟨(R u32 Z1206 32),(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),Z3697,(R Z6026 u125 125)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6904 u74 74),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1533 32),Z2840,Z4067⟩,⟨⟨Z622,(R (R (R (R Z7373 u37 37) u75 75) u101 101) u119 119),Z622,Z622⟩,(R (R Z1788 u3 3) u51 51),(R Z3210 u118 118),Z5001⟩,⟨⟨Z1017,(R (R (R Z7775 u37 37) u101 101) u125 125),Z1017,Z1017⟩,(R (R Z2109 u9 9) u57 57),Z3452,Z5603⟩,⟨(R u96 Z1244 96),(R u48 Z2404 48),Z3764,(R (R Z6138 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7069 u77 77),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1577 32),Z2985,Z4301⟩,⟨⟨Z738,(R (R (R (R Z7463 u37 37) u77 77) u101 101) u118 118),Z738,Z738⟩,Z1847,(R u112 (R u96 Z3300 96) 112),Z5077⟩,⟨⟨Z1041,(R (R (R Z7813 u37 37) u101 101) u119 119),Z1041,Z1041⟩,Z2189,Z3531,Z5738⟩,⟨(R u89 Z1340 89),(R u48 Z2467 48),Z3823,(R Z6294 u77 77)⟩⟩,⟨⟨⟨Z377,(R (R Z7179 u74 74) u75 75),Z377,Z377⟩,(R u32 Z1633 32),Z3035,Z4569⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7543 u37 37) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1968,Z3333,Z5184⟩,⟨Z1133,(R u48 Z2255 48),Z3615,Z5864⟩,⟨(R u32 Z1414 32),(R u112 Z2487 112),Z3859,(R Z6582 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6692 u119 119),Z160,Z160⟩,Z1476,Z2750,Z3886⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R (R Z7299 u37 37) u75 75) u77 77) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1712,(R (R Z3130 u53 53) u57 57),Z4751⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z7743 u37 37) u101 101) u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2061 112),Z3412,Z5305⟩,⟨(R u32 Z1215 32),(R u48 Z2361 48),Z3706,(R Z6042 u77 77)⟩⟩,⟨⟨⟨Z261,(R Z6958 u125 125),Z261,Z261⟩,(R u96 Z1547 96),Z2866,Z4119⟩,⟨⟨Z634,(R (R Z7380 u75 75) u105 105),Z634,Z634⟩,(R (R Z1812 u97 97) u115 115),Z3234,Z5060⟩,⟨⟨Z1023,(R (R (R Z7800 u37 37) u101 101) u105 105),Z1023,Z1023⟩,Z2146,Z3493,Z5679⟩,⟨(R u89 (R u73 Z1283 73) 89),(R u48 Z2410 48),Z3771,(R Z6178 u74 74)⟩⟩,⟨⟨⟨Z310,(R Z7088 u105 105),Z310,Z310⟩,(R u32 Z1581 32),(R (R Z2996 u114 114) u121 121),Z4349⟩,⟨⟨Z747,(R (R (R (R Z7467 u37 37) u77 77) u101 101) u125 125),Z747,Z747⟩,Z1854,Z3317,Z5133⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R (R (R Z7817 u37 37) u101 101) u125 125),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,Z2209,Z3539,Z5746⟩,⟨Z1380,(R u112 Z2474 112),Z3828,(R (R (R Z6318 u37 37) u77 77) u101 101)⟩⟩,⟨⟨⟨Z385,(R (R Z7192 u74 74) u77 77),Z385,Z385⟩,(R u96 Z1646 96),(R (R Z3051 u115 115) u121 121),Z4601⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7557 u118 118) u119 119),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1977,Z3351,Z5203⟩,⟨Z1155,(R u112 Z2273 112),Z3619,(R Z5934 u118 118)⟩,⟨(R u32 Z1424 32),Z2646,Z3863,(R (R (R Z6603 u37 37) u101 101) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z6771 u37 37) u75 75) u101 101),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u89 (R u85 Z1503 85) 89),(R (R Z2757 u50 50) u53 53),Z3987⟩,⟨⟨Z590,(R (R (R Z7324 u37 37) u75 75) u101 101),Z590,Z590⟩,(R (R Z1736 u2 2) u50 50),Z3175,Z4848⟩,⟨⟨Z992,(R (R (R Z7747 u37 37) u101 101) u125 125),Z992,Z992⟩,(R u112 Z2070 112),Z3424,Z5368⟩,⟨(R u32 Z1221 32),(R u112 Z2376 112),Z3741,(R (R Z6072 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R (R Z7009 u37 37) u101 101) u105 105),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u96 Z1557 96),(R Z2892 u118 118),Z4175⟩,⟨⟨Z676,(R (R Z7410 u77 77) u125 125),Z676,Z676⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z3259 u119 119) u125 125),Z5064⟩,⟨⟨Z1028,(R (R Z7805 u37 37) u101 101),Z1028,Z1028⟩,Z2176,Z3503,Z5702⟩,⟨Z1307,(R u112 Z2433 112),Z3794,(R Z6238 u75 75)⟩⟩,⟨⟨⟨Z334,(R (R Z7137 u37 37) u101 101),Z334,Z334⟩,(R u96 Z1602 96),Z3005,Z4407⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z7497 u119 119),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z1864,Z3321,Z5144⟩,⟨Z1115,(R (R Z2237 u75 75) u105 105),Z3572,Z5807⟩,⟨(R u89 Z1390 89),(R u112 Z2478 112),Z3832,Z6350⟩⟩,⟨⟨⟨Z404,(R (R Z7214 u74 74) u125 125),Z404,Z404⟩,(R u96 Z1650 96),Z3075,Z4629⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z7589 u37 37) u101 101),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z2021,Z3359,Z5253⟩,⟨(R u85 Z1175 85),(R u112 Z2281 112),Z3641,(R Z5962 u74 74)⟩,⟨(R u32 Z1432 32),(R (R Z2651 u50 50) u51 51),Z3869,(R (R (R Z6614 u37 37) u101 101) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z6856 u37 37) u101 101) u105 105),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1522 32),Z2797,Z4031⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R (R (R Z7362 u37 37) u75 75) u101 101),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3184,Z4916⟩,⟨⟨Z1010,(R (R (R Z7771 u37 37) u101 101) u118 118),Z1010,Z1010⟩,(R u112 Z2076 112),Z3436,Z5459⟩,⟨(R u96 Z1236 96),(R u112 Z2388 112),Z3760,(R Z6106 u75 75)⟩⟩,⟨⟨⟨Z289,(R (R (R Z7015 u37 37) u101 101) u125 125),Z289,Z289⟩,(R u96 Z1561 96),Z2962,Z4239⟩,⟨⟨(R Z723 u74 74),(R Z7450 u77 77),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1828,(R u48 (R u32 Z3274 32) 48),Z5069⟩,⟨⟨Z1036,(R (R (R Z7809 u37 37) u101 101) u118 118),Z1036,Z1036⟩,(R (R Z2185 u74 74) u105 105),Z3510,Z5712⟩,⟨(R Z1329 u25 25),(R u112 Z2437 112),Z3810,(R (R (R Z6264 u37 37) u75 75) u101 101)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7150 u37 37) u101 101),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1606 96),(R (R Z3023 u51 51) u57 57),Z4533⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7527 u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1943,Z3326,Z5152⟩,⟨(R u85 Z1122 85),(R u48 Z2243 48),Z3589,Z5848⟩,⟨(R u89 Z1401 89),(R u112 Z2482 112),Z3852,(R (R Z6420 u37 37) u101 101)⟩⟩,⟨⟨⟨Z475,(R (R (R (R Z7265 u37 37) u74 74) u101 101) u105 105),Z475,Z475⟩,(R u96 Z1654 96),Z3086,Z4693⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z7607 u37 37) u101 101) u118 118),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R Z2028 u119 119),Z3380,Z5266⟩,⟨(R u85 Z1188 85),Z2314,Z3651,Z5978⟩,⟨(R u96 Z1446 96),Z2673,Z3877,(R (R (R Z6626 u37 37) u101 101) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z6670 u125 125),Z141,Z141⟩,(R u96 Z1457 96),(R (R Z2678 u114 114) u115 115),Z3882⟩,⟨⟨Z522,(R (R (R Z7270 u37 37) u74 74) u101 101),Z522,Z522⟩,(R u49 (R u1 Z1669 1) 49),Z3108,Z4713⟩,⟨⟨Z967,(R (R Z7733 u37 37) u101 101),Z967,Z967⟩,(R u48 Z2048 48),Z3395,Z5298⟩,⟨(R u32 Z1209 32),(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),Z3699,Z6030⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1534 32),Z2841,Z4101⟩,⟨⟨Z627,(R (R (R Z7374 u37 37) u75 75) u101 101),Z627,Z627⟩,(R (R Z1789 u3 3) u51 51),Z3222,Z5007⟩,⟨⟨Z1018,(R (R (R Z7797 u37 37) u101 101) u105 105),Z1018,Z1018⟩,Z2136,Z3460,Z5649⟩,⟨(R u96 Z1245 96),(R u48 Z2405 48),Z3765,(R (R Z6140 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z7074 u37 37) u77 77) u101 101),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1578 32),Z2988,Z4303⟩,⟨⟨Z739,(R (R (R (R Z7464 u37 37) u77 77) u101 101) u119 119),Z739,Z739⟩,Z1848,(R u112 (R u96 Z3306 96) 112),Z5083⟩,⟨⟨(R u85 Z1070 85),(R (R (R (R Z7814 u37 37) u101 101) u119 119) u125 125),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2203,Z3533,Z5743⟩,⟨(R u89 Z1342 89),(R u48 Z2471 48),Z3825,(R Z6295 u77 77)⟩⟩,⟨⟨⟨Z378,(R (R (R (R Z7180 u37 37) u74 74) u75 75) u101 101),Z378,Z378⟩,(R u32 Z1642 32),(R (R Z3046 u115 115) u121 121),Z4573⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7544 u37 37) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z1971 u101 101) u118 118),Z3335,Z5185⟩,⟨Z1138,(R u48 Z2260 48),Z3616,Z5869⟩,⟨(R u32 Z1418 32),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3860,(R Z6584 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6698 u119 119) u125 125),Z161,Z161⟩,(R (R Z1487 u21 21) u25 25),Z2754,Z3973⟩,⟨⟨Z567,(R Z7307 u75 75),Z567,Z567⟩,Z1723,(R (R Z3131 u53 53) u57 57),Z4757⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z7744 u37 37) u101 101) u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2064 112),Z3417,Z5306⟩,⟨(R u32 Z1216 32),(R u48 Z2362 48),Z3708,Z6046⟩⟩,⟨⟨⟨Z262,(R (R Z6963 u37 37) u101 101),Z262,Z262⟩,(R u96 Z1548 96),(R (R Z2887 u118 118) u119 119),Z4121⟩,⟨⟨(R Z643 u9 9),(R Z7398 u77 77),(R Z643 u9 9),(R Z643 u9 9)⟩,(R (R Z1813 u67 67) u97 97),Z3235,Z5061⟩,⟨⟨Z1024,(R (R (R Z7801 u37 37) u101 101) u105 105),Z1024,Z1024⟩,Z2156,Z3495,Z5686⟩,⟨(R u89 (R u73 Z1286 73) 89),(R u48 Z2411 48),Z3773,(R Z6182 u74 74)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7099 u37 37) u101 101),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u32 Z1582 32),(R (R Z2997 u114 114) u121 121),Z4353⟩,⟨⟨Z749,(R (R Z7493 u37 37) u101 101),Z749,Z749⟩,Z1856,Z3318,Z5137⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7821 u105 105),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2223,Z3540,Z5779⟩,⟨(R Z1381 u25 25),(R u112 Z2475 112),Z3829,(R (R (R Z6320 u37 37) u77 77) u101 101)⟩⟩,⟨⟨⟨Z400,(R (R (R (R Z7194 u37 37) u74 74) u77 77) u101 101),Z400,Z400⟩,(R u96 Z1647 96),Z3052,Z4605⟩,⟨⟨Z883,(R Z7561 u119 119),Z883,Z883⟩,Z1996,Z3352,Z5211⟩,⟨Z1167,(R u112 Z2274 112),Z3620,(R Z5951 u125 125)⟩,⟨(R u32 Z1425 32),Z2648,Z3864,(R (R (R Z6604 u37 37) u101 101) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R (R Z6785 u37 37) u77 77) u101 101),Z184,Z184⟩,Z1519,(R (R Z2759 u50 50) u53 53),Z4023⟩,⟨⟨Z591,(R (R (R Z7354 u37 37) u75 75) u101 101),Z591,Z591⟩,(R (R Z1737 u2 2) u50 50),Z3176,Z4854⟩,⟨⟨Z993,(R Z7768 u125 125),Z993,Z993⟩,(R u112 Z2071 112),Z3427,Z5386⟩,⟨(R u96 Z1229 96),(R u112 Z2385 112),Z3756,(R Z6084 u118 118)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z7010 u37 37) u101 101),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1558 96),Z2946,Z4211⟩,⟨⟨Z695,(R (R (R Z7415 u37 37) u77 77) u101 101),Z695,Z695⟩,Z1818,(R Z3260 u125 125),Z5066⟩,⟨⟨Z1029,(R (R Z7806 u37 37) u101 101),Z1029,Z1029⟩,Z2179,Z3505,Z5704⟩,⟨Z1326,(R u112 Z2434 112),Z3795,(R Z6239 u75 75)⟩⟩,⟨⟨⟨Z336,(R (R (R Z7145 u37 37) u101 101) u105 105),Z336,Z336⟩,(R u96 Z1603 96),Z3006,Z4449⟩,⟨⟨(R Z774 u77 77),Z7498,(R Z774 u77 77),(R Z774 u77 77)⟩,Z1869,Z3322,Z5145⟩,⟨(R Z1116 u21 21),(R (R Z2238 u75 75) u105 105),Z3574,Z5811⟩,⟨Z1395,(R u112 Z2479 112),Z3842,Z6351⟩⟩,⟨⟨⟨Z405,(R (R (R Z7219 u37 37) u74 74) u101 101),Z405,Z405⟩,(R u96 Z1651 96),Z3077,Z4653⟩,⟨⟨Z920,(R (R Z7597 u37 37) u101 101),Z920,Z920⟩,(R (R Z2024 u101 101) u119 119),Z3372,Z5257⟩,⟨(R u85 Z1177 85),(R u112 Z2285 112),Z3642,(R Z5966 u75 75)⟩,⟨(R u96 Z1440 96),(R (R Z2652 u50 50) u51 51),Z3871,(R (R (R Z6616 u37 37) u101 101) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z6859 u37 37) u101 101) u119 119),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1523 32),Z2807,Z4035⟩,⟨⟨(R Z616 u75 75),(R (R (R (R Z7370 u37 37) u75 75) u101 101) u105 105),(R Z616 u75 75),(R Z616 u75 75)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z3206 u118 118) u125 125),Z4926⟩,⟨⟨Z1011,(R (R (R Z7772 u37 37) u101 101) u119 119),Z1011,Z1011⟩,(R Z2105 u9 9),Z3437,Z5499⟩,⟨(R u96 Z1238 96),(R u112 Z2389 112),Z3761,(R Z6110 u77 77)⟩⟩,⟨⟨⟨Z293,(R Z7039 u74 74),Z293,Z293⟩,(R u32 Z1573 32),(R (R Z2967 u50 50) u57 57),Z4259⟩,⟨⟨Z735,(R (R (R Z7453 u37 37) u77 77) u101 101),Z735,Z735⟩,Z1834,(R u48 (R u32 Z3280 32) 48),Z5070⟩,⟨⟨Z1038,(R (R (R Z7810 u37 37) u101 101) u118 118),Z1038,Z1038⟩,(R (R Z2186 u74 74) u105 105),Z3512,Z5720⟩,⟨(R u89 Z1335 89),(R u48 Z2457 48),Z3813,(R (R Z6268 u75 75) u105 105)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z7151 u37 37) u101 101) u125 125),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1607 96),(R (R Z3025 u51 51) u57 57),Z4535⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7531 u37 37) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z1948 u37 37),Z3327,Z5160⟩,⟨(R u85 Z1126 85),(R u48 Z2248 48),Z3591,Z5853⟩,⟨Z1404,(R u112 Z2483 112),Z3854,(R (R Z6540 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R (R (R Z7266 u37 37) u74 74) u101 101),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u96 Z1655 96),Z3100,Z4697⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z7608 u37 37) u101 101) u119 119),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2030,Z3384,Z5267⟩,⟨(R Z1199 u119 119),(R Z2317 u37 37),Z3672,(R (R Z6000 u37 37) u101 101)⟩,⟨(R u96 Z1450 96),Z2674,Z3878,(R (R (R Z6628 u37 37) u101 101) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15594 ok15594)
