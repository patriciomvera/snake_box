import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s32754 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043618164838932889616) (lf 1106053) (lf 1106053)) (node (lf 34636696870927) (lf 9372062998708729348180) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 17247862888) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 891795194289356822) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 7527055294175667142684) (lf 42334217707533) (lf 42334217707533)) (node (lf 101166412513416) (lf 88520215789582) (lf 101166412513416) (lf 101166412513416)) (node (lf 118761216090248) (lf 8781541966586139164680) (lf 118761216090248) (lf 118761216090248)) (node (lf 132507191877809) (lf 1125984577425801242) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850312) (lf 8855419026968287068190) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 131404458746023) (lf 84671052791834) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 1125976880844259340) (lf 5436465225) (lf 5436465225)) (node (lf 2105473) (lf 91266444836902) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107194376) (lf 9298086850338686091310) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 17247535154) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 909805195557945358) (lf 14564270233) (lf 14564270233)) (node (lf 3440987) (lf 137447141425202) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208351879) (lf 7526983234382605828120) (lf 11208351879) (lf 11208351879)) (node (lf 122606218043535) (lf 17247830049) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548473) (lf 639585920856735752) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 82470620250134) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835717) (lf 9297996768450533867548) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 1125988427059118094) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 639588117464072204) (lf 42336231399437) (lf 42336231399437)) (node (lf 138555109834932) (lf 1071947978161569828) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117108257235091) (lf 7600878305864728363048) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703057) (lf 91270269943844) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 76973062373388) (lf 14027399313) (lf 14027399313)) (node (lf 3408145) (lf 1071947978161930278) (lf 3408145) (lf 3408145))) (node (node (lf 32437673631771) (lf 9371900852629469298742) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924949019) (lf 137447611514930) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139083) (lf 747678904554389524) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473785) (lf 7248429124) (lf 3473785) (lf 3473785)))) (node (node (node (lf 110510650499207) (lf 9371864807339775852568) (lf 110510650499207) (lf 110510650499207)) (node (lf 28590255439909) (lf 1157536164036034568) (lf 28590255439909) (lf 28590255439909)) (node (lf 1630279) (lf 693629116385280008) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 1071939182068908054) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42884040736783) (lf 8043537107742221467678) (lf 42884040736783) (lf 42884040736783)) (node (lf 96768634470540) (lf 141297177165844) (lf 96768634470540) (lf 96768634470540)) (node (lf 44535523139599) (lf 6272586616372495335436) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523849851) (lf 137447141163044) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237015) (lf 9372080988917983051816) (lf 1237015) (lf 1237015)) (node (lf 31889461510195) (lf 17247862820) (lf 31889461510195) (lf 31889461510195)) (node (lf 120960776315028) (lf 693632414920163342) (lf 120960776315028) (lf 120960776315028)) (node (lf 3359007) (lf 891806191956049962) (lf 3359007) (lf 3359007))) (node (node (lf 6862900449933387776138) (lf 9372080998813587701818) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998013082) (lf 108862456348742) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369947) (lf 81368424267796) (lf 8389369947) (lf 8389369947)) (node (lf 7379382255796850196496) (lf 1071965570348187718) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 7379454317793297612932) (lf 9150296715071022415900) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 100067236438150) (lf 1157518572118163468) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259987013) (lf 765686710691774472) (lf 57729259987013) (lf 57729259987013)) (node (lf 69276682272814) (lf 7453250302382673575962) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7600842271574514024582) (lf 7822257243650597011486) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61027123585039) (lf 88520753037334) (lf 61027123585039) (lf 61027123585039)) (node (lf 122609439695047) (lf 747674508521160716) (lf 122609439695047) (lf 122609439695047)) (node (lf 2072701) (lf 7248429092) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 9371927868729675431980) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 1071947981584711718) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 78069889384462) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 130849266237490) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 8855419052257054507084) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 6979993633) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 909808495569223700) (lf 16980353181) (lf 16980353181)) (lf 6715371526736136437776)))) (node (node (node (node (lf 1204359) (lf 9371864802941729341456) (lf 1204359) (lf 1204359)) (node (lf 52228882882575) (lf 9150666044325327929434) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 141303216980076) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 1125982378402283542) (lf 778321) (lf 778321))) (node (node (lf 41784394776589) (lf 8043591149838238384156) (lf 41784394776589) (lf 41784394776589)) (node (lf 31888924573739) (lf 141296774037518) (lf 31888924573739) (lf 31888924573739)) (node (lf 6040420427) (lf 8781559980984648679432) (lf 6040420427) (lf 6040420427)) (node (lf 140753663295664) (lf 8781559990880253329434) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10403111059) (lf 9298239963929923944478) (lf 10403111059) (lf 10403111059)) (node (lf 8781442908838841073806) (lf 891801247240732698) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448785) (lf 76972793823244) (lf 5436448785) (lf 5436448785)) (node (lf 1056881) (lf 91264968589350) (lf 1056881) (lf 1056881))) (node (node (lf 101715094462601) (lf 9372080992216517935150) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 141300800766002) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 1125977980356149262) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408225) (lf 130849266565170) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 7379454317788934766616) (lf 13356032135) (lf 13356032135)) (node (lf 8191210140627843104910) (lf 1157503178686709768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 6124985639985762959368) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 82468875567126) (lf 1777825) (lf 1777825))) (node (node (lf 7527046280383705464964) (lf 9371864809538799108124) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 141297176576020) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 666609713080860684) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114521783) (lf 909820588183601188) (lf 17114521783) (lf 17114521783))) (node (node (lf 86321931657349) (lf 7600959370658021179432) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 10804936740) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 6272559595874242691086) (lf 6107619411) (lf 6107619411)) (node (lf 3522833) (lf 909820588183666730) (lf 3522833) (lf 3522833))) (node (node (lf 31887850700827) (lf 8043699252721969889338) (lf 31887850700827) (lf 31887850700827)) (node (lf 103916399583387) (lf 141300800766020) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 81370840072212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391869) (lf 130849266532420) (lf 3391869) (lf 3391869)))) (node (node (node (lf 92918464454789) (lf 6346391615862070296604) (lf 92918464454789) (lf 92918464454789)) (node (lf 1368103) (lf 88519813693448) (lf 1368103) (lf 1368103)) (node (lf 5771952199) (lf 909801896485879816) (lf 5771952199) (lf 5771952199)) (node (lf 68177238007884) (lf 84665751076890) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 113809185431687) (lf 9371720695450234617886) (lf 113809185431687) (lf 113809185431687)) (node (lf 1433647) (lf 88520752660502) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 7453178237092054122508) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389615675) (lf 6979878948) (lf 8389615675) (lf 8389615675))) (node (node (lf 47832447049751) (lf 9371729710346070769708) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 91268122558502) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 78069889269774) (lf 52232641470487) (lf 52232641470487)) (node (lf 3359023) (lf 93465468354602) (lf 3359023) (lf 3359023))) (node (node (lf 8043618171440365453450) (lf 8855365006862502707272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 141300532576326) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 81370840186900) (lf 6241820701) (lf 6241820701)) (node (lf 6420169578360718196752) (lf 1071967769371230282) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 10403029131) (lf 6420223628153316507676) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241189) (lf 891801246301208588) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 74772294025224) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773255855) (lf 8781415875692177211418) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44531361898509) (lf 9150422816960100646942) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510351) (lf 141297311350806) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 7305676342096147333132) (lf 122609439694991) (lf 122609439694991)) (node (lf 14020102025498287898684) (lf 130849266565156) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 7895918115861830975622) (lf 7379508373079091216430) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292327) (lf 141298653085738) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 78072305303566) (lf 5973401625) (lf 5973401625)) (node (lf 3457357) (lf 108858631045170) (lf 3457357) (lf 3457357))) (node (node (lf 121506572230797) (lf 9298239989218691383372) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 7248429089) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 81370840449044) (lf 6376087583) (lf 6376087583)) (lf 6715389541134645952528)))) (node (node (node (node (lf 10000343173) (lf 9372080975723843518480) (lf 10000343173) (lf 10000343173)) (node (lf 86441664369572614550798358) (lf 9372063014101892137072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 630578717978099720) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 765694403380854806) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552835723) (lf 9371765730346996776988) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816082665643) (lf 1157536164438687758) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982156300426) (lf 1071931485487513608) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2072825) (lf 1125984577425915930) (lf 2072825) (lf 2072825))) (node (node (lf 46731190542357) (lf 7527046293573482151976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 141297579606042) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 891789697536802828) (lf 14027448525) (lf 14027448525)) (node (lf 2105585) (lf 1125991174495567910) (lf 2105585) (lf 2105585))) (node (node (lf 119307280490633) (lf 9371864822732938641460) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416524441) (lf 17247830066) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195803) (lf 1071934784022609934) (lf 67626341195803) (lf 67626341195803)) (node (lf 3514795) (lf 108857154650180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 8855247886883911794712) (lf 40133852274697) (lf 40133852274697)) (node (lf 270365) (lf 88519813136392) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 675614714251886600) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 7453376400973216923670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 8855419025868775440412) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 81372517908500) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849485) (lf 666609717644263436) (lf 121509793849485) (lf 121509793849485)) (node (lf 16644751542) (lf 1071950177184858148) (lf 16644751542) (lf 16644751542))) (node (node (lf 117108257235077) (lf 9298077839840896450600) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879653521) (lf 17247535140) (lf 11879653521) (lf 11879653521)) (node (lf 51132995625029) (lf 8781316789903305113614) (lf 51132995625029) (lf 51132995625029)) (node (lf 3490073) (lf 1071950177184923690) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769747) (lf 9371873833230728282170) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528610987) (lf 17247649860) (lf 138001528610987) (lf 138001528610987)) (node (lf 999920078253801626) (lf 747678907507195924) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3539325) (lf 909835983359918150) (lf 3539325) (lf 3539325)))) (node (node (node (lf 110512261111941) (lf 6862900449926877265948) (lf 110512261111941) (lf 110512261111941)) (node (lf 3087335463) (lf 725157614727577612) (lf 3087335463) (lf 3087335463)) (node (lf 118211393151111) (lf 747672308289945608) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 84667898560538) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 7379508364282998194206) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637770743847) (lf 1157518572789252118) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104501263) (lf 76969169682444) (lf 52232104501263) (lf 52232104501263)) (node (lf 140204713140443) (lf 108857154650148) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 47282624118807) (lf 7600977387255553949740) (lf 47282624118807) (lf 47282624118807)) (node (lf 103366442524820) (lf 891803996489564198) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564384967) (lf 747675606824828942) (lf 14564384967) (lf 14564384967)) (node (lf 3359035) (lf 93465736970282) (lf 3359035) (lf 3359035))) (node (node (lf 51129237069845) (lf 8855419050058031251528) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 141300800831562) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 81369363939348) (lf 14832853205) (lf 14832853205)) (node (lf 8043483056850111528976) (lf 1126010965705195594) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 11476787339) (lf 6715389547731715719196) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999397) (lf 88520081948684) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 1125974681821003784) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1144046262788145326) (lf 84667898675226) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 82209907429036952849072136) (lf 7600977379558972555294) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403519221903) (lf 1157555956185153558) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 8781415867995595816972) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153060609606779068) (lf 765703200681836582) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7896026205551422750854) (lf 9371783754641110941742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 93463991631905) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 891790796243107854) (lf 8120901705) (lf 8120901705)) (node (lf 3424597) (lf 111056177938482) (lf 3424597) (lf 3424597))) (node (node (lf 8117288054694580748428) (lf 9372081008709192351820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228309023) (lf 130849266352161) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 81371109064724) (lf 8523604047) (lf 8523604047)) (lf 7822194185559232315408)))) (node (node (node (node (lf 10134560903) (lf 7526974227183351070744) (lf 10134560903) (lf 10134560903)) (node (lf 105014032031895) (lf 88520619204628) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 639585916293333000) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 891795194289471510) (lf 2105567) (lf 2105567))) (node (node (lf 112710479126669) (lf 7896044218846057807900) (lf 112710479126669) (lf 112710479126669)) (node (lf 95669055742090) (lf 141296774299662) (lf 95669055742090) (lf 95669055742090)) (node (lf 1679437) (lf 9224443968341068857352) (lf 1679437) (lf 1679437)) (node (lf 2072789) (lf 91264028819492) (lf 2072789) (lf 2072789))) (node (node (lf 46182978224149) (lf 9150368779262130241576) (lf 46182978224149) (lf 46182978224149)) (node (lf 3288702993) (lf 141297579819034) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 9224263826554996965388) (lf 14027432137) (lf 14027432137)) (node (lf 3514795) (lf 909818389697478694) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576596) (lf 9371783759039157452854) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576115755) (lf 130852689133618) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626072629275) (lf 9224047658170929299476) (lf 67626072629275) (lf 67626072629275)) (node (lf 3506545) (lf 111057654333508) (lf 3506545) (lf 3506545)))) (node (node (node (lf 39585103085577) (lf 8043618169236979400728) (lf 39585103085577) (lf 39585103085577)) (node (lf 1319069) (lf 141296371531784) (lf 1319069) (lf 1319069)) (node (lf 46184589230149) (lf 6272586614173472079880) (lf 46184589230149) (lf 46184589230149)) (node (lf 65978214719560) (lf 8781559988681230073878) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 43433863667727) (lf 9372026939125384740892) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292621) (lf 88520618819604) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 675616913275142156) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13872528070709319761976) (lf 5503336484) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7822230220957885309074) (lf 8855419032465845207080) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 32439284441139) (lf 17247649828) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544200349672429731860) (lf 675618014934253582) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3440925) (lf 93465468239914) (lf 3440925) (lf 3440925))) (node (node (lf 102815008776339) (lf 9150566947541339553850) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004373065261226) (lf 141303216980036) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1126021967331803290) (lf 7305676346494193844244) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3506559) (lf 1071965570347974726) (lf 3506559) (lf 3506559)))) (node (node (node (lf 110512261243017) (lf 7822131141761518780444) (lf 110512261243017) (lf 110512261243017)) (node (lf 819750800968704134) (lf 88520081571852) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117661570228358) (lf 765686708007419912) (lf 117661570228358) (lf 117661570228358)) (node (lf 69826438094895) (lf 7453232287984164061210) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600770206283894702214) (lf 8043600158137004769310) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585067) (lf 891801246972297238) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300615) (lf 76971317166092) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654890217658) (lf 111057654333476) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 87421443301511) (lf 9371864818334892130348) (lf 87421443301511) (lf 87421443301511)) (node (lf 34638307680295) (lf 91270270484518) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 765690006542303246) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440961) (lf 111055641018418) (lf 3440961) (lf 3440961))) (node (node (lf 85837127537679366701088780) (lf 9372081006510169096264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 1071967769371164705) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 891794097059708948) (lf 14832804045) (lf 14832804045)) (node (lf 7526983229984559317008) (lf 137447141605458) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 13624500363) (lf 9297933718055750565916) (lf 13624500363) (lf 13624500363)) (node (lf 101716168335497) (lf 141296640294924) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211819656) (lf 74773770567688) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856946257) (lf 1125984577425653786) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059469) (lf 8855364983772758523934) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015105904783) (lf 765700457674129434) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 76971317280780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 115457138711704186097745982) (lf 91264028917798) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 48929945346057) (lf 9371846805035894243374) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639465) (lf 93469293772842) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 1071934784022282254) (lf 14564384921) (lf 14564384921)) (node (lf 3424599) (lf 1126010965704917042) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 9372026966613175435342) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 137447141425185) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 693636809342795798) (lf 14967070927) (lf 14967070927)) (lf 7527055287578597376016))))) (node (node (node (node (node (lf 1138821) (lf 7822320286348798918672) (lf 1138821) (lf 1138821)) (node (lf 52228882915343) (lf 9372081013107238862932) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292335) (lf 141303216980072) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 909809593067274262) (lf 17114587343) (lf 17114587343))) (node (node (lf 42334217805837) (lf 7600842270470639566876) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099802173576) (lf 747686058359308302) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1663051) (lf 909801897023062024) (lf 1663051) (lf 1663051)) (node (lf 140753663541456) (lf 891797394118197274) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7674638256168252833928) (lf 9150566932148176764958) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131403384938639) (lf 141297579343898) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 891789696731480076) (lf 5436465169) (lf 5436465169)) (node (lf 1056895) (lf 91266713272358) (lf 1056895) (lf 1056895))) (node (node (lf 84122774184073) (lf 9150666020136072118318) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 108862456250418) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 78072305565710) (lf 16711884953) (lf 16711884953)) (node (lf 3473755) (lf 7248609330) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 8043492068447412797464) (lf 13355835527) (lf 13355835527)) (node (lf 7010483411371519295630) (lf 17247862817) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 8781289765007005958152) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 1071939182068645910) (lf 1810593) (lf 1810593))) (node (node (lf 112711552966797) (lf 9371783744745506291740) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416811) (lf 725162013311025172) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 639588118403596300) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114800343) (lf 93461844148260) (lf 17114800343) (lf 17114800343))) (node (node (lf 99516339626131) (lf 7896026211044618059816) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 93469293232164) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 1071933684510769164) (lf 50033618231379) (lf 50033618231379)) (node (lf 3440913) (lf 1125991174495682598) (lf 3440913) (lf 3440913))) (node (node (lf 50029859676187) (lf 9372026953419035902006) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924883483) (lf 141304022384690) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733373595) (lf 765693303332306964) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506553) (lf 130849266352196) (lf 3506553) (lf 3506553)))) (node (node (node (lf 92919001325703) (lf 9372026936926361485336) (lf 92919001325703) (lf 92919001325703)) (node (lf 2953117733) (lf 74772293885960) (lf 2953117733) (lf 2953117733)) (node (lf 47834058006599) (lf 765686706262540296) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 1125982378402660374) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87420906365067) (lf 6862963501421172195358) (lf 87420906365067) (lf 87420906365067)) (node (lf 846773498580123788) (lf 1071945231933227028) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535523106831) (lf 693631311784656908) (lf 44535523106831) (lf 44535523106831)) (node (lf 69827377979483) (lf 108856349327396) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30238650343447) (lf 7527055302971760164908) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 141303216980004) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8781343811501069385742) (lf 1761367) (lf 1761367)) (node (lf 3522847) (lf 909820588720734250) (lf 3522847) (lf 3522847))) (node (node (lf 8043492070650799079562) (lf 8855355999663247949896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 108860308865094) (lf 1548349) (lf 1548349)) (node (lf 6241869853) (lf 891794094777843732) (lf 6241869853) (lf 6241869853)) (node (lf 7526956208386795044880) (lf 1126008766681940038) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 7379454317793767399558) (lf 9297870667660967264284) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1384489) (lf 88520081686540) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 74771354501128) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735759) (lf 765696604551594010) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 7896044219945569435678) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 82472029798422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532717255) (lf 747674509460684812) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727732019261) (lf 130849266352164) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 118209782145171) (lf 9372026947921477763116) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639143) (lf 1125991177113255974) (lf 12416639143) (lf 12416639143)) (node (lf 5973401685) (lf 891790796242960398) (lf 5973401685) (lf 5973401685)) (node (lf 3457353) (lf 137447141310514) (lf 3457353) (lf 3457353))) (node (node (lf 103914386186389) (lf 9298140910026889052236) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091053) (lf 10805379154) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 909808495837659156) (lf 6376087639) (lf 6376087639)) (lf 7379454313390888255504)))) (node (node (node (node (lf 1204363) (lf 8043708236831480463376) (lf 1204363) (lf 1204363)) (node (lf 52231030431767) (lf 9372026973210245202010) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325151) (lf 137449758998636) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 747680004871340054) (lf 761945) (lf 761945))) (node (node (lf 41784394874893) (lf 6863008536317934354460) (lf 41784394874893) (lf 41784394874893)) (node (lf 3087368235) (lf 88520216051726) (lf 3087368235) (lf 3087368235)) (node (lf 6040436811) (lf 9224281838754483224584) (lf 6040436811) (lf 6040436811)) (node (lf 1007699) (lf 84669375332378) (lf 1007699) (lf 1007699))) (node (node (lf 84672462880915) (lf 9372026940224896368670) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651726) (lf 909815645750247450) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965257) (lf 1071933684510654476) (lf 7583965257) (lf 7583965257)) (node (lf 2105599) (lf 91266444984358) (lf 2105599) (lf 2105599))) (node (node (lf 119307280507017) (lf 9371765743541136310324) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622839) (lf 10805198898) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 78072574181390) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440993) (lf 137447141638194) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7305658333200028598407) (lf 7527046284777389129752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8191210140627843072142) (lf 725160912994074632) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 666607517144612872) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 82470351962134) (lf 2105553) (lf 2105553))) (node (node (lf 7527046286980976582794) (lf 8043735265026314502172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59927477723179) (lf 765700457271476244) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947084) (lf 6272559594774731063308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17047683286) (lf 93463991631908) (lf 17047683286) (lf 17047683286))) (node (node (lf 99516339658901) (lf 8855337967672552390696) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686313) (lf 8657453092) (lf 11879686313) (lf 11879686313)) (node (lf 49483795300435) (lf 666610813532012558) (lf 49483795300435) (lf 49483795300435)) (node (lf 3375385) (lf 93463991697450) (lf 3375385) (lf 3375385))) (node (node (lf 49480036745243) (lf 9298077849736501100602) (lf 49480036745243) (lf 49480036745243)) (node (lf 138001394393259) (lf 5503483937) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003676356763) (lf 81371108507668) (lf 138003676356763) (lf 138003676356763)) (node (lf 3416479) (lf 137447141638212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110510650499205) (lf 6420178592157042720796) (lf 110510650499205) (lf 110510650499205)) (node (lf 30239724216359) (lf 141296371826696) (lf 30239724216359) (lf 30239724216359)) (node (lf 5772001351) (lf 74772293910536) (lf 5772001351) (lf 5772001351)) (node (lf 68177238007852) (lf 84666959036442) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 113811198713999) (lf 6862972508620426952734) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189349391) (lf 747686058896179222) (lf 26941189349391) (lf 26941189349391)) (node (lf 61029271330891) (lf 693631313932140556) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727731871803) (lf 7248314404) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29688827412503) (lf 9371765739143089799212) (lf 29688827412503) (lf 29688827412503)) (node (lf 11363464596172608782356) (lf 141298384650278) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 47834326425623) (lf 909805195020763150) (lf 47834326425623) (lf 47834326425623)) (node (lf 3506479) (lf 93465736790058) (lf 3506479) (lf 3506479))) (node (node (lf 8043618172539877081226) (lf 9150512912042392404040) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094074925) (lf 141300532609094) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 81371108622356) (lf 8389369933) (lf 8389369933)) (node (lf 6862891436130552741904) (lf 1126010965704982602) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 11476770955) (lf 6862945485923151052828) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999399) (lf 909815644810723340) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 74773770420232) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654084813006) (lf 84666959151130) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 44533509398537) (lf 9297996769550045495326) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221931) (lf 88520753250326) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 7453250294686092181516) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599005) (lf 137447141638180) (lf 16980599005) (lf 16980599005))) (node (node (lf 7896026205551489900690) (lf 7600896323561772761134) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819292311) (lf 141298653233194) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 78072573739022) (lf 5973385289) (lf 5973385289)) (node (lf 3359055) (lf 108858899480626) (lf 3359055) (lf 3359055))) (node (node (lf 103914386137229) (lf 9372026965513663807564) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 10805411922) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 81371108884500) (lf 6376054863) (lf 6376054863)) (lf 6862963493724590800912)))) (node (node (node (node (lf 10000375941) (lf 5829873772398985314328) (lf 10000375941) (lf 10000375941)) (node (lf 86441664369572614550798350) (lf 9372081028500401651824) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 7453115184498247565320) (lf 499769) (lf 499769)) (node (lf 1827037) (lf 765694404588814358) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 7379535384781250838556) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082649227) (lf 78070828769294) (lf 102816082649227) (lf 102816082649227)) (node (lf 113263389532298) (lf 1125974681821265928) (lf 113263389532298) (lf 113263389532298)) (node (lf 16980582613) (lf 1125984577426128922) (lf 16980582613) (lf 16980582613))) (node (node (lf 46732801155093) (lf 7379481348182792060968) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719401) (lf 88521021653018) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 891789699013197836) (lf 14027448521) (lf 14027448521)) (node (lf 3416479) (lf 7453376409769309945894) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007061) (lf 9372026952319524274228) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622809) (lf 10805411890) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 675621311321653268) (lf 67626072694859) (lf 67626072694859)) (node (lf 3539297) (lf 108858631045188) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926016521) (lf 7379517368183718068248) (lf 40134926016521) (lf 40134926016521)) (node (lf 270361) (lf 747686057956655112) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 675614715459846152) (lf 2105505) (lf 2105505)) (node (lf 66528037642281) (lf 891795195094941718) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 9150566931048665137180) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 88520618704916) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239378634) (lf 666609717912698892) (lf 120960239378634) (lf 120960239378634)) (node (lf 17047404726) (lf 4563812388) (lf 17047404726) (lf 17047404726))) (node (node (lf 117110136316053) (lf 9371864816135868874792) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686377) (lf 111061479538724) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 9224038647673139658766) (lf 46734814781461) (lf 46734814781461)) (node (lf 3522841) (lf 1125993373518676010) (lf 3522841) (lf 3522841))) (node (node (lf 87421711769739) (lf 8043735281518988918842) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001528610971) (lf 10805379140) (lf 138001528610971) (lf 138001528610971)) (node (lf 1126021967399051418) (lf 747678908983590932) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3359103) (lf 909835983628353606) (lf 3359103) (lf 3359103)))) (node (node (node (lf 92919001391241) (lf 7379409283991684235292) (lf 92919001391241) (lf 92919001391241)) (node (lf 3624206375) (lf 725160913262510092) (lf 3624206375) (lf 3624206375)) (node (lf 117661570236615) (lf 747672309497905160) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826572574799) (lf 84669374955546) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198697607) (lf 8043591150937750011934) (lf 113811198697607) (lf 113811198697607)) (node (lf 25841409253391) (lf 88520752775190) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 76970377641996) (lf 61028197523471) (lf 61028197523471)) (node (lf 139105067032763) (lf 108858899480612) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421443301523) (lf 8043699245025388494892) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 909818394999078950) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 747675608032788494) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391803) (lf 1071950177185366058) (lf 3391803) (lf 3391803))) (node (node (lf 33537051025421) (lf 9298239987019668127816) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 141300801011786) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 1125981278890917908) (lf 14832853197) (lf 14832853197)) (node (lf 6346391609265000529936) (lf 9224444004624952574026) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 13624270987) (lf 6862963500321660567580) (lf 13624270987) (lf 13624270987)) (node (lf 57727112224777) (lf 76974471659532) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 891787497708224520) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654017433774) (lf 84669375070234) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 82209907429036952849055752) (lf 8043699237328807100446) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015105904807) (lf 1125988427595989014) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297862) (lf 76970377756684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2089087) (lf 765703201621360678) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 7600959373956556062766) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 93469293559850) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 78070829056014) (lf 8120901657) (lf 8120901657)) (node (lf 3473749) (lf 111057654333490) (lf 3473749) (lf 3473749))) (node (node (lf 8117414157133615939732) (lf 8855419053356566134862) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341879) (lf 130852689133650) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 1125981278891212820) (lf 6375989279) (lf 6375989279)) (lf 8043555114444149587984)))) (node (node (node (node (lf 11208302727) (lf 8043483061248158040088) (lf 11208302727) (lf 11208302727)) (node (lf 122606218076311) (lf 88521021857818) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 639585917232857096) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 909809593067388950) (lf 1826977) (lf 1826977))) (node (node (lf 112711552868493) (lf 8043618171436002656284) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266125508746) (lf 88520216346638) (lf 102266125508746) (lf 102266125508746)) (node (lf 44535388921925) (lf 639588115316588556) (lf 44535388921925) (lf 44535388921925)) (node (lf 2072757) (lf 891803990382395428) (lf 2072757) (lf 2072757))) (node (node (lf 46182978256917) (lf 7379508369780556333096) (lf 46182978256917) (lf 46182978256917)) (node (lf 7583703085) (lf 1071945232335880218) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 909804096046317580) (lf 16174948557) (lf 16174948557)) (node (lf 3547567) (lf 8781559997477323096102) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161576584) (lf 9371846809433940754486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67624193450011) (lf 141303216980018) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357961290) (lf 693635709831168020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408249) (lf 111057922768964) (lf 3408249) (lf 3408249)))) (node (node (node (lf 39585103151113) (lf 7822320290746845429784) (lf 39585103151113) (lf 39585103151113)) (node (lf 1319065) (lf 891801246032773128) (lf 1319065) (lf 1319065)) (node (lf 5100863557) (lf 693629112761401352) (lf 5100863557) (lf 5100863557)) (node (lf 65978214719528) (lf 9224281846451064619030) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 25290780835855) (lf 9372080982320913285148) (lf 25290780835855) (lf 25290780835855)) (node (lf 103915460059277) (lf 88520618999828) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960038027404) (lf 675616914483101708) (lf 120960038027404) (lf 120960038027404)) (node (lf 13872528070709319761976) (lf 6979731492) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7822230218758660702340) (lf 9298239969427482083368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 10805379108) (lf 3691421747) (lf 3691421747)) (node (lf 12544200349672429617172) (lf 693632411296284686) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3473693) (lf 93465736675370) (lf 3473693) (lf 3473693))) (node (node (lf 120407194820755) (lf 9298140900131284402234) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004373065261210) (lf 137449758998596) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1810525) (lf 765693306016710676) (lf 1810525) (lf 1810525)) (node (lf 3539327) (lf 1126008766681727046) (lf 3539327) (lf 3539327)))) (node (node (node (lf 6198790635083801870468) (lf 7895918118056491204636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100067236446375) (lf 141296639705100) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 7305676339897124077576) (lf 1646665) (lf 1646665)) (node (lf 69276749652046) (lf 747682206042079258) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 7600842263877932630150) (lf 9371765731446508404766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049810447) (lf 1157533965952270358) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 76973061996556) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144052860663316666) (lf 1071967769371164708) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 100615582834823) (lf 8855364991469339918380) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 141298385092646) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 765690007481827342) (lf 14967038103) (lf 14967038103)) (node (lf 3473729) (lf 5503483954) (lf 3473729) (lf 3473729))) (node (node (lf 85837127663781805736280084) (lf 8855365009061525962828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 1157555959674814538) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 891794097328144404) (lf 14832803997) (lf 14832803997)) (node (lf 7600770206279531741200) (lf 130849266565202) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 1155085) (lf 9371720694350722990108) (lf 1155085) (lf 1155085)) (node (lf 828759099802173576) (lf 725160913396727822) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114362699792520) (lf 1125974681821151240) (lf 114362699792520) (lf 114362699792520)) (node (lf 111225898279995991998988336) (lf 891797393312874522) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 97316510998665) (lf 8043735266125826129950) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458746027) (lf 1157518573057687578) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125265038) (lf 76972793675788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114816751) (lf 891803990382493734) (lf 17114816751) (lf 17114816751))) (node (node (lf 48932092846101) (lf 8855355985369596788782) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 141298653560874) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1125977980356034574) (lf 14564368585) (lf 14564368585)) (node (lf 3539287) (lf 6979993650) (lf 3539287) (lf 3539287))) (node (node (lf 17044242358287) (lf 9372081009808703979598) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325111) (lf 137449758998610) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 693636811490279446) (lf 17114587355) (lf 17114587355)) (lf 7379508356586416799760))))) (node (node (node (node (node (lf 1204357) (lf 7600977371862391160848) (lf 1204357) (lf 1204357)) (node (lf 52231030431771) (lf 9372026971011221946454) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292319) (lf 137449758998632) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 82468875304982) (lf 14966972575) (lf 14966972575))) (node (node (lf 24191134990349) (lf 6862999529118679597084) (lf 24191134990349) (lf 24191134990349)) (node (lf 101166882300040) (lf 765700456868823054) (lf 101166882300040) (lf 101166882300040)) (node (lf 49483258363979) (lf 909801898499457032) (lf 49483258363979) (lf 49483258363979)) (node (lf 140753663541424) (lf 909811792627712026) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10134659219) (lf 9298140884738121613342) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 88521021358106) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 909804095509397516) (lf 5436448841) (lf 5436448841)) (node (lf 1056893) (lf 1071947978161668134) (lf 1056893) (lf 1056893))) (node (node (lf 101715094462613) (lf 9298239972726016966702) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 141300532297778) (lf 12416639157) (lf 12416639157)) (node (lf 9150562459341049888920) (lf 78072574001166) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3539291) (lf 130849266532402) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 8855148807692109463576) (lf 11208417415) (lf 11208417415)) (node (lf 8191075032088930599054) (lf 725156514947497992) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548449) (lf 9224011622776840503304) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1125982378402398230) (lf 1777873) (lf 1777873))) (node (node (lf 6346382602072256233604) (lf 7822320292945868685340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124898341) (lf 725164212334313492) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162629) (lf 639588119879991308) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114800311) (lf 93463052107812) (lf 17114800311) (lf 17114800311))) (node (node (lf 117108525670547) (lf 9371765736944066543656) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702697) (lf 141298653020196) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 1125976880844521484) (lf 5839167571) (lf 5839167571)) (node (lf 3457297) (lf 93463052173354) (lf 3457297) (lf 3457297))) (node (node (lf 50031738724379) (lf 9372062982216054931510) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665770) (lf 108862456250436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003542139035) (lf 81367216193556) (lf 138003542139035) (lf 138003542139035)) (node (lf 3539321) (lf 137447141425220) (lf 3539321) (lf 3539321)))) (node (node (node (lf 110511187370119) (lf 9372062965723380514840) (lf 110511187370119) (lf 110511187370119)) (node (lf 3489988645) (lf 88519813513224) (lf 3489988645) (lf 3489988645)) (node (lf 47284235075655) (lf 74770146426888) (lf 47284235075655) (lf 47284235075655)) (node (lf 62129722466349) (lf 1125982378402873366) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 7527046288075924013086) (lf 87420906365063) (lf 87420906365063)) (node (lf 103365704237196) (lf 1125988427461771284) (lf 103365704237196) (lf 103365704237196)) (node (lf 52232104534087) (lf 693631312992616460) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827377979451) (lf 111055641018404) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47830836387863) (lf 7600842279266732589100) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579237) (lf 91262820859937) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587159) (lf 765690004797423630) (lf 48934106587159) (lf 48934106587159)) (node (lf 3424553) (lf 909820590197129258) (lf 3424553) (lf 3424553))) (node (node (lf 8043618172539944263826) (lf 9298077857433082495048) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094124085) (lf 141300532396102) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 909808493555761172) (lf 6241820749) (lf 6241820749)) (node (lf 5829873768000938803216) (lf 111057654399050) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 7379454317793767399556) (lf 9371657643955939688476) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786663461) (lf 88520081833996) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874311) (lf 891787497708077064) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203907735727) (lf 765696606027989018) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9346855575561) (lf 8043618172535514284062) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 141297311170582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 747674511205515276) (lf 113813078204559) (lf 113813078204559)) (node (lf 14020102025499227553852) (lf 137447141425188) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 118209782210711) (lf 9372062976718496792620) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639127) (lf 93461844148257) (lf 12416639127) (lf 12416639127)) (node (lf 5973401673) (lf 909805195020877838) (lf 5973401673) (lf 5973401673)) (node (lf 3490121) (lf 909835981346619442) (lf 3490121) (lf 3490121))) (node (node (lf 121506572230805) (lf 9371927886321861476428) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091037) (lf 8657895506) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 8781559987581718446100) (lf 6376087631) (lf 6376087631)) (lf 6420241635954756255760)))) (node (node (node (node (lf 80273610948740) (lf 9372026932528314974224) (lf 80273610948740) (lf 80273610948740)) (node (lf 52231030431759) (lf 9372081016405773746266) (lf 52231030431759) (lf 52231030431759)) (node (lf 516157) (lf 141304022384748) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 747680006079299606) (lf 1056857) (lf 1056857))) (node (node (lf 95118293049483) (lf 7379517370382741323804) (lf 95118293049483) (lf 95118293049483)) (node (lf 3892674603) (lf 141296774184974) (lf 3892674603) (lf 3892674603)) (node (lf 120410416455883) (lf 74773770682376) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007667) (lf 84669643767834) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 9372080983420424912926) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 1157536165243994138) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 1125976880844406796) (lf 5436416017) (lf 5436416017)) (node (lf 2105597) (lf 91266713419814) (lf 2105597) (lf 2105597))) (node (node (lf 119309428007063) (lf 8043618184630142189620) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622761) (lf 17247649842) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 1071934784022577166) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473761) (lf 1126030756914511922) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 7379481339386699038744) (lf 1122313) (lf 1122313)) (node (lf 1318945) (lf 725162012505718792) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 666607518621007880) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 1071939182068793366) (lf 1712289) (lf 1712289))) (node (node (lf 7527046286980775231620) (lf 9371900838335818137628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403964941) (lf 81367216168980) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 666609714020384780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17047683254) (lf 93465468026916) (lf 17047683254) (lf 17047683254))) (node (node (lf 117108525703317) (lf 9371846801737359360040) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686289) (lf 17247387684) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 666610815679496206) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 93465468092458) (lf 3408153) (lf 3408153))) (node (node (lf 49481915793435) (lf 9371864826031473524794) (lf 49481915793435) (lf 49481915793435)) (node (lf 138001394393243) (lf 10805198916) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 1071938082556903444) (lf 138003407790235) (lf 138003407790235)) (node (lf 3441021) (lf 1126030756914511940) (lf 3441021) (lf 3441021)))) (node (node (node (lf 92919001325701) (lf 6641539521041959993372) (lf 92919001325701) (lf 92919001325701)) (node (lf 29689901285415) (lf 88519813726216) (lf 29689901285415) (lf 29689901285415)) (node (lf 118211393167559) (lf 1071931485487136776) (lf 118211393167559) (lf 118211393167559)) (node (lf 61579966644268) (lf 891797393312612378) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 113810124955787) (lf 8043564129339985739806) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026184060967) (lf 1157516373765963798) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232104534031) (lf 693631315408535564) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827243499579) (lf 130849266237476) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47281013456919) (lf 7527109346167288709164) (lf 47281013456919) (lf 47281013456919)) (node (lf 12416622741) (lf 91270270189606) (lf 12416622741) (lf 12416622741)) (node (lf 52232641372183) (lf 78070828793870) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391797) (lf 1071950177185185834) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 9371873840927309676616) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 1126008769299300422) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1071938082557018132) (lf 6241755165) (lf 6241755165)) (node (lf 7379400270195359711248) (lf 111057923014730) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 13624254603) (lf 7379454319987958022172) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241161) (lf 1157536164304470028) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 74774038855688) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654084812974) (lf 891797393312727066) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 82208726765350394861289480) (lf 9371783745845017919518) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 97318524477583) (lf 141297311383574) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 765688907970199564) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980598973) (lf 1126030756914511908) (lf 16980598973) (lf 16980598973))) (node (node (lf 7896026202252887867526) (lf 8043618181331607306286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282290327) (lf 909820594022334506) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 1071934784022134798) (lf 8120901717) (lf 8120901717)) (node (lf 3375445) (lf 1071965570347876402) (lf 3375445) (lf 3375445))) (node (node (lf 121506572181645) (lf 9298276018015710412876) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341883) (lf 8657928274) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 1071938082557280276) (lf 8523604055) (lf 8523604055)) (lf 7527046280379342618640)))) (node (node (node (node (lf 81373256810629) (lf 6862891440528599253016) (lf 81373256810629) (lf 81373256810629)) (node (lf 86441664369572614550765582) (lf 9372081032898448162936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 630578720125583368) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 765694405528338454) (lf 1827033) (lf 1827033))) (node (node (lf 112709673787525) (lf 7600896313666168111132) (lf 112709673787525) (lf 112709673787525)) (node (lf 837765199746654346) (lf 88520216166414) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119860459298954) (lf 74774039298056) (lf 119860459298954) (lf 119860459298954)) (node (lf 16980582581) (lf 765703198936973348) (lf 16980582581) (lf 16980582581))) (node (node (lf 46732801187861) (lf 8043564134837543878696) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703087) (lf 141297579786266) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 891789699281633292) (lf 16174948559) (lf 16174948559)) (node (lf 3449251) (lf 891803991187963942) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007049) (lf 9372080995515052818484) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 8657928242) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 675621313469136916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457393) (lf 1071965570347876420) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40134926082057) (lf 9371765728147973521432) (lf 40134926082057) (lf 40134926082057)) (node (lf 270353) (lf 88519813251080) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 7453160220494521352200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129453998121) (lf 909809593604456470) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 9298140883638609985564) (lf 43432789811215) (lf 43432789811215)) (node (lf 59927477723149) (lf 909815645347594260) (lf 59927477723149) (lf 59927477723149)) (node (lf 990906280989769868) (lf 9224038646573628030988) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 108856349179940) (lf 2039929) (lf 2039929))) (node (node (lf 6641530511650192507012) (lf 8855364989270316662824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686353) (lf 141300800765988) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 675618012786769934) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375389) (lf 891806189405896746) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558611) (lf 8043744288718243676218) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001260044443) (lf 17247830084) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029609626) (lf 765693303869227028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 108858631143494) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187435657) (lf 7526983236581629083676) (lf 110511187435657) (lf 110511187435657)) (node (lf 3624255527) (lf 725162012774154252) (lf 3624255527) (lf 3624255527)) (node (lf 113263121064070) (lf 747672310437429256) (lf 113263121064070) (lf 113263121064070)) (node (lf 69826572574767) (lf 1071941381091786778) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198828687) (lf 8855247890182446678046) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049810471) (lf 141297310908438) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 891789696731217932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204578660539) (lf 1071965570347876388) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100615582834835) (lf 8855355984270085161004) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796967) (lf 91270270304294) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384919) (lf 747675608972312590) (lf 14564384919) (lf 14564384919)) (node (lf 3375425) (lf 1071950177185398826) (lf 3375425) (lf 3375425))) (node (node (lf 51129237069837) (lf 9372026963314640552008) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 111061479817290) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 7453376399873705295892) (lf 16980353243) (lf 16980353243)) (node (lf 6862900443329807499280) (lf 7248609362) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 11476885643) (lf 7527046286976412385308) (lf 11476885643) (lf 11476885643)) (node (lf 89464347826477860678582280) (lf 141296640081932) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125705) (lf 909801896486141960) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974385) (lf 84669643505690) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 9371864810638310735902) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 88521021095962) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 891789696731332620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 14093889002893577404478) (lf 765703203097755686) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 13745439023113) (lf 8855337970971087274030) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 93467146076202) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 78072305451022) (lf 14564384981) (lf 14564384981)) (node (lf 3539285) (lf 111057922768946) (lf 3539285) (lf 3539285))) (node (node (lf 8117414157133615939724) (lf 9150666037728258162766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 130850541650002) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1125981278891245588) (lf 8523603999) (lf 8523603999)) (lf 9150359758868735950864)))) (node (node (node (node (lf 13355786375) (lf 6862900447727854010392) (lf 13355786375) (lf 13355786375)) (node (lf 105014032031887) (lf 93469293944874) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 7305550239107557474312) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 82468875419670) (lf 1810649) (lf 1810649))) (node (node (lf 95118293049477) (lf 8855274910680699322396) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266259726474) (lf 141296774479886) (lf 102266259726474) (lf 102266259726474)) (node (lf 51132458688581) (lf 6272532573176966791180) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980287669) (lf 909818389160312868) (lf 16980287669) (lf 16980287669))) (node (node (lf 86321931657363) (lf 7527082322370501181480) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288670225) (lf 1125988427864424474) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 909804097522712588) (lf 14027432081) (lf 14027432081)) (node (lf 3383707) (lf 91266445099046) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161560200) (lf 9371864823832450269238) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 32439015923739) (lf 137447141163041) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 693635711978651668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424633) (lf 1126010965704917060) (lf 3424633) (lf 3424633)))) (node (node (node (lf 84122371432583) (lf 8043681219631762702360) (lf 84122371432583) (lf 84122371432583)) (node (lf 1319057) (lf 1157533965012746248) (lf 1319057) (lf 1319057)) (node (lf 5637734469) (lf 693629113969360904) (lf 5637734469) (lf 5637734469)) (node (lf 61579698176040) (lf 82470352076822) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 42882966880271) (lf 6715371534432717832222) (lf 42882966880271) (lf 42882966880271)) (node (lf 846773498580123788) (lf 141297177133076) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120960239378572) (lf 675616915422625804) (lf 120960239378572) (lf 120960239378572)) (node (lf 2040025) (lf 7248166948) (lf 2040025) (lf 2040025))) (node (node (lf 7822230220957683957892) (lf 9372026945722454507560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 17247830052) (lf 3959857203) (lf 3959857203)) (node (lf 14564368533) (lf 7453178238191565750286) (lf 14564368533) (lf 14564368533)) (node (lf 3490077) (lf 1071950177185071146) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 9371927876426256826426) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 141304022384708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 765693307493105684) (lf 6241869909) (lf 6241869909)) (node (lf 5829855753602429288464) (lf 108858899759174) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 7379382255801213173892) (lf 8043492070646436053020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95668787273862) (lf 747686058225090572) (lf 95668787273862) (lf 95668787273862)) (node (lf 44535120453701) (lf 765686708946944008) (lf 44535120453701) (lf 44535120453701)) (node (lf 69276749652014) (lf 765696602404110362) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 7600842271574581174410) (lf 7527109338470707314718) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123585063) (lf 909815645481811990) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 6272640659568023879692) (lf 114912858300559) (lf 114912858300559)) (node (lf 138555311210682) (lf 1126010965704917028) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 118207768879239) (lf 9371873825534146887724) (lf 118207768879239) (lf 118207768879239)) (node (lf 11437260579666835947558) (lf 91270270517286) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14430036119) (lf 765690008958222350) (lf 14430036119) (lf 14430036119)) (node (lf 3506497) (lf 6979878962) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663781805736280076) (lf 9298086866831360507980) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 1126010968322555978) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 8781541973183208931348) (lf 16980353229) (lf 16980353229)) (node (lf 8043492064049366286352) (lf 137447141638226) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 24740957921293) (lf 6862972507520915324956) (lf 24740957921293) (lf 24740957921293)) (node (lf 101166882300070) (lf 725162012908371982) (lf 101166882300070) (lf 101166882300070)) (node (lf 118760746303624) (lf 891787498513547272) (lf 118760746303624) (lf 118760746303624)) (node (lf 111225898279995991730552880) (lf 84667898822682) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114908697043081) (lf 8855392005370522796062) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384971407) (lf 84665751052314) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 76973062111244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718399) (lf 909818389160411174) (lf 17114718399) (lf 17114718399))) (node (node (lf 84628054252200188107210772) (lf 9298077843139431333934) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 1157562554597195818) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 891790797048430606) (lf 14564368537) (lf 14564368537)) (node (lf 3359067) (lf 7248429106) (lf 3359067) (lf 3359067))) (node (node (lf 34636696870935) (lf 9298239993616737894484) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325103) (lf 137447611514962) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 82466727821334) (lf 14967070879) (lf 14967070879)) (lf 7379517363785671557136))))) (node (node (node (node (node (lf 1138823) (lf 9298077826646756917264) (lf 1138823) (lf 1138823)) (node (lf 34636696838159) (lf 9372081014206750490710) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 141304022384744) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1071939182068531222) (lf 17114587295) (lf 17114587295))) (node (node (lf 41783321034765) (lf 7527082315773431414812) (lf 41783321034765) (lf 41783321034765)) (node (lf 1400875) (lf 88520215904270) (lf 1400875) (lf 1400875)) (node (lf 5235114059) (lf 909801898767892488) (lf 5235114059) (lf 5235114059)) (node (lf 1153054011731607728) (lf 909811794104107034) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10403094675) (lf 9371927861033094037534) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 141297579491354) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 76971317428236) (lf 7583965261) (lf 7583965261)) (node (lf 1056889) (lf 1125991174495420454) (lf 1056889) (lf 1056889))) (node (node (lf 119307280507029) (lf 9372026949020989390894) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639145) (lf 111061479538738) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1071934784022396942) (lf 1794139) (lf 1794139)) (node (lf 3375457) (lf 137447141605426) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 6715371531134182948888) (lf 13355901063) (lf 13355901063)) (node (lf 8191210140627843104918) (lf 725157614459142152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 666607514057605128) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 891795194289618966) (lf 2105561) (lf 2105561))) (node (node (lf 7526974222789667537028) (lf 9371846795140289593372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 88520618442772) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625468997) (lf 639588120148426764) (lf 59929625468997) (lf 59929625468997)) (node (lf 16711868599) (lf 891806189405683748) (lf 16711868599) (lf 16711868599))) (node (node (lf 117110136283283) (lf 8043618178033072422952) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702673) (lf 3355738145) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 1071933684510949388) (lf 6107603027) (lf 6107603027)) (node (lf 3490065) (lf 891806189405749290) (lf 3490065) (lf 3490065))) (node (node (lf 50031738740763) (lf 9372080996614564446262) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 141300532297796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003676356811) (lf 81369363677204) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375485) (lf 7248609348) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110512261111943) (lf 9372080980121890029592) (lf 110512261111943) (lf 110512261111943)) (node (lf 3490021413) (lf 74775448403976) (lf 3490021413) (lf 3490021413)) (node (lf 5235081287) (lf 74771354386440) (lf 5235081287) (lf 5235081287)) (node (lf 68726792233005) (lf 9224443976037650251798) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 8043555122140730982430) (lf 96216999387271) (lf 96216999387271)) (node (lf 103365905588364) (lf 725164212468531222) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 7305604284502109274124) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389615707) (lf 5503483940) (lf 8389615707) (lf 8389615707))) (node (node (lf 47832447000599) (lf 8855220876281263800364) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834789) (lf 91270270042150) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106488855) (lf 78068681310222) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391789) (lf 909820590465564714) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539944263818) (lf 9371864833728054919240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124061) (lf 108862456528966) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 81369363791892) (lf 8389369941) (lf 8389369941)) (node (lf 6346382602065745772560) (lf 111057922834506) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 9597722763) (lf 6346436651858344083484) (lf 9597722763) (lf 9597722763)) (node (lf 22542605918217) (lf 141296639967244) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 909801896485994504) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507191861423) (lf 765696606296424474) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 26939175854093) (lf 8855274911780210950174) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524510375) (lf 88520753217558) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491851) (lf 765688905822715916) (lf 131406606491851) (lf 131406606491851)) (node (lf 14020102025499227422780) (lf 130849266532388) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6715326495144419672198) (lf 9372080991117006307372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 93469293297706) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 78070828908558) (lf 8120901719) (lf 8120901719)) (node (lf 3391821) (lf 108857154650162) (lf 3391821) (lf 3391821))) (node (node (lf 103914386186381) (lf 9150666036628746534988) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341815) (lf 17247830098) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 9224281845351552991252) (lf 8523604059) (lf 8523604059)) (lf 6641602564839673528336)))) (node (node (node (node (lf 9463472261) (lf 9372062961325334003728) (lf 9463472261) (lf 9463472261)) (node (lf 86441664234464075638292494) (lf 9298276037806919712880) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516153) (lf 1126030759531855982) (lf 516153) (lf 516153)) (node (lf 729121) (lf 747680007018823702) (lf 729121) (lf 729121))) (node (node (lf 112710479093899) (lf 8043600157037493141532) (lf 112710479093899) (lf 112710479093899)) (node (lf 3892690987) (lf 909815644944941070) (lf 3892690987) (lf 3892690987)) (node (lf 119860593524939) (lf 74774039117832) (lf 119860593524939) (lf 119860593524939)) (node (lf 679987) (lf 1071941381092163610) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 6420241649148895789096) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 88521021472794) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 7453376395475658784780) (lf 7583965201) (lf 7583965201)) (node (lf 2105593) (lf 1071947978161815590) (lf 2105593) (lf 2105593))) (node (node (lf 101715094446217) (lf 7822320306140008218676) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 10805379122) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 1125977980356329486) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490145) (lf 909835981346619460) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666230281) (lf 7379508360984463310872) (lf 22541666230281) (lf 22541666230281)) (node (lf 270367) (lf 725164211529007112) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 9224038644374604775432) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 1125982378402545686) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7527046286980976582788) (lf 8043744272225569259548) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 59926672416805) (lf 88520618557460) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 666609716167868428) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654621479094) (lf 93465736462372) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 99516071190661) (lf 8855355982071061905448) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686381) (lf 10805084196) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369477) (lf 666610817155891214) (lf 48933972369477) (lf 48933972369477)) (node (lf 3424537) (lf 93465736527914) (lf 3424537) (lf 3424537))) (node (node (lf 49481915809819) (lf 8855364999165921312826) (lf 49481915809819) (lf 49481915809819)) (node (lf 105015911211163) (lf 8657715268) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967399051466) (lf 747678905359712276) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3506557) (lf 909835981883523142) (lf 3506557) (lf 3506557)))) (node (node (node (lf 110511187370117) (lf 6715326497336932417564) (lf 110511187370117) (lf 110511187370117)) (node (lf 29689901285415) (lf 141296371859464) (lf 29689901285415) (lf 29689901285415)) (node (lf 113812943986823) (lf 1125974681820889096) (lf 113812943986823) (lf 113812943986823)) (node (lf 68177036410924) (lf 909811792090529818) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 96217938911367) (lf 6862999530218191224862) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 765700457405693974) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 9224065668171392303116) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255135803) (lf 137447141310500) (lf 8255135803) (lf 8255135803))) (node (node (lf 47282624069655) (lf 9371783753541599313964) (lf 47282624069655) (lf 47282624069655)) (node (lf 12685058197) (lf 141298384797734) (lf 12685058197) (lf 12685058197)) (node (lf 12617996333166656897046) (lf 78072573624334) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3359031) (lf 1125993373518938154) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 9371909869724328706120) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 111061479604298) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1125981278890770452) (lf 8389369885) (lf 8389369885)) (node (lf 7600761199080276983824) (lf 1071967769371410506) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 10403045515) (lf 8043537106642709839900) (lf 10403045515) (lf 10403045515)) (node (lf 57727649128485) (lf 76971317141516) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 1071931485487251464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131957436039342) (lf 909811792090644506) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 82209907429036952849072140) (lf 8043681222930297585694) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131403519221927) (lf 1071945232067444758) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 765688909446594572) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980353213) (lf 765703199473877030) (lf 16980353213) (lf 16980353213))) (node (node (lf 7896026205551489900678) (lf 8855274920576303972398) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 855785096552431766) (lf 1157536166317735978) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973385241) (lf 1125977980355887118) (lf 5973385241) (lf 5973385241)) (node (lf 3391829) (lf 1126008766681628722) (lf 3391829) (lf 3391829))) (node (node (lf 6936696433977169445004) (lf 9372062994310682837068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228309039) (lf 17247862866) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1125981278891032596) (lf 6376054815) (lf 6376054815)) (lf 7600833256674315042832)))) (node (node (node (node (lf 9597689991) (lf 7379400274593406222360) (lf 9597689991) (lf 9597689991)) (node (lf 87421577519247) (lf 88520216551438) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 630578721601978376) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 82467935895574) (lf 1827025) (lf 1827025))) (node (node (lf 95118293082253) (lf 7822257242551085383708) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266259734699) (lf 78073983287310) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860593516682) (lf 1071931485487693832) (lf 119860593516682) (lf 119860593516682)) (node (lf 16711852213) (lf 91262820859940) (lf 16711852213) (lf 16711852213))) (node (node (lf 28589181566997) (lf 8855220874082240544808) (lf 28589181566997) (lf 28589181566997)) (node (lf 3288703017) (lf 88521021685786) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 8781541968785162420236) (lf 14027448465) (lf 14027448465)) (node (lf 3482023) (lf 8781541983078813581350) (lf 3482023) (lf 3482023))) (node (node (lf 6789122479188201341064) (lf 8043618185729653817398) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67624059232283) (lf 17247862834) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694811) (lf 8781325800401094754324) (lf 67626072694811) (lf 67626072694811)) (node (lf 3482023) (lf 111056177938500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 39584029343753) (lf 7379535382582227583000) (lf 39584029343753) (lf 39584029343753)) (node (lf 1319071) (lf 88519813398536) (lf 1319071) (lf 1319071)) (node (lf 46734412161093) (lf 675614716399370248) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 909809595080851478) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 9371927859933582409756) (lf 43433863553039) (lf 43433863553039)) (node (lf 90673421238059478307651596) (lf 81369363652628) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114362968260748) (lf 675616912335618060) (lf 114362968260748) (lf 114362968260748)) (node (lf 1693423836756377656) (lf 111055640870948) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 7822122132367603810436) (lf 9150512894450206359592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855234388183685070992) (lf 10805198884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995510293) (lf 675618013994729486) (lf 51132995510293) (lf 51132995510293)) (node (lf 3391773) (lf 93463991844906) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 8855419042361449857082) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 17247862852) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1126020867820175514) (lf 765693305077186580) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3408255) (lf 108858899578950) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110512261177481) (lf 7600770212876601507868) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617059377319) (lf 725164211797442572) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575174) (lf 765686706799460360) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129856700463) (lf 747682203894595610) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6420178585566483398790) (lf 6863008537417445982238) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637770743823) (lf 88520752922646) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 909804095509135372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654890217690) (lf 111056177938468) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 118207768879251) (lf 9298077842039919706156) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 141298384912422) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 765690005334343694) (lf 14967038151) (lf 14967038151)) (node (lf 3408193) (lf 108856349327410) (lf 3408193) (lf 3408193))) (node (node (lf 85835946946058649289785356) (lf 9372062992111659581512) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107373) (lf 141300801044554) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 891794095583313940) (lf 14832853149) (lf 14832853149)) (node (lf 7379409277394614468624) (lf 130849266532434) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 13624369291) (lf 8855211860285916020764) (lf 13624369291) (lf 13624369291)) (node (lf 97318121824393) (lf 88520082161676) (lf 97318121824393) (lf 97318121824393)) (node (lf 118761216090310) (lf 74772294172680) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129856946281) (lf 1071941381091901466) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316511015053) (lf 8043708244528061857822) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384971431) (lf 747686059164614682) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781587041621250719886) (lf 909804095509250060) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 14093889002893577273406) (lf 765703203366191142) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 31337759301653) (lf 9150485876150976970798) (lf 31337759301653) (lf 31337759301653)) (node (lf 8120639543) (lf 141298653347882) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 78072573886478) (lf 14564384969) (lf 14564384969)) (node (lf 3359063) (lf 1071967769371164722) (lf 3359063) (lf 3359063))) (node (node (lf 8117414157133615890572) (lf 9298239990318203011150) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341871) (lf 141303216980050) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 9224443974938138624020) (lf 14967070935) (lf 14967070935)) (lf 9297933711458680799248)))) (node (node (node (node (lf 10134610055) (lf 7379409281792660979736) (lf 10134610055) (lf 10134610055)) (node (lf 122606218076303) (lf 141300800765985) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 639585919380340744) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 82470351814678) (lf 1810641) (lf 1810641))) (node (node (lf 112710479093893) (lf 9150422815860589019164) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 88520216379406) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 639588116256112652) (lf 59928551710789) (lf 59928551710789)) (node (lf 1745077) (lf 91264968343588) (lf 1745077) (lf 1745077))) (node (node (lf 99516071190675) (lf 7379517376979811090472) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703081) (lf 1157562553523453978) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 76972793937932) (lf 16174948553) (lf 16174948553)) (node (lf 3375377) (lf 91266713534502) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 9371873831031705026614) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 137449758998578) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 8781343814799604269076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 6979993668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92918464454791) (lf 9298059816646293913624) (lf 92918464454791) (lf 92918464454791)) (node (lf 29140078370853) (lf 909815644542287880) (lf 29140078370853) (lf 29140078370853)) (node (lf 5637767237) (lf 693629114908885000) (lf 5637767237) (lf 5637767237)) (node (lf 65977744687144) (lf 82470620512278) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 42884040622095) (lf 7379454321087469649950) (lf 42884040622095) (lf 42884040622095)) (node (lf 103365905588394) (lf 88520619032596) (lf 103365905588394) (lf 103365905588394)) (node (lf 1695823) (lf 9224047653772882788364) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 130849266090020) (lf 2056315) (lf 2056315))) (node (node (lf 7822230220957885309060) (lf 9372062974519473537064) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 10805411876) (lf 3959873587) (lf 3959873587)) (node (lf 14832803989) (lf 693632413443768334) (lf 14832803989) (lf 14832803989)) (node (lf 3522845) (lf 891806190211219498) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 9372026955618059157562) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126003273486385306) (lf 108857154650145) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6241869901) (lf 8781415872393642328084) (lf 6241869901) (lf 6241869901)) (node (lf 6346364587667236257808) (lf 1126008766681907270) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 7379454313395251101828) (lf 8855148809891132719132) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100066833784966) (lf 765700456734605324) (lf 100066833784966) (lf 100066833784966)) (node (lf 48933166964805) (lf 765686710423339016) (lf 48933166964805) (lf 48933166964805)) (node (lf 61580100878382) (lf 7305676349792728727578) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 7600842271574581174406) (lf 7600896314765679738910) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026049777679) (lf 1157536164975558678) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 747674507313201164) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654822838458) (lf 6979993636) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 118209782161559) (lf 9371900847131911159852) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 141298385125414) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 999917878962077846) (lf 765690009226657806) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3522881) (lf 7248314418) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736230924) (lf 9371900864724097204300) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 1157562556744679498) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 909808494092828692) (lf 14832738461) (lf 14832738461)) (node (lf 6420223621556246741008) (lf 1126030756914511954) (lf 6420223621556246741008) (lf 6420223621556246741008)))) (node (node (node (lf 42333143965709) (lf 7379481341585722294300) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768366002312) (lf 725164211931660302) (lf 96768366002312) (lf 96768366002312)) (node (lf 972891882211819656) (lf 891787499989942280) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 111225898279994892218925104) (lf 84669375217690) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7674638256168252850316) (lf 8043744273325080887326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105872015) (lf 88521021210650) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 1071933684510507020) (lf 5436465229) (lf 5436465229)) (node (lf 9445881521099197104318) (lf 91264968441894) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84628054252200188107210760) (lf 9371864819434403758126) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825541145) (lf 10805084210) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 891790798524825614) (lf 16711885001) (lf 16711885001)) (node (lf 3391835) (lf 130849266352178) (lf 3391835) (lf 3391835))) (node (node (lf 52228882915351) (lf 9372026969911710318676) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 141304022384722) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 82467935780886) (lf 14967038159) (lf 14967038159)) (lf 9371765723749927010320))))))
set_option maxRecDepth 524288 in
private def p32754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c0078891001a041c55e835117221b961a4899087a3109c21882c70e1601ec016870f13de1c444f5870100ae01644048841046a0c8428780f30ae60e0c4c5872286371c2c38789ef0e1a27c438889eb0c4210cc218842d084e25643218c010c6218cc4e38933008e0a14016805700a2202441a88a906362d04843908503e90c6e388870b13d62024287870d13e225643218a2307a20c6c380807b015203cc035806d00d21c8446d87130f521b9239cc79f0e71266620a875913171c543ce86b6808f18ac3138431085a011c822496580520a0a4a5c7370f561cb23cac7170f292496010810091b71afc385870d13e2188430c8427083e0ef42da89ad0d962792448c431084e0b1c03582be906b073414f864300fa02bc53c47ff8e221c3c386870b142a28444b28641013627ba3b1ca3d1472118452544cb8f2e1d8a120c431085a09f2105c70b0e22268c38789a50416266c31885710e1a269c31586211802190c320894b133a12f403d809b01461ffc44884cb07020df412047478c8210dc5db420b841600b431586270901132e386870b134e0f4c2e787111346143c19082350e1e269438084330d761e6c3ce87130e2a1cdc391878b03ba03bc308819f040602c483588da841718ac31384810e161c444d1870f134a262c31989250e1a269c380909300b2011c02b8051106a1ffc11985730a1e082c4ce85cb0c821d1c03d80f30e421c9439387130e2e1c643b3878d0f3212ac308867b0996267c7f086ae8e8f1c2c38889a30e1a269c3208621086610c42138a7900fe0204448894b210e07d484282c284171c2c38889a30e1e26944c58633124a015c3ff8059106a01440239095212618ac310820b09790ade03b800c84171c2c38889a30a1e1c3c4d2857304661c344d387010c4210cc213807b01e61c8439187250e261c5438b87370e8e1ea4397875b0f1a06040bf810d04162244051808f03e6252c00681b50c860f4415b8b9713320e7c372420b82821c3438589a70e021864219841f0b9e0f4c30881dd082a082c0cf822711b5262e385871113461c344d3862b0c4e188460086430c82252c4ce898b134212f403d809b01461ffc44882350642173c1e990910e421c4c39b81df021a15024c5c70b0e22268c38689a70c822674321894b0e1e26943138433086210b4213838107060df484a8925106a262c839819d206204bc1638025020a024400649a194961c2c38789a5134215b438689a70e021aec3ce87150e461c444d18c010c822674321894b0c56188484984bd212301ec04d87ff046a424284ac3810706249402c8834a1270c7c190892500ae1ffa848c50f01e519fe190850f0cfd1ba61e985cf0d761ba43cd908f8f561ea2846c5390ede1e6a120c24116791eb63cf87ac8e671c6c399508b8d962c7a844c5cf03bd2d065bd8a79054e2d02843c6210866109c0fb810703e9421603a800ca10701bc0e55081842e070a83fc62b0c4e003c240507d82ea00ea83dc4a1054e03943f650798862107c0148023060941de037800ca0eb1c2c301862ea0e70cac13d50718e0e159c2f18610a0df413c3ac506da09a077a835c41f0c3208a2834c06901511ece30886f70f661e1a0e3c2390bae071a833c32520cb095c141506384720f641fd8434a0c310a421082bea0bf176425941c78bf218ba0e2c1c700160712825c7112095299e5328a6708691a26388868895532aa45538434a0bb123427a505b820e04d282cc7570829415e3478cc2a0ab19dc32f5049a0921052227c44f0019414e03480a4a0a31c6c3c9504f8e2a1e72826c6110e6e1eac3c45039a072075a825c51f0d111dbe3d5876e8f1f1c643c78610a0931d543d9c7b50f65411e01682849dbb3b942ca8edca08b0a0c014847e8e9b10543a687ab0ead104e2b685c90a761dbc3b887130e2a1e6c39c86bb0826077a598cb31165e10d252cca5b14b210d2821c23b2062189c21a504187ba0afa81fc417207b106c15f41978476065a81dc4c9088d40e639e84150e321d7281bcef9073a3bc281ac3fb076d40ce2be90318476066a817c4c91f2140b611b83ff044540ae1e99024a0531bec35950278df619ca3a8c7b50ea1409638285cf082a077c3ab90238f561cda810c7090cfa10543ca87970eb5192e38287090c95407e308877d0f6a1e1a3bbc7b50eed40763da876aa0370b4c128497f8e221c343858989130e19044bf501985a60a3a80bc01701b12e165c2900f8e161c4433682c90e161c3c356835304a92f160fd81ae970b2f1412487110e1e1c2c3158627086210b420f8b9b17022e4413e8b97165a19dc13486ab0d5a0dbc2ae8b8508ee403a80ac29f048d06b60e781aca0270064006501185aa0a2a805c10500192f1680582490e221c3c385862b0c4e10c421686ab0aba1a3c5fb8bc504fa2f9c5f78bb108ee2ce433b8269201f1184495500d85be0952805c2490e1e1c2c216841f20130dbc356500788c2111a08dc1cf0235401607a801700ce036a801c0671ffd400624f84889fff008c0064ffd898e122a7fdc01f00193fe615984a31fef073c0454ff580ce005c0064ff380ce00327f8c49f087d3fbe263844a95a32bc416a8ad09fdb1c4438582f70cd93fae16a828e9fd3150c2954fe7872a0d027f2c50b063e18d433e4fe3886210b412b827c9fc318ac313844d08ed) (ReplayFast.packedGroup 6 0x1a840978011005a0f4408680970e1618642198431084e107c099829f11520b1c15f8891020e0414394811f00f6029c11387ff082608bc2b3864105c6211c45d8a030ade0e0c0c085cd0e5e1ce40ec45678e221c343858a1313fe22e442185cb0ada0f4c1c181811296077a171c22f050e025c099870d0e161c0432088471176280c2b7838303020684395873113821c7438c8b8505221d243d1897f0d760c541fa867705c5104e388870d0e162434320890a8263159c453852d025e00441e880970e1e1c2c21884270a1604cc14f88a911220b1c15f8107020a1ca409080a71fda03d43ff86ab0a86104c0308fe1092624b4499849f026124ce20f86190866089c388870b15222f4c5ed8b0d15be07ec33b890a925b2e0424f8b888827025c315861900ae115420984f9092a161c295841f0c3210cc11387110e162f9c5728b11153218c40fd890a901f1c3c385880e914f159c422870f0e161ab2422c70f0e1610b420f836f101f157435545678c56189c23b8566901310c421382c71122029a3d4c183020a05b22b3c0970e221c3c38586270c3210c4216856702662edc5e58c0108c227544eb86330d561ab4496855f06da09f22b3c3d1025e0044387870b0c4e1864448800d020a203a285cbef0d1e2e5a283c76308da2112209c7110e1a1c2c4ec864113a904ce388870d0e161ea44538a1282631a3c5d8412f87a2043404b870f0e1a1c2c380862b0c4e10c42168427083e12042859043025604144048507026204bc09989330c8228544ec88bb0ace280c318823100f610dc20941318e1e1c3438586a1026224cc32086451152259a499c7110e1a1c2c50987a91153224400645078c56189c24087110e1e1c2c2838c0114222754420c63712792026218842d0509142e218842d050a18ac31384810e1e1c3438588350a0e190450a89d9108e250431888088a0f18ac31384810e1e1c2c6008bb7149e11b409689d687a3025c385862b0c4e10c421683d10a0e142c240812b108200a414188350c8230045db8a4f16be09b4236892c9083141c1e8812b0a16025c218842d050a18ac31384810e1620d4420864111523004096c633125904ae387870d025a04ac35049258066292a285c70d0e1618ac3138433086210b42858023004e04048188811108e1d1e386870b0e1e28543888a130c56189c24089d90c6200c4525450b8e1a1c2c3878a150e22284c315862708f222a44ec45078e1e1c2c216841f0036006480443d1812e1c44387870d0e160f445098a151176141c11885cd0a16007400c80170e8e25041c086330e1a1c2c30c841f086608ac486870f142a1c04315862708ee2a745da8bc915d22764104845f11eb184435d904f0f15229e32289668e8f142c374c01b0481142e1e880070002025c28580a70acd142e386870b0e1e28543888a130c5610cc218850b0202250406380c90c66262433889fb0cae300a2b3c70d0e161c44509862b086610c42138103058e20444b380810c8a29e21e8c0090002025c388870f0e1618ac3138433086210b4213841f0dd204dc46d83d1208609ec013801f02ba056c23c81010416159c50889d70e8e28021e8c0070002025c2188427007a029c1e882c70f511ba60048001012e1c3c38586270c321a7c09a86e9003a0064407c55f0d551ea6388870b0f511ba646d862b086610c42168427083e410c013801f02ba056c080820b0c4e18ac23c870f0e1610b4140856713ae24fc40780330ec5159e313862b08f21c4438583770ace1d8c454893d006620322b3c7110e161c044ea892d114e273c32086330ace1ba246dc431085a109c20f801b004a410a454c6310ec62ed4422c4631791210638786270c5611e438589d7108a24fc01a8762906b1c44387870b1422210c49e89d50c6e202601a8a4a8f53190432389628e531c3c386812502461a82285c62b086610c4216803f124a09ea1e8cb97085a107c00d801916be0dbc576835b04150c6e38d8728812f142c04b831b11221c2c2138431058e004c006810d0e1e27bc38889eb07a224cc3198a21167a0c7c1c0807b0e1a27c4380862b08661ea40cf81e11152029c1e990391012006c4924809972210b420f8b5b04ce0d64525820b00320dba3d4c70f0e1627bc38889eb07a224cc31987a9170a2d6a3d4c70f0e1627bc38889eb07a224cc3198b150c3210cc20f802500422ba41138a9d03f623d204bc70f0e1627bc38889eb07a224cc3198a21063e0e04213843106360b1c03d870d13e21864219841f000a0024285810d020e041458a8ae9044e23d40fe902b1152025c08e880900b62104372c02f1495142e387870b13de1c444f583d1126618cc5c88b3d085a109c55e83510dc90f4618d84310e161c3c4f7871113d610b414283d1138e18c45c887a90e1e1c2c4f7871113d60c6c218842d050a09f400d83d1138e18c4510850b0ae2109c163800f1122003403d870d13e21c0430c8433083e20d41a8811f021a049c091810500ba277c4548ae9044e03d42e483d320da23d41048a9c906b109c218831b058e01ec21682850e1e1c2c4f7871113d609f400d83d1138e18c45108b3d0ae2003c448800d0e1a27c438089910d420f3c1be83490d762af43cd81250e2622a439b90888f531c3c38589ef0e2227ac18d8431085a0a1413e801b07a2271c3188b3d084e)) (q (ReplayFast.packedGroup 6 0x10340eb46e58e1a1c2c3878a15007e10cc3158619086210b420f81550336006c00c801704fa13d4115894113f6243431980b51539088e01f850f064208d4086870d0e161c3c50a84330c421864218842d083e088c00681050b62089c506890d0b86068c0ec8b150e6e18cc3d588a71281088e386870b0e1e285401f84330c561864218842d083e05540cd801b0032005c13e84f5128227ec3198a9d044602d4486419b807e1c34385862b0c4e10c4216828508fe25043b189d882ab1c34385870f142a00fc2198627086210b40148027003a09f40cd89410dca211a099c1330e2601b40aa47198c561884259471382661d5c009810d00f61c3438587010c4218642198427083e00343948105044e1e6c4b3887b07a608c42e781df0e7a1c643d786e70d7e0eec2d987128f3700fc386870b0a16190c45d870d0e16107c30c8433044e00fc321890d0e1e04bc31086ad108a1e743478b1116722b940d182a903f628345bb879b15311e76386870b083e18642198227007e190c486862116062b5459681a303f60aa45068a8916d21e6e2d8848d05ea03823abc06902ad04ce09980ed025d1d3e1a886a08267082c0768433084e18840fb8097026629e40998bef15821c2c31386210a822edc29988ad0106257a3a1cad50d1e2b92398c7af0e5f1e4439e45cb8b9622dc45181a710c9172e2e588ed034626f238ec70d0e161b6238ac7150e3a0e841d18b688e3b2df41ce8ba28e371c6c3a1471595f62c7c1cf8b028e271c3438589671192258438a894e8b9706940d08906841710c421382c6811f0e8c146403f807e1884047862b0979023e3858711086600fc3108427011e22e409781f6811f023c01f80ed8c56188425e408f807e1c443858431084e025c16389630266020c53c4043802e010a022c0790019010e038800c807f1c34385871114261c3c50880ed1326010c42183830ae601ec38086b70f361c4c39b8045117200fc0f0820a808b08cc2e7810f0e7100fe022803f0c4210cc21381f30b96023c09747158346422a076c0ed0e2a18ac313842d084e120401683510e161c3c3888a110086210c2b982330e0204343ff4715808a00fc0218061106903b6076810d0e161c443878a110086210c2b982330e0210c421690470ffd1ba6084844f80d2003218bc79f0e5d0116218842d001e0a1400780430089082e387870d0c4e18842a086a082af004c083800c825b1d6420a412b8c4210cc21381b103e503b6216842706a1011683f8834808341bc20a403f8e161c440218843000e011401f8023003e008406380c9130e27e4338804115b62b345788ad1098e2b7c14c809b092501063858711008a010c421803f018a242c010801f085a107c0ab403f8e161c3c3888a110c5618642198431085a107c08080190036010401f822b025a242c0ab8ae8808b011437480450e161c44076812b008e0112076c431085a2592022c70b0e22203400480070002010c421823300f624f4017831d041620d418b87150e4603cc0768503016227e42278044862f00bc385870f0e2228441c18573046618ac313872f02fe050423f8009000e0004388870b0c3210cc20f844f004627e4514822b016a242a105c04300020074032862b0c4e11da103c233030203cc0afc72f0f3e1c8a0adc2330f3a1e8c38a87190e461d6439880ef082a081c0be415782860dbc10541558c561884259812e8257141c4ea40458e161c4431584310866040440686270a1a11e44ea40438e161c3c021804502b60574357404580860114385870f02ae055435740458256010c0a0807b0e221c2c2198427083e0034035806700d201b4022906b1172242c3a7820b02be28142f783170e1a1c2c3888a1307a6173c1188701084e107c0ee87350e7a1c7438c87410f5e084437383eb0d7e0ef44df474f8e1a1c2c3888a1307a6173c11887010c4218641f8874f03ba1cd439e871d0e321d043d782110dce17a435f85b514151d3e3858711084e107c18bc1a1076e26fa106c7b50e9d04ae3138433085a004c007819c808710c42168427083e010c82140458c4210cc2138069011e04bc0f94043801e01ec388870b0e1a284c3878a110c4e10cc2168199021a04ac106800d00860114209803d002e24f4096890b101a0e045108ae9153a0c7410381fb20562c540f088b8841b10cc216862703321c343878121023e1a82095c433085a189c0cc810d0e161c4430c841f00ce08ac485820d025622e2106c22f00d201ac03d870d0e161c44509870f14221c0421385cf07a61ce439b87130eae24944b1820d127a0e0418b841507e20fac1059035137d0836385870f0e22284402c805313aa203418c820c924b01ac2188427057d0836388870b0e1a284c2e7850d0e0215c411887890c2217bc50287570e420f4c313842d01e603bc0168031041a210c20a903106ee057c10548a7850a1c8401680f2908308c40d185e9209a07723ffc3830d6e06043d187ad8f221cc23a4c0730e911d8e31a89248e930084006473987a6077a283c5070ec62e9c2348bb48e2f2e443478be6825b1c44385812d0c622102096c7110e1604b44ea46e58c661b9235dc3d10f0d172e394800c8acf1c5c39244138c4e1864219842d083e0564818801704550f463da874085c7189c30c81050abd04c63d68770825f142c098870d0e1e) (ReplayFast.packedGroup 6 0x272628a8454938f11b44a249c1839a022a4dfc2ad011126f62a184569363121c322865e935f003c006493d850a0962057c93d087502ae0578003015526b6053832307c20afa4d3c1a7018126962608786934714b421f493d88b624f24d0c0f70149267e33b863c933b070c11c81e90c5d266e4568458932b099c121499385b60a2a4c8c4990c99262e2c3848a93130b4c12a49878306004403049838b0e12224bfc2a9048d25de169828a92e71b84324496788d211224b1c395114d25861a9895f84c6097a4acc21702b9079e03481e701490ece1d683b292a3147408043b3876610d24a7c5e107ca04fa4a5c3950519251e84786e6928b127c21d4941855224ca49fc463089124e628a8938927b22b422a493986661a2249bc49f126b14cc21f493384e6090a496c35304c124a62a184bf08b122e645c8242924b098c12e491986060972489c261121b0b24145490b8dd61b7246dc0e50111232612188bb851622e613182c904b922de0c18136915b12fc243484180de04247fd47b580d2041c0f081c88f57128c24346e58ce6161c372479f804e1ba23cbc4c908951e4e3ca878a8f2308c4836478d8b8621023b0c23120490b8e2b782e2833717140cd473984621ce235cc7070d71077611881dc83b708c40ed41d9846207620efc23103bd1bde38186f68df31c0c37c46f58e061bd235bc7070d6d03ce11a80f281df08d40774181846606020bec23302f905fe119817e8dcf1c14373467b8e1219ea39fc7610e7d1d963c887648ed31e5c3b447798f3e1de23b8c79f0ee11dfe3d5877e8ecf1eac3b347538f561d4a3bec7b50ef918463c986108f171e3430847898f1618423c3c7890c211d763c38610882b1d7420a475b8eb61052107c22f041d08461178210842708bc10940f1846a03c210ac22f0429082e2fc820a81ff08f407f4121846a048233fc7090cfd040e11e8102820308f408041f3847207ca0f8c23903e107be11c81ee83eb08e40fa422b846e08aa113c237044d1a1e38886868d0b1c4434246838e221a0a3d4c7091fc9067611d819c833308ec0cc4225846e0892114c23704511bfe38586fe8de31c34378475980f2125a3a2c0190f5109d613a84150eb21e7c3a248a78dc21b723afc4150c2241443af47558eaa1052451c4150ec21d7a43dc21701b12196278802308b11c4e03380f5015113f60848217210513de0378712861f13f430b84f686130c2420d830e908f01c417a802101c1055603881548e832e14387870b0c4e186435686ab0abe0db43a04845804a05c2421c2f50042098241ac3b50e39204603880e0901b039405f47f98e1a1c2c3fc48059fda403c3a047258e221c9440286370c662722402c7110e1e27d431a89ca8fff09b4129473d8e1e1cf2392c7110e1e1c923fcc5ad0dad1d065ab868f16951cf639e8741123218c4489479d897e112a1bec7110e160df23cdc641012d1dae2cc848a8ec71c4438789d1141218dc49c474f97461a3c5ff473d8e221c3c39e4737803e1cda3a3c54b08951966388870f0e1a19623a0c6330c6a25da39ec983122e18dc4ba47378212085c0b8472788f61c4438589af0caa26c2392c935126e18c44944713803e085c07046e5897e122a35dc68f173519f62a1844a8cb3283c49d863713a517ce36089ba8b9b127c5834507928e194c4a244d5929a21cc03f87ea895b0ab44aa447d88c210ea23dc6590cae00fa228c7f9100a02e43ec4433816a02dc4664413812e1c4438689db0ca6254432189dc86fb25cc4e68655139101960fd80c080c70194000806285c708c4088837f030103fe19680fe844711ec312847c8417144482e42078a32174c31741f78e1219f209fc23903ed04e609f80050271075e2bb85ff0a2618ba0cdc4370a0a12b20aec01f01ad056e30886bb0429055e11a807f0b9a077a0aac2f5053904ce009806b001904be3cc81278f221c9a090c3210a1e03ba048c091023f1c3438786270c4210b421380ed8a821d3a048c70d0e161c3c50a803f0c56189c310812f0122047c09980ed096611dc009806d13b20034318810505c62f245f38ae90a96281a08fc70d0e1610cc3158431023e008c00e810102aa204208fc11f0e1a1c2c3878a15007e18ac313842d083e11dc4ec85070c62006c5748b5b17220dbc1ad89a6823f1c3438584330c5610c400f8019004e04040cd88108123082c097810d0e1a1c2c3878a15007e10cc30c841f00f6004c048809b0146204445d83210a1e055c0ae800d020a089c486812114061a842b6811f108e0e0c3a3802d040d048601f850f06420434386870b0e1e2854380812702422654423837d079a15cc0ad86b682bb04bc111870b0e1a026c40880a31176004c03d810d0012057409b869f02690576241803f0a1e08d4386870b0e1e2854313861911b6104c48681d713f6123450685c30346076439f87610f2641c4503845102ba157a0ebc03f0a1e0c8411a870d0e1610c420f81d7016a17cc0d080ef13821c7c3da876b09aa194432b898905220c1a0abc223007e1c2c386812f013620442878321014622ec048807b021a067c0ab81070dca104c48681c303ae12344fd46e5820e04bc051801320b61a7c09b42238e161c34097809b1022028c45d8091002601ec11186e502ad075e11a80b50be603bc38f87250f6a1e5c3a0873b0426))) (q (q (ReplayFast.packedGroup 6 0x18ac30c8431083e13e4185894886fb1c745eb84a91751025e0078712807f1c7404887110c561884218842d09660a1413e801b025611bc01f8b7b18122edc1be8a5b14f2244c2508fe3012e250c32a895486fb3004604862b0c3210c420f800f0e26129427c830b06f900fe01f8b4308f62ee201fc5070cee00fa283cb3d08f62ed201fc091086210b413e862b0e3a1884259812b08de0a143888619084e107c01f8413093e128c5988b6b14ce0aa4007871309f20c2c4ad85068257024438e862b0c3204ac3a084f912c904ae2138431058e224415f842d04fa0bd4095447b8e1e1c3423d86a106860244131824488f714b47f84413812210c4216827d050a1c74388862b0c32107c237895514b6003c38984f90616104c23d897a894b18ac30c846108da2f2c52789650e2613e2237c0910e3a18ac30c87410363259427c8ad500e20a62048c50b08de024435d8677037e127c5da4091894a06c43a0870f0e1a1c2c0488381130a27721c0c71d0e310246252871d0e1e1c343158621012212cc4f64091894a1c74386862b0c42024425989c481231aec285846f0cee129404886550cf206c43a084410e3a15c431b87650f461c74386862b0c4212cc49883810d7118de386862b0c42186423884b313ba25f449884f9019600cc403446f894a06c43a084410a161c74388870f0e1a1c2c3158621141e27dc49d83810d5611344e986590ae22f4c35c87a1099611bc25989e888df141424f846e894b142c25281b1153206fa252c1bf0c561c7431084b303621d0428587110e1e1c343858431084e129436b86ab130220d424f82bf0e2e279c49789db12aa18dc22689c2894b06fc0d887410a1600fc315871d0c4212cc38886190b5e12945da8c07093e1b0c4f044a58c421c7430c85af0e161c3c355803f0c5612cc38884a50d862ef456689e7125e18dc21d44a58e2227cc2268762837f1c7456841b18d761c74388870d0c56188425981b1012e129432989e8836318ac38e862109661aec0df84cf097e1d0428586270c3210c42168427083e127c2518a01176a299c01186c100ce41fc22c8481001a03d405480d9101205840d844a58d76142c315871d0c4212cc32381bf099e11ec25f87410e2210c42168427083e24bc4bd8a8d08aa116c252870108762cc2380c62b0e3a188425987110c4e1864218842704d210ec5008b4f05ea0afc5b582a912a9129621d8bb4837f1aec23d84bf0e82142c38e87110e1a287c0df80910e86194c2f88a8d1276115422d8ba90e221c34315871d0c4212cc4f484a5094e1c3c50783810e021e6e296843c8e031c343878711141e1c044fe856d0e4b1e3c3d186b68d8311545468724837f142c35d871d0c56188425981bf0c8f194c3cd41bf8d7600fc38e8b350c561884259847b097e1d04285871117a61b0432382b3125e25ec5368273151a290400781be8d8300fc38e870d0e1610c42138b03057e1b045ef88350dad2c0e38e803f175218ac31084b30e82142c35d871112aa25242548a8d14da115483f81bf8e3a1c3438586210c321b045ef86d70db206fc2d84a998c82121a544c45b087929d6014825e930329d45d8497980d2078405646bb8d762fda407c02720151d0e04887110e1a25e44c0471d8e861c723fcc3430e9f004c0f0810702791c7638e868d17191d0e345871d8e161c3438e86d70e9d1c763a7870f0e161ab435585870e1a189c30c86d90ff20e54407855f0c32107c1138431085a109c38e836f0e862c7c544868f15322f144f24a8996062f145444b1f89ca211a407c80f0e812c5613382529623006c0064b0d857e02aa583c8e311ae051c40e4afb8d8623b2578c07905352bb603c829c92d70aa414647278e4e25aa574c2bf0149270e388870d1386190c4e2495b8862109c15f895a95cb150c2244adf8052115a56dc0270aba115a530c9470f0d296e5a08a61164a0ab452d4a6185520acc5304ad58c5618647f682f509f10fde3c783f70f721bda568cbd10d1e2e224b2c431085a2592566cbdf093e2ef24b2c455003a25922e6c5cd1619262e386870b13152b0613482509317262c36b48358c4218642d788350b612af612b86ac953b00744d7471d884e107c38e87f9076d2a461318242951b10c420f802300520c32545c26904a529d63478b8094970b7c1284a3d803a28e6008800c945316c436b41bf837e113a4c2c44d0d5525e6329898492eb098c31e497180ea0ed414e496f891a16ba4b5c96b0e221c2c4b8865312dd2526388870b129125761b682609293256c283894892b711ec388870b12b619544ae473d80360972392c73d08f61c921bec7110e160df423d89750ca625e2095c431085a0a1413e801b001e03d402e80a7001a035c08e812a836306c41134a2383e207d41ef813a9443176c1ec81f4942b03545034a13844e08a400f8105142301cc0064a0d86521a1a505c02904c12826184830b00520c9412f4a07880e08a2502c05907220672501c57b0aea114a500ca8b151a18ba4ffc327020524b6164892c93f7131c24349f995d22b9c21a49f5879227c6373908f20b127be1ee8323086927ae53a8a71086927965888b0f0869277e34e86dc93b3146c34449d78c4618b411c823d0966029a4eac4a3093e33ca4e8c4a3093e33824e7cd6108c6306a4e6d01f0b39272e70f84611c2d) (ReplayFast.packedGroup 6 0x18c5928b0304ae223258cc8bf029e2c6448fc91f167922fe5298011144a2c6459a88be96870db40b34b1f963e296245fca530022289458c891f117e0d0453148bf917e299259ecb3d14c52d0621e811304892cf60878340906708f411d8263005e018c512414f800208f411b823904761f0440b881f0fc6247c419836d14aa053c2a1845714d2111c0008003047a08dc25f80b501b2294259cc4bf01b12cd60028003046e08e41ca81a10382295a48fc7e300020d4c4af823b14ca10ac212842f083a296459a8a250022294c592891f107604541224b3594ca1074217842b084a29640168015163f091445fc23b04720d0c3cd8138905308dc11d88bf028620a23f1c005000210ac11e8237084a10bc20e823b14ba2c7c0318a2514b2099c3f188bf10522cb412683530286059c52a4b318a5a0d0c09c4b2d8002000c11e82371661247e31486230a811ff611e823b123e20cc01787fc963f29740028001046e08ec58f8a53165a0d4c0b38a5506b6298a596c2630002000c11e823704762cb43e0881f049e2cc616480b301ae2942596ca65164b044421e4b1f885610bc008827a963300b4215823d047210bc11d87cd102e00bc4368b0320ca223611d8239102e08dc42980050002059c446814314a92c0e11c823710a608f43e680010006035c43f80b314a128ee236846114752b561c4825e858b31dc646846118f9037e1c6838504bd037606e800701bd03fe02d80610a4203fa160c2c108460b12568c4d3200d057e1c1857302fe057c078421581660fd410a4acd893612743c44abd870e419a54cc3830d6d2a36303822a94f300640b84a6d8af615d422b4a678052019c17f80d7080a282a4e4c07309ca124a4a4c94913921a1a52dd04b13921a22527c02912ca11642bb848094830ca4333894912c924660108918945313ac2494a1f804a0d9c1304a0f8a5a04da506c263007127f628a868293ef120422b49ef93de27ce4f984cf09a63d924f9cf7709923db24f8c40b0c0e08a24f7cd6d1ac6131c6b249ed87160f024f4c6890cd91026204840115d9279e33589e18ce62776194868893b712ec3ac89d388aa1164103c5f7040d271633b864c9387128421d499d8c02281a4c5c2c905312616250843e93030ed40e4497d8bbe04fa4bdc46d08752596014845492b7039401c49498a3e1a1a49dc0210606098249ccf891ad6133c7ba49319ed2118c7ae492f8aba05b2494c02908b112ee03c8492896f12ec30f84b69153180c37f489188c610ea43dc39102cd1e8603882f502ab00843d08154906b0a741eb829890130b9c199832f04ba001c14c42078aee081a403c2f712e11d960148764900b0eac14d476584ba1d9414e47b380f200a457687a184ba1d9614c83fb070e1cea3b1c29d0e760a623a1c60104551d06267848a8e770cac1eb83c08e4f00843934729847a08dc393c2f501ad1c763458b9e8e33099c1284717846e08e4347868b15fe2d9c5cf83b50381199e28a866714191c56230863c8e27147c34147118c020892374c0190dd11c3e37d86aa8e1b19b4339893904b91c2e24f84868e030ffc2fe81bd044d1b061ad82528d77019c07a800f012e029c33cc3e103e5196603984948c1f182c306860f0d8a0fb44f8465587ce0dc482c465381be036c3008165080a01bc11346478b0615e435746378aee16040b6462f802604d2213c027084d05be115836d061905ae0b5800902dd18ae035829907fa0a6a313c0ad014e0cb40804621827a04dc1c790308c3301b425884928b9b03044948150807f00fc4f7450b807e26721d9c03f0765081e01f820683af00fc0eb41c7807e071a283c03f20c510d601f862e878300fc21a43bf877e105c1e044a5801e007c0c581be88f7126425f849288df011c482443183462282216c36d04bd109e2ae8458883f17d41fc87b28827253443a81a11189024604888748703212446381a511850df646287ed048302d424341bf81ea01720d8c3b5053504ae09581de82ef077409085670e7504ae39787af0dcd047e0bb875e81db05d441c40d380de21ea023c9bb034222d201fc1bf007e20143858711007e19ac25f84870e161c4401f866b097e262c38e80ed01a6011c388870b007e19ac25f871d0ed604ac08f85cc82571c2c388803f0cd612fc3b580d3008e2c6408fc757023d03b65668c0c81a71c44385803f0cda19ac38e862b0c3241e406984f48123068c4624047808e1c44385803f115a19aa023c431085a109c20f80470946299c24f8047976e128453c403f807e18ac3138477084e10c409582bf007e0244216828500ae0144023838108b61c74387870d0c4e188412081b120d2296c237806f001a041c07641b18c421c7430c870b0e1a28a40d8424197b630244a28bb88363109c095803f01221c3c385841f077a1aac356844d1fc61c5439386ba825710b40488431025609f438e870f0e1a1c2c3108619084e107c0d880750b621b5c1dd8abd052d06c62168091086204ac13e870f0e162af414c412b812200fc2168431050a015c028804707021c3c38686270c42109c45488090e5203b201fc71d0c56188401f84b3025500fe01f87410e3a024431586190362090201fc71d007e2dbc5eb8bdb0c56188459a82a908de12cc38e803f17ae2f6c0488431085a2f4c1428677012e104c1be8a6c88df)) (q (ReplayFast.packedGroup 6 0xc4477802d0c5218b42404149904610ac11e8237045a08e4217823b10ba1f441f58149116a0e8434a8693111204e445583c506f6044c2b78a19049a21bc36688b1064204b418b904703010936017831d049a06021d0c239029222d411b885d07d6208c316842f11661a2445883a1078a1a6c44443a1847208f43e883210ae60e0c383822d11461e9454c43978dbe1bc20a4c237047221741f588230792052445983830ae61c1411c823d0fa208b4316842f0d122da4458414987921c143708237047221741f5823d0fa2208c075822d0c5a10bc0a486db0b96302c3448c05116219dc19086f50f6e1eec84788a30dce0dec2e388890d2e22aa0a4c6e1046e08e442e882301d608ec35286a3111e05ac0a186dd15e503ae11b8239047611bc1cb86a50d4605ac075858b0742208c2c881a1115e223c0a48ad28b2308dc11d816b11b223fc0a38ad28b1708dc11d8623084a1afc378823d045a08e4316842f11ca20044dd889b107226d44cb87050b9e0f4c2b485ef06ea0fc434489b70642143c3af40eb8d7e186c20e86ff0c4610943788237045a08ec2c585970b222dbc40d84310e0a03ac0d1881d160e238c2b4854f8f121de42a740eb8e0a08dc11d816b047a08b411c88510f96222c44c814306ea0fc42b4854f15d61dec3bb86e30e661d543ae80eb02fd2dbe11b823916ed0e5e2378623084a1afc378823704720e5c5b78b77834e0694365886296df1afc30d841d0dfe08f411c889f16de20740d187cb0a1e140c44e866311292dbe40d85730706188c21286bf0de210c438285910b162dae116872491d308f411b87d50642239a44fc237047223a40d1889e886308dc11c8430903b08f411b87d50a1e140c473866311bd206e11b8239047620540d1881c872f1afc31184250de208f411b822d0c5a10bc11d868910360e5c4728801137620e44dc89b70e0a2d7e1e983830ae60c845af831b0e66228c10081fd073704840e7817c872f08f411b822d072e0e6c41181a1120624143ee8b6b1201206e11e822d047208ec44d88b511661f4440d88b1072e0e6c5b5c705070615cc5b4c32113312d7e3d286b691eb06842e78904904708dc11c823b1046068440d475b8e0e0e0c2b988f48d9b18b4217868888df08dc11c846f0b9517ce07885670eb511be31184250d7e1bc42378b5f0be511be11b82390d9a1b142374b5f846e08e43618431886223aa5adcb0b14ae128c58b4a6d94da10d2574c42f084a08e411e8ae896af0c8c1634b4f8bae19e25a5c2a7048527de58189f6968717dc2af4b3d85ea097259ac2db0cbd05960b28b2f8c02089a596c0a312f92c961968102963f0bf414e4b1986da24ea581c4570a261162562c4950a22125a559c52d0279299600280032101297617c82e9078106d600281b50159289614f839505352806008901292d3003c7fa491f8762102436f491b80460362468c005014d22fe18380d6911b0acc121487f8d1e2e0a436c2370476009c41fc55d02d120f637d866a906f188c316861b0c52280403d800f0902289c236814e90670bdc337482f847a08ec00781d900b9207e11e8237085e107406e80d900420c1a40bc01f01b1200e11e8237202d1fee314823d0c5a08ec23b80628faf08f411b82fd09d603723e6c23d046e1f0601184e501b1076600e8629047a18b411d847703b2018a391c23d046e08e400280090e46029a39ccb0908c628ba391c48d01b11b4e231814e8d3f28b41dec26715910766215842f050a006c13e414f847a08e411d81d90f9a1f040a78111021e200c34f87fa849b0c5c096414f8856053c0098425083a10bc554800f14562acc3698273157507660a78013001e093451581d9005e1094215842f083a2aa41de8ab28da71094215842f083a2aa41dec23d047210ec24c87d7048507660a78013049a08e411d88170e46172412681d9047608dc40f8239102e068c0d08837107a1b4c0a78013049a2acc11d8239102e08dc40f81d9033e068441b800300021ce4212841d047a0ef414880ab105b126421d4739847608dc40f823d01ae20b40598a7a8da71b4c41f87390e5e1ebc4174723887a2aca0ecc003000a08e411b814f0026093455281c1038608ec40b86290c36188c2a0883b0b92076439787af105e1c8c2d7482f8d7e1b4c41f87e387a61b9a391c24d0472053c0098ab90006001411b8aa5038616b43458ac4849b053c1268013001e1c8c11d8239102e1f8c08a843c8fc710ac212823b06a220ba3ebc29f01551c8e51b8b2f007609cc5d9424d829e003c0028001046e08ec1268a3702ea00bc56b816706a61f8c1298b4c849b000c0008005029e004c00787d704991ae635c904f0e451f5e11e82390876126421e80ab02264052126c42b047a08dc11c842f047628c40ba802f1592059c126885310da09ec12b80d70fae21fa126c23b046e28c40ba8ac902ce00bc215823d085e043c126891b11a209ec12b80d712d21f5e0598a80849b10ac2128350829f08dc11c8a65029e09344298b25047a08dc12687d7029e20cc532842b084a10bc20e8b1f14a51f8e11d8237168509360a78a65085608f411c8425085e107445f824d166a1f344198b02849b22fc0a7823d0472093448f87cc849b053c5968833144a29743f1888d06a60932581cb4114b128960a788bf14ca08f411d8b19144a) (q (ReplayFast.packedGroup 6 0x1ebc3c7856f0ad215cc42c885b10c21a5c351884d0b960dec30741278d3603cc11c8047005e069c11b81a50d9a217c11c8237109a08f43e2850f0476204c11686990d22216409c88610b7a044c55f875b0cee2b0a079c047005e069c11c8237034a08ec409861b083a178c2f3885b0b9603cc37f86a9109e1b7434c869b10b2213409c811306722aba079c239008e00bc0d281a7046e03cc1e483c510c61a6c42640f3805e011c0d381a5046e08e42f385cb0bca215c334884b07d2194411d88130bc6216c3518861070608f43e286cd10be143c19080eb045a40843188853089a1bec2228bcc805f08f411b862d085e00bc3ea812d046e00bc023881b04722144079889f0ae6049c2e1822d0292172c2f3878f0f462a620a4c047103603cc44f85730706049c11b8239005e21442e1822d0e4a011c079889f046e08e401788510b86206c07584250c4610bc2c7858d0bca237c0a488e702ae19a437d86f118162f74218864315da0afc1c041578ae608dc11c88510c36107437f86dd0d361a644678a9911c2043c84641498c5a10bc331868681e7049c11b802f008e08e40a4815701e6178c2f388e30d46172a093c237005e18b42178709024d055e11b802f04722144023881b0ade15a447088e30d46172c36688e902ae1a5c3538693119e235c21883cf021e0dec1f9876082af08dc11e87d504722144316862300f601fc25e88dc829308dc11e87d50c5a10bc096c50f024d03ce0238237047200bc42885c3045a18b4217878f0f0e18443d790230ede0c6c39980f3024f1a2447340f3808e08dc11c802f10a2170c11e87d5103603ac1908237047a1f5411c88510fc623ac349869511c2233c1bd83cd0a1a055a017c4250c4603cc1cb802f0472011c0d186cd113a03cc07586db1816303c33b8c04805f08f411c804703461f2c366889d0a1e08dc07985cb0e0600bc2f4881b01d608b421286230ca21be43dc86df0de210c42e0878f0ae6227c3db908f0f7208b411c85c10dce1e3c1e7856f110a1a5c44b40f38472011c0d1862d085e03cc344889c81e700bc11c80470346206c0758237047603cc0968127113e1a94351888b02d6050c37d8af2824f194411e823903461f2c43e80b30a1e0c8438485e9103608b42b981270f1e1d743a5879907a20b940fb82150c66050c129412d808e068c09640f3805e011c0d180f3025b04b444f8127008e206c2b98383047a08e40d187cb0a1e1c242f48b6a825b107411c81a3103610ac11b8425085e08ec35286a3111605ac0a18aeb15de19dc4fc40f3847a08e40d187cb0a1e1c242f4881b045a19443348895016a049c079889f0d4a1a8c4458899028615a40ad40f38ae603ca093c2390b8216f44508699112d03ce11e82390f96143c19087090c5208b4316878f0eba18443cc901d063607dc26b80f10c621104016847f112500be11e8239008e068c3e5881b046e10441fc820103fa0fd41f885cb10fa222c18b86a5113a227c287815f005e095c435404781e618b42178149047603cc41c812d137215cc1c181a10472226c11e8801046e239411683210a1e2d7c0238181024e0f3434d898c830308ec41c823d100208dc472820103fa0fd41f8815f12da265c016802f157a249a093c1810a1e0c843af841503a2075409387ad024207ec0be41818642081410181ff082a049c3d6839a825b0684079823b107208e411e8801046e23940758181025a0dd41bd8997131a1b3435289b70b96143c2fa823b107208e444d823711ca08b434b86951366011c2e4856f14c10686079862d085e1c240a4c689136d04b607981a1030204b411e880101d61b340a4850f136d068611b88e504720fe41f885cb0d4a265a0c0c23901e6226c11b88e5079a0f4c4c68695008d052611d88390472226c11b88e5045a105482c87ad211e05244d985c90ade04443af81ff02f9052634980470b9e1b9a096c23d10020c8436689b681e703ac11e8237045a208c0a481a1078e1f74079860d0c1615bc2b988fb120604b4126831d0302228a18ec23706f61a5c469424d846e1ec434985ee825b08dc11c83e707da236435285ca81e708dc0a481a1047a1f741e3882301d608b411c812d118200bc18e837f081e172c21989010e12143c12683e711b21a94481863308de1ae4079446f846e08e4212842f00f601f41638380849b0dfc18e802f082a09340938590886708f411b87dd045a18b421786870cc60c5c47b80dd119a140c21983e9142e17ca207c82306fe08f411b81a10fba0c7401783c7045a18b4217870307da09344518415039e1eec09380f30c12143c37c89010ca21a1a096c2370292068411e87dd104603ac11682390b1604b4207837507060dec46c890311a61b34480850f0d4a172c35388ff0bda1bdc3dc878f0d2a23d2096c149034208dc09683e907ce233446c825784ae0e86215842f04f90c5e316842f0cca1a1a096c149034208f411b87dd025a0606190846e825b05240d082370302234c411823d0fba08b42c583c7025a0c5c20a81270a1a1cbc45187750f621b8c34e88fb0b92055a0c0c22d029206842c583c7025a0c5c411810f074206020abc11102ae10ec29d46e382920f1c0d080eb046e23d42f7c6e712091436018850d030216460e780f28b1708dc384846f8d9a24021d0c149046e0684411823d0fba) (ReplayFast.packedGroup 6 0x2400585ef05ee0e6c130829d07f60f02207c4af081d198e03684af0926145c0538679015119661ec81f28cab00941b0887b04bd190e1e083630c65190637d86d68c6709e412f46318bfa0892308c0a707c202a2307c4070455183619381008c170e74147460984c60d4c12d45f380d610522f7c2f7106917b62ff84fa8bd31bec35645e792be09122e5c4e3092e274c24945c385aa2b022e0c3a31fd516e616a8d5a8b6f0c8c186459f8ba2176424a459182e6162a2c6c4610891162e009813a89b701b426d84af0925159e0b9803a8a77003c809450d853e262a285c06b205210544f6870e8a13165424444d7804e115a237c49f1ad510ce230843c87eb0fd46ad4431872a0b2414e441f88c610f220ac2bb100910461648672881f12c421a440d8b6600ba1fcc32701490fd61548d8487e7081c24b43f18af2114a1e8c135206604f21e4c499078f116c21d439b85720bac14c415f846a057a0bbc70902ed05be201816e872f08bc20f438380d2142a1c0c3c50ca90c863b28a0a808f0c8402340e787e2039a1bfc00b0e450d7e0828a00836b002c0da431d801e1ba218dc7b3141506fe00781be862f173c3f1428180422cf213fc281085209fa172c0730f810b0e009897884af1e8449d424d80e21ca2120c2ad05150856038872684270bdc339420f804a25720bdc40102f505962028164840b0f84596420380e22c7a100c0730f9907de2058a8c836301d40d841dd8b0228120e8c49909250666236843c825f0e440cc40ef80f21252023c50f01de04bc02341a58b72184c2db41a186460c120c0c20d0e5505ee36a85fb0dfd05e63b7872c82ef143c3c9867e82bf142403f87870ece12aa0a4c237047600040028168824301b424a411188ee0172074c4eb092d039e0a1837506bd011e190867a805f08dc11c81c5005e2c5c0a48af901d20524212842f057e044403d80e7005e08dc11c81c5008e08f405587eb0fe61f1c24c83eb0bd204842e183c703ba1afc39a83d10efa084c2cf80eb1636049e37d86de8223039c0178237047207140a48af9162e08f4212862d0c4610bc52b82c3055a044425c8b5b0fd9044611b8239038a00bc0738149085e10941618b1715f2295c156823d0fd61fcc09086bf0f8e0f1c2e180470bd208ec3df84830b3e1e1439f81db021e04443f389df0fe1048611e84250c461bc458e86cb0fed039e01782370472071458b80e7024e2c2c090806d14ae12a4582412189321252073c237047207140178b1702922be407380e985522bd2073c02f046e08e40e28047162e18b431180e701d22c2c25c824100f629fc0338121145e22b440141218912090450d85e90c9e19342e0822d047208ec28781210e3e159c1e8878b041e084c0bc840d07d605dc40a414f960a18a4316873901e711e40a740e9846e08e40e2802f02922be40748a7f051601cc11e82370592037406b84eb00422c6c16a8af681d300bc11b8239038a052457c804701660a2a073c02f046e08e40e2814915f2011c50d822d084a10bc11d815f14ae0b0c43a882b12a625342e185e907d60f1c0798b0b03021afc32c859f14fe1e143bf80e701d21cfc451878702f6076a0c0c4250c461bc458e86cb12ad03ce24380f30515057e11e823902b710942178b0c8293052411b8239038a00bc58b815b047a0a7c0558a5705662bd20a4c237047207140178149025a057c36e8b1d02b6060436486c7135106060af86dd005e08dc11c81c5163a056c0a4812d13561b3c4f1415f846e08e40e2802f162e052409686e10c9d056e0a481578c5a188c2594149846e08e40e2802f0eb2052458b8b1b15da0b2425f90551625052603c849509321d6411b8239038a00bc2718b09160a11f4589412d9616049e58b849f160903ae2678486808f049c09686fb046e011c11c81c5005e03ac58b412d8dbe049e01782370472071430d841d163a049c09686ff02921b2c362890682932bec472412d846e08e40e2802f163a2c5c09380470c861904212862d0c4610bc096815711ca237446188cb0d8605244764157846e10943168623085e1b2c36288f3118e233448381498cd212cc3ac82be825b08dc11c81c5005e2c7458b8127008e190c32084250c5a188c21782c902921b2c479812d118d05261648237047207140178b17024e011c3218641084a18b4311842f11ba230c096c4b315da0afa093c237047207140178b1d0c46109437889050d9e23aa079c2c9047a08dc25f80f2808f10bc31682370c46109402386f1005e08e40e28b1d0d12239c48086cb1211011e023802f046e08e40e288a70c5a10bc344812681e703740794127846e242411d882504721a6c34c88d50272043c55240eb963619dc5894047847208dc01781c5008e03ac43140f3816e29fa075c239046e08ec409869b0d32213442c813902262a92023c2370472217442881c5005e1b8436586dd163900be11b8239084a188c0758047005e069c0d280f3024e194409685cb0dbe0fb437886f910c61edc2e083c9128d04b6023802f034e0694096812701e608e411e82370f8a1b3442f850f0e1203ac11684250c461bec37888630b820f24530412d847208dc11d88130ad215cc42d86a310c1049e0798239008e00bc0d3823d046e06943e286cd10be143c19087090476204c075822d024e218c2e083c90dce))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec3468860912f002c42e411180160e6c00480050cca0bdc11d823d0c520444368486180160e6c5d68fa50cca2184784489584c6224e071805e8a17002c1cd84db03761a245f188890df61d8433684bf05f6112c2a1850a911f3d6c445c68d1f4922267bd868d1fb1221615488c890fb1184437c00b03a1206e24c847c8f3b16b424b85ad10351b1e154897683771b1c34781bb08823acc7ae8f5f1e4a0aa43ce8f610cee21bc2698b3490df264408e479d8d1e06ec7af8eb30d8e3c94154868b1ec6110426d8761097e13ac0b1844b0a86152c4bb90291c2e0db477c46c78d1e06ec7af879d021a21bc345868f037611040058f631d663d747b086770d8e042c43e87dd0fe2217477c487d8016134c42e865f1df20b2410746c7801604242d68e170d8e125a3cec86f0d1e06ec22080091b823acc7ae8f610eae041433b8e170a9621ec3ee811d0fe212bc77c868304d21e743d98c63044609fc234892a8f3b002c3ce849690f7134c225486f8d161a3c0dd84db00160e6c5bf8f631d663d7433288611df121ae002800b096204842eb80ac8fe3002400587f08dab13ac10182fd092e1b5433948638762142a430c6890df619b442fc2c91581217613482430a1a2b0242dc34912fd21661ad8a8a90a70cc4368485183f62072409c4bf103911ee21f847b08951fce6d281051bf91b1e25f87468377002c40984930fe604343638517088206ec058869301f61a2409085f909f6038c25f844708c202fc34582c90d1e3e1c427c6fb0cd920be3478e728fe720bc0058813092612fc22384610d1e1fcc4e5484d9b2604246cd484b855220e61ce828c905f152c00588130f3a124a412c10b0b5a373a332c0090cca0bdc411c36304c12076004881c902720b4409849910461a3c23089cb020a24d46e44823895e1a3c2a58461089612fc34589e70df63e1a358c6b11c912076060892d02a1206e4b883b50cd21b7a409c441102606ea40acad11d75204e24c843b08c21a3c7c284d30f6f112c292843e837704743ee87b70d1e06ea0a9c0090016054a0ddc00b092e12640dd843a900b09a44cf48019c3e1fce0828dc88fd7382c0828dae83770024005845b08c61184635815381ea40140df80d90376101c2fe8153044d1ede25f87eb0f6e111a3f5c4bf0fd6111a3f8c24d02a91fae27484bf08b620bc20784a50d1e1d1c4e5415585ea055442147e79b96041471047b788c611843c3c68f18d51c5623e8eba8d6304246fe457f8afe1ac2091c2f5041d04763ee800b092612fc09181d7023a1b2e63b87a51f3d04760058493097e002400280f5014e1b1c08e81bf03db116c22341d783ae07b436546d184ba09841c382848d97002c24984bf0f0d07b60058009000a03d404b80a70d8e0a7c08e8a9100b5075e0058493097e075c0f6437f9d7609b474b41ed8efe312a0ebc00b092613ac004800501ea029c363811d00b63b8c76f8ee104c6049633b871482471f740058493097e0494091868f1eba1e9463141258fba048c347800b092612fc3bf8124838f09cc37a41258d9631aa091c00b0926137409085f906fe002400280f50f6e029c3638123023a07b409281c7037e16cc0eb857f0d421b4435547e3800a002c13389950e5f1cbc01c47dd82c635f40b187d58d1e358a371c3c700b91b2e230800b0dc51a4e002800b0242124c36385170202189c21181b70d95058e0b186931ae612643e8c47d1b051f3614d825f072a0d4c1a0469389321a3c6b4847d1ac1058e0058493097e058c3498d7282c7002c2498163020a12fc34787471a691efe2d084348bd3001400580fd0f7e047405341638bd2002c24981210bf21b1c28b84fb047a1f3421a8d670d1a058c6c447cd8b421f2e6b3868d1b1117a60058493024217e4363851709f61f2c3e381638b5a1af42f4810b02c61c3a3e5c1210016124c3638517047a17e43e546c7800a002c3db80a9014e0f8436347cb886a16843e3c68b0d1e35ba3e0c68f1a8d1efe004800501fa144c02e47b98d1e3ad20ddc009001612340dd80d88f6f00140058121036e029a3d9c48d0ef11ec623186da8f5f118c3d6c533087904be07a8009000a04ba3d2c469088d1e8e2ca848a825f06fc097805e8f4303d4002800b135a025a3ccc6130c3e13ca3c9c29f12651e3e004800b0bfa17ec07089dd0cd51de6004800b0ef11e1e8038785991a1dfe23184468ef709a41398c548ef303d439285fd01b11dde29981988ecf143432647258012002c39247658c9a18d412147618df6278441e475b8cee196c37987328e9711a439cc27320f91cce24a86d7093225ca397c29f01c602a216cc2d90ebd1cb614f809683a31b840e84729892a1c9e24c843e8e4b03d480280d90e47101c113471f8b2a14aa37cc5330a5507460e8843a8deb1184121847d0c8a18f2374c46108fa1264371c4930dc312fc22346db8a961122367c54b0b191b3617b82608d8f07cc05186c68d9707cc04c86c78bae0482362c2b905351b0e0f081368d7301b4207843509b2124a356c49f015d1a9e30f85d90c4d1a9624b84930bee174c2d9469d89c2103a34dc0a512a202b234cc239047a029233cc2a912250f7e1ef83dd0cf2108c1ef83dd0202029234ac1ed01591a4e8038d828cff12cc313467b853619ec32c84b3015919ee14d86590cf302b428e80a48ccb) (ReplayFast.packedGroup 6 0x230476b44118df61042483c34900121e9c4b085e89183039c00588c11207217478c48c181ce2f3c3f88665112b36045688fc890c71a3c0738fc48f2b080c1cd88628ecf1d9c0738783093e1a3c23e8ede8f071a3c76b47678f2a1d9c44a849f08fa1e0a44ac0e71992233474347678ece039c3d4868f119a346a3d4c68f1f891d9e24f847d0ecd1e5607387950f52393c24f847d1ca51ea63ca80e70f52118444a88c111f7127c23e48c18f5a3b5a44ac1070d1e369a3d4c7950d1e3b7a3d3c00b048e28941a04795912a1e0c07387810dea2c2c73082691cb21fc43328d3d15a23a223c1c0e71d0e1e0624f848713f612247f8843b0d1e1a3426285bd0b3a117c3c087830efa1dc43ca87a70a720d242f482470f520ac43738648912b1d9c08380e708c21a3c346843b093e3d0c6ef8fcb06921e3a3b3c76710fb1a3c7a44767820e1a3c6f48349048e0a7c0d888888bdb07ec00581a9072a06ac14e8587118110b67558e9f0fe23532073c42d01ce17b2395ce3f02123a32073c0e7112a23ea08ec2a7048d039e073842d023a22546838727854e0b16123820d867a0a320bfce1d021239c2073c42d01ce1c9c7ad40e7858a21f421680e71e6e23347a540e7858a21f43b38903120e073c1a4800b048e217414f85e90236045c14d827304e215bc1ca817f068206a4395820d01cd241e162842d0016241c08486e91cf9241e3b3842d023a37ec47089058d1a390a481c87d0ece10b40058903020a1ba47144903885a37444668dea9203240408381051bf524066ca81091b390b1643e842d058a3e7a43ec11d085a347c43e8d0691ff3c7c3f88d848ecf22543b388fb885a3d6a47bc605044d19f625f867c91eb0acc1234767823a10b444a8d070d1a3e7c42c8f371e123e947d087f1118623841598d731f4639f4123867709a607ec19e8767017a01fc0d4472790fa1c9a44ac8f500161ba4162c42d088200240028fd509520acc21d88910112090c22d8895058923d6216811d10fa347a479cdc7020e39c2477c4a90566022a393cf7b085b10b439388eb8d1e3aca216c42d11d61c9c347811d19e6385c7ae82a705162d2c1648269041e3be2216c7270d1e3acc47587270d1e0474679800900163c9470b8f5d1ebe0acc42e8243085a3be2189cd610fe23be213ac31304e923b61348b4a8ecb0acc3b248eb8a961c9c347811d00163acc6798f5d1ebe0acc22584bf0db6090c2498635132123860d883b512e216b45ab83e30db91c9e3478727020a238443e8e1e91d30b2412048e18d1e2382216c2630859238e1b6891291c323843678009000a3aec7c182b3095210ec22d84630112090c44a8c6a91c3047443e8cfa8e4f1a3c47088e30a66239c230800b088e12fc393849291cf3e0c472c4a9087d238e43e8dc891c31a3c08e88df995a33ec46ec4610f5923661f0829a9187002400588c291af12a421d48d5865e1a22469c6fb0e1922ee45d8b4a919f1bec17b870c919b12a423e48cb9dee0acc66e48c785ee083a461c2f70bde0a6412e832b058d1de60058779092d029605280ba9183125c45ac2c9097e0192456c00b02a607ec25f8247092e0a7c2c3829b072a06ba450c4d305be0192052c0e3039a0a7c052489d82e6052a437c4970eb712fc3ad45ed8bda3b1a3d9c2db051d06ee2d68496823b04740dd889c8bdb21f476f450b85b601920c5c2690bd1054e005818a823b054c0dd8009023a21f47ad8f371f420aa442d8dd10eae20e473e41639fb637b442d8f4c823b054c0dd81630fe204747ad8f0904d217a46e881050a1517a61a482448a172164714411d8882058c058811d093211f40a9416382a6142c0dd84410012002c0b1887d1eb63e847d184d30d961ecc3ab81051cfa38a40fd85ed0242124c2fc85e909f517b67d08fa30cee110425786830d1a3e942f68631091a23e22f6c4970bda22b23b3c00b0ece01923d9c1bb1f46134c0058dd10692091c14f898b20a91af63468fde8cc7224463544a58d7a1aaa0ebc2670489062e123850d00c9054e45081bb1d163dec7ea815310963d220a9c44103763e7c450818b03ae1264331886f091a12bc24c87b302a6041425284768cc706ec0eb84990cc621be4488c8c8cc706ec0eb8be30016125c274840f0fe23c7424c8f7b0012001407a8889123e12940828a131c7a035c1ad82c904a91296085820b878e12920c5c1bb0a163f5c5f18f9f0882002c0b184d310de116c231844b058a22242a188ad0b42169c10584930932103c21f86bd0a5a16140c8818b0215082e002820b09f617a433148ad892e2b1427d86030dae1a4435548a18376041c6f48f7b0fbb0d2444488a10f1f40540d8450b915a110428587dd09b6002c27584970f1e047425887610b6522b6456800b0882142c3ee84eb092e06ec2d688b38dd2223a456c4410a161f7427584db0376229e3b088888a1706ec44e81bb0a16229c4568009116621f47928e6b1ebe0aa4121828b051a25dc13182c904ba40da459c1bb10fa3cdc458cfa1115f212c73e48ad9e923a2c7bd884b1fa922ae4258fa6914f002c08388a1114e1ba47ad48a7820e21f479b8dd11147216c7d048a19e9237a47bd885b1fa9227e1a482468a1706ec285889d9dbe06ec43e8ec691373ae4430c68d1dc9142e22084db0222142c43e88611133225c77c486189b6)) (q (ReplayFast.packedGroup 6 0x276c1d2c8b50641077e0fd800b093212a425384950926077c2c384bf0e6a06bc032875107d20e92409c1fb001210ec21f845b0a4a204c22a42058282042c55e868f02820024005819f1366286c3458dcf104a0ed40d884950dbe08140fb81c4957b1a3c0738dc2951b1a3c546849f1532041c2848e7295331a3c6e44a8d8d1e2a64546868f1e5a3dcc75d82a914023e1480888c91e012a663478a990012002c6e481071ce63dcc5c7876113b613947c284bf1ad2019416482df06423c0254cc68f151b039c7b44853820e370a329c86509e20c0c49d891900ae214c329405790ca13c4181893b1232194c02b84548f231e440d541b98012080c17e84f103722042536c009015d296e1ce8fea8d3b125c34e849488eb154423a8456944b100c18249e39392139410089e2936f08044db4a1b89ca08044ed48a985e608ac27184e109b222a24ebc00900162194181893b09e2059407048c3800a002c33289d7118528661ce87b2942f0d6c806448d892e12342494a1380121994271842f14b620ca502c009001613c4101886505fa03841ff8b2e94030024002800b09c6172c24986230c5a2ba425e48c985521aaa35ac7011021044633288c30c5a0442355c009119118e631c865b0d6a1bcc355459f8012002c2cf47618012002c27185cb08b218b43b086a4891b12344b28207125127be15988da8b3f167c53649ed939213944f1c9d3092d26de4e484e512ca0fcc49448a9915216b42d186ff086a154425248a989c212542078551094a22a40d883b5040a07120b1c26d04a1039e07389ef13c6039c4f689b70a66058c2198f82936f058c3f3484d936e21324f1c9e301ce27be0b18f7c93c7278c07389ed82c63d7a4f1c6cf01ce058c7c1431389461422073c0e70626058c75b8ebb11f63aca4f0ce1b020a37124efce1b021239ba4dbc107020a37e246ec4c90f450c4e0738163062623747ac89ab0012385c7ad8f5d0b2a26dc79282a911c63be44ddc269048526de0b18b7f01ce110444b8ef90fe219944f7848a9357385c0848e6a91bb237424f89aa935b127c28449ab82c626ac28489b89357058c23e8e1f021239ca46ec16301ce386c0828f711b8a23747b94313935a26ac18981631e4a0aa47ad81631eba152c3cb844b1ac2131c1218f6104c609a448c8ef8935b26ac0b180e71eb126ae4db89aa862726ec4d681631eb6058c7ae854b06252776264848a8627058c3cb8897062526ee4d689b7893e26dc4dd49cb88c23dea4ddc163137311f47bd49b7893e058c284843b08c239cc08389371b9126ce73781071b8926b60b180e71eb226b4230816301ce002c4d98d650fe226d642e8efc9367058c0738b87088202c444b8efd0cca27bc22349ad82c6039c7b949ab81ce058c7b884658d9e3dca1fbcfc9179e199478c430f8cee111c82a865b08ca0fda0b1c30f02c6265e3478ec6931b20f43b0868120950c3e0b1830f0d1e3e82262c4c51c2925b670781051b610c3e0b1830f0d1e25e44b68e7d12fe058c7cf88971e1125b6187816312da1a3c4bc8e7d12ff212c79b496d920e25b24bcc1091c5125b618781630d1e22be6e881051c510c3e347830f02c63e823d3c61504550c3e187834912fe22bc3d348f989920192457c85902c61a3c79b89071e111e9e1a481631e72241c3d3835b1e150c3e18781630d1e374408388ae861f1a340b1896d12f21a3c4cb81071e6e3e944d48e7d175a050407384410fe219946b9830f1f4613240fd8677131a23e4318c631205a07dc36f49a990b23c224cbc16313231a3c6e8498d90121a124bcc16301ce25ce3478f968ccb1994461496d82c6151e3478f9e82c7151c0b1854c92c31a3c431495f9c7a04146f4495d9ca2042470249018d1e24024a9c10d11811dc62308ede8a8f151c230868f02c6039c4a28ed68a8f1a3c0b18ede88bf3a2c0838de882c7117c2a380e70d1e058c42d8fc71faa11845f68be90876127424d843d0a6a1dc24a8ce8b021238f2484ce85021238d23b8c447089217ac2a743f5846208cc08b41638a8e117c3b885e904c60d2412382a9021a1a3c143890908c2216422384c9098e3c7c1fa891902c525361a4824705521a3c7ea48c1833e042a3b8c8c10ee1151e347845f0a8e24041ce896b0f291e066ef81051c69151e484846102821a3c22f80e70f02151c7e34781855220e43c089479bbe041c74249098d1e3f54460c45f114f0aa416248639b4e041470247959bd6041471f454d8d1e3b8222fc45f10c6229c230854d1d5e112421d868d0a86128422384c9098e002c66d8b3f1a9e3ba43ca8eea8a9b229c347854d08be3d2c44b89071e3d229e347845f1fa9153622f868f1faa11842a6810510c6151e5f68be90a8e38fa431c45f0ee31a3c0738fc68a9b117c3478dea8a8f112421d854d0a8e127421e8acd0ecf1dc429c445f90c6127c22f868f0cf711f47a444c5820a36ea22fc45f0ece218c24f80e70876118424389fb097e1a3c086819f000a002c76f8349048e3fe414f8d1f0cf6187c4538fd688bf1d9c431849f0d1e10fc21d846108be11742438489098a162429c877117c22f943c448958992121a431c8c101ce218c67588cd1e89218e460889510c5240e46b8d1a912b1184073889511ae335a44ac0e700161a3c48180e70fe2230c44a48c190c61a3c0738f4301ce) (ReplayFast.packedGroup 6 0x2382266c10700823dec3ee845e8303041c02080e71ece375c1a4868d1f763edc3c788c91e7d04be0978a011e8504be3288a1307ed0296002800b0d560a7c2458097015212fc05240fd85a62b02052c0f9149d010607e864300821a3c0c080e71ed63af47978e751f0616540978199091231b424c849d0942126c67e84cd1e0626ec14f8097014a35aa266ccfd0282042c0868e750b2a3cbc5ca8ebd036a35ac0fd86ab0e3e0a942a285490f2104be0c0868f008203f473a85950c863cbc7c18ebd000a002c0978f031376142414f82a7093210dc67e87e3014a02a463680f50c8904be0c0868f008203f473a8595025e07a667e81b789421222097c04103021a3c0738f6b1d7a2e543218f2f01fa39d42ca81410216043429785310a4a04bc3228f83000a002c2848499086e06d463682730e5e1aaa0dac009001603d43d08a6701ae23dc802412f83f629b4355881d0942126c15284cd0f2103f632180410d1e050407388c11ed63af47978f830a66066463680fd1e0626ec1538cfd158204bc1698d6a81fb010434786431e5e03f475e412f801211d40838a89025d03f6004868f0082039c7b58181118214cc7c1819918da11d43458f8b172600140058a6d0d561264250829f087a33f40da9069015a116c07e81b703d2115483a86de8c8701040c086430d1e3af473a859511f9190e020868b0d1e230475e8f8b1f061ddc4b881b118da0a7c191868f00823e0c3458f8b1726039c7b581810012002c53689bb09423c0c67e84150c8523f6347800b1f0623f432287f110ba3c0a47ecb930906002c058885d09163c0c33289389183041c6e548138aae13b422c479d8b5a1252158c2e70c8506061588181102618c402086458d1e35aa1bac3ab12150d760e681388303060440942e382e605320c0c79d0562002400586450a6614b4020868f0a4a149c7c18dcb020e39d40fd81af035605440a681cd07ce05cc1ba813906860914134827305c606041ae481380821a3c7ba479d80821ca63478ebc894f1a3c7b242b18082039c3478f6a855f1a3c7c14041855e24dc02042af8d1e129c3948f291d6e0aa47b982b1094e1a3c1578eb68e531a2c02089370a6623942538041021a1a3c0a080090016042c5c38cf71d6e3de40d88971082a3dcc14f82b90eee319c158864385e6190a38ec0090016191621f843d0932116c24a84570b0e3fa2253c1410082043408585330016204c318879d0e3a204c50081410082043408585330d1e0024005868b094e191425f84970926116422a85ad173e081a322c00b0e5210fc4c9864516691ca63948f32894f3afc2538f310d8e3c12429c323082e0c3238ec71d02820104086810a8e3b204c31880410a66002c38e879d8e521f1a38ec0410a66239434788130e3a18c4005868b118212fc3ce88fd10a619dc3948f0705be197a47ecf8719f616b41da89710dbe1b14204830c8f3b1a3c409868b118201043188533021a0504005879c91830024005849713b616b45cf479d8e5234042708b9f0f39214e345868f00821c74004800b17323e343bb88e10b5a31bc23a869c8f3b22a4190471d8012002c2e5879d0e39204e0a0868f10260102412c00b03f610fc24c84950926161c25f81af086310c403248138a66043408580e700161a2c7b787298b5a1ca235bc68b1edd18c6004800b13c50296002800b03f625dc16980a5035509ae36c86eb0b61081616481df8cee133c32f412b893e29b2020c041093e29b4020849f0d1e039c28488531cd90106546868f00160814083812b00823adc5958b270ec23afc0ef8ea30c6209ac74b4631965226dc2468d47079b12fc16d905483bf2ca4004800b1436276c6a384bf20aa0b2416f83211d2d01060958205020e2a3434781df00823ca415482af056326ec77e42af8d1e232479440418d1e1d841e686311026209413486770486201431d8ac104a60aa415882af08d61c1c1bb86b705ba2d9402048258012002c5a389ed1aa1204e39a8eef0ecb0b7c56047358552264a318cf311e0a167e15489ba879b1a3c3b083cd0012002c4db84a70cee167c6ab8a870552123425f824304c60fb412e459f801626dc347814103f623245b3868b091a3ccc25f84d909c218c442886830b3e149447e44a791923cc21e6ce5d1cee23242e18e5683bf04ac546868f0016077c4d989b5170e002400588c30fe20c847bb8d65059219dc0fd8065097e173422a835308b625d412f41df951a002c42e80090256286c0a08a8d040a041c3b0868f03be395c5a38f051aa2276c33b81fb115a17b426c84e10686073434182250b3e04e447e81730a4a05320efca8d0256081408387610d1e1cd4253800914361a3c00581df150e19720efc2870d1e22b42f683cd0d16077c40944a78012286c0058b99094e35b239ac009020e1d840058aff1cee19764ed8649864217c625f83ed85924152095c205151a1a3c0738eb51eca04ac79382a9119226ec77d412b8d1e039c75a81071cda2a34005812b10ba3bea095c68f050e039c75a8a8d02221fc47b68d630cee22b42f683cd0d16077c21d843f0c921d94298812a855711d4151c69d0b4e168435c426b85aa19dc808868b05460aac82a865d1fd609442f883ed0dee09ac8244205957a08143478a8d0e6a05044604735936628046d28db51b9a23242e18dae894f))) (q (q (ReplayFast.packedGroup 6 0x15b631880090016381459b8e9f07ef12341fb820e885b0294216884b0a93062c7a4442d9d5610b42a2c39d20310fe6052868f0a923b5a052c0a50ada1a3c2a283f9014a067c020896d142601044b685e70b93001400585c88bcf01042b48009000a002c2f3880f03bb0db42ae81dd15b5179e004800b15c219722e4ce41101e37b22a2c0a50a8a15b6020868f12bd151634780a50082225c43143f9814a01043478780825f13c417e886502c22042052c68f033e0434085812f014a0fe42a289071e3915160cf810d021604bc05289070a8915a63188009001608dc4ed832109c2281a2a2c00900162d544ed85cb0aba2b6c25f8f2109df116c33b863887f318c4004800b1d3e2cdc4ed832107ef0db42ae8adb09c2281c0eec25f03ba05aa1d2c263053e1f32097c0a5021a067c085868f050e00241fb8f190ca21fc41b6855d084e1acc581860309f10296052819f0d1e18c4124810d00120014005812f06922174123829f05660a6c14c8d1f07fa1a6443585cb0cb20fe4186412f8012002c59b842d1dbe276c2e584bf0a5e3b8a052c00b0d1e0e9476b404181ce04bc05280411da10f3616f80c0825f02940208ee1079a010405284ef025e04ac59b800900163b5c21685cb142e3b8a297c2df20a90f36052804101ce3b4405280411dc213bc1e6835b014a01040958989085913be05280411d7112761ec81ee87eb116c3cd43cd87ea0f34052804102563b821e6c0a500823a7c09783f5014a01041e6842d9dae18c46a643cd808202947708edf050e002c59b8ed7140212341e68ee2837306e4502420589423482097c12f07ea02940208eab1d3e10b402080a51dc23b7c241800b166e230c19082051dc504be02080a51d3e010405283f51dbe3b84755800900162cdc0978ed713b60c842f88ee287eb029402080e71da10e9642e8fc485c30aa414542d99a5618c46e242cf85522652104c46d0e71060625489c482bf037c1a841538e7e1dd2088c2c90c1502960c0804101ce00240528f671ef63df40888eff04d2054c3568f7082a7039c7b3819f0c621d841fa8d66822301047be80e71ece04440a5c12b1ee104460208f7d1716039c7b3819f001618c43b0848d1ace3dfc25f873500ca3cac1648320814b0604052835b10b2010407380091faa3ed408886ad1f89044607380411f6a00243188d8303f6173416f81510a8611642718fd6814b06040cf814102160104104811102be04ac5f6814b04de02940a941b58aae13bc22c40a5873a0a1c095819f0082050478f8be91b0a29b424c849d0942126c69081b5191e11b413981990d560294122863f054a0a842c7828f068a15b416c41539e3e3f6c4eb8d84829707ec0208005001629b424c849d0942126c0a58f4b073a20e40d4829f039a02b4690414b83f601045f681af099e019424580bd02a60b84167858f046a0d141a3833b0ebe05442b4814a835f3c7c5f586651fb5057e0888041074a3f1c29781fb00822fb4005815f1e960e7414781af05b6161c24b84e31fb5057e0fd8009115a20942f683430a5a07342e4813902e608ec0a6814b13b6150c2b18339097e115c0d780bd08b6178c0af843a87ef0fdc7a143a580820e942a28f191b021fc42a4c84b1e8515160cf80410c621d846aa8d870a8a212c6ad4545801618c454a85448a6311b4139899e899b168436e43a58082002400581fb10960e945e78f191e860c8416485cd06a60cec2f343a59096067c020800b0ec20e947798b731e9a123433b84bf09b2138432d868d10a21bcc7a785430e6612943df43a583f60e92088c04101ce3c547db84cd1f5e14c407380411f6e127c4648f3f090e04442678fb8899b01040738fb7099a14c66be87f110963cfa266c0e700823edc0fd88c91e7e0e9645688250bda0d0c29681cd02720cec44e4209830201040738fd51f6a08240958fc48413039c0208fb50c62360c07380411f6a3f54005884b1e3a3d245f183a509190606104818100823a2c42c8e7088d712fc82a4209830201040738009099a11ac24f8209015e3d9a266cfd510b23df2235c04101ce11ac1048f671ee218c46b3446b830201040738009001608247b38b8b1ee23dec2e5826907eb292c7bf42098302216426641818082060472d804101ce3c5477f868d1e3a3c7c791820902563c62104c04116aa039c78a80090016172c2d6886f1e410606020820903023a32138c2730bd106060c082090082039c0958e828413060402080e7020e14c47ea8deb1f6e3df4104826f00823614536849909423484355829f0bd2025c1398c8e84df23fc7a5420981ce01047db8a6d093a126c2358bed01ce3edc0048349120e17a412383f51e96098c1378271054a097c12e835305920d042e6839904121d7a235c46b0a6a10f2298c1810256041c02080e71ece375c02080e71192241c79f41818082060474681810a620104464800b1d0a3a2c5878e630ec2123419085f11d1d14c602080e71d0514be7e386311b0906060c084cd0a5e01042988f7d06921a342a4811d0bd209cc321c00900163f1c5f58fdd1a420aac6474549920e3d2a298c04100162324097853117163dc47958f7f0a8b1924246453180161a344838f4316e63d347a7848d0b5a1d6a297c181020e01040a0800b11e637ac4a38ab90d1a18c4464848d1bde36ec27083211152) (ReplayFast.packedGroup 6 0x165c76b4907804a059a480c079053123fe0078b1091fb009c2e548d980ea23640e048f7871e059a313c0d711ee036a064c0a70a2e0324313411982ea0462464c8c91ddd23ce1dc83ff038523263478ef2918707840e148c19e7a0b7c77848ad85a60b6c79046b986461ae2454c2b31375227616982df1e61143613389950a1a0942449c2a712ed21be30284fa90d72b14431c5df09791a760f0869a892301a434e42358a2612420bbc23502ed0e5e38183968f3b25e473e46d580f21b521b0c01906c106d601181b48d8b01ac362439b80d60e6a0dfc017037d095e03b879c837701dc0dd424d84ae00841264851801e03d400b805e909b0b2405f48258046284240ec39503951ae60e5840706191a7635c85a90d390fc62c083f0902307840e0480f872a20060fc81ca8fe7161c0e546b98d3a168c35c47f1803604ca3f5c01d01ea019c43284f101b2401430087228fcf01b42e547e385ee0972175c2eb07811f7602486d0837300a4126807103711f36236827312b51efe04080388f77138c22c4155804209340aa47a180e20a6a3cdc01111250556038815487e701cc272802307e51e560118a1a8f2301cc4db42e383f60b8a3c0c68f1ed10bfe1b482ff04c11dd63478f3284b30d4c13182588ec3131c3d1475f854e40423adc4cf0f451cfe557810515a517360fd85cc8e73128467247338b6200ba397c68d1f951cae3468bfa8e3b1a347ee471b8d1a324a379c2a70519103620e8623084a0eec20641dd8012041408481dc8d6707ec0a843f388aa0fcc22c46b18d163c1a248c61f0c2e14642d9849084df157413746ab8d163de2349c46d133d19963478efc8cbb0bdc19046598d1e19263458ec08c871a3c31cc68b1f1918ce38d87ba8c631a3c301c68b1e650fce10084e507e627222f8c68f1d7d17b63478eb68bcf1a2c77645c98b3212222b6cf4f0d1a3caa06fc0df007d15a62ee84bc83730bd419040cb819606e20eec1dd041e15a42138605140d105624f899a849f1af47bf41af89521932097c2d5014b0d6c12a404181ce0104052812f035e093c08283f98d1e370a155c4bf0555093e0738041014a04bc12781ae8557126425d41af9c6604146eb412f81ce0104052812f035e0aac08482d98d1e39b2155c0e70082029409781af049f1a3c70c41af9c660424741412f814a039c0978f6901ce04bc0528f6b01ce04bc05280411c32002475a81af1e4e0aa44dd88e31df506be052812f01ce3d9c29981af11ca33d20d7c0e7025e02940208e191ece1a2c7b789ad1eca2e0c0868009001610540d78efb0fe2083c15883f918c906be073812f014a225c75a412f825e1a3c05280e71f6904be05280e7025e1a3c7db412f825e212c05280e70d1e3cfc0d789071e2906be07380a50d1e212c44b8f3e82971a3c7d7412f81ce0294095c68f1da1029602080a502962134052804102961f9c0528041029620040cf80a50082052c0978009000a002c095880f155e06bc16c8dc50162172c6e6876505561faa0d7c49f049d04ae0cf80a50082052c09589e10ec2388c00580a500822b4c0a5812f0c6234d43b287eb035e12320bfc29f0361052e0bf80a5029615b40848e748adb05fc05280411c4105fe0528041029605fc299856d0e3a277a2b6c0a50082052c49b817e8ad3109c0ee80d5041d13be2ae88648297052c27789528a9b0aa480844ef8a6610b65448ada829702947bd80a502963df2155c55d03ba0db4137414b814a2e2c09780090016052c31885cb1ace3dfc3b28eff055612320a5c0a5029506be25f867715a62cd482a8e1105920b7c1908e0a825f029402087f3014a3af4052812f021239240528ebb035e26b409780a51d6e0294004800b1652172c2ae842715b60fdc75f42ab897e2e2c005863109c6359c7bf867720aa2cd416482df1e560c8477f412f814a010435881af135a14cc020868b1c0604340208e09087e010456486310012002c24c84a9025e32da0d7c0a51d7104be1558692814b010405289010d1e029402089510e560294020812f1212127c00481af049f15744cd41af808206bc127885b1c29093e3468041035e0d24127878f1c85093e05280411bf504be0d78349014a0104346824f02121d842ae842715b604bc1fbc4bf09dd093e31880410012002c6fd8ae11c8634e42e585ad025e1e3c24b86771c2a12fc59a41af8d1e0294020895c825f39040848e8e8197002409740a5835e032c05284830082002c347879512be212c262824f12da1fc446185c90e1612fc26784271a71093e134824504860cec14f898b049d06be065804112c1032e0d7842d014a0e7414682a70d1e212c4a98d21053e3f54086819f00120014005855d084e266c24c80a903163c7c107836d03ba032c137c9f10d6506be1fb81af0d1e3d2a0d7c95307ee10b408680a5090600243478fd50aba109c581818b04de06bc78f80b10ca2077430284f8885b15341fbc0a50012127c4cd855d12a5029634780a486c30d8431940a587ee0294020879487ef1a3c05283f7073a04347e386311dc23f54346828d054e3484321802d07f311b4416869287ef1a3c0528f4b014a3f1c0868ee11faa067c44b8f1f0ad200240ee810a814b1a3c1fb80a500821314425886287ef1a3c1fc80a5085a01040868631033e0024005856d10962dcc08583f71de5)) (q (ReplayFast.packedGroup 6 0x854087842b084a18b4217841d034606b423f8acb050627e423c846904da2bbc343892b0cee2baa23fca3702d608f411b8215035a043c215841d06de10ac2178283160a1ccc41444798c5a10bc17e8856835b18a4316847e834705ac11e8237042a2e0c0878ad916a20d6c3ff8bc682d7043c516823d046e08545198a350293292442c8a3081e701ec314862d01e5043e3f78b7f161a18b40b5862908f21fbc5c18a3508c60524557842b04721094311823b1716150429988a51076043c1a8898e82931fbc5bf87ef020a05ac51a8b0d170608e411d84630892150c21e8149141d05ae3f7823704762dfc020897506da08ec11b87ef16fe01044ba835302d6068c03c81ad05320b2412a8b46835b05ac0d180790fde109421781ad058e0c1e11e8239001e029a0d6c03516fd068e0b587ef047a08e45c381a314c601ac0d68a870b622e0c2648307014e1264243430794c6003c51a830716fd16c611b823b004e20fc3f78b8b0346298c5c3810911a22bfc24c8508835b05ac3f781a314c601ac30d823d046e188c0ae86d310da001408486990b6227a20d1c7ef170e050430d86230346042439f8aff171616c42ca802f072a06b20d1c7ef02d6068c57f838380ea24f20d1c1a303b3186c311819f0b61068e3f782370476068c0ec8b4683471fbc0b589ed15fe2e1c30d82370c5a08ec4368b830da62a1c27a84c90346039451a801912ea0d4c57b80110705068e11e823704721f3c3ed81a310151b4e0b5861b047a08dc3168071102e057417e84f287071fbc0b589ed15fe00bc1ca8aaf035a16545c5416b8fde05ac3698a6d0f920e0c53147c98da629b40b5802f084a10743e483b7046e08e456148818a6623923e4c6230c5a1b4c03d84b513c229b40b5802f0fde08f411b8239084a10745b383b7170e2dfc5948a87038641ec250800313ae28d2399c733140a2d62399c26704da2cea369c16b005e08dc11c8425083a0edc57d888288a308f411b82390f921144369894300fa2202369c0b3016e23c20b5c7ef02d6042437186d316fd1b8e2d6840c8da71fbc0b581090da6298c5b3823d0c5a188c4f08b87096a128439986f9000e01bc5438b2920f61b8c51a46f98da6298c5b3823704721be2399c7ef16ce05ac08486d314c608dc11c80030df307041ca86f316511b4e2c3823d046e08e4212841d00d207041dc85ad13c22e1c0558499091105ae2c387ef17161ccc0b5806d16fe2ba40a480130a861be455743078c5218b422086d282d71fbc3998b67046e08ec5318b7f00822c345c18a11146a118c2248543029205ac0b4830706a600945438989168d28463f78b83008208f411b823b003205a42a184491652116c1538a10961b1fbc5bf804110d91b4e23c86d2960f0d2408d4b058c5210ac316842f08fe0a0c3fe4307847a08dc217841d003e1d2403980d902ba13ac022830695f7109420e807700f20eda4f6c237047201d40e149e9852200ba206c40d046e08e4212841d13da0ee403b81c0881b186c20647ef8d1e1fbc52289e9046e08ec4ba835306da2d5459b8a8b17c52bde11e823b00b6098c1294acd84c6018a3f7c68f0fde27a60208bac8fdf1a3c3468bfb0fde00945aa801f152a27a438c8b3693d318b421782c905be2fcc42bc6fb13d11fbe34782370476059c1a9836d16aa2c5459b47e5800a000c30d82370472188c01781c10b611f2611e82370fde215c3e480830fa602e43f247c9847a08dc11c87c901721f1242bc2370472020405a807f10911fbe3f7807f10ad1fbe11e82390fde020c3e74ac380de070a51bca3713c62e9251bc9e3176611a451b48838212070a42bc2370472220c0598856957f1a3c54a4abd952a1a3c543491b847a08dc278891a8e67186c2128623083a1cca4f6c61b0c4616bc4f64a6d8c361094311841d02121cca468c23d0472002c468493d8c3608dc11c8623038607041da85ae8f7b10ac217893c8e670edc39941d986da241a01ac04103b100ce11e8237047607ec21d82470692090c515803500661ef251dc23d047610ec22d8a119522018a0ecc9e11422055c03c8425085e0b1c05081d900192846212842f14220b1a40bc23d046e205a508c15713c20a7c24c80a1142229b403c800d00522af44ca8a3a957b2cdc3478b28951b08f411b823b087626541218a83159600cc01a81fb0f792a26123833904a929b6522868f1469299e570868b15e528ee5a3868f16a9286e4bd8b129427109421782c69423278c21d4a0584e609b45904a0194be298c52a8a57073a2f124f8c3b7005d27b60178425083a0ee24f1ca3b1492118c5e349e1884a10bc15f49df8b0e0e5401743838c52186c11b84250c5a10740178383076d1b8e11e823b0dc5275e11e823b00321b8a4e4c1870a7a04da497c027125d26de00b8a10936b01cc07049b384be0c94130499f84ee0bb439e499b8662040a4c5c40502da08924bcc01f02d925d600c816692db039c006496180da00324afc041001906ce0d9822883df07bc00881f492bb16540d5495384ba0dba195c3e107820cac196805a92a32dc43478b64928f01b41af469580da1a6421a840f0d2924e616a825086030c0450f45db8a5a04ea07fc0190022060c07f42fb86da009412f41f5826a04ec2ed81f4819701c4065800c85d70bec175490b901219b2484cedd0b32) (q (ReplayFast.packedGroup 6 0x6dc2ca8091054e2cda0ecc23904762f5459988e516620472043c9e10472021c0ec8ab517aa073c25482ad10e907660cf8425083a06dc08fc58713e1021e4f081a3046e08b411c823b143a2db45558b790942073c472887510aa021c40c85350a6e121c18c82b503fe07f4281811e806710ac11e8239084a10bc20e81d9006627840ad80ab081b0a3452c82a914ed00ce0d6816b03b2068c0198a6b14a22f142ca8a70806706b40b581d900d60e84019840d106e2a6a206c06b0742000411e823901560c1c0d1810f085610bc20e8bc50b0e00bc2068291050a254a019c06b0742004c11e823901560c1c14f816b034610ac11b8425085e107411d863503f616d40198b3314622aa424f8175104100ce0d1869f147e28d424f80328d3f043c4ca8a8d093e2d4a31ac10f151e2a0454f8a27093e2a320ecc39503b200ba2daca4d167e26545ae414f800202bc0a7415b847a08e40ad8a5e8b6301cc5144541802226da1a8c0730976207a13dc23d046e08e4462884900fe1f4a0d5c1fb035506b613d8351035a01d40cf84b9850e1c5c3958b8a881b08f411c80ab03da029c14880010f7906b60d6841d084a0eec1a8861b0c4600bc2da8aed059212ec25f81a3047a08dc11d840d15fe0194543821504022d1c5c1844704a2116c231826300c628d225ac201150d103620e842507760d4430d8623005e16d457682c90d1a068c25d84bf047a08dc58e8065154208540528b62877b00445884351881a09ee02081ad97761a2c5d641a3821e06b456e81a315ae127c57541ad821e06b452a81a315ae12a457541ad83461264087823d047201b418380ab159228b414f893315cd068e08781ad14aa0d4453e8ad7077a043c564810f03462bbc0d68a5504f62b741538acf00f212d4565885d15cd12d6087829f054e2b3c23fc2f70531068e087835114fa09ec56e81a305920b6c567807905320a7c56b810f035a29541dec8db145a28ec56443b7854e0a2a0d1c10f06a229f40d68a5515d6090456781a315b2134c82a8ae68347043c1a88a7d15ae043c13d8add034601e40d68a550c5a188c02084bd001a12ec00e84bf101a28b21a8c10f047a08dc1a88215159e09ec56e80730042035c16481ad076e29521a8c10f04f62b740d68a55047a08dc1a88aef0fae13ac56780dd05920ede1208aea86a3043c13d8add04022b64039865106a2043c13d8add00e608f411b842f083a00040d188be86a308f411d8351002e200c0a4805c86a3043c565823d046e28b41a884bf01ba0b241de825086a3043c3d28ae68347043c13d8add00f208f411b8001034629f410a80d7040203643eb8acb05922b6425f8aef04a2111c32f863515cd068e087827b15ba06b452a842b084a0edc516801115922a8c5698351069211fc56381a314cd11fe11c862d0c46073c25e8886876f043c0d68a5501ca00b413d8add00f20edc56c88db053e0a6416480bf09a62bbc17b8acb0d3e09421dbc10f035a2954072800104f62b7403c8ad70876236c22d829f08aa0a6425f884c835b043c13d8add00da2b5c0f681ad08750e8611e8239074107b600781ed060d0df61e3845484f708f411c848308fe278413d8157015509ee13d8541090611fc4f0810f047a08dc316862314fa12d41be427b8a82120c23f89e1021e10ac3168623085e0edc0108017159609ec34f84b912210ede23f83b7130600ba1dbc23d046e109420e83b7090e01bc59c4541821e295423f8acf054e2b2223fc10f0912161c23f802f15e60ed4563859515c111fe087859315c111e611b823900ee1b8c0e143a1814e07b601a869882d701c40b54149897e07b205ac0b512ca00a40b5861b0c5a052446784f8829302d456f81490346043c1a9854302d60e842d8816b157e068c1a9854308561094217841d0d66113634789e48743043c56983a1150d052605a8029021e10ac11e842f0476097c131828500ba00440a48ac915a617a45514149885602d4014825f085e186c316896502d61b3427c8285034600a412f826304c20b244b284bf047a08ec02e8011089a0524543444d957e05260328af502922bfa1d0c6b315fd052603285e9154902d6087823d04760e8403180b5146a28b40a48a32816b043c215841d074210942178479016a11fc56540b587421ccc087842b083a0dbc2268829016a2e3c2368b7e816b043c215841d06de1ccc05a8b5908da2d32226c23d0476113205ac23d046e0d6c2a088bd0fc202d449044798e6605ac087842b047a107411d8a8314fa0dbc543835b089b1ff43f08031104d06b6087842b084a10bc20e8a2d13f211b456b416b82d608f411b8215085610bc23c823702d6200c00b823d042a10ac217823b040206b413e8063089a2dfc5c38415172506b6100816b047a08dc10a810f085610943168623085e10740d68acb15ba27e456b8041147a25a413e835115922a8c25a8a5504d20d24250891c835b08f411b821502d6005c06b82fd0592200c25f80a503591a1e3478bac8b631a3c570447984fa1fea0d1c3b50b5a00ba0b5c23d046e068c01180d70592036425f891b042a06b411e8237042a05ac0d1802308f2035a2a0c10f085608f411b841d04760d6c1b78827117a1f840a28031124611343fe447f93f2217456444798e660a0e1648250835b2d845ac905516b9068e0b5823d046e) (ReplayFast.packedGroup 6 0x1a2c3478e788c372d5c4b882c083ef08a418e81f68beb007c08285e180263fca1c9c3930b0640c22edc3ff0455172e5328840810f147404345b5801e019c04b83e1014d15fe2da857f1e820acc67445b59da633541568ea68aff0aa41538d148a6f35544568ef28a6b0f541fe809a8a2701d40d6450380120004122843d0686176a26fc5ad076a1b7225cc517133512d662284a58d1e312a248c55708b10dfe1bf826704e63c02246cda104da36a223ccc6308c23192228c2691851113e6318c65089b1184635443592620fe6234846d1ead0e661fc8dd684230e642fa839d073e084431986f68863137c059404785a60b54023442f931608a2215cdab055a32a2212c73103b510762d08494881f1a3c6dd440d854e33921f2c68f19f50f063478f0287671a3c62b43a19d3e0e0e3478e9686a31a3c755432b86563e2c7ba83a30b4639d2195c39f073a3a4c2d18fd086433d7c2508f7486371a3c79743198bc6148c2b187670f110c1e3478cf685d73aac15ec68f1d450ad63478ce685633484151c68f19f907be15388ba811b002c0018183026a02341f081ee84f7007c10b816884f30db42ae823c84ef0ea446c423d95be00a453a800d00a215fc4fb423b820a060c0b4423984ee09e404d41f38bc20f940f941f588420e340fa42378a7e02ca116c5130a3e20f206fc6fb0e1e129434880b30b421902017c02f01bd081e01782ea840300bc47e41fd805e0caa0f6c02f092106b6017865c834700bc246416b805e0ac20adc02f0545055e017840e829f00bc3f3414d805e172a0a2c02f13a5050e0178a5c827300bc103412d805e1d8a08fc02f0e75045e01789da821f00bc18d40f3805e0c8201fc02f007d03a601783b2816b00bc83a40b3805e10d204dc02f0781024603980e8810f026c5924083801e113a03ec39f051d00d615989328067001c02e4031820e41da017c02f006600d42d68033005e01dc0cf8031097211e201ac033005e01dc11b8239038600c60208030805f00cc0178031093218b431184bd00da07b401a8a1b145d00d601880330c4618b401784bd00da18a401a861b00fa020c24c843b0d320004043897b1576068c0ba80b303f60242059c45b034626f40a640918066080454d4087805e12640198629006200d430d862d0c4612f403e806d03da10fc51585331489020e019802f006200d43168623097a01b40f6869913c603ca040c175022d01f6009869480c7041c51e403382ae00be01780318d0e2dfa017c1a3084a10bc017807b006601f401881fb057a018a018c1ad0062095c20e8425085610bc041407d806201f40398abc80fb00c424984bf00fa2a541008bc1088e11845f1407d80621a3c25a81a30d1e01f42a58b8280fb00c424984bf089621fa019c1ad0062095c07784bb02d6161c25f8abd034601e403e841d084a10ac21789e5008201e41438716805f06b40188257034600cc52b802f01de01e425d816b0b0e12fc03e8a50805f068c2158425085e10740178a51040216c41a88a69097e1d1c4f5402f84ae043c040802f15f61252040c587140100ce01881ad047a08e4212842f015601b418382bf00da0e840198a3701e501f62188bc4806718a43168481016900c611e8239006200cc03e8a57161602ac4f0806b07420c1c096814e80fb01f4020838280fb01f4019842b047a08e4212842f083a27840558a6b14a627ac49b8a7680fb00cc11e82390476041c1c189e102b602ac535807d000604dc296823d047202ac7f88a7680fb08f411c80ab020e10ac11b8425085e10740e08395081900ce019808100fa041c1c1407d80620204585803300f6284c0d181ad02d629fc25082390476018c03e81450f2e2c2421f843b0a5a116c05a8003001604da040c031084a107404080871616047c24440878066041c0d189e100c6020403e8143046e08e411d843f0a5a04e409b834300061f940e18fe70df100ce0198081894212a45ea4033806206b40d1823d046e00cc0b589e1010201f40ba808715f22c2c24384bf162e23a406e408782d608dc11c806f010e010434786f90385021e5228803097e121c5e7406380c609ea03ec239047601f440c408195721a3c5574033806206b40198087154a020455a89e103fa2aaa043c1ad006200cc04389e101222db45ea82ad051626fc059827a812327840488b7903fb121c24484bf0b0e114401781d9859206a61ca828e81232784217841d126e1eac21d84bf0992116c2288bc112ca0c12043c1ad006210ac212842f083a0204041c44d15fd020611b8239010100ce11b823914fe00cc040c075076a01040e04033951e00cc542407d847a08ec415807d0f8500ce2448587153e00bc156894a806306b4019808702d600c404184a10101020e0d18ab5151e073c0fd81a913be06aa040c081150229ec5478ff9153d02060d18237047207ec031885511b6073c5158a3b154d00c60d68087006200ca031c23d046e08e4031885500fa1f62031c23d046e08e404180810f8900c60b581a300622a3c0fd806304f62f541598b3280c701ec509403182d6128411c823b087e10ec2968139068600c459f89ad166d00c622d81a3047a08dc11d8247048a0acc1318a9f00c607ec526882100621f62043c033046e08e44f0808703b22db45bc8b2309420acc048848883b308dc11c81d90942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115205ac95307da1a3c0208ec7016a260402081391e122b0416988971e6d04e61f68139008214bc3ce80410d1e22bc4af88a31d8d22be3ce868f008222bc30582c900121a344698fa48f3b01043ce88e911331a3c79b479d808204e4297c68f1f4504e647588b9016a2604020813911323c247cf852f1f4104e647588b9016a2604020800b12a61e747d0813920a923ae45c804101ce3e4244cc8b9016a26040208139897e133c09c8f968f3b0b2416d80f31e6d08b60da881f045a049c2d280b2816b02d444c80b5008223aa1fbc68f1f2102d61fb892512a61a34347804101ce00243ce88af12be0d2442c83eb1cfa3e447d08fa51e1231dc0aa8475133e3cdc33c896b06c60e5437680b4915f041c73e43f7924a254c347804107ee22bc4d480410d1e25fe7d0815512fd0fde4a9819f021a2494347804101ce042c7c88fa109de2b6c213855d07ee3e8a4c0c04107da25f63478d7291731a3c1f6489980823b1a1f6c0411eb6260402089251ac200247af83ed1e4a0aa44bb8ef911720b821f6c041124a35840738f5711323d844be8041130e39ac4a98f5f0d163d8c1f68970930f01044a98f5f130224946b080e71eae0024005898b0272053425f8f610e6a3c944c39054931701044928d61033e3d7c4c080e71eae00244c58f2505521a2c7b189931ec2252c135498b80823d644928d6111321d6c7b0498785920b7c0798ef8913301044a9898111d222624c0c0411d65249602089811df2002c4928eb31e4a21744a940b58db21b7435485a50169260e16084b70cee27544aa4981808205544928f2492fb12fc26781391eb124960208eb300123d7c4a982a905c2090c4dd82c9124a3be24afc04112be37024b7c5a50c81257e020899092bb0e542c3812684d7204c37d826b024d254e020893c92871a3c7ae493d8a8e3d7209cc00908aa00240058459092e04e424948c19f560aa476748839182220c6a948c191820b4c16d8f0e926300742ae84270476060c302842e908b328c1538d4c8e0b019c14e85f3028515be1b688448a6b12844bd43eb84e60912117c22f07d511e608387048817106c29a41f7881607da089c56f02250fe61fc84788197008c06540c9800e032213cc1dd04f1248e08289c88c5f041c31747fb8ff61d8a401c013100509ee084827a8477006411d490b85ce242a02bc02100ad207e278881e8ec7174c3b14475803a11d2490c10902d124761ce834092372904405490782ea00da47ec68f1e4923c63458dd291d30024005811f8d9a0bdc23f825d1046047c14e48d98d1635ea468c68f1df123163478e48917f1a3c7c248bd85662652315c309064e18ac18648ad850a09fc1c38a0a907f20fc15382a9194d15e615382b31abd15d62ba8578914b1454339488785660a9c7aa48839af20b546ac45cf8d1e3b8a215c34d01350eb637683ac884b13ac0dd43e788560a9c1548cb287a71a3c646431787a60c5a1c0c3e707010c5e18b85cf084921fe3478d868b8f171c6aa48758dba17ec36c448d8f0e3232228c2691a5d05e6228817909190c662de831890db1a3c679485f8d1e39aa42bc5d30bee02ca2e3c68f1aa104c62e3813090ab1f9c63c826918a516862fc85a109b202ca1b4c02716050d8e1b48363013521360079002907f326c1568d4e907b133c4d38740907701cc011814c906f0074057482b8b0e1d02414c463098e111a413c3b10135208617e80710532021c06d481f80461152273c61709cd206600b806701ea189a40bc02912bd202e014825c9007078482947ff8d1e356a281c03b02e6140a3fec68b19f11d0e3458d008067060c019472381b21c8c06d437b811610fc0e68ab282fb101c3a1417984ce09cc6d9411382260dec29c817902f91fee30a861d12dd00ce0018032875b0eb436c47ef9ede1a2c7b344e789ce279a3f3cc471d9209b474c4451985a1144613419b8b8a15ac3c5876903351f96133826918bd1f861338269192d1f6e4cb8eb28fb31a3c62e47bd804e1ef2317c1e10c5d194e01086528faf029c5a780a88f9f106421083b88f93181406a860e8f8b01b429d465d842e0f660c18974827f0f6409f4231846208bc4ae44ed8cba124a218c4ed08611f0e2ec80b2865320f4339832914491ef62ae87ba8f131a3c62242ff80420bfa202c3fb080a070229ac535080e07023b3c68f18c91d4e60f868f1835155603389a0833b059c2aa819c817b039405e4381878a0ce41c08753074d04c637381310a71056e036815a8ec717e428880b2825b0c94214841b02590c1620b842306091cfe25482ad0c9d1cee0e581c307b225f2399c4a911211cc6267872b8942121a343c68704a11a0637d883d13ce1a044ec4207840e25c238bc85f12e1078e0f1813489af009c26b823b02d2061c24046378c6e27da1b3ca1f06ce101c48345218032261a23bc0190022060c030805b0a4211da2edc1c30bb60722382c069002607843da90030bb6070a34fc07505360a641d783a90d3d1be601384548def0ed410146e384d20912369c0770b5a260232ec0010cb91a7e173809a8d33288c09b45798af204da34ac5f90b4613740594687816e00e232ec1e1019118d610d81c28c6740bc6b940b588b22c0c05a43eb8e0a0fac4fa422984560c74114416b803605aa316c1051ff518a620b84230615047e1fd811e8c47) (ReplayFast.packedGroup 6 0x13bc37e8b031026061c21784d68d53118c83e46a58d4a217c35285f70e4620bc354849f0d1e11f473647458a4a1122391c6a50bee20bc3478e75093e271c41b8c3a8e27099c36046fd8aba009c277893113ed1bc600990028d531a3c73a46a59ca23a2c738860184d20f664d0824480c3131c803403380660f643a2860100c11a8e13389388c1b18340198a3c8d430c5c27b4679893e2252335c23f0519199e748868d1ce10a5e3478e56826b242c456408d800601ac0c1808d026a04ec51082968c33059c4ce816c8acf05b41318566806700cc2908331070e09f2306ca3d00221d141ec855900c117de742868f1cdd108621083d0819b15742138931019a08ea218c01d016610c423984548bbb0c0c01088d28ad3125456285688baf15f42bd805c8bab14443e1416181b21c8c0b0800c8b73118481d45a38d1e35f229bc41b08460ee228cc3d50771138e3838347133113761598ce6891f0aa41538cfc8903164c2cc8e70887331546468269189505c62ae8170882f01b43eb441380f2145433388d505310fc626e8712878f194429b82df0b71040e0e78e8281a7007c06940498662147404a804902050df628e860c86ef361433b8d8286570cac69082a71dc10cae15687f519b10c467e68ed905663472182c4bb0b4203ba117c4890a4e3fc2112c0770b46125a02ac7bd001313540a7868f09c601541bb84bb0932105c0048045003a1a2c638897b1f0d015602a84d506ee0df43ba414f89aa0ddc0a2414d845e21520a2c68f00ff1a2c7b1405589aa0ddc004841709c620ec02a806d029e068c00e807f03da280c1f886c3028a05342a8845308b62364112822f20fa23c2117c7e713b609cc785422598f6314c3e98c62829b138c0f6806d092612642718551078e114a0a2c417001201fc02a84e303da280c1f886c300da124c24c814f003a068c26a837710761544229845b028a05343458d98829b14cc21c41459a6e3834117901a80ff138c02a806d092e1864209405589aa138c1bb814d00aa125c00387bb091e115428c84bd0bba17644f386a30d420d0c3458d0d023a3b3a02ac14d09aa0ddc271883b00aa12640a2801d0d1634346bd8c7b1182236a02ac587029a0a1c26a83770012105c271883b0926001c03b84550f7608942bb85f70b6616ec30f85d70ba2175416089e709021aa435186fd00aa0c1419540558d420a1c0868137031e0d3c1df805900aa026c188868b1a1a230403f432b8d163a02182c68b1a1a374c34581cf1af606ac717422f9c1a30cc1368e2a829b1354345822f00ee053400e84e3092e168c24981a309321354271843f0d1e14b421d845b08a60a1c1bb84e3107612f428d866f0cd60c1435186f10d420d0c7608f8707d631c2117c37709c60cac352800708aa116c117837d199e235c749437d8d161352195c37709c61eec2298007046a125c24985d3097908be26a837709c620ec1178493091e001c22a87bb08b617dc2d9848f0d161a3c6b78587090619e45e2832b11ae3402117c4e3093208bc2e98497000e0df233cce4511ae32fa117c37709c608bc30a85b3092e001c22a85770f7508be1bb84e3045e125c2d98617097908be271800708aa1eec28c822e89ab13542718679092e123c00383c908a91fa63468cf88cf319e441d837709aa1fa4003806d00f2138c424845508b622242b6843b0fee12a465180fd19c519e61bb84d50fd2001c03680790f76138c03b85f70b66187c4f386a91092115422d843b0fee19e42b648499fba1a347be47f79dc212a466c47f585660aa467647e986ee22240a6801d06ee1fa4649868d18d11fa626a84e3092612644bd47d3873e406226ac377111d104e1bb85b30bf6139a1bbc4e313a6138c4c6845486e71a3c7af422f816612f42fb848e8013002c004814c80ff0dcc26a822f00fe104c18b8956845f1fd43e987e90fee0ddc117437390e621c4424887910ce0dcc11749df8d1e34ea4edc2670fcd275e7928d6105a63be241fc26d0c7915e641f8c9d0af235124e9c0070d02124a2dac3c11e3d105e00180010299100e1a4811c852b100c1fd841b082e0b1c14a458181ea16d227bc49f0c9d088603985b1012213ac2e984f701c208842d9404f809e160424049c98f063ada4decf7513531a3c7e3454189a601920d9c5430d65030e05a85408063004401840618306006401980610662030c13e8419071a06cc09a49a78a4a06624b3c54312cd268619d8252932314942c6494f929e07224c7c1fb120f152c0a84031802e00c208cc4c90efd02ae3058f8281031264123811901020a7c21b81cd120e038c055473d9696098c39e898b85920eda4c3c2c9053e2a224c0c0790a19257e007896092b70a9c4ca495384ce406a0e8c46303a10abe1578fd48d3b004c34e48578a3a215a070c01f01c1014e029897485370aec035829a924b01bc070417b8cde05ea22cc41b08b123ae03c80910b6213ac10182fd0e020a64043c08701b922e611c873c902301a440848af88da256a404c8090d11228e03c8299106a0cbc46a84db058d225e5768759072a161c5e2479d82a2112c05c82548e2713a4059471184da24e20cbc6d1032d11661988626844b1c44112860508b11b461c88ad48b2f165c7c085991ee1165e2ca85971ef118a631486d08a5f1a3c79f43ed88320a1209cc71313fa)) (q (ReplayFast.packedGroup 6 0x484228cd611e4a104e1698ac11eb9048629981210826138c20bc2691ad1104e27188d904d23cb2090c06d0882067c21f8499083e10f4090849308c2169c27d8517082e003c635434580be0d146da84e3082611421a2c345082634bc2e18d3088270b4c5608dc8868b34a46de87651b7d0ad615a8413068a20fc68f4413868a0ad420984c5018701cc42e898101863232262c413056a0d14039885d1ef621546f44345856a104c039885d068a1a3c1f7c0731eba01044c0884918d50d1642e868f0afe3d7215ac345056a341c2098345056a017c6768d1f0b8611f44c68d22856b0d14436841300e6017c02082b507de21243478c1119f6099c23187190dea011e31e804700710fbe34788de868b104c02f834507de1e6c2628f368f371e6c15387bf107231a23cdc7bf18b90fbe03983ef117e131615388391eb50fbe1f782a711da20e47bd43ef80e63cac3cd8f490316212442c84c4868b104c02f8249110e1f840a6825104a60fbc5a5895118b23ce479283eb068a0c523f0c887115623b440487e091571efc3f2888d18c1221e0398887117e23b44558f5c917f3ce479288590316384c1af8db6910f01cc0208849110e23b42bf884b080637c2443c8870a6610f408d846106923cb2443c68f1b691efe1338463132a1efc448479b9b763d2c25487f51fed15e61af8e1e8827104c2bc807910ba24f2246cf250c023ce2209c4130af220fc4c0848c8d0f099c3bf84630d0d104e02f857900f220fc3cd8d831a3e3dec42a8de906be38f40528a1705923f5c44b8413109d21561a4824705663f523cdc83f11c601e441f879b06be1a3c70f88058e8e228425f8f850d0212ea3cdc83f0d1e15fe67d8dc90a66239a0b8c171048d15e62bc857f11b2360c4768ca28aff15e402f8d5b1e9209a43b284e310a915e62bf88e304d215e22bfc8d900be15fc271826906f515fe443837b8d1e3cb20cacce711ca3cba0b8c34306f5017e2bf83f30f36017c3cd8171032a15fc02a88bf0d1e35b460d8d6b1ad211b440248bf80f2015442e89a1117d18ae315829880bf017c0b849d390ba143461049a184de1e1a4a1c68f193d06562bf879b032a05c2182c68f1ac10656182805f80f223fa02ec05d00be0654096827c91ff21744a1430580f2010451e8475060a126403c885d087e14cc54c48e38d1e35a23cdc57f07e6238c2bf879b02b611d402a88d911fe308c4ca82a91b2123fe16a8ac10a9a0aba471c1710afe1e6c47f83f300aa238c3478d5691c7268447186011e6123fe1f980550fee010447f49a18eca238a47fcf3d1ab21d9479c48f18b860b5465282411b151e6e3cd857f07e6015446c857904d20abc2a68d8c91b30b4c1708ac1055d1e6e2bf83f30f36015447187e511b11e6e0b8857f0f360fcc02a826911b3221c2bc479b87e601546ae8cef1ea6292c13188d9003a3d4447284a90566235c299808908b61e6c6de47e18fc224e45a58d268fc3099c3f0875f182d238e62f8d5d04de3d4a443c2690eca33c4443824291b3342479c88931ae915e62bc82428f033cd46b880fd1f2515fe2bf817100f21e022bfc17111fe15fc4ce80b512d21d9c4ca82a91f7a18047b548ad802625822bfc1710afe23fc05a899500e6268446c880900e6265405a88e311e222b464048f1816a01cc2e18d1711e23f02471cd131f7a220447149a199d23d0462d88491e6a22046dc499d8d1e3c9a4c6c4990b6123fe338817091e321247ca88811bb9236646c8d0291c731fc4248dd891b33cd44768f9291a71a3c67a478190ba1e02460c533160d22b62e18c7e8ce31a3c7b48d6301fa3c9a0bdc4db073613ac048820305fa1a240bd867090f31a3c7ab48739ef6359c07e8f2a90ab21547a6487189c2169c3ac4849802e28e23fbc01d12bd05c63fb81711f6a170c424482f856606020b8c3f3105e05c46c1883f1ab5219e15989c484df099c525417185be02d456082df07e6067c7bd80a5201a38f41a9802704de05c2417c2d50b86182c7bd47f78fee20bc02a83f310aa20fc7a6485581fa361a417c7f71f7220bc424cf3f107f01e442e482f81fa35f4404c5b109d61a023fbcfb500aa3f5a3f3c07105fa0a62333cc3f0cce34fa3eec01d07011f5e03588fe8a7701ac29d47d3894227ea3e1c4c7091614a4225466792d2332a311c6230ccd1b4636882848f771bec17b8213109e14544044775816a2a72352c20f06da00940ee842702e2181450a467d804a238a14bc6a5052e217a2c9c59309150a5e3dd86a5052e19f40aa87748daf1bec17b82131216213c28a84f50bfe17e481486d7024e0f6c1b147758bee1a3c69d85b91ce519f63ba87bb0d4a0a5c2fb868f1cea19f43dece5d110a39d2117c49f045d1eee352829705b217dc014868f0d5a39d23bac8c50d491c8e1d588b88d4b0a5c2fb8e7d1d161a943918e8308c240ec0aa8d3e8e470a5c73e85f700521ab474646a5852e394474585f71cc61a947418461207634fc01086fd910a3a32352ce510ae63a3233ec49f0036224461d4331921a1c3210ac21505ea01c414083310fba00321c0c06b135d0ce619c8b0115fa0e022b9c02911090a5e2b986a5052d18fe29390008ae71a9472d44e38df6094c1288353059240a433e8672862b09a423483eb007620fc31f8573062a138a167ce75059e30ea217c0270aba) (ReplayFast.packedGroup 6 0x23ac00f8190801300240ca81bb04ae10942d688e1097e126419c83c907ca0fc443682a709be27042e543f1820e01cc4248f2518b2099c22881c30bbe0fc428b86c11c25145e083801f030e059c274c35304a50f9624c87b6879300240ca8339037612fc47085ad084a095c1e488fd07ca042426f8d0b19e604bc65d43e5897e01cc39d81f9042e137c67983e51975137e153844b0a964044716445183f2085c70983e586b6241a1e4c339032a095c24c81bb097e23842d68009084a01cc020847d0e76085c1bd83e5054e10fc22585330a9640446cb4339832a00240dd84e511a600240ca88e10672041c0398849037613941e482a7132a1d9a1e4c1bb09ca267219cc009032a06ec27288e1084a0ce479a875f1f290ce60ca8257093200240dd84e511c210944ce82a7087e14cc8088ddc832b00240398099032a33141f98cc70dd233320cac0090132065416c833910be0a9c0398041109226543748c4086730a9c80888091b3e100c73b42d98132082e34783c91cb90656004809907e60b62004c20b04ae12640ca80090d1e33cc23e8cfa8417026482b81958d1e065447080090132082c0dd84bf00ee16b4153844b0a960ce469a8e170082114219cc2a704ae126404581cd00ee16b4084894b0391082e03b820b0dd23cb20cac099067206541e4c83f1ce50ce64768d4104cb0a9c35f82d3203626241448265067204720cac0991cb9053e247899280131a3c0ca80090792137c7ab8cf3029e0a9c8088f6089bf01dc2d681bb1eae138405a841d1e491146169820103f22074144441d876a25c430781ca8793010412b81bb0a2201dc2d683c910c6176a1e4c5110c2612f2004c19501320f24736800919860a9c44990111a850f2604c8e6d0132002469d841d00f20f2220ec0990792217473943c99cd21d9473241958d1e0652100c2d3018106560ca8200856b099c5258f60841739ac4708f24840302641008077041634ec7368055083a39da105c07900ee3972100c2b507920804228820b0d46306a228c45119fe09bc6084451854e10744ca8c6e883b03f449c826718d50f26632895b19e90ad604c82b5037612fc4708c571e4e355c67380e50402227405f42b59a760ad47368c3b1986080401380e51cee0b7c05f84bf022d0ad66608c3904ce223473341958132065403b8e6b056a01dc7368cc300aa0a9c8088e76856b01e403b800b1cbe24c403b82b4832b02641af83c9032a123c4bb88f10415065604c8194879309241e4828719e6275c1db43c9828226ac73582570b5a1cec7ab8f25043208044b885b70361065615a85ad0ad2137c6da853303290ad66cd85331986239473a420b9ac608046b6419189d620842d840998d1e02620bcc26d115d048675380551d61026602e8121013201cc75986e91d75048604c805d07e63ad2061cead02c6310a04cc0c30132017475c8eb300ba3aec036804103a231143e286cf1bf9030e02e8d470132017475a8eb300aa3afc12480410fee31141bf8a4a8133030c04c805d02173aec668846111ae3af204cc05d013201e46a38cd11d6a3acc02e80551d7e3ae4124804114960dfc6228a3d1b4a14cc4728ebc81870174759409980ba3a8c6a38cd105a6017e1208ebc80bb107415a81790132067c02f80c300ba37440c58f9e80bb0fbc30e806d049220fc4c08c8d001e005c07a86bb0792017202fc2b502f20fbc04c805f08a201b4085812100da004c3168615033e25a40c881490e49042e0368451021604860e88120821718740cf89690d76042c24c820a898b03d42eb441d8132131415a8099083a017a24bc2d520a9107620e84519e6e3e7c134847b04851076036844e832306440df43ef80da0fbc24984970b4e055a1f7c06d09d20fc40ab841c82f3145c2288099056a017c0bc83ef107e360a1f7c06d10ba14341f788a1014a3f5c16484db053223544274179856a145c228809900da21746f4834903ae091c122829f05320b2405280b502f1145e02f82b50132114428b86011b05145e1a2806d0dd215147a444c5907e3dea228c45101320ad4036885d1ef5114604c84511f3e35cc07e8f3688f70aa47d0445181320ad4036805f089f1ba47bd43ef9c7a251c64643459e6e0b4c5608f9e82f3092413484390f8a38f2090c6e91919026615a8099068a0484347806d10ba0fba090c68f01320ad40908178889b15e4635417980da05e2090c099056a017c41f8121100a35a21a2c68f056a0264036817900be0ad404c844d0a9601b441f83451b911136036812102f321747ae4121808220fc4c08e1f0f8a31aa04cc68f00be05e415a806d0242004c04c862d033e152c22086db089610d425f8517089d05e615a81210132017c03680130c5a385c020896912c230c413384630a0504de56082e11f05026609082b500be04dc23d854b028201b4220824900821b6c225845b097e124c24b8499096212bc2d3843f016614b404c413782420ad402f845100da1ba46b48e1f0d0e251c63540998026258401581910b1604dc1a18099159a0912090c2b500be04840bc844d0989145e3bc8968898b3c944048f610b863d72226c0410a6625a420f844d087905e66e08121056a0924020896902f236d449c88091b9911ee6b0854b00da0924450844b097e124c340888315823ea21a2c53308f5048602f82b5068a))) (q (q (ReplayFast.packedGroup 6 0x2f0c29c8fb70ede26943d540a18b2a129a02ec00900ba02841a482470146030e3478d108147046c15985331f6d02866ea8dd7135a376a02ecf6519ea3d9c6e18027894224d2004c009004e3b7c02e807307e63b443748ec680bb028401380091a9a01740518e51037616b403b84bf07ca3b1a051c5451a99028601380091d710176013800904923aac02e8ee101420fbc31280a31da23b7c0bd8ee30d0619dc0618c4b04fe11a413682231255030e7688079002e003c4b640a387e6028600480271d563b1c013800901423b4476f846101461b8425d40a38012009c0508ed110363b7a050c009004e3b7c02e8d4d09aa3b1c771804105be1fdc0b18c4a80bb009c0048ec70012009c76f80a1004e002402e83f31a990176004802719b23b7c0bc8c4b00ba0286768809988c211f4155844680bb009c00484d5003a3b8c08b82df08d63b82013c009004e028405181bb04ae16b421284bf09ca126404c805d012a030c7d18fa1092e3e7a061c0c308fa3f5c0978e3c81873ed42cf8fb680bb02640518027084a002402e8fa30b863e7a02ec099014606ec12b8499004e139421280a100e60174004814d08fa22440b68c8d1a3e030c424840308bd05367da85c31f71030e2018d95025e37b204cc027014602640048f37004e028c0dd84e50132095c0048f3f093219ea051c05d001239f4050802700e6017400480a31cc61c9c13280b1107601047478e8b0e22199a051c05d0012030a050c027001205347ad81bb04ae13947b38499137102662d682570376028c4704027813201740048249004e34fc12b80a1093235cc16787d11af90b3e12484d50082361c3fb83c70e32307a013c00900ba0264124802701420d14004805d0132009c1678041037612fc2d6806d07910b3e12b8499037612fc12480a1059e19ec79f42cf9e96092426a8f4d078e41547a4402780da39f413284d500821fdc0138e8e856b1b1c7be42659d0608363748e8a8133002404c826511c23d6c79b82b5108a328c106811c856b002404c8d070012026413288e111263cda04cc0090132099412b88e109320ad443982cf08fa360c16980a5112632f2167c0090132099447082b5059e35f442284d52022361a167c1bb0b5a12fc03b83e4856b3cac70a835b15163d22132c05d00120ad466582651a7d0ad602e80091cc6030e41f8e8a8133002404c80c304ae01dc470849908fa22447a4887302db347c646840306be37a2061c05d0012030c02e8009029a332c7318e8d00f226041598c3f06be227c6ce414d80ba00247384099801202640dd82570b5a01dc47081090a22053419584bd0bbe07241ca816d051325ac6c2416d85a60a220a6cd5b1e7e13547a687651e91030e69f889319950266004805d1d0634fc26a8e8f05be2b04745402784de30fa004c009013206ec12b85ad0932009c061816d084a0254051814d1d4a3acc766812f1bfd05360208969029905b6013800901320924050816d1d4a352475982d3014a37fc18e8c4702c63b220b6c68f004e02640b680c3037612fc0e2c7471bf905b600480990186009c12b8499063a0536347812191223112061c027013206ec2288027018604847618d491d6637fc02a8a171d99048634780270132092400480a1057a01046a38eb505a61fdc0908c4481871a3c061800901320c740138d47188a0b4c090c1631d75030e0048099063a092405080271a8a048416f80c2804f002404c8257037612fc2d68027029a10940b680a311fa1a3c7af8f6105aa41547ae40a3876a25c40d880d5014607120b6c25709320104448847d12d21e1a0a6c257093206ec25f8249014205340b6868f031b1d1c70b416d82da1a3c23e8d690e8e1b1c710416d88fa0dea0a6c24901420c740a688fd0d1e104c6b0414d84ae126444883b304ae1264347889118361b1c6364027801202640dd802709ca21e40dd84e5084a01044b4820b133a1a3c63286a31ed90256420809f0b95009e004809900da009c04a814d10f201543ba868f1ac20ad4631414d849202840dd85ad008219c402a84e10fee11e40a6868f04ce406c69587771ad105363478c1b18d61d9463740958492002404c80a1012a23f2050c5ad03760ed44b8891f0d8a1b7c334830c812b026412b849900120104105899d0fee0ecc4bd837a804f002404c8257037612fc2d6807b04920c74084820b04fe0b3c0138781029a01540ad879f061227f444185610142025404f8915122e243c3ef88690e120a94154850f0f1a08046bb4027859e0424105831d04ae12642d681bb00da092419c805502b61e7c0138553061227f40508095013e0cdc0e480e9031a05b41c582d886731d9c133901b12f635fa167c10904160c7412b8499037616b40368249059e1f9402a815b0f3e009c2a9830913fa028404a809f066e0724074818d09d205b216cc43b087e116c2968584859f042479a89351b72004c0f08757038605644d186c28417095c36980a30361026604c88c50132002416c885f041601044b4868f059d0b6616c809911b2277a0cace6d00aa39da004c0090672065412b868f09321c547594339867200241f881bb08a313943dc43f18672002404c83f31c990ce619c8009032a06ec2d6868f097e01dc6a38eb307cb01041e4c2d3051e203c10043398012065447082bc832b026400488c48323) (ReplayFast.packedGroup 6 0xed44b881b1053e1a3c0c5889f1ba1062e00987b51022161c2d5860f0f3e18cc2454131815a0b6479b40ad801200cc14b80ff026e1afc0eb868f015a06c438b829f1faa127c123843b087e0d241a3856b026213da056c68f0a921a3c034818b068636ec00981e10e9e14b421f8499015a0a7c12182691e91075e34782650e2e3f120c5c6bf048e075c14f818b207636ec161849904aa10fa0c5c06918ba2a7479f417f869a18ba07fc137056a04dc07f817f03160d240048033052e0b7412382cd053e06c411442dd8f1e3ce216cc68f026d0b3e0fc87f2859b1284123843f053e0acc29981b11e9505fe09b80ff06920024019829702fe224c3718d1c82ff0d24371824702fe3d1207fc0ff058f04dc15ac2d3051e0cfc4c440ff826e0024019829701fe08a438b868f1a3d08a63008cee83b7323451e8fb481ff08a409b800900660a5c35f80ff01160ad40d8871703b60a7c2a384a102e2004464a42b5801200cc14b813701fe3cec35f84a1087610fc22d82550d1e3d2479f885915b63852045c4a30566193c18b808a85570d0c0b9835c84ab25442b584c90f2e117424285e30a4616f42ce8b75203d03fe132807503621c5c0ed829f0486098c64280ff147a38dc7d882551f8909963478f4284ab0d6c12a42298452099465583e712ed09960048033052e1c5c6584229912608a20edc1b1053e26520a9c2a7094206dc123808b087e10ec2de834703b615ac0a98538845304dc0048033052e103c38b868f1bd1077e3da81df1021081e1da89710f6a20442d584070451077e2d5860e826f00240198297026e35a40ef87171aad077e09b8d6b0b3e35a20e9c6fb0dca049a09bc00900660a5c09b82690e2e074c0ef901b0e2e3caa0efc26920361c5c1348f2f03be1bec56082c9109e19cc28a88d50d120cd479289371b6a090c40184dc83bf22740ef8f30826f3dec7c180091ee600cc14b8249026e3cb41da897103620c8c13286fb0db23d741f189371fe20b1c1038dc90a5a0d343a742659f0a20ac03a83b512e21ae40d842558a961e72019c0b5006508c6300868f1b0508061348595048a122c1218ac104a608c41e582dd059a195c1b8863b0c7a1c1c2b8899883ab1a3c6c041a79ec2066e3568f8882f30c146b9417784ce0f620b6c6fb114a213a05fc45b15c9023663187dd19e501763478f588067002402e816d006636046b3808d1b0e138c1348d82811b2a4c54b84c713f63fbc223848b0aca14142c785890a9e21646c1403380ba00240b6808d099211043cb81790a86066c01986fb20521c3c1a982550592213c33985150d2213d42fc8640806740ec22d87970aca13240d380331fae02fc16f900d13620cec123403384921e943b2885d031632440018ded0066216472040bf9fae0b7c3a0865f017e163c2c48176834f3dfc3b28f7a83371afc7a481d520761e5c2b284c91e9a277444a82df018219842828589072d05e6169848b0402069c147408d833e3f141348f7102f21b040cd84e3011905b602e800904ca05b434787c31ad207546b642898572026a132c05d11ba0992137cf6103aa3d72132c00903361a3c111408d9f9e2f6471c826915162174560818b048a0d541ac82c9062a37941a1808d1911088e7b98f7703ab09a4271419b89a60b7c450826f0eca403422580c1190a066c71b41d381fa3ca20cdc3530a8607e453c414d8a0a066a055c5250879017602e80ab03a6360c0ea814d1ab507560e980ab1ace0e7414441d3815601740e9806b033e21747da8f7b153a02846468a4b0bd23f5c6f4842f0e2638f20e9c17b05a6182c15a413785a604da0bdcf2b0c023d220bccfc501fa3d0a055c05d01561f540bc806b153a274a0bcc64502f20aa44258417048505e66ae86011aad02ae02e8009015601ac42e817910ba0abc4d688fe82f31a3c7b940ab801205e405589ad0d8e1232055c17b05a62b04055417b9ea21804797417982f21b1c7a286011e5105e67a380fd1f990536035885c827b1a3c794413b9eae028e4d68f6a81430924133843880bb002402e80a11a0e3e8444682691f3d02860508d051942165424584bf099e342c684841115810286050831306e502867cd888d04d23e6202ec05d00120284051813d194629bc68d8a731a42127c21f843b0a5a116c2b58489090e163c2c484bf09821e2c2658455029a1be42298001068632f42a182e3027504f60048307135a0ac2051c0a100ba028c250813d02f236141598995183e00440b84179827a128421f84a10876116c08686bf0492074c7ea817b0c1a05e464741d3894210ec2b582b309ee091c1e7813082f73df47ea88591c7d04f62508508819b033451e40a3814200244de82b3117a2394477888d048e14b40e68269068604f40088c84814302840518caf19f2062c68f40a380121afc0bd84a1087e10ec2b580a30f563fe415988ef0912192c28085e5156e13dc0ea81d314c1028e6f580a31ef905ee7b88ddf0147062c42a40a18012028405189ad036e0ac2051c0a3060d05b63478d648147028c15984a9111a3fdc1348de08147378c4608f74814300242ca83070b2a149c21f88e51bc62c1c190405d80ba002405080a31a2206dc7d7414d83ae1b8c23840a38146343c4d68d14814706dc25340a1801204340508d111afa3ebc250858f0b1210fc21d856b177e)) (q (ReplayFast.packedGroup 6 0x1eac2518241016e26fa116c61509f1088e37d8328820b0da408240ad820e02b2100c287065507de192845883eb01a434e41db8832102a0e9c39103e906fe08386c28317181c0fb40c9800203220b4c1071021041608284d682831d047b040ff8c2e19fa065c033019602d407f8ebf05aa1c44622884d025b017c66840ff8046002443284f1103e409c2bb82c9051e0e54116826a819702940198eb504023aca023c26d08da271c0238162814b00cc0528ec71dc2271c24f88371895024e06584f1103e01c417e80230cde036c14c851f0096024c59240bf80663b1a055c0b512d102960198ed11d8e1184050c43b093e3b8202dc68f1a9900ce0c58009006602ac7e240338446016c01981bf01fe062c09680ab1e9225c41648251014a098c05080bf1c79016e0048297044606fc22080ff031602ac019824917c23d2405a81d302820cdc7cf8fd700b605a20e9c0ab025a062c0df822300120a5c07f8f490066076c05a8e3d014a1b0416480a1047e074c00883b11f3e20641668d1e844706fc07f818b025a02ac01980091bd23d241a481db0f1e0a5a0edc07117c2076c19b8fd705fa405414c41db86b609520e9c071053906fe0c580ab00663ed4011815d9faa1ab47cf40ff831602ac0048fc5001204b40df824b052e088c08380330882062c05581d31c7a007c7cf80ff1a3e057400981e104c6028445b84c508ed074e1ad812f014a1b047eb82c903a60e543358340837f088c0df8107006601bc0c580ab1f6a076c378895b1a3d088e0c5812d015625346f441bf801204b412582968317180409641698142138a096c12d015600247b88f7b1eb611f409dc49f1ef904b609d812d015600cc7b38f7f103e116c7be89451eb5054e18a8cf4827704ec2e1813b015600cc0b48f2a827702ac7bd412d815600247b840ab816a013a02dc0ab0026007c03880f50306016c0968153071a04ea055c01100e2060c0c5812d0155062e0c1801108ee148430e85770af609ec34c416980e2217209dc183037e0fd42c5404f8d1e013a055c27d03ea0e1c32e404f806602ac038885d0066013c0048f731eba04ec0b48f690a9624fc0664169806600247b9813b19f61bc46e48937055d04ee35f84a1087e14cc7c182b306261a8447740cd99f625a463540ab815603344dd82a91ebe013c545835704d209144dd8ac105a20aa415282a111da170c01986cf19fa05a418b813a82d31b3c4dd829f0a661ddc21f843d0932116c04b8c65103e31ba09dc34b15622ab43a640cd8156013c0198f250d9e3c9c0668ce706721bc43bb8db4819b26ec1598f2e815702ac7ae822f1f0502ae01980091eb23ca47b988ed015633dc7b282dd0de21ddc6e2404f819a04ec38b8009009e04ec1118297031605a2111cf5904032644219413b80660334038804f00123dcc70f8f5d03160a5c1da89710362085c0e082c905f20ba41f0809b0e3231ac0c4836512e9033602780cd02761f0c1374169840209ba09dc13b04d203340278033001201840c582970b1a2a2c2a183530e6e138c711413b819a013c7ae830719f604ec1908c6a827725a401940cd809e02ae0048f290462088a046c0ab0891013e01980cd02760c340278cb9058e0d1a027c03300e2008c006833f058e02342ae8adb084e2c0c027892f02d20d941b580d5082a0a6441a828919f90cfe01980091ee63d6416e8cf70de21ddc19f430d806601c4004830d1c36385c25082c7186228f449a8d92861b00cc0388023001a002418682690aba2b6c2138b03009e05a406a8299053e090a163c2c700650c367b98f5d085a18fc7c1413b819a00247b48f650e2e04ec14b4229876a0a5a066c0330452033401980090a660c344c28345085a387c65c8777068f213461843458a6626140198f6919ea1ddc18ac96918c90c3670d842d1ec9033601980cd04533d747928f571c2e13bc2e18f60819b0c540198009068a0d1c066802d04ce0d5401186f1169632e42ae84ef160633fc26b8229042e0a5a066c033068e0d64378835d04d22d2c65c8c110aba0c34066435d889a31ac70f806f01990d66019834706ab3da470c88ed0bea33d21a3ce111e4e2b6c378845b1386339a1a2cdc91b8636d46c984ef0b86373219cc2e318ad0c5619c803300120c5419fc0091b890ce601980091b8a0cfc0378338867f386c7b280cd18cd0ce67b28a3d18cd0b7616e8c66866f131c4fd8fef0916111c28285e30b1215942a787090e06196a19ac0411e6d095612a834083bf077c7bf4323830e09ea141c68f19050576141815c8643118c2248525083d05760f0823b00de085c0ae81c301f2169428b80b2862f0aa424786f11ed50c567948f650de2256c67b430d830609ea11dc06f0b56087c0e140bf842e148405f823a861314b43fc4307894210fc29381b6860b3d9c4268cf885c73c9c4268ce685bf213468d42dd99ee21347b242d9854e0b3625081708497182c1ec8839049608fc48e42c780e2143215ac4a1015d095603883950f42261c14e42318a9a3dd2114c5950d46318c0db8c1083bf14cc6e6418b8b2a062c28484370e89075e15984a902e1062e245852b088610f20a9c5f3104e1c12019c0b5006504de2a5879682631a3c6964033826e00cc11840ff88061a3c0a940ad876a077c4b84033858e0024019829701fe04dc05689730262) (q (ReplayFast.packedGroup 6 0x78a16eccf31ac202dc7af42c799a215cc67e4181854e264a013c005052e032c02c8027030108563458d6e804f01d4031801d010600c477c8cdf004e36ba0f4c9371b9d060600e8005052e020c02c8f25056a339a065c0591dfe3d6c02c80051ce200740658cf90082020a065c0591d72032c39e8f2a8197128402c8eb9000a39c42898f7f1ef6219c7be4059805a016434780ca80b31a3c002802d0bee3c647cb8ed700b23d0c0c08fc9003a1a347e58475102610c4375896e8303007402080831a360a9c7e281811f8d01667cb8041006100b634781e900b201040168215014a09bc44488ed10c109be3468d24842b001400e8083052d07a634781e9111208540f4802d04de01d4346885d1dc909be0f4856c842b07a4002862283d300b40a0c68f0149016602c80f38d1a1a3c7d24059805a00cc4cb40518d1a3c8a018c1b9006100b6347802c8063007403a80f304f209ba016c0b5000a01644268297006200b46718db11d3e0d2412382b31e3d00b605a801d00de00340da884d016211d40aa8057133e0bfc4a482dd042a11cc028804b0166202c164802d19b23aac078c2411dc100b62dd83c3005a05040f484a30fea12dc16086ef12ae255448887ed0a1e0c7c0788721211e1a34373421582aa02d400e884d08aa12fc10a8ec70e56336210ac01d08aa12fc0a087ab03d31cf47a54059816a007414b808300b23b1c15a8cd880b3007405a808300b23c2415a8ce280b3007405a8083042a01640f4807501e609be0b582770c1e1f24248405985f60db402c892e842b007405a808308aa2b6c0f4807501e605ac3e4827683d300740a082b50e7a3cda0a0cced0ae60ac205fce9f1d56144c7714005828200140f48efd017e3adc027cf590082013c35541e9800a050475b800502823d6400e804103d20e0467b8f75056612a44468f73138a098c3f18f7683d305040028eb70282001400e8f29036f22147ba41619d52296c76d41418d1e02fe00280bf1e32032c7b840bf817e00147b88ed7003a1a347e588cf019b3f1c4428f42817f00147b88f971f9202fc22d8041003a3b5c7e380cd1e860e0448140cd8e6a235c16f8d80817f02fc78c80cb8d1a3f2c0198ed6817f007422b854308aa12fc0cf80bf1e8605546c0826f0d4a38d205fc39d1dae25ac7e340a5814a00cc76f4005828202fc0658057000a0584020884d01990596019874282c33be409cc3171d6500160a080cb00ae02fc0cf8f5b1ef63bfc00281b7014a165a002c86509e20074220830519f2002c00287eb01ea15640b040cb862602fc0a0832b01960104426819f008603362ca80cd036e3342066c595019a1a2c01981b71a0103360db8cde8087010c00e828110860854028816515bd032e19580bf03d2032c75f8f05006618e2065c141017e0c4c19581e9058e01044268595003a00b4066868b019503360db80cc819704e474b80cb1d8104e609c848f0b86260c78142c79d463bbc019860283d302fc0a08313065601044268595003a267c4a482e303d206dc67f41e9817e0504020884d0b2a0b1c16084b703d23af4668849f0cee12b20f4c57303d10b8e0208595088206dc171432b817e0cac79583131d7205042208f7b06723bfc1348f7d00820cda19cc44105023df40208263066f2234182432b817e3dfc75c8f7b0652170c77f43298ae63df2192cb4b04c6262c4054313817e3d6c0a08eb3062606e41924313817e3acc7ad8313064b3be418bc03300fd0c4e0a0899f017e3c947598f61033e00747ae894905fe1a947af82a90cee08144868818840b275416084b712a902fe3478205003a02fc34686ad1e3e3f540528fdc817f02fc44542058282067c00e8057027206d417f86a5044e0814020884d042a12dc1898315062e080441c431785823aac7a5849f0cee1fd44aa43159dbe3f542b98f4886273b8c7ed85731e9908164bf8ec6828305041028313062a1a2c4d68f8a862b00743568f7c862708140a0868f0d1a00743568fdc840b05040cdc145111d050600e814103360814135868f05f326b475e426b9d3e029476f42058066081434786ad1e05081601986ad1e3d066e0a0801d0336081434786ad1d79081600e81d98d5a3b820cdc19f0d4a050400e81d90d1e16540cd826b072a0c341898bc50c8a15cc6ab419b8b2a1a3c00e819b00821a3c00e8d6d1ad235ac24f85730cee355c32683810566250a0cdc741033507660a0819f0d4a11d400e81d9102610c413586eb072a0c34320858705f215cc17741d9833e1a9400e86ad008200747ed8e3f1b0a133c2858f4b015e0e0410241418fb600cc0a088d1017d05060cf801d062a1a3c2ca8d6102821bec3dd870d04d607647924315803a35cc7ad8fa1062a3e8c37d87bb0e1a044479b43159f3e007426790550e6a0b2479b880b016a0e04131888d1a0d0c361d8830c862738442b98e20861b0bdc39142f99ab62f1470a42ef9c7e2f146c240bf817e3c22174c9d10e710b761b1823914e90b4615682b31d290b3625c80d6858f3e0c2b98eba81030204057422d805208b449442a584da292a144c079147900060008289022d0a6614c8f24854309cc236850285330edc6794289916a043a13ec39f0f6509be359892d00c909564d98a7507da2822116cb03045a27da125c4cf079908fe21186288463026c17788b8816f) (ReplayFast.packedGroup 6 0x59c0048e9e838b01f41f981c51d72369475b8eb30a663af47f88eb2838b01f41f9819d8d1e059a03ec01900f90626010821706da15bc32a819c82cf00b476b412192ca08d452740cb802a205c6a48c47101a334a03ec12b1d6900660ec80b50032032c6a687db09a601f2065c0190fb61a3c40a8d4680330064065812102ce3b5c0aa826a82cf00240aa8e9e8243226c065c7db0032032c3478eb7098e19240e28eb7098e04843d18e488243007c10b897104ee050c1b281671d7a062424f812081970064347815501950af630e86150b5d0ab61b6820f05f600944d986d10c3109fe10588e08033039c00c427d8d1a3afa0b0c49f19b5034e40080c08033076406980191d8e058476b8eb904fa006c4af8cd91dbe2334770401980321f6c347826d9bfa1b3c75d405f83760354094401980be3b1c75580d31d720064728826d073a09fc7f58e9e84ff1f1466c820f059203c200cc05f1d8e0064136ced702c3131c03ed0071dbd006602f8eb91d56006474f800905aa01f4772401981a6006402682b680bf1f0c15e85ed01a61f143478cd10d163b040048e97041e0b2402f404d80320db410782fb02c226cc0268367042e0c2a0b0c36d05f601344ba412980ee095c2d6873a81a7034c7668ee306423132069c2eb01a61f6c41484b481a7034c0b087db02523b5c62487b11c0504a60948c4b1ca2118c05f84471a9a12fc039826d1d3e00242e08ee484db008475c860b0592036c12e80e314190586069827f1d8a312414b8463017e11246a58543003e09b474e81611d6d09fe15682cb04fe0b2c3c484630892150c163802504d90b2e6a48e4b14323aca156c2ad1ca23ae43058a5b0592083c74f42ad8fb61e2415682c78d1e392474b80090b823b02156c93f0a86118c00f826d86da159c17d40d39392034c136427f989609ec6a6426d84da1f6a13ece9f00122182136c1291d72312c2318447097e06ec0bb41298f12118c36d868f1bf9034e069812904da09f400483a084fb1f6c25f827c84db06ec13f412980ee110401282b702520ab425f826d04ae16b4257809f0c6a13ea136c26d04fb1dfc6278c1904fa3112156c1bb030d04a601282b700ee110400a827f0376095c2d6851109f6086c2ff81c30252248213fc26d02ee31146a3827b88c602fa136ceb31d9e09f46a440d381a6025444d80d3012a19620c3c6591135025612b85ad0129034e4208015003e085c03b8187136a034c4ff851d0925061e42084bf0896150c13d8129030e1a5453242058a3a1d8c06941dd900603140b441d98b9e3afa0bbc68d02ed06de760868b1d7105de3478ee482bb3adc09cceb901973a5c0048648817f134c22340b1934e1122040c1dd15b615741b6863680631a3c016c01d005a0294430402d803a018c74f802d03723532016c483005a007474f80631d8e0104143803100ea02fc13c808101621d0411685870d1a155c20e8ee4803b00740bb8483005a092409c401d803a3c74241802d18aa018c143868d1e4602d40188793036100760db801d0195027604e817d0381032e03180cb0372360a065c1b91ae6271c065401d836e00a4031801d02ba01d4346827112660a7c0d880f31bde205c3e689c70026348200ec063050e120c00e8041006106de241802d0052323c3568c76836709cc31e408180c60a1c241851311d200c2031c0631d8e018c241802d1896020466c84a102f725ec76f408180c63b1c0318483005a312c755807b01023a7c0238ede8103018c763802903b1018e040817b02ee018c784417b890600b409cc68d036d020609c817b0366020419285731a41020601480690eae08141a4888500523e8413c80811c7d08162b98dea836705ec241802d0ae6323a0bdcf371e96120c0168c5d093e25ec7a44165817a0b3c2454139890600b414b813902ca3aac1ce8e9f1896120c76f827f014a09b448481a502f5059609c8483052e00b40b2839d0d1a06dc0bb81b2836f31540198c92836725ac78f417b877e249a0b2c17b1de504e60b28041066a04e47634165805205940ec8ec682cb120c1248031027215cc0148325090600b414b839d191e2fa45f68d210d4a38fc30580af0592126c4058a0b04c60d4c2f48deb0de20c546c282ef03320c643594139805222147d0404f8d4a3812018c005003a00c40278c5500c73c7c4e38f1c809f00a4027806303b1032e0aa8d8480c700a405786ad094200a469086a5026638fc15782091bd5013e01486ad191d00c677980290d5a3d2a00ec297000a31dc3ed8f091e6e03cc35281551f3e38a46b987bb07d608b419d81b2800b016402b8f711d6e013c05a805900ae0014794801d1d6e06dc77e400580b2015c75b8f71000a013c77e4005800a015c01885f680af009c02c805700c6010409c406380b2015c0208f5a80af001402c8297004e015c00e8139056a0074041816519a1015e00e80831ef63ae467c8269111a3df2013c0b5000a0a5c0658059059601bc031802700ae0ab2013c005052e0b2c0378063004e007404180cb00b20814156cef91b5e14cc7f88f02840b0a1c02c801d133e252416383251d7e3aec75e8677055a0812165c027003a001414b80830196016416e8b49168a354474b8cdf054e2d2c12383b7051a0de416582d7078a1d543a8868b074d0b7600e808305ba0ad416341e38306))))) (q (q (q (ReplayFast.packedGroup 6 0x16b40dd8257158a126425e81e50386172c0fc80d504c20d4c078843f08fa14940a88e1e80bf1d2401080150f7a267c03980210b5a04a402f821d104622e4074813f0db9019e3a480490411003e05a800e809b013c7714043809e3bb2007c00f009a019c03786f100fa061c021829700fe023c1d180d9005a1bcc67c408f9e5600b47a1407f9f9600b47c0407d80fe01be026800f004201bc03881331086048c140406f830e013403380ed052e003c037807d0ada023c3f4407d80fa3d3a076c067009a003c3a48049034a05543a4801100421784076888f046a1a3467c81e718d103b601085e11e9e3a4403ecd25054e20e47c04067809a019c076800f0de200140a6807100f9010e038804300fb210c03e828081db019c03fc00f009a0482033c23d028a071402680f5123224ec01083031046093400782ff163201fc0338013103207dc1b181eb069e0f4203fc68f00fe03b2091c84900fb0a54091807105ea008431384b9133601f4423420980321ee207ac23d0d16071402680f5052d07163a4800f0022004c0a2868b047a1a3c6808c710e663e2a090c82500e61394008812080df00842f0404d82aa0134007806f0de207140b382091e560c9467c4209805a1cba0b3c1671d7107163c8806e836b0b3c7ec406f801e01bc424804d038a003c01081b51ece3dc46348f5b08c61d5c0ffcf5b138633e20dac1ff009a06d20ffc04d10c10716026800f004201bc3ab8849038a3d9c6348f5b19f2079e3998f7c838b01343a48049034a06d600780210eae1a347a787271a49069600c8ed0809b003c037804d147a1bc40d287950502098c34781b5038a1aac3458c711a0214d47c341c599e622347af41b59d6631146688eb70a6a3aea0d2c00f009a1bc40a6c68f0d163b0479983251a010136007806f1092013203fc01100fe192434586311a020b647bc40f1920e385a026c23d0d1e013403f80ed8d1638943d88c70809b085c02640d7843e16ba058c3b907aa1082026c20f05f619541768284809700c4013c68f0e5d003e0aa80b1009a02c42b68027077e003c05880210d4a012c0028297034a065c078802d1f0231a42408e1d074603b2025c2ff0d4a06d4113882500e61394172804b12c9009e0588027009b05346f74027801e01bc7ff80b10ca6092406b8483005a009c75c8c69009a38747bd8209111d035e05880d701e1068e7be82d71ef502c6058868f0c62008434588851f1504b661a83eb1c6d03de64383eb1f99012e025812081af1e4400740b1801e194c02785e6801f003c163823d001f035c2b680b101ae003c14b81a5113603dc49d8b1906a604b4078814d0b320e8c1df80210d1a023c67c8e1d12d2065c0768c68825b37bc7c08349123903de09680f6829b1a346e3412d81e216643468ffd1efd03de7ef8fcb1f020e743798d251f4a20a44b48c9281af18c4010800f01620a5c32c80f71276246458c835304c61a2c06b868f17422e74712854b0e3e1b6c0a881ff0a1222145a5814c81ef02c400782970d1603d606b868f0ec23e3206bc68f1ef1014e318856c801f003c2b68631001f061c029893b1232098c06b899f16320d8c0e280f71696090c3468cf9053e03d400781e681af014c48c8263030e02c458c80d702f603dc3468dc718d21aa47ad40f79bde17a47c040d792760d4c0108303104601bc12781a3059a152c0a881f9124a035c25f80f7025a122a127c93b06a62464181806f00420b342a5824e859b1a2c3478e24849f05440fc82cd1249014e0c380b100a6093c07882dd0d1a3dfc263868d088e272c7ad42dd9fbe37bc7c084c70692121c201824709321cb4692424f80a602c407881890d1a3dfc634823990523d6a0c4cfdf1f4a20a464940f19f9603663468f7080a702c40e282ff00de008410b818906da0bec026856f0472014c2ad80d909e61e6428885af0c2203c20d1c68b034504b62c3812c8347322c7ce87af1bcd02c605881a3058d08d63468f66834708f4058c0b10ada068c3a48049003202c4010862311120b74127895f0d1a08d2127cfdd10963e02058c6310e92012400c868b00421a3c7c381c51ec60db4230891301620a9c638895f1a01023e153808e83471d2402481a3049e18e40d182df8d1e093a024c07309d60c0c02485b085bb0b3c3468f7d05af250463442cf992625047ee41a383460b2e11e82c79ece1a347dd423d8d1e1ada0d1c1a300e607144598888844b089425e8492846b3dec7ad8f7d03b3233467c41c58d1e1a2c7b18e250d9e3e1a0d1c6510e920136026818882f7241470e413f87b6253a024c02101b6012412e412d8396141c0e140f1842e01bc27e813f0385013e328804e8197006c4af407d8c2e089a027c187019601f4002800901e20e84002807907e6043c0d182c9097e04b47638d4d008209fc7288065009d04b60028079034612fc08782c907e61a3c6a38eb3008209fc72480650d4a37f2078c07d019600141f9812d1d563b1c6a6804105b61fdc0788cd8825b00141f9868f1a8e3a8c75982db00821fdc09640cb846a05ec0e2807d030e07640ce8079021e068c16482e7097e032c0adc15b0be6154405a8363047909ae014891b066625220bdc1c500fa061c0ce817b0d1e3aac7288a191a9905ee12b84990fb61a3c0bd8c4a846b3ae46d28c451d661ddc75d41d98d1e) (ReplayFast.packedGroup 6 0xa411f87d90102057c34781971c2a3d247a68f4b02ea19dc418402f805e00a402c8011022e043c0328475030605aa081c029022e1364087887108ea05ac2d083750165030e0e788ee80cb043c1738029008a01e40ad801480b300bc008805900620d24061405980b2019401883eb0f51030e3478dde80cb00c4141402f802200bc1cc83490d1e31f41f58fb4805f00bc3eb80c2805f00bc1fb827f07321a3c08188ef1f6d00be1fb801b005e0a5c4b881b1076a0bdc173829f02d609dc376887502de2a4412f402f829600bc1a4811b0a663fe47db402f8d1e375a008c011005e0194014868f011e22b46764065802214bc017c02f0d1e019206cc513036225c430d822d02fa09da032c029026600b468d8ca310e2043c08b827f140e0b2425f8ccb00ca041465e402f805e1a3c7c88d1118fa004c06c8faf12c20a847da40d981b2127c7db402f8d1e1fc46884011805e004409a8c591e760acc4998f38826b1a3c6ad8c5d011705347a540358d1e023a008c02f113200bc347801103ae3d2a017c02f011600a405d8165026a00d402a810f022e09fc02282c9097e04f46bc8d7720aa35d209ec029022e12fc08782c90002203461e4135817600a409a827f008a061c3a9868f1b0604f46c241878052045c25f810f0592000440681718d1e30fa09ac1d5017604d20b2c165006a21c4087827f140e25f40148117097e043c164880d020a30ca01acc751f3600d47cc416582ca21c4087827f140e05c434781051a7105c60148117097e043c164880d0d1e05c2082c10f05ce0bcc01481170caa041404d855303070eac37685a10db905c60148081186d05960ea813585061f343d440bb85120012045c08b026a35c47c7807904fe0ef473d8c7303f6039405e80bb097e0b2444b413582ca168c347813482cb006c0088045029504f623688d6826b31f43e68fb48117022c09a827f0279053625489ee827b1a3c1568e32826b38c417d8263111a3eca045c01b00220114718820f06da060c1b082f30c321a7c01f808a805f00c4017412980521bec17b81350fc5022e008818306c207f482d402f805e0fdc241810d0d7e04a414b897103620bdc14f813d029a30740458535055d053603a83bc827b128446d8171002204f2094c4a10d1e35f40fd87311f721bec10984bf017a121463e8587061a1b7a017c5a3090604a47c88e27004a231c1078f9505e6133c3ad829700ea06c41da802f02ca31cc00881e302d504a624184a102520a5c03a897103620bdc14f88db077a04f63988c808253067c0948025041e0db417d82e70c320e440c1828482531a3c719412189520482091c435088d03b64998f5c81ab118c4e1407d809e3b52010c2170381003e010800f07e601f47e3802d1ef901f600783f30042059c0dc807d011d01767cb802d1eb50086010805d00820dca02ec021001e06e418d800f00420354192805d0de20a8a02ec00f07e60084002805d0d1e31b46e587771f0501761b9802181aa003c010805d0d5a06e41f9807d0279017602e80ed001e06e40188f2481db008444280d480bb003c1f9805c81ab1ca406a87db093e0084057800e81ab003c1f985ec801f055400740978552193a007c0b5001d012600c8ea6801f01242ee800e809303b40d28049012e3ee479f8faf1f223edc154849f138a3ed204bc0ed0092025c7a18f371e96127c33d4097809203b40d28021024604fc04b8fa1098e401c7ea4097804204a4263814d0e16121c24c80d5012e267c2c082be829b341c3858d20825304a409fc8851fb504a644287d31f41048e01080f5910a3f1a078ca43148e1d72076c00f0bba1a3c078802101da3c9c4428f6a81db1a3c078804901da03d47978f25093e048623e8f2c81eb00843e188851f1103c600c8eb481db3adc794807d1ee9027e13182fa80bf127c44840498e92012402f81a5013e3d9c7958f7d1ef6068c4b481d91eb5027e3a4804900be069404f8f3f1f6e00847c8885b1bae17840088d1118fa12a406cc97b1f69027e3a4804900be06943a48021013e178400880d91e9631743fa89331e91036604f80210bc208043a480110042178406c8c8f12663f5206cc0d501b2118449988d71829036664687331a3d035663b89411f3d027e010809f1b763cdc7a58f4908c2235c676895f04e2317204fc09f12d2080412383491ba237ac65788cd1bd1027e3a4800f002a027c6f58c2b128237a204fc073013e22c442d86e91fa9027e0398749004216b40dd8257013e070c06a825d00cf098c2f4405f80ce1d24024805f0d1e3c9c7b68f5701b2054c7b589411ed103661538f6b095227147b4407f813e072202fc0670d1e017c010895f0e92004c04a807f1b6a1ebc62b407f80e6008403f40959e4a01be6318f5f12823d7202fc68f00ce1d24039802100be00440378ce718ae3cbc3998f2480df01bc03fc6e9110a3e0a037c1ef19e5017e160868f00be019c0378db519ce3cbc4408f2480df1d2400a899f001e01240378021091e244c03e8f830d9e0db4710407d80422212037c48f033e3d846e08f5f19e6073c7ae86850cee21dc0f9849d099a07c202fc0670d1e003c02f802112be01bc72e8c3b1cea2504739406f8042257c3a480730b5a06ec12b80950932027c0e181f901aa09841a989071862224470b405f80be00843de80730042)) (q (ReplayFast.packedGroup 6 0x276000809d00160434467868f1f9232445f88bf51f4613242318891083e111424d83190915027600080bf013a118c3478c83112a127c647409d89a61a3c36540818002020403c868f1ae61ba46c1408181020002047c08f0a8e1dfc1e9408f8d1e019a040c079023e020434780899fae1ba47d1408180f2134c05f868f00ce3e7c2318c8c80cf1e943748c7680171a34005405d89921daa005c001001601746998c2f00ce047c3f1806b04c632d44468df480cf37dc26987a51be5017602e80670fc501761a4800b00ba30941f58d8e80bb002c000804d052e0d242f4826304ba097c164835306820db402e88f9107a391a02ecfd30a8238ea005c00b0262002c000868f0692091413182fb00b901361a4804c80bb307c69c874b1b05002e00587e30d9a0e1c008c6fb12160a12005c68f0002002c0088349013e0912008c01100021a3c02e8ddf1bda30ac4148dd080230d24000868f00ba091c122801104c601ac12e825f05ce0a4c1b186ed0dba161c4ee80f7062204b4159874b182501760268349001737b4615800b1bd1013603c8011848e0e94122400b89a61e92000c00b000206dc005800102ed002e000800b00221fba025c06d09d901161cf896a80730acc254808880231a34008800b00023eea008c00b000208f2005c0110016359c00082148053012c7b140158d1631c2005c015002200a4022805d010200140268f7b1ee231a47ad846d04e6066449983eb015e00e401d852d053e0d0c24c80e302e62d046e380130b16002c05440818d16068c03fc06d0ee90176022801100960174002868b1ef63dc40ff846d18d10176008801500aa013467c8f7f013a3df2026c68b0089012e3458f5a808b0054008802900023e047c380451a023d8c025800518e211b41398041048a066401d83430a5a14cc0b9858b1b9d012e7c080410fee22b463887771b9d01167c3804500aa3e3404e8f8a808b0a9c002893318e100560088001002a35bc3458d66802b0114008804d00fe023c7b8804b00d606b47bf84cf002a0172025c005002231a467c804b1ef501fe3458044809b00a402a868b1e563dec7bf810f022e0b2425f90551ef9012e3e68f5a808b00440008f33000200447c08f87008a3de40028c710096340403581ad1f1a1d0429381991ec5012e3e68f62808b3e1c0148055021e045c7c682c9097e41547c540118d1a004400080358d1e3622008c0010096004400080350d1a01543478fde806b1a340798041006a032c3478d25013a3f7201ac68f036900460088001006a1a3c2b6403580021a3c38e80550d7a00a408b84bf021e0b2482a88888023012c000c001009a00446a38eb5006a3af40028c451d663aec23689451d6d00d675980410052015475f804f115a334402a8ebf013a3af2008c011009a00046b180351eca3d5c7b58f690552264c24f8f6d12f6319437d801b066100d602680110002358c7b58f6900fe3d5c02080348023013400080110ae635aa008c04d00020ca40268001005200442418005014622140378f8318da066402083eb08da09cc3bb852d068600ec2c88dca802315cc7ba8f5f00aa01047c480110fee053a008cf831f120b6c1438f5f005231b404080111c420d4c3bb85cd008a372c3ab8e748147120c0028029091e22141218f8304e631b204ec2db04810136026812b009a000434788a71f6d01fe00d888480c71d3c2be862e809b02d40008287009a01fc34780631b0101fe026800100aa1a3c6a68d871ae60ddc6c28d83055224cc60f87f7035e328a026c02900020a1c026868f00c603d40b340658942058202cccd3016e3b2a026c0550d1e01940268ee300b228f403b8a191ca1016602a8ee305b601340148c4b143239440dd8757097e0162032c68f00aa00a409f802905b6286404e82b7035201dc12b85ad00fe019204ec2e11d1901962d6825700ee21ac0e4404585b6060417082b0802300a412a8a0a800302d4000400d80823582000c01100023c9c7b38f571ac601147b280a30019011675a8f571ac601e47b480350036257c1de8cf51b8614cc4728f6a806b3d5c63283f904e600ec01c8b4101ca370c67a801305422582006ce6d00ea25c41da82c905ee01947b64001802200a40008ea31e4a003479486ad1e5d003679280551e623cbc796800d0fee20bc673400d9e563c940148c5704e622343bb8ce7115a36d2000c001001a35846b48005183635944e38d6a801b0004002800d1eb6059c7bd8f7118d21f3467c806b035a3dfc26780158276121a006c001000a00a40948081045a005414b807512e206c41da80d9013a003200ac005006a005475b40358eb6069a00acf731eee3dd47ac853118cd00060008d6900aa35b40148117097e043c16490551ad50006081827f10e2043c5038029008a005401a8e730002387a01ac029022e12fc08782c9006a065482a8e74806b00a408b84bf021e0b2402a80011c4641547104015821e0b9c1798029008a1954082809b0be60052008c0b500220d44095805b006a0672032c741099e161c0694035805201e40878117008a00d451e82c9097e004c3478c4b00b3203466c4035809e00a403c827f00aa011472a800104f2381a017c04f1b5900460178011006a14ba008c02f002214bc207834900b21fdc032868f11ea3d2a032c68f19d9016602a826b0692) (ReplayFast.packedGroup 6 0x2247b04037803600dc7be88851e5500de01b80410196006c0338f2f19fa123c45d4067910a0484673403780363c947af82a90cfa244c0738e1706a6032c2a5874702a202e414c4011800e00040018011006e01367ad8f7d0cf23dc201bc001006e1a2c220804d1eea3e2c3e186d71f110136220822f00be1b5c7bb8ad11ee500de2208f5900521b5c3e18f60802300447ad8079089d004600d801100f2013402080cb077a00dc3748cfb11ca149443d81de809b006c0088f5f1ec2134c07380cb19e61d1c446809f1c2d001e0008003009a001c347801b00ce023406640078d1e020434780e70196001c123833d051a3d2c7a488cd19d902067d08f371096216c73e8dd1001701dc005404d80060004026868d0d1e0204042808da0762254230849f1fa902162208fcb0dae3f2456887a881031a3434784411f422eac5d78f970c6603cc3cb903b112a122c36b85650b7e178c7d1830f1f3d013603c868f01021ba403c801b01ce01341de8de8810301e4347801b016a01341de8dd080cf3e844428f36802301e408f400b820e0ef2003c7f504023d2a001c0010016001c008800b000e3594000800b000e000c6b389cf1ac21f1c4168256800f000400580070992020404680010006002c00380850102132433c87ab19e6019c034847f053e03b2046c77f1ebd02264038f25055219f40c64085810a3e243e18f7c810b120c33c80850f863d6a003c0070016000c0448c671eea017c4038f2912823dca044c007001600040018089002a023402e808f0d163cac4a08f7a811f3ccc4a08f86811b000400580070006022400a800300ee11fc14f89330016022e7c3868b1ef5022640382570932025423e866280cf3d744a08f24800f002c0008007002a00a43bf84d3008b190c7bf40078016000c0008007000211040228122800f319c6368c6f000e1cd462b4015802a31a202fc6ab1ee1011625f81bb13e5002e00580670002028c3478d730d1e017c6c2400b808a002a033c0010006019c044868f0992067c04540898002000c04480670d7e1a3c0cf84c9090e122c2df87972076178c2b285050b3a1df4078877f08f60b12033c089008b0004001868f00ce011403b868d01e60744649406780ce3e5c7e38c830e660aa442d841f1a36091c1848dde80cf01dc2d681bb04ae12fc24c80671faa0aa404b8963051901167e380451f950226000800b01121a3c79b86791e95022600084c90006067c044868f0117122c24385bf0d1a1e5c81d8c9317fa2fe42f184670a0a2732044c075099225c41da82c9018207e42458587006b02d40e5400b8016009c001800100ee009434781d1111d0096347871a8017000c005826503620a7c14189330f51002e000800304ae1264003887d08fa2262003c0e704fd000e0058003000e34ec0008297187639ac738841f0a5a118c29980251b3601b401a8cc2800f000c003800b183635ac4a08d68810b3d8433c8f768103318c264870b18d901be7ac88dd1eb501767c5868b1ef9001e000800300160204073806f055a001c7be805d1f05001e154894105c2090c7bd8e1f0592001a040cc6918c631ac02ec44107f2023201bc6e91f0500d607282a7023a021415580368017000c0058001052e397403c8e6b004b1ba4739400b800600040058d57004a00446b240258002000c60d8d6100f20742008c9cf1ac211bc21d400b8006000400580111e521324792877f18ad004622080110992017401280350102231c36b8e250e8e3e02040c77f1ec100d63b08238804b237463440119ee23d640088f77118e119470d401198ce09ec7ac400b8002000c0058c571e4a3cbc0e38f2c80170004001800b00f2110421a80bf004a1eec00840259ec21ba47c2400b80f2318c3748c6a800f18244c74003800e00d400380030ffe212c3478d84800f00040018007052e002c012884b1352132446e877f01010096425897311ba3e82005c89904ca1a3c62e8463128a3d2a003c0010006002c3478e7d004a001c10640258dfa398a005c0010006002c00380250d1e02244258fa10dd20aba044c00718ba3cdc70a889103f6126424a84930b0e12fc0d580bd039a0324676400b8002120c00180a90d1e002c1ce884b0112118c20f88910efe11242e284d10986158c04583490a721db43b9877d0ed212ac072868d006e166c5e2811281170444047408990963e82005cf370016022c676400b80160222054c0030d1e020204ec4d305b61ecc3a3866104220302047c91d04b20912044cdbb04e23d22040cc5d1096323a001c003010221fc347868d0f763622040c00100061a3c6b98c1f08c6360c1bb81b280070004001809d0112001c04082f708fe17bc14e829f0486098c12d83fb0f760eea044c0070d1e022417b88a3106612fc0474089800e022204ec00109a61a3c3658ad10f0902063478fc9192204647d1401185ee17bc57683bb1146102433640038002000c14b8011006b1a3c69f401180f2047c008868f1d1d00460b884d3088e1e942318e7e8017039c45640038d1a027401a809d0102002c00080a910fe047c3f188e9000601ac0e980108153075405188290ec235ca051c68f183d02760408001013a028c05484c9015e047c035868f19263e9406a8d24815f32643bf8fac81531a3c7e540a3817e194405187610311028e64584631f39))) (q (q (ReplayFast.packedGroup 6 0x70c0778759158a0ffc25886050166248c115402b810e041c456820b00d216a401581bd15e20a7436282bb0c1e101c04d810502fd00ae2d48107115a0784009802b0a76012c4918156805705a41d7810704ee021c45680c712020ae4000809b011200ac0f68193021714f4037408982d20ebc0838277018e240415c8088818f05a41d7810704ee021c148880305860c9c1be808981360d340444087820e082c45681e100d2004c4db85f50096042c3fd810d02d2021c063829120a5021e0438900821b033c3808aec8217070c068875882133c2c78789c51e1904160c2815902d20f5c082808185720202082c3d7207a0ee2081c8030a3a0b0a07fc15903c201a4009880301e2031434d903108361e9a07ec4b301e903ee2d785da81ef004c11589690c4103d60f080690026029c19682c281e707840348013020e1ed40b485fd0b5e18742e885d300de029c0ac803d0c4103c60838069100600f44d740ed83c2041c034840506de0e241c2862e81d7232c154840c81cf199478c40038392000c0e040e581ca3c4c2678f1681cb134c2648f1a81bf234478440d98082035600c8e9a80a700cc02940d380aa0012066c0330035032e1968958819324cc78040c3870a23da05fc223205102f60208ea0811b0bf404687e681231a3c023401785fa080c36a819109d6024411080170d6902be62a89411e390106020805782aa0002020c05700823be204cc97b1e01010602b8f0300ae02640208c511e0a3c041bf869280833be477f8041011e02ec66f8daf0a662394781409980ae3c147818ef91df63c0423088d719be010404c8c5106fe049204cc969017e354202bc05701160264347802d1e3102660458051016a09fc057868f1e123c7c6d880991cb6023c0618ce2815f022c05a80bb0d1e02667848f1f1e3a31543bd86928117022c04c868f1e310266051868f1e12026478e40518d1e0142045c08b01471a3c78a408b8d1e3c7c78488fb1e39015e3478f20808f028c045804700660174154805520220112023c047014602bc0458005017a00cc002801504ce1a2c0208b4b1a021bc46e787771f0d011e05180af011600cc02380551efe0b545608888808f11047b880570066099c5a58047111102f601980c112a60052051ceb30116010400d80bd1d7e013c3788cd101463af205ec08b1d723acc020801b103e116c05e86f10f5a369205ec0551d6e006c01182b519a102de27582f10cdd022e0458eb500661fba045c0b7017a00cc045803301920aa402e40c9806626541458243002a0b2413190050292214205ec0b7006602bc05e808b818203f404540c18f8e1f2a05ec0bd0066027c06086230de623b41d18f86818300cc04f83b700e60b2416a804509d616c4337851b044902f601980270173027c250847d011502de1248139015e3adc75e849f087608bc3b840af9d6602a6019819a814b022c347888880af3d9c02b8c6881470b54120409f8ffa340204bc6970d5d02560f0806911e61ed2047c7f700090236427816d11a9017e10c8168804f009c02f4089875e18bc0c7809a810b1a2c3478f8a81030ebc04d40218212008203ec625040901de00c807c80df004c0df406b80323b52033c00f1d3d015e2418056801f003c00040658ba616cc08382b70b5d016e0838206809b01ac315401b803635343e0801b8036013476880011d3e016c004816680b7013444d40598c2603fa026c0010706006c3dc804d00b2013c2f840598cb20024026805b000a17c402c82970eb631241528ed880b3019c02c405b8012001402d80090bda0024267875b052e041c2458587049603ac0fc806500d2230a02dceb1189a0b4c0b18ee6809b01544e4804d0cb201540008005001a1bec24584bf0ce60b2402d8250809b01542f6805500020014026806f2036016e347805a809b196402a804d052e1a3c17c8eb2809b0154002804d1d4a3abc75689c718850136169804d0b0e0a3c1ca8126809b25dc14f848909320b0c026406f9d4a3abc49b8da280cb01340328ea480cf004c3cf80ac80b70dfc6224059800206c44b888530c35013603280588037000400d8e9f006f226c00480a51dad006e0008383003613243478eb30e163af200dc01b005300242f6401b800205dc0ae401187520a6a006c5870b2a08a4093400b81f6200a001c5fd045500060058003001a3adc6a3800100de3ae2006c003001606dc00580031d66000400680410196042a006c0010006002c7598c451d720104448849904ae0ab4136400b8016000c02d400b80160004001868f0fb6003476f846100321bec0738ee109ce235c66c84db0196037c4b38c4a801b3b7c2dc8ed68017000c0bb40078d1e09ba001c0070036359c3e38007003600a400180010022359c006800b1ad2118436d8d3506020d8411886fb0759002e220800b1aca35a4237847c801706ec12b85ad0a2221bc005807701961cea014c011000e000c000801b001a00a46b38d3b1aca16548008d6a8053032c64f8d6b119a35a200dc011000e000400d868f1b02361424f87d080370044003800300021a3c6c280e71b06032c23088d7194500460bc8007800600040038011006e013400380110002000c01b801b0052019c7ba806f8992122c294879680cf08bc4428f288053001c0088001000600dc7ac8f5f005201bc26487c3052e) (ReplayFast.packedGroup 6 0x30415280a4804b0094006801b0012030405287650015009601a800d00120094027827d008500961f98079001a143400680251ed63da4454806e804b003400480250d1a02ac7df8fc31152346201ac019005f003403c800910ba0292016c00d005e00b40198df30d1a3724016c00d005e09a4129800d005e09a4122800d005e00cc19d8dcf0d16371a006c00f00be021c016804101ce003426484c70b8e011402d400d805a110406c805f00ae01d4043802d0082039c2c9848b009a161c24386f7076a1b7c01a800d03160ba202bc057005a0104073805f010e314477c84630f5e270c00940458dee011202fc087005a0104073829700be23742e3405f811201340168441011a017a044c68b010f3bfc02bc02d0882022a009ccdf0006004a016c04101ce00b402b829701be26b42da4057805a015c1c140638132314202bc057009a06c414f8041003e0014016868f0192314202bc68b005b007c020802d01cd010602080571e12010402b807900c6004478a4083816a25e2040c0b5011d01f605a80ba80df02d40a9406b816a1bc2034c0b510910106007838311a21a3c03c804100aa019677d86e91e01018e02a83f30082006a010c001019a018c01080e680c7018c00080cd003601547908041078e0edc77940638002033478a8001019a11f478e4021800203342e3802d00423c5202fc00f01b1016e00780bc80b3001c04f4015804a0052028c0b50a7501360288f0680971c9c6714049859600cc768403f807e0692022c68f0d6100fe00b801a801b3a6478685c70992003477882a91df202742c9848b051a3c3c4ae8f10801b171c74c84c90906164c2458f11001a0102016c02d1dfd00c62418005006200f662889411e0100ae29a8cd08043128444a401f81463bea009c00f1b5d00463748f1c80170b7c0224003820e01a40f0800b0006200c1618103003e00ac01e862f004203c40b481c30ff614dc080801308320ff40084013807a000c31780f11006078408380210206002c00f81690a6e04040098841016100f6015801f0006040c16188030016078403481070092174c3fd80b30bfa05a43e785190836076c01e80f10022040201ec10700d2078400f800b0092000c081802b0586174c05985fd02d2146420285fb1006215c04b806e8057042c01e81690026007c00182c30c2a018c024802b00c900f601f8013003e000c161861500c6012403288030016146420d853d03ea00f4037403f80c6012401f810a8093007c00581070f6a0f5404a403f8b06018c007810703c2004c2ba832301da000c30a801f0586002c03281dd0a321004357401f80060b0c00f85ad0206174c259401f80d2078408381c3003e0082015c38f01fd008600181030586200c3a7862f00c6176407880b3043e086c08084292061007e03481e1020e070c001801f00de0e3c07f8756803f01a40f081070386000c08182c30bb214f405984b30c0a06ea008c96901c240c2001c00b207e004400781e100d2041c010800307ae002c1dc80cd072a0a7c00f4021802201a4009831d004200ac1ef80488057012c1a6800f0042002c00881a103c2004c04d892301ea0cbc10d815700261e7c18e81e100d200ac05986a7007e01ba015c499001e187c288802b019a19bc07385c701ca121a015c00b020e00aa025c021009318bc01fc1590ead00ae2d780948043002c0078011053e05a41ca83d70772033400fc28d11910046034810700420f74008801f042e030c04d803f0195004603481e100220084015801301f2029c288834d007e0372015c06903c2041c00881c30026002c4b48169016216942d6804b0041004608381e1043e004430e853f01ed004610f800f020e0084378829f0016078403480130056004407b80b30a5a03e4053834d0932144428d803f0cde0124019843f0211012600780d500d600640248e01025e3ad2008c02b00220084312804b801603f48204011820e0044456402b843e003c076802107ba041c00581e100d2004c04a85af115a03140538157208214f4197806f016e1bfc3234021820e25a400581e10026008483083d080431d3c29f80630c5e002c0f08069020e008410b818507ae0ee40e180e9047603d403e80b2802303440dd400b80960134317800b015a25c42f9834d0285002e015804d00de002c02f83af075218bc0f0801300221554215401180560134037800b00be0ebc1d4862f057210aa005c00b009a01bc025802b03c201a400981070d4e016407d400b809a18bc01581070106004407983af069a026c15c800a809b00ac083804d12d2020c078818f00b6004404080f2809b012c01581e100d2004c083804d015a01642ed85af057a1a9c310405f8f6a05a42e880d6809b041c0268971076a05a40678132809b041c378804b001e0e4c076802b03c2004c02682bd0c422d0c2e885af0bf61aba026c1070de2012c007804d05720aec1c980ed03c201a400987b503860ebc148821f01360e3c0c9874f00be029c07c823680bf157c2ea89d90cde1bfc357404d809600ac0f08013020e0b0c08184b30c3a1764310404b8096003c026404b809618bc02f82b9057610aa02fc06f00560b0c081905e809b012c0f08013030a017c1d4809b05720e6c40185550099017e083816902b204ca025c3af00bd00ae0f080690026041c043802b0f6a)) (q (ReplayFast.packedGroup 5 0x340098017004300cc347868d0c023f6200bc01b002e1e0c006814102ed004e009801b1d72311400b80ab1d6e0c1c6684013801a00cc009801f0042005c00a8027015602e2010c021001a00cc01780268043004c00f800d006600746b384c90041008e23e80a48043401c052401d801a007406083070d1604dc68080511c49007634580608027003401980d3002900460048013003a00441838021001a00cc24180130d161a3c042849f0a120a5c00181e880430034008803300b10046008801f0036024c009868f1d7e013c035802b1d75007600480130022007c006801d0066009c02a83f3006a190a00ec0090026003401480090cb2004e00680131302003400980330022007c013801d1efa271c7bd40138022007c0b38011003e0fcc00d40118882118c19080110efe118c0068321083e10ec2e284ff04ce1124343803b04a6150c2b185eb02e608cc0a383530a9e2a5c0418ae2802300fc0508ed680130bac00780530003000478f83c1000300840008f090d1e010a000c00d1192004400980010d1e1a2c66f804d01020024073849f00c5004e0008ce300220204057400180f6008c009800101ce00c40104023801a2324254800d05a20a2c379873f0c9a0b243648675009a091c19e884f0089008600688c88027004400f84a908fa0172000c00d01d623244c9800100e61394011828b0592036c071803880130024007806d0eea008434780128043003c004800d1de63c2478f8f1d12820aa462a807f19c612a447288ef0042091c039811500d236c2009c00d1dde00f47814011803e004c008868f003e004c008800d00861a2c0268f0108c201240008449088e2b442a184bf017e3c12024c01301ce01cc03280428023039c0248f0900da0042024c04b1dfd004e0098eff114e3c7a009c68f0026395c0248cdf003e237400080ab18a20c8402140138092004c78189370085012600f88d109421a3c5a28b49112211f402d401f801e007c024806f1d4e0244768406f80660b2a024c06f00923ad4006803304790126006868f009101be024800c80c331140198c7080bf005c012405d801a3bd202dcb4b023a1bcc1db8379078a0fa413a40579f0204ec2e44045808e3c12000c0010b8d010e0238ef88083011c74b402d808200b40068033001500b60208045005a010c02b800d0066051202bc00d006614cc34786b70866016a022c043008a3d9c02280251ee2003402b804100c2016e01980a480af3d6c022c0430082009400680330d1a3f2c34680331f76066c03080a4808700340208033004a0014013819b014a00544e38085003a0172020c025009e01dc0ce8ebe806b) (q (ReplayFast.packedGroup 3 0x12001c001008e000a000c00f00020016001800f008200143478066800b00dc04880038006002400680a90fb6000e0088009001a004c0028007006600540098007005e0064009800d002e007c003803300163dfc7b887d319f2000c02b86228017003400980070066009c0068013002e007c0038033003a02ac0054019802600b2005c059060e009a003c0191d7e311400f807d009d001600480110026001c00d801900e2007c005806900be0012005c00900221294003c00d0066005400380ab00a2003401980130d1e002c0608a1702f5001e0068033002a001c0178027000a1284011801e802f001403e80248027) (ReplayFast.packedGroup 0 0x180010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32754 : (runProg 6 (evenMask 217) (s32754,get4 s32754 0) p32754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h89 h105 h114 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u118 := (R u122 (R u114 (R u113 Z2553 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32754 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z738,Z5851,Z738,Z738⟩,⟨(R u96 Z1602 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),(R Z7311 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z263,Z5106,Z263,Z263⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z6114 u82 82),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6852,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2876,(R Z7452 u98 98),Z2876,Z2876⟩⟩,⟨⟨Z404,Z5303,Z404,Z404⟩,⟨Z1192,(R Z6307 u89 89),Z1192,Z1192⟩,⟨(R u48 Z2035 48),(R Z6991 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3264,(R (R Z7582 u89 89) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z591,Z5564,Z591,Z591⟩,⟨(R u32 Z1431 32),(R (R Z6496 u89 89) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2286 112),(R Z7145 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3737,(R (R Z7717 u89 89) u105 105),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4928,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z768,(R Z5930 u116 116),Z768,Z768⟩,⟨(R u96 Z1648 96),(R Z6742 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R (R Z7348 u89 89) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z292,Z5146,Z292,Z292⟩,⟨Z1096,Z6166,Z1096,Z1096⟩,⟨Z1931,(R Z6891 u98 98),Z1931,Z1931⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7497 u82 82),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z489,Z5355,Z489,Z489⟩,⟨(R u32 Z1221 32),(R Z6350 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),(R (R Z7017 u105 105) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3393,(R Z7614 u105 105),Z3393,Z3393⟩⟩,⟨⟨Z621,Z5692,Z621,Z621⟩,⟨Z1485,(R Z6531 u89 89),Z1485,Z1485⟩,⟨Z2329,(R Z7202 u82 82),Z2329,Z2329⟩,⟨Z3862,(R (R (R Z7749 u98 98) u105 105) u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z174,Z5028,Z174,Z174⟩,⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z6000,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1765,(R Z6787 u116 116),Z1765,Z1765⟩,⟨Z2748,(R Z7379 u105 105),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5203,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1144 u82 82) u118 118),(R Z6216 u118 118),(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨Z1981,Z6934,Z1981,Z1981⟩,⟨(R u57 Z3106 57),(R (R Z7521 u82 82) u89 89),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z512,Z5417,Z512,Z512⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z6384 u82 82) u118 118),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R Z2184 u98 98) u105 105),(R Z7076 u116 116),(R (R Z2184 u98 98) u105 105),(R (R Z2184 u98 98) u105 105)⟩,⟨Z3460,(R Z7655 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z665,Z5752,Z665,Z665⟩,⟨(R Z1518 u89 89),(R Z6574 u105 105),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z7238 u89 89) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z4741,(R Z7787 u118 118),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z191,Z5070,Z191,Z191⟩,⟨(R (R Z988 u81 81) u115 115),Z6056,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1821,(R Z6824 u118 118),Z1821,Z1821⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7426,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z352,Z5261,Z352,Z352⟩,⟨Z1168,(R Z6266 u105 105),Z1168,Z1168⟩,⟨Z2014,(R Z6961 u98 98),Z2014,Z2014⟩,⟨Z3158,(R (R (R Z7547 u82 82) u105 105) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z551,Z5502,Z551,Z551⟩,⟨Z1394,Z6434,Z1394,Z1394⟩,⟨Z2242,(R (R Z7118 u89 89) u98 98),Z2242,Z2242⟩,⟨Z3620,(R (R Z7693 u89 89) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z702,Z5807,Z702,Z702⟩,⟨(R u96 Z1559 96),(R (R Z6629 u105 105) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),(R Z7266 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z742,Z5863,Z742,Z742⟩,⟨(R u96 Z1607 96),(R Z6676 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R Z7319 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5122,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z6128 u89 89),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6859,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2892 u116 116) u118 118),Z7464,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z443 65),Z5308,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1197,Z6314,Z1197,Z1197⟩,⟨(R u48 Z2045 48),(R (R Z6995 u98 98) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7590 u98 98) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z599,Z5586,Z599,Z599⟩,⟨(R u96 Z1445 96),(R Z6504 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2304,(R Z7157 u105 105),Z2304,Z2304⟩,⟨Z3759,(R (R Z7723 u89 89) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4942,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z774,Z5960,Z774,Z774⟩,⟨(R u96 Z1652 96),Z6751,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R (R Z7355 u98 98) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z296,Z5164,Z296,Z296⟩,⟨Z1102,(R Z6180 u82 82),Z1102,Z1102⟩,⟨Z1943,(R Z6903 u82 82),Z1943,Z1943⟩,⟨(R u123 Z3044 123),(R Z7504 u82 82),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z496,Z5374,Z496,Z496⟩,⟨(R u96 Z1236 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u57 Z2095 57),Z7041,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3399,(R Z7635 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5720,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1500,(R Z6540 u98 98),Z1500,Z1500⟩,⟨Z2336,(R (R Z7209 u82 82) u116 116),Z2336,Z2336⟩,⟨Z3874,(R (R Z7755 u98 98) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z179,Z5058,Z179,Z179⟩,⟨Z936,(R Z6006 u116 116),Z936,Z936⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6798 u82 82),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7400 u82 82) u89 89),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z333,Z5221,Z333,Z333⟩,⟨Z1148,(R Z6238 u82 82),Z1148,Z1148⟩,⟨Z1990,Z6938,Z1990,Z1990⟩,⟨(R u57 Z3112 57),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z531,Z5430,Z531,Z531⟩,⟨Z1315,(R Z6407 u89 89),Z1315,Z1315⟩,⟨Z2202,(R (R Z7085 u82 82) u98 98),Z2202,Z2202⟩,⟨Z3536,(R (R Z7667 u105 105) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z669,Z5764,Z669,Z669⟩,⟨(R u32 Z1523 32),(R Z6580 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R (R Z7242 u89 89) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z4754,(R Z7799 u105 105),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5074,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z993,Z6066,Z993,Z993⟩,⟨Z1828,(R (R Z6832 u89 89) u105 105),Z1828,Z1828⟩,⟨Z2833,Z7430,Z2833,Z2833⟩⟩,⟨⟨Z357,Z5265,Z357,Z357⟩,⟨Z1177,(R Z6272 u116 116),Z1177,Z1177⟩,⟨Z2018,Z6973,Z2018,Z2018⟩,⟨(R Z3184 u58 58),(R (R Z7557 u82 82) u118 118),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z560,Z5511,Z560,Z560⟩,⟨(R u123 Z1404 123),(R Z6452 u89 89),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2249 48),(R (R Z7122 u89 89) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3675,(R (R Z7699 u89 89) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z706,Z5812,Z706,Z706⟩,⟨(R u32 Z1574 32),(R (R Z6633 u105 105) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R (R Z7272 u105 105) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4903,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z747,Z5870,Z747,Z747⟩,⟨(R u32 Z1629 32),(R Z6720 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R Z7332 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z283,Z5137,Z283,Z283⟩,⟨Z1070,Z6140,Z1070,Z1070⟩,⟨(R Z1919 u97 97),(R Z6865 u105 105),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u122 (R u114 Z2983 114) 122),(R Z7473 u105 105),(R u122 (R u114 Z2983 114) 122),(R u122 (R u114 Z2983 114) 122)⟩⟩,⟨⟨Z472,Z5318,Z472,Z472⟩,⟨Z1201,(R Z6324 u105 105),Z1201,Z1201⟩,⟨(R u112 Z2058 112),(R Z7002 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7596 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z606,Z5624,Z606,Z606⟩,⟨(R u96 Z1456 96),(R (R Z6512 u89 89) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2311,(R Z7163 u118 118),Z2311,Z2311⟩,⟨Z3763,(R (R Z7734 u98 98) u105 105),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z159,Z4987,Z159,Z159⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z5974 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),(R Z6768 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,Z7362,Z2645,Z2645⟩⟩,⟨⟨Z300,Z5183,Z300,Z300⟩,⟨Z1113,(R Z6191 u89 89),Z1113,Z1113⟩,⟨Z1959,(R Z6911 u116 116),Z1959,Z1959⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7508 u82 82),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z500,Z5388,Z500,Z500⟩,⟨(R u96 Z1244 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2141,Z7049,Z2141,Z2141⟩,⟨Z3437,(R Z7639 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z645,Z5731,Z645,Z645⟩,⟨Z1507,(R (R Z6544 u98 98) u105 105),Z1507,Z1507⟩,⟨(R Z2343 u105 105),(R Z7220 u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3879,(R Z7770 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z183,Z5062,Z183,Z183⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6030,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1809,(R Z6807 u89 89),Z1809,Z1809⟩,⟨Z2787,(R (R Z7404 u82 82) u105 105),Z2787,Z2787⟩⟩,⟨⟨Z344,Z5237,Z344,Z344⟩,⟨Z1159,Z6248,Z1159,Z1159⟩,⟨Z1995,(R (R Z6948 u82 82) u89 89),Z1995,Z1995⟩,⟨Z3134,(R (R Z7532 u82 82) u105 105),Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5473,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1354 u82 82) u89 89),Z6414,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u123 Z2223 123),(R Z7096 u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3589,(R (R Z7673 u116 116) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z678,Z5779,Z678,Z678⟩,⟨(R u32 Z1534 32),(R Z6604 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R (R Z7250 u98 98) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z4763,(R Z7811 u118 118),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5090,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1004,(R Z6074 u105 105),Z1004,Z1004⟩,⟨Z1843,(R Z6838 u89 89),Z1843,Z1843⟩,⟨(R Z2838 u115 115),(R (R Z7437 u89 89) u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z378,Z5277,Z378,Z378⟩,⟨Z1184,Z6280,Z1184,Z1184⟩,⟨Z2022,Z6978,Z2022,Z2022⟩,⟨(R Z3208 u118 118),(R Z7568 u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z564,Z5541,Z564,Z564⟩,⟨(R u32 Z1414 32),(R Z6465 u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),(R Z7128 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3710,(R (R Z7705 u89 89) u105 105),Z3710,Z3710⟩⟩,⟨⟨Z719,Z5816,Z719,Z719⟩,⟨(R u32 Z1578 32),(R Z6637 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),(R (R Z7278 u116 116) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4912,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z762,Z5887,Z762,Z762⟩,⟨(R u96 Z1644 96),(R Z6734 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z7344 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z288,Z5142,Z288,Z288⟩,⟨(R (R Z1091 u81 81) u117 117),(R Z6144 u105 105),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1924,Z6880,Z1924,Z1924⟩,⟨(R u122 (R u114 Z2989 114) 122),(R (R Z7491 u82 82) u98 98),(R u122 (R u114 Z2989 114) 122),(R u122 (R u114 Z2989 114) 122)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5337,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1215 32),(R Z6332 u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z7008,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3337,(R Z7605 u105 105),Z3337,Z3337⟩⟩,⟨⟨Z614,Z5662,Z614,Z614⟩,⟨Z1477,(R Z6518 u89 89),Z1477,Z1477⟩,⟨Z2315,Z7187,Z2315,Z2315⟩,⟨Z3831,(R (R Z7742 u98 98) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5007,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z5992 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6781,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7373,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z320,Z5189,Z320,Z320⟩,⟨Z1124,(R Z6206 u105 105),Z1124,Z1124⟩,⟨(R Z1974 u118 118),(R Z6921 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3077 u59 59),(R (R (R Z7515 u82 82) u89 89) u105 105),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z508,Z5408,Z508,Z508⟩,⟨Z1255,(R (R Z6376 u82 82) u105 105),Z1255,Z1255⟩,⟨(R Z2159 u58 58),(R Z7061 u105 105),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3454,(R (R Z7646 u98 98) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z656,Z5744,Z656,Z656⟩,⟨(R Z1514 u89 89),(R Z6556 u98 98),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R Z2347 u105 105),Z7229,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3885,(R Z7778 u105 105),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z187,Z5066,Z187,Z187⟩,⟨(R Z983 u81 81),(R Z6046 u82 82),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6819 u98 98),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2807,Z7415,Z2807,Z2807⟩⟩,⟨⟨Z348,Z5253,Z348,Z348⟩,⟨Z1163,Z6258,Z1163,Z1163⟩,⟨Z2004,(R (R Z6952 u82 82) u105 105),Z2004,Z2004⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7540 u82 82) u116 116),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z543,Z5480,Z543,Z543⟩,⟨Z1371,(R Z6426 u116 116),Z1371,Z1371⟩,⟨Z2233,(R Z7108 u98 98),Z2233,Z2233⟩,⟨Z3616,(R (R Z7689 u89 89) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z693,Z5788,Z693,Z693⟩,⟨(R u96 Z1548 96),Z6613,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R Z7259 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z4775,(R (R Z7822 u105 105) u116 116),Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,(R Z6084 u118 118),Z1023,Z1023⟩,⟨(R Z1866 u98 98),(R (R Z6842 u98 98) u116 116),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2843,(R Z7443 u89 89),Z2843,Z2843⟩⟩,⟨⟨Z383,Z5288,Z383,Z383⟩,⟨Z1188,Z6302,Z1188,Z1188⟩,⟨Z2027,(R (R Z6985 u89 89) u105 105),Z2027,Z2027⟩,⟨Z3235,(R (R Z7578 u89 89) u98 98),Z3235,Z3235⟩⟩,⟨⟨Z574,Z5550,Z574,Z574⟩,⟨(R u32 Z1424 32),(R Z6474 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R Z7133 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3719,(R Z7711 u89 89),Z3719,Z3719⟩⟩,⟨⟨Z724,Z5834,Z724,Z724⟩,⟨(R u32 Z1582 32),(R Z6649 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),(R Z7296 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z739,Z5852,Z739,Z739⟩,⟨(R u96 Z1603 96),(R Z6660 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R Z7312 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z267,Z5107,Z267,Z267⟩,⟨(R Z1040 u116 116),Z6118,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1871,(R Z6856 u105 105),Z1871,Z1871⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7454 u105 105),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z405,Z5304,Z405,Z405⟩,⟨Z1193,(R Z6308 u89 89),Z1193,Z1193⟩,⟨(R u48 Z2039 48),(R Z6992 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7583 u89 89) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z593,Z5581,Z593,Z593⟩,⟨(R u32 Z1432 32),(R Z6498 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),(R (R Z7152 u105 105) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3738,(R (R (R Z7718 u89 89) u116 116) u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4932,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z771,(R Z5934 u118 118),Z771,Z771⟩,⟨(R u96 Z1649 96),Z6744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7349 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z293,Z5147,Z293,Z293⟩,⟨Z1099,Z6170,Z1099,Z1099⟩,⟨Z1934,(R Z6894 u105 105),Z1934,Z1934⟩,⟨(R u123 Z3031 123),(R (R Z7501 u82 82) u89 89),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z491,Z5357,Z491,Z491⟩,⟨(R u96 Z1229 96),(R Z6354 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R Z7018 u105 105),Z2084,Z2084⟩,⟨Z3394,(R Z7617 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z622,Z5704,Z622,Z622⟩,⟨Z1486,(R Z6532 u89 89),Z1486,Z1486⟩,⟨Z2330,(R Z7203 u82 82),Z2330,Z2330⟩,⟨Z3863,(R (R Z7750 u98 98) u105 105),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z175,Z5053,Z175,Z175⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6001 u105 105),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1770,(R Z6794 u82 82),Z1770,Z1770⟩,⟨Z2749,(R Z7382 u105 105),Z2749,Z2749⟩⟩,⟨⟨Z328,Z5211,Z328,Z328⟩,⟨(R Z1145 u118 118),Z6218,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1984,(R Z6935 u89 89),Z1984,Z1984⟩,⟨Z3108,(R (R Z7522 u82 82) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z518,Z5422,Z518,Z518⟩,⟨Z1307,(R Z6388 u82 82),Z1307,Z1307⟩,⟨Z2189,Z7078,Z2189,Z2189⟩,⟨Z3467,(R Z7660 u105 105),Z3467,Z3467⟩⟩,⟨⟨Z666,Z5757,Z666,Z666⟩,⟨Z1519,(R Z6575 u105 105),Z1519,Z1519⟩,⟨(R u48 Z2352 48),(R Z7239 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z4742,(R Z7790 u118 118),Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z192,Z5071,Z192,Z192⟩,⟨Z989,(R Z6058 u89 89),Z989,Z989⟩,⟨Z1822,(R (R Z6829 u89 89) u98 98),Z1822,Z1822⟩,⟨Z2821,(R Z7427 u105 105),Z2821,Z2821⟩⟩,⟨⟨Z353,Z5262,Z353,Z353⟩,⟨Z1170,(R Z6267 u105 105),Z1170,Z1170⟩,⟨Z2015,(R Z6964 u105 105),Z2015,Z2015⟩,⟨Z3167,(R (R Z7548 u82 82) u105 105),Z3167,Z3167⟩⟩,⟨⟨Z554,Z5505,Z554,Z554⟩,⟨(R u123 Z1395 123),Z6446,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2243 48),(R Z7119 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3656,(R (R Z7696 u89 89) u98 98),Z3656,Z3656⟩⟩,⟨⟨Z703,Z5809,Z703,Z703⟩,⟨(R u96 Z1560 96),(R (R Z6630 u105 105) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R Z7267 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z743,Z5865,Z743,Z743⟩,⟨(R u96 Z1608 96),(R Z6686 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R Z7321 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5127,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6130 u98 98),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6862,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7468 u105 105) u116 116),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z5309,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1198,Z6318,Z1198,Z1198⟩,⟨(R u48 Z2047 48),(R Z6997 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7591 u98 98) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z600,Z5597,Z600,Z600⟩,⟨(R u96 Z1446 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,(R (R Z7158 u116 116) u118 118),Z2305,Z2305⟩,⟨Z3760,(R (R Z7726 u89 89) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,Z4957,Z139,Z139⟩,⟨Z775,Z5962,Z775,Z775⟩,⟨(R u96 Z1653 96),(R Z6757 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R Z7356 u98 98) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z297,Z5173,Z297,Z297⟩,⟨Z1104,Z6186,Z1104,Z1104⟩,⟨Z1948,Z6905,Z1948,Z1948⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R (R Z7505 u82 82) u105 105),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z497,Z5378,Z497,Z497⟩,⟨(R u96 Z1238 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7042 u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3432,(R (R Z7636 u89 89) u105 105),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5723,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1501,(R (R Z6541 u98 98) u105 105),Z1501,Z1501⟩,⟨Z2337,(R (R Z7210 u82 82) u118 118),Z2337,Z2337⟩,⟨Z3875,(R (R Z7762 u98 98) u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z180,Z5059,Z180,Z180⟩,⟨Z941,(R Z6008 u116 116),Z941,Z941⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6799 u82 82) u105 105),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R Z7401 u82 82) u98 98),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z336,Z5224,Z336,Z336⟩,⟨Z1151,Z6242,Z1151,Z1151⟩,⟨Z1991,(R Z6939 u105 105),Z1991,Z1991⟩,⟨Z3115,(R (R (R Z7526 u82 82) u98 98) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5453,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R Z1330 u58 58),(R Z6408 u89 89),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2204,(R Z7087 u82 82),Z2204,Z2204⟩,⟨Z3542,(R (R Z7668 u105 105) u118 118),Z3542,Z3542⟩⟩,⟨⟨Z670,Z5765,Z670,Z670⟩,⟨(R u32 Z1530 32),(R Z6584 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),(R (R Z7243 u89 89) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z4757,(R Z7802 u105 105),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5077,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z998,Z6070,Z998,Z998⟩,⟨Z1832,(R (R Z6833 u89 89) u116 116),Z1832,Z1832⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7434 u89 89) u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z372,Z5266,Z372,Z372⟩,⟨Z1178,(R Z6274 u118 118),Z1178,Z1178⟩,⟨Z2019,Z6974,Z2019,Z2019⟩,⟨(R u122 Z3190 122),(R (R Z7560 u82 82) u118 118),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z561,Z5534,Z561,Z561⟩,⟨(R u123 Z1405 123),(R Z6456 u98 98),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2253 48),(R (R Z7123 u89 89) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3680,(R (R Z7700 u89 89) u118 118),Z3680,Z3680⟩⟩,⟨⟨Z714,Z5813,Z714,Z714⟩,⟨(R u32 Z1575 32),(R (R Z6634 u105 105) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2406 48),(R (R Z7273 u105 105) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4904,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z748,Z5871,Z748,Z748⟩,⟨(R u32 Z1632 32),Z6723,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2472 112),(R Z7333 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z285,Z5138,Z285,Z285⟩,⟨Z1082,(R Z6141 u105 105),Z1082,Z1082⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6868 u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u122 Z2984 122),(R Z7482 u118 118),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z475,Z5330,Z475,Z475⟩,⟨(R u32 Z1206 32),(R Z6326 u116 116),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),(R Z7003 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3331,Z7597,Z3331,Z3331⟩⟩,⟨⟨Z607,Z5649,Z607,Z607⟩,⟨(R u96 Z1458 96),(R (R Z6514 u89 89) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R Z7177 u89 89),Z2312,Z2312⟩,⟨Z3764,(R (R Z7735 u98 98) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z160,Z4992,Z160,Z160⟩,⟨(R u48 (R u32 Z796 32) 48),Z5978,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6769 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2646,(R Z7363 u105 105),Z2646,Z2646⟩⟩,⟨⟨Z308,Z5184,Z308,Z308⟩,⟨Z1114,(R Z6194 u98 98),Z1114,Z1114⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6912 u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z501,Z5389,Z501,Z501⟩,⟨(R u96 Z1245 96),(R Z6370 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,Z7052,Z2145,Z2145⟩,⟨Z3439,(R Z7642 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z646,Z5733,Z646,Z646⟩,⟨Z1508,(R (R Z6546 u98 98) u116 116),Z1508,Z1508⟩,⟨(R Z2344 u105 105),(R Z7221 u116 116),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3880,(R Z7771 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z184,Z5063,Z184,Z184⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6034,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6808 u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2795,(R (R Z7405 u82 82) u116 116),Z2795,Z2795⟩⟩,⟨⟨Z345,Z5242,Z345,Z345⟩,⟨Z1160,(R Z6250 u89 89),Z1160,Z1160⟩,⟨Z1996,(R (R Z6949 u82 82) u98 98),Z1996,Z1996⟩,⟨Z3141,(R (R Z7534 u82 82) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z539,Z5476,Z539,Z539⟩,⟨Z1360,Z6418,Z1360,Z1360⟩,⟨Z2224,(R Z7097 u98 98),Z2224,Z2224⟩,⟨Z3591,(R Z7674 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z679,Z5784,Z679,Z679⟩,⟨(R u32 Z1535 32),(R Z6608 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R Z7256 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z4769,Z7814,Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5091,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1005,(R Z6075 u105 105),Z1005,Z1005⟩,⟨Z1851,(R Z6839 u98 98),Z1851,Z1851⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7438 u89 89) u116 116),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z379,Z5280,Z379,Z379⟩,⟨Z1185,Z6290,Z1185,Z1185⟩,⟨Z2024,(R (R Z6982 u89 89) u98 98),Z2024,Z2024⟩,⟨Z3211,(R Z7571 u105 105),Z3211,Z3211⟩⟩,⟨⟨Z565,Z5543,Z565,Z565⟩,⟨(R u32 Z1418 32),(R Z6466 u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),(R (R Z7130 u98 98) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3712,(R (R Z7706 u89 89) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z720,Z5828,Z720,Z720⟩,⟨(R u32 Z1579 32),(R Z6638 u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2410 48),(R Z7282 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4916,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z763,Z5895,Z763,Z763⟩,⟨(R u96 Z1645 96),(R Z6737 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7345 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z289,Z5143,Z289,Z289⟩,⟨(R (R Z1093 u81 81) u117 117),(R Z6146 u116 116),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1925,(R Z6887 u82 82),Z1925,Z1925⟩,⟨(R u122 (R u114 Z2990 114) 122),(R Z7492 u82 82),(R u122 (R u114 Z2990 114) 122),(R u122 (R u114 Z2990 114) 122)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5342,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1216 32),Z6334,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),(R Z7009 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3339,Z7608,Z3339,Z3339⟩⟩,⟨⟨Z616,Z5671,Z616,Z616⟩,⟨Z1482,(R Z6520 u89 89),Z1482,Z1482⟩,⟨Z2316,(R Z7191 u89 89),Z2316,Z2316⟩,⟨Z3859,(R (R Z7743 u98 98) u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5014,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5994,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6782 u89 89),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7376,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5192,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1129,(R Z6210 u116 116),Z1129,Z1129⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6922 u98 98),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z3078 u58 58),(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z509,Z5413,Z509,Z509⟩,⟨(R u57 Z1258 57),(R (R Z6378 u82 82) u116 116),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R Z2162 u58 58),(R Z7071 u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3455,(R (R Z7647 u98 98) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z657,Z5745,Z657,Z657⟩,⟨(R Z1515 u89 89),(R Z6566 u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2348,(R Z7231 u105 105),Z2348,Z2348⟩,⟨Z3886,(R Z7781 u105 105),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z188,Z5067,Z188,Z188⟩,⟨(R (R Z984 u81 81) u115 115),(R Z6048 u82 82),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z6820,Z1818,Z1818⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7416 u105 105),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z349,Z5257,Z349,Z349⟩,⟨Z1164,Z6260,Z1164,Z1164⟩,⟨Z2006,(R (R Z6954 u82 82) u118 118),Z2006,Z2006⟩,⟨(R Z3154 u121 121),(R Z7542 u82 82),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z546,Z5484,Z546,Z546⟩,⟨Z1374,(R Z6428 u116 116),Z1374,Z1374⟩,⟨(R u123 Z2234 123),(R Z7111 u105 105),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3617,(R (R (R Z7690 u89 89) u98 98) u105 105),Z3617,Z3617⟩⟩,⟨⟨Z694,Z5792,Z694,Z694⟩,⟨(R u96 Z1549 96),Z6616,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),(R Z7260 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z4776,(R (R Z7823 u105 105) u118 118),Z4776,Z4776⟩⟩⟩,⟨⟨⟨Z247,Z5101,Z247,Z247⟩,⟨(R Z1036 u82 82),Z6102,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6847 u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2864,(R Z7444 u98 98),Z2864,Z2864⟩⟩,⟨⟨Z391,Z5293,Z391,Z391⟩,⟨Z1189,Z6304,Z1189,Z1189⟩,⟨Z2028,(R (R Z6986 u89 89) u116 116),Z2028,Z2028⟩,⟨(R u123 Z3248 123),(R Z7579 u89 89),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z581,Z5555,Z581,Z581⟩,⟨(R u32 Z1425 32),(R Z6476 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),(R Z7136 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3724,(R (R (R Z7712 u89 89) u105 105) u116 116),Z3724,Z3724⟩⟩,⟨⟨Z735,Z5837,Z735,Z735⟩,⟨(R u96 Z1599 96),(R Z6650 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R Z7300 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z740,Z5859,Z740,Z740⟩,⟨(R u96 Z1604 96),(R Z6670 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R (R Z7313 u82 82) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5116,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1041 u82 82) u116 116),Z6122,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),(R Z6857 u116 116),(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7461 u105 105),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z5305,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1195,(R Z6310 u98 98),Z1195,Z1195⟩,⟨(R u48 Z2041 48),(R Z6993 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7584 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z594,Z5582,Z594,Z594⟩,⟨(R u96 Z1440 96),(R Z6500 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2292,(R (R Z7153 u105 105) u118 118),Z2292,Z2292⟩,⟨Z3741,(R (R Z7719 u89 89) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4933,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z772,Z5954,Z772,Z772⟩,⟨(R u96 Z1650 96),Z6747,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z7352 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z294,Z5150,Z294,Z294⟩,⟨Z1100,Z6174,Z1100,Z1100⟩,⟨Z1936,(R Z6895 u116 116),Z1936,Z1936⟩,⟨(R u123 Z3032 123),(R (R Z7502 u82 82) u98 98),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z492,Z5362,Z492,Z492⟩,⟨(R u96 Z1232 96),(R Z6356 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u57 Z2086 57),(R Z7021 u105 105),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3395,(R (R Z7633 u89 89) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z628,Z5706,Z628,Z628⟩,⟨Z1488,(R Z6534 u98 98),Z1488,Z1488⟩,⟨Z2331,(R (R Z7204 u82 82) u89 89),Z2331,Z2331⟩,⟨Z3864,(R (R Z7753 u98 98) u105 105),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z176,Z5055,Z176,Z176⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6002 u105 105),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6795 u82 82) u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2750,(R Z7391 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z331,Z5213,Z331,Z331⟩,⟨(R (R Z1146 u82 82) u118 118),Z6230,(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨Z1988,(R Z6936 u98 98),Z1988,Z1988⟩,⟨Z3109,(R (R Z7523 u82 82) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z519,Z5423,Z519,Z519⟩,⟨Z1309,(R Z6405 u89 89),Z1309,Z1309⟩,⟨Z2193,(R Z7083 u82 82),Z2193,Z2193⟩,⟨Z3510,(R Z7661 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z667,Z5759,Z667,Z667⟩,⟨(R u32 Z1520 32),(R Z6576 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2359 48),(R Z7240 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z4751,(R (R Z7797 u105 105) u116 116),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z193,Z5072,Z193,Z193⟩,⟨Z990,(R Z6062 u98 98),Z990,Z990⟩,⟨Z1824,(R Z6830 u89 89),Z1824,Z1824⟩,⟨Z2822,(R Z7428 u116 116),Z2822,Z2822⟩⟩,⟨⟨Z354,Z5263,Z354,Z354⟩,⟨Z1173,(R Z6268 u105 105),Z1173,Z1173⟩,⟨Z2016,(R Z6966 u118 118),Z2016,Z2016⟩,⟨(R Z3180 u58 58),(R (R Z7551 u82 82) u105 105),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z557,Z5507,Z557,Z557⟩,⟨(R u123 Z1396 123),(R Z6449 u89 89),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2247 48),(R Z7120 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3658,(R Z7697 u89 89),Z3658,Z3658⟩⟩,⟨⟨Z704,Z5810,Z704,Z704⟩,⟨(R u96 Z1561 96),(R (R Z6631 u105 105) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),Z7268,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4900,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z744,Z5868,Z744,Z744⟩,⟨(R u32 Z1627 32),(R Z6688 u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R Z7322 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z281,Z5128,Z281,Z281⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6132 u98 98),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1899,(R (R Z6863 u105 105) u116 116),Z1899,Z1899⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7469 u105 105) u118 118),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z459,Z5312,Z459,Z459⟩,⟨Z1199,Z6320,Z1199,Z1199⟩,⟨(R u48 Z2048 48),(R Z7000 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7592 u98 98) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z601,Z5603,Z601,Z601⟩,⟨(R u96 Z1450 96),(R (R Z6508 u89 89) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,(R Z7159 u116 116),Z2308,Z2308⟩,⟨Z3761,(R Z7729 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,Z4969,Z141,Z141⟩,⟨Z777,Z5966,Z777,Z777⟩,⟨(R u96 Z1654 96),(R Z6758 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z7358 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z298,Z5177,Z298,Z298⟩,⟨Z1105,(R Z6189 u89 89),Z1105,Z1105⟩,⟨Z1950,(R Z6906 u89 89),Z1950,Z1950⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R (R Z7506 u82 82) u116 116),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z498,Z5381,Z498,Z498⟩,⟨(R u96 Z1241 96),(R (R Z6360 u82 82) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z7046 u105 105),Z2136,Z2136⟩,⟨Z3433,(R (R Z7637 u89 89) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5724,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1502,(R (R Z6542 u98 98) u105 105),Z1502,Z1502⟩,⟨Z2341,(R Z7211 u82 82),Z2341,Z2341⟩,⟨Z3876,(R Z7765 u98 98),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z181,Z5060,Z181,Z181⟩,⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z6010 u118 118),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1796,(R Z6802 u82 82),Z1796,Z1796⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7402 u82 82),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z341,Z5230,Z341,Z341⟩,⟨Z1155,Z6244,Z1155,Z1155⟩,⟨Z1992,(R Z6940 u116 116),Z1992,Z1992⟩,⟨Z3121,(R (R Z7527 u82 82) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5455,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u122 Z1349 122),(R Z6410 u98 98),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2207,(R (R Z7088 u82 82) u105 105),Z2207,Z2207⟩,⟨Z3564,(R Z7669 u105 105),Z3564,Z3564⟩⟩,⟨⟨Z671,Z5767,Z671,Z671⟩,⟨(R u32 Z1531 32),Z6598,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),(R Z7244 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z4758,(R (R Z7803 u116 116) u118 118),Z4758,Z4758⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5078,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z999,Z6072,Z999,Z999⟩,⟨Z1834,(R (R Z6834 u89 89) u118 118),Z1834,Z1834⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7435 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z374,Z5267,Z374,Z374⟩,⟨Z1180,(R Z6276 u118 118),Z1180,Z1180⟩,⟨Z2020,(R Z6975 u105 105),Z2020,Z2020⟩,⟨(R u122 Z3191 122),(R Z7563 u82 82),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z562,Z5537,Z562,Z562⟩,⟨(R u123 Z1406 123),Z6462,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2254 48),(R Z7124 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3707,(R Z7701 u89 89),Z3707,Z3707⟩⟩,⟨⟨Z715,Z5814,Z715,Z715⟩,⟨(R u32 Z1576 32),(R (R Z6635 u105 105) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R Z7274 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4804⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4910,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z749,Z5872,Z749,Z749⟩,⟨(R u32 Z1642 32),(R Z6724 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7336 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z286,Z5140,Z286,Z286⟩,⟨(R Z1089 u81 81),(R Z6142 u105 105),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6869 u116 116) u118 118),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u122 Z2985 122),(R Z7489 u82 82),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z478,Z5335,Z478,Z478⟩,⟨(R u32 Z1210 32),(R Z6328 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),(R Z7004 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3333,(R Z7598 u105 105),Z3333,Z3333⟩⟩,⟨⟨Z611,Z5652,Z611,Z611⟩,⟨Z1466,(R (R Z6515 u89 89) u118 118),Z1466,Z1466⟩,⟨Z2313,(R Z7181 u105 105),Z2313,Z2313⟩,⟨Z3829,(R Z7737 u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z161,Z5001,Z161,Z161⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z5986 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6771,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2647,(R Z7370 u105 105),Z2647,Z2647⟩⟩,⟨⟨Z309,Z5185,Z309,Z309⟩,⟨Z1115,Z6202,Z1115,Z1115⟩,⟨(R Z1972 u98 98),Z6916,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3052,(R (R Z7513 u82 82) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z506,Z5393,Z506,Z506⟩,⟨(R u96 Z1247 96),(R Z6372 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2151,(R Z7057 u89 89),Z2151,Z2151⟩,⟨Z3451,(R Z7643 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z650,Z5738,Z650,Z650⟩,⟨Z1512,(R (R Z6548 u98 98) u116 116),Z1512,Z1512⟩,⟨Z2345,(R Z7227 u89 89),Z2345,Z2345⟩,⟨Z3881,(R (R Z7776 u105 105) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z185,Z5064,Z185,Z185⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6038,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6811 u105 105),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2796,(R Z7407 u82 82),Z2796,Z2796⟩⟩,⟨⟨Z346,Z5243,Z346,Z346⟩,⟨Z1161,(R Z6252 u89 89),Z1161,Z1161⟩,⟨Z2001,(R Z6950 u82 82),Z2001,Z2001⟩,⟨Z3147,(R Z7535 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z541,Z5477,Z541,Z541⟩,⟨Z1362,(R Z6422 u105 105),Z1362,Z1362⟩,⟨(R u123 Z2225 123),(R Z7100 u105 105),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3614,(R Z7678 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z680,Z5785,Z680,Z680⟩,⟨(R u96 Z1546 96),(R Z6610 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),Z7257,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z4773,(R (R (R Z7818 u105 105) u116 116) u118 118),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5093,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1014,(R Z6076 u105 105),Z1014,Z1014⟩,⟨Z1853,(R Z6840 u98 98),Z1853,Z1853⟩,⟨Z2840,(R (R Z7439 u89 89) u118 118),Z2840,Z2840⟩⟩,⟨⟨Z380,Z5284,Z380,Z380⟩,⟨Z1186,(R Z6294 u82 82),Z1186,Z1186⟩,⟨Z2025,(R Z6983 u89 89),Z2025,Z2025⟩,⟨(R Z3233 u59 59),(R Z7572 u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z567,Z5547,Z567,Z567⟩,⟨(R u32 Z1419 32),(R Z6467 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),(R (R Z7131 u98 98) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3715,(R (R Z7707 u89 89) u118 118),Z3715,Z3715⟩⟩,⟨⟨Z721,Z5832,Z721,Z721⟩,⟨(R u32 Z1580 32),(R Z6639 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),(R Z7286 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4926,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z764,Z5907,Z764,Z764⟩,⟨(R u96 Z1646 96),Z6739,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R (R Z7346 u89 89) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z290,Z5144,Z290,Z290⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z6148 u116 116),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1929,Z6889,Z1929,Z1929⟩,⟨(R u122 Z2991 122),(R Z7493 u82 82),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z486,Z5343,Z486,Z486⟩,⟨(R u32 Z1218 32),Z6346,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z7010 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3341,(R (R Z7612 u105 105) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z617,Z5679,Z617,Z617⟩,⟨Z1483,(R Z6529 u89 89),Z1483,Z1483⟩,⟨Z2318,(R Z7195 u105 105),Z2318,Z2318⟩,⟨Z3860,(R Z7747 u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z172,Z5016,Z172,Z172⟩,⟨(R u112 (R u96 Z823 96) 112),Z5996,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6783 u98 98),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7377 u105 105) u116 116),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5196,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R Z1142 u82 82),(R Z6212 u116 116),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6925 u105 105),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R (R Z7517 u82 82) u89 89) u118 118),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z510,Z5414,Z510,Z510⟩,⟨(R u57 Z1261 57),(R (R Z6380 u82 82) u116 116),(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u122 Z2178 122),Z7074,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3456,(R Z7648 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z660,Z5746,Z660,Z660⟩,⟨Z1516,(R Z6568 u98 98),Z1516,Z1516⟩,⟨(R u48 Z2349 48),(R Z7232 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z4734,(R (R Z7782 u116 116) u118 118),Z4734,Z4734⟩⟩⟩,⟨⟨⟨Z189,Z5068,Z189,Z189⟩,⟨(R (R Z985 u81 81) u115 115),Z6050,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1819,(R Z6822 u105 105),Z1819,Z1819⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7423 u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z350,Z5259,Z350,Z350⟩,⟨Z1166,Z6262,Z1166,Z1166⟩,⟨Z2007,Z6959,Z2007,Z2007⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7545 u82 82),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z547,Z5487,Z547,Z547⟩,⟨(R Z1382 u59 59),(R Z6430 u118 118),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u123 Z2235 123),(R Z7112 u116 116),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3618,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z695,Z5794,Z695,Z695⟩,⟨(R u96 Z1556 96),Z6626,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),Z7261,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z4779,(R (R Z7826 u105 105) u118 118),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z261,Z5104,Z261,Z261⟩,⟨(R (R Z1037 u82 82) u116 116),Z6106,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6849 u105 105),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2865,(R (R Z7446 u98 98) u105 105),Z2865,Z2865⟩⟩,⟨⟨Z392,Z5294,Z392,Z392⟩,⟨Z1190,(R Z6305 u89 89),Z1190,Z1190⟩,⟨Z2029,(R (R Z6987 u89 89) u118 118),Z2029,Z2029⟩,⟨(R u123 Z3255 123),(R Z7580 u89 89),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z588,Z5557,Z588,Z588⟩,⟨(R u32 Z1426 32),Z6492,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),(R Z7138 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3733,(R (R (R Z7713 u89 89) u105 105) u118 118),Z3733,Z3733⟩⟩,⟨⟨Z736,Z5848,Z736,Z736⟩,⟨(R u96 Z1600 96),(R Z6651 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z741,Z5862,Z741,Z741⟩,⟨(R u96 Z1606 96),(R Z6672 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R Z7316 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5118,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1042,(R Z6126 u89 89),Z1042,Z1042⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6858 u118 118),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2890 u118 118),(R Z7462 u116 116),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z5306,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1196,(R Z6312 u98 98),Z1196,Z1196⟩,⟨(R u48 Z2044 48),(R (R Z6994 u98 98) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7587 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z595,Z5583,Z595,Z595⟩,⟨(R u96 Z1444 96),(R Z6502 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z7154 u105 105),Z2295,Z2295⟩,⟨Z3758,(R (R Z7722 u89 89) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4940,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z773,Z5958,Z773,Z773⟩,⟨(R u96 Z1651 96),(R Z6750 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z7353 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z295,Z5156,Z295,Z295⟩,⟨Z1101,(R Z6178 u82 82),Z1101,Z1101⟩,⟨Z1941,(R Z6896 u118 118),Z1941,Z1941⟩,⟨(R u123 Z3035 123),(R Z7503 u82 82),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z495,Z5368,Z495,Z495⟩,⟨(R u96 Z1235 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u57 Z2089 57),(R Z7023 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3397,(R Z7634 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z634,Z5707,Z634,Z634⟩,⟨Z1489,(R Z6536 u98 98),Z1489,Z1489⟩,⟨Z2335,(R (R Z7208 u82 82) u105 105),Z2335,Z2335⟩,⟨Z3873,(R (R (R Z7754 u98 98) u116 116) u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z177,Z5056,Z177,Z177⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6003 u105 105),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6796 u82 82) u98 98),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2754,Z7394,Z2754,Z2754⟩⟩,⟨⟨Z332,Z5217,Z332,Z332⟩,⟨(R (R Z1147 u82 82) u118 118),Z6234,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1989,Z6937,Z1989,Z1989⟩,⟨(R u57 Z3111 57),(R (R (R Z7524 u82 82) u98 98) u105 105),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z522,Z5427,Z522,Z522⟩,⟨Z1312,(R Z6406 u89 89),Z1312,Z1312⟩,⟨Z2198,(R (R Z7084 u82 82) u89 89),Z2198,Z2198⟩,⟨Z3528,(R Z7662 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z668,Z5760,Z668,Z668⟩,⟨(R u32 Z1522 32),(R Z6578 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R (R Z7241 u89 89) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z4753,(R (R Z7798 u105 105) u118 118),Z4753,Z4753⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5073,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z992,(R Z6064 u98 98),Z992,Z992⟩,⟨Z1827,(R Z6831 u89 89),Z1827,Z1827⟩,⟨Z2823,(R Z7429 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z356,Z5264,Z356,Z356⟩,⟨Z1175,(R Z6270 u116 116),Z1175,Z1175⟩,⟨Z2017,(R Z6971 u89 89),Z2017,Z2017⟩,⟨(R Z3181 u58 58),(R (R Z7553 u82 82) u116 116),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z559,Z5508,Z559,Z559⟩,⟨Z1403,(R Z6450 u89 89),Z1403,Z1403⟩,⟨(R u48 Z2248 48),(R (R Z7121 u89 89) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3672,(R (R Z7698 u89 89) u105 105),Z3672,Z3672⟩⟩,⟨⟨Z705,Z5811,Z705,Z705⟩,⟨(R u32 Z1573 32),(R (R Z6632 u105 105) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),Z7271,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4902,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z746,Z5869,Z746,Z746⟩,⟨(R u32 Z1628 32),Z6698,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),(R Z7325 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z282,Z5133,Z282,Z282⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6138,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6864 u105 105) u118 118),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7470 u105 105),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z471,Z5313,Z471,Z471⟩,⟨Z1200,(R Z6322 u105 105),Z1200,Z1200⟩,⟨(R u48 Z2050 48),Z7001,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7593 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z605,Z5610,Z605,Z605⟩,⟨(R u96 Z1451 96),(R (R Z6510 u89 89) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,(R Z7162 u116 116),Z2310,Z2310⟩,⟨Z3762,(R Z7733 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z158,Z4981,Z158,Z158⟩,⟨(R u48 (R u32 Z787 32) 48),Z5970,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6763,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z7361 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z299,Z5178,Z299,Z299⟩,⟨Z1108,(R Z6190 u89 89),Z1108,Z1108⟩,⟨Z1954,(R Z6910 u105 105),Z1954,Z1954⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R Z7507 u82 82) u118 118),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z499,Z5386,Z499,Z499⟩,⟨(R u96 Z1242 96),(R (R Z6362 u82 82) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2138,(R Z7047 u116 116),Z2138,Z2138⟩,⟨Z3434,(R (R Z7638 u89 89) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5728,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1506,(R (R Z6543 u98 98) u105 105),Z1506,Z1506⟩,⟨(R Z2342 u105 105),(R Z7216 u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3878,(R Z7769 u105 105),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z182,Z5061,Z182,Z182⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6012 u118 118),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1798,(R Z6805 u82 82),Z1798,Z1798⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7403 u82 82),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z343,Z5236,Z343,Z343⟩,⟨Z1158,Z6246,Z1158,Z1158⟩,⟨Z1993,Z6945,Z1993,Z1993⟩,⟨(R u57 Z3124 57),(R (R Z7530 u82 82) u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5463,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u122 Z1352 122),(R Z6412 u98 98),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R Z2212 u59 59),(R (R Z7090 u82 82) u118 118),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3572,(R Z7672 u105 105),Z3572,Z3572⟩⟩,⟨⟨Z676,Z5778,Z676,Z676⟩,⟨(R u32 Z1532 32),(R Z6602 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),(R Z7247 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z4760,(R Z7804 u116 116),Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5083,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1002,(R Z6073 u105 105),Z1002,Z1002⟩,⟨Z1839,(R Z6835 u89 89),Z1839,Z1839⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7436 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z377,Z5272,Z377,Z377⟩,⟨Z1181,Z6278,Z1181,Z1181⟩,⟨Z2021,(R Z6976 u116 116),Z2021,Z2021⟩,⟨(R u122 Z3203 122),(R Z7567 u89 89),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z563,Z5538,Z563,Z563⟩,⟨(R Z1407 u89 89),Z6464,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2255 48),(R Z7127 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3708,(R Z7704 u89 89),Z3708,Z3708⟩⟩,⟨⟨Z718,Z5815,Z718,Z718⟩,⟨(R u32 Z1577 32),(R (R Z6636 u105 105) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2408 48),(R Z7277 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4911,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z761,Z5883,Z761,Z761⟩,⟨(R u96 Z1643 96),(R Z6725 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R (R Z7343 u89 89) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z287,Z5141,Z287,Z287⟩,⟨(R (R Z1090 u81 81) u117 117),(R Z6143 u105 105),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6870 u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u122 Z2988 122),(R (R Z7490 u82 82) u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5336,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1212 32),(R Z6330 u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),Z7005,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3335,Z7601,Z3335,Z3335⟩⟩,⟨⟨Z612,Z5658,Z612,Z612⟩,⟨Z1476,(R (R Z6516 u89 89) u118 118),Z1476,Z1476⟩,⟨Z2314,Z7184,Z2314,Z2314⟩,⟨Z3830,(R (R Z7741 u98 98) u105 105),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5002,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z5990 u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1723,(R Z6772 u105 105),Z1723,Z1723⟩,⟨Z2648,(R Z7371 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z310,Z5186,Z310,Z310⟩,⟨Z1119,(R Z6205 u105 105),Z1119,Z1119⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6918 u82 82),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7514 u82 82) u89 89),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z507,Z5394,Z507,Z507⟩,⟨Z1250,(R (R Z6374 u82 82) u105 105),Z1250,Z1250⟩,⟨Z2154,(R Z7058 u98 98),Z2154,Z2154⟩,⟨Z3452,(R (R Z7645 u98 98) u105 105),Z3452,Z3452⟩⟩,⟨⟨Z651,Z5743,Z651,Z651⟩,⟨(R Z1513 u89 89),(R (R Z6552 u98 98) u118 118),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R Z2346 u105 105),(R Z7228 u98 98),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3882,(R (R Z7777 u105 105) u118 118),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z186,Z5065,Z186,Z186⟩,⟨Z967,Z6042,Z967,Z967⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6818 u89 89),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2797,(R Z7412 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z347,Z5247,Z347,Z347⟩,⟨Z1162,(R Z6254 u98 98),Z1162,Z1162⟩,⟨Z2002,(R Z6951 u82 82),Z2002,Z2002⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7539 u82 82) u105 105),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z542,Z5479,Z542,Z542⟩,⟨Z1368,(R Z6424 u105 105),Z1368,Z1368⟩,⟨(R u123 Z2232 123),(R Z7107 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3615,(R (R Z7688 u89 89) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z692,Z5787,Z692,Z692⟩,⟨(R u96 Z1547 96),(R Z6612 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z7258 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z4774,(R (R Z7819 u105 105) u116 116),Z4774,Z4774⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5098,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1021,(R Z6082 u118 118),Z1021,Z1021⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6841 u98 98) u105 105),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2841,(R Z7440 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z382,Z5287,Z382,Z382⟩,⟨Z1187,Z6298,Z1187,Z1187⟩,⟨Z2026,(R Z6984 u89 89),Z2026,Z2026⟩,⟨(R Z3234 u59 59),(R Z7573 u118 118),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z568,Z5548,Z568,Z568⟩,⟨(R u32 Z1420 32),(R Z6468 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R (R Z7132 u98 98) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3716,(R Z7708 u89 89),Z3716,Z3716⟩⟩,⟨⟨Z723,Z5833,Z723,Z723⟩,⟨(R u32 Z1581 32),(R Z6640 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2428 112),Z7289,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4927,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z765,Z5922,Z765,Z765⟩,⟨(R u96 Z1647 96),(R Z6741 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R (R Z7347 u89 89) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z291,Z5145,Z291,Z291⟩,⟨Z1095,(R Z6150 u118 118),Z1095,Z1095⟩,⟨Z1930,(R Z6890 u89 89),Z1930,Z1930⟩,⟨(R u122 (R u114 Z2992 114) 122),(R (R Z7494 u82 82) u105 105),(R u122 (R u114 Z2992 114) 122),(R u122 (R u114 Z2992 114) 122)⟩⟩,⟨⟨Z488,Z5353,Z488,Z488⟩,⟨(R u32 Z1219 32),Z6348,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),(R (R Z7016 u105 105) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3392,(R (R Z7613 u105 105) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z618,Z5686,Z618,Z618⟩,⟨Z1484,(R Z6530 u89 89),Z1484,Z1484⟩,⟨Z2319,Z7198,Z2319,Z2319⟩,⟨Z3861,(R (R (R Z7748 u98 98) u105 105) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z173,Z5019,Z173,Z173⟩,⟨Z894,Z5998,Z894,Z894⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6786 u105 105),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7378 u105 105) u118 118),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5198,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1143 u82 82) u118 118),(R Z6214 u118 118),(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1977,Z6931,Z1977,Z1977⟩,⟨Z3105,(R (R Z7518 u82 82) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z511,Z5416,Z511,Z511⟩,⟨(R u57 Z1267 57),(R (R Z6382 u82 82) u118 118),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u122 Z2181 122),(R Z7075 u105 105),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3458,(R Z7653 u105 105),Z3458,Z3458⟩⟩,⟨⟨Z663,Z5749,Z663,Z663⟩,⟨(R Z1517 u89 89),(R Z6573 u105 105),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2350 48),Z7234,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z4736,(R Z7786 u116 116),Z4736,Z4736⟩⟩⟩,⟨⟨⟨Z190,Z5069,Z190,Z190⟩,⟨(R (R Z986 u81 81) u115 115),Z6054,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1820,(R Z6823 u116 116),Z1820,Z1820⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7425,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z351,Z5260,Z351,Z351⟩,⟨Z1167,Z6264,Z1167,Z1167⟩,⟨Z2009,(R Z6960 u89 89),Z2009,Z2009⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7546 u82 82) u105 105) u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z548,Z5493,Z548,Z548⟩,⟨(R Z1385 u59 59),(R Z6432 u118 118),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R Z2237 u105 105),(R Z7113 u118 118),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3619,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z697,Z5801,Z697,Z697⟩,⟨(R u96 Z1557 96),Z6628,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R Z7265 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z4785,(R Z7829 u105 105),Z4785,Z4785⟩⟩⟩,⟨⟨⟨Z262,Z5105,Z262,Z262⟩,⟨(R (R Z1038 u82 82) u116 116),Z6110,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1869 u116 116),(R Z6850 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2866,(R (R Z7447 u98 98) u116 116),Z2866,Z2866⟩⟩,⟨⟨Z403,Z5298,Z403,Z403⟩,⟨Z1191,(R Z6306 u89 89),Z1191,Z1191⟩,⟨(R u48 Z2032 48),(R Z6988 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3261,(R (R Z7581 u89 89) u105 105),Z3261,Z3261⟩⟩,⟨⟨Z590,Z5558,Z590,Z590⟩,⟨(R u32 Z1430 32),(R (R Z6494 u89 89) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2285 112),(R Z7139 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3735,(R (R Z7714 u89 89) u105 105),Z3735,Z3735⟩⟩,⟨⟨Z737,Z5849,Z737,Z737⟩,⟨(R u96 Z1601 96),(R Z6652 u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R (R Z7310 u82 82) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32754 ok32754)
