import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s30233 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3514795) (lf 891797393312727066) (lf 1155209)) (node (lf 59926403964965) (lf 8043618172535514284062) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 725164211797442572) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 9224416946743304585224) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789811215) (lf 7527046280379342618640) (lf 8560181053094384680996) (lf 43432789811215)) (node (lf 1499191) (lf 9150566937645734903848) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731860) (lf 1157536164975558678) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114800311) (lf 1062926485121548300) (lf 17114800311) (lf 17114800311))) (node (node (lf 84628054252200188107210772) (lf 8855256894083166552088) (lf 1044943972181000234) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 9372026949020989390894) (lf 16980091037) (lf 16980091037)) (node (lf 104576584816600607743361050) (lf 141302814277674) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114816735) (lf 7453367389375915655182) (lf 17114816735) (lf 17114816735))) (node (node (lf 8191210140627843104918) (lf 7822239228152575868956) (lf 9224416980828165046342) (lf 8191210140627843104918)) (node (lf 179226167328839) (lf 9372026965513663807564) (lf 179226167328839) (lf 179226167328839)) (node (lf 761945) (lf 7453124191697502322696) (lf 761945) (lf 761945)) (node (lf 3309861) (lf 8781388851895389683734) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989885655154697) (lf 3539313) (lf 8560181047596826542106) (lf 1188989885655154697)) (node (lf 61026184060971) (lf 8855392005370522796062) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858300615) (lf 1044923633632083980) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438094895) (lf 6051207673089068548108) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44533509398537) (lf 9150485859658302554128) (lf 891803990382428198) (lf 44533509398537)) (node (lf 3825639449) (lf 9371783753541599313964) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 1157536165243994138) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693423836756377656) (lf 9224416948942327840780) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 6107144219) (lf 9371873814539030609944) (lf 1126029657402867754) (lf 6107144219)) (node (lf 12819292335) (lf 8855364996966898057270) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 891820489163980868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 8781596013080202592270) (lf 3350935) (lf 3350935))) (node (node (lf 160532187643941) (lf 8043699236229295472668) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502125765) (lf 9298122900026426048596) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 7748326140072920563720) (lf 1712289) (lf 1712289)) (node (lf 3195187) (lf 945838390623223830) (lf 3195187) (lf 3195187)))) (node (node (node (lf 352269) (lf 3506557) (lf 9224434971037418749978) (lf 352269)) (node (lf 1071961176664227982) (lf 7379481348182792060968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125265038) (lf 1157532865903755278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 8781343810401557757964) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1243039680132481045) (lf 8043483061248158040088) (lf 7748515307749944885286) (lf 1243039680132481045)) (node (lf 34638576050203) (lf 6863008546213539004462) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 1157554857613033508) (lf 14967038151) (lf 14967038151)) (node (lf 69827243499579) (lf 8559982882616152113166) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025429) (lf 7600770212876601507868) (lf 1044946171204288562) (lf 33537051025429)) (node (lf 1564857) (lf 8855364999165921312826) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 1157555959406379078) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 747678905359712276) (lf 3490065) (lf 3490065))) (node (node (lf 126455515512999) (lf 9372026939125384740892) (lf 126455515512999) (lf 126455515512999)) (node (lf 8560262142083443753096) (lf 88520619204628) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 7748380183268449107976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 9224443976037650251798) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42334217707533) (lf 6420169578360718196752) (lf 1125990074983727140) (lf 42334217707533)) (node (lf 16174686381) (lf 7822320299542938452008) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 891801246838079508) (lf 16174948557) (lf 16174948557)) (node (lf 9445818463007429755056) (lf 8707610877302113878028) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47832447049751) (lf 9297915701458217795608) (lf 108856349179946) (lf 47832447049751)) (node (lf 4094124061) (lf 9371864819434403758126) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 3355787297) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227553852) (lf 78068681359374) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 8707773037675025088580) (lf 1302559)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 1126027460996972648) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 7453376399873705295892) (lf 3490073) (lf 3490073))) (node (node (lf 128105521160359) (lf 8043564129339985739806) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 891801246032773128) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1044909887320375304) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 7453232287984164061210) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1220749) (lf 3309929) (lf 1062934181702942746) (lf 1220749)) (node (lf 90673421238059478307602444) (lf 9371783745845017919518) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 747686058225090572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 639588115719241740) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113811198828687) (lf 7379517363785671557136) (lf 8560199067492894195748) (lf 113811198828687)) (node (lf 11437260579666835947542) (lf 9372026945722454507560) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 121510330785989) (lf 1157554856673509398) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114652887) (lf 7748515293456293724172) (lf 17114652887) (lf 17114652887))) (node (node (lf 119307280507029) (lf 8043618169236979400728) (lf 945866977925742634) (lf 119307280507029)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 137447141097505) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 9224254820455253835790) (lf 2105473) (lf 2105473))) (node (node (lf 270367) (lf 9371765730346996776988) (lf 8781596046065551425610) (lf 270367)) (node (lf 1035945575865450695) (lf 7896161339924160348238) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827037) (lf 666607514460258312) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 8781397859094644441110) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11342585993) (lf 3424633) (lf 7748542322750639390746) (lf 11342585993)) (node (lf 61026049810447) (lf 9298122870339612098590) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 1157562552583929868) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 7453160222693544607756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82209907429036952849055752) (lf 7822347307946563190800) (lf 1062940778772643878) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 9150503889449974857772) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1157562553523453978) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040025) (lf 666610812995141646) (lf 2040025) (lf 2040025))) (node (node (lf 50031738740763) (lf 9371909843336049639448) (lf 945863679390810162) (lf 50031738740763)) (node (lf 17114325167) (lf 9298113876334496874550) (lf 17114325167) (lf 17114325167)) (node (lf 9224362949183415074970) (lf 945863684692525124) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 9224434964440348983310) (lf 3514795) (lf 3514795))) (node (node (lf 12148121765) (lf 9298086840443081441308) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 9372026971011221946454) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 738665109035188232) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 9224254824853300346902) (lf 3424565) (lf 3424565)))) (node (node (node (lf 614415) (lf 3408255) (lf 7231871364596804927524) (lf 614415)) (node (lf 7583703087) (lf 9150368779262130241576) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1157555955648282638) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 738667308058443788) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525703317) (lf 6862900447727854010392) (lf 9224254833649393369126) (lf 117108525703317)) (node (lf 67623924949019) (lf 9297978763947629002798) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 91270269976614) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791643) (lf 738668407033200654) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 85835946946058649289785356) (lf 8855148809891132719132) (lf 1044950569250865202) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 8043744288718243676218) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 945866983227408458) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 891794094777778196) (lf 3277077) (lf 3277077))) (node (node (lf 22542605918217) (lf 6862945487022662680606) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 1157502079175065608) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361843598065704) (lf 882780298319052808) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293509) (lf 7231862351899992031258) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13758505101) (lf 8043483056850111528976) (lf 945846087204618276) (lf 13758505101)) (node (lf 8855234388183685070992) (lf 9371864816135868874792) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 1157552657516003348) (lf 16174948497) (lf 16174948497)) (node (lf 16980582613) (lf 891789696731267084) (lf 16980582613) (lf 16980582613))) (node (node (lf 1252047979033116695) (lf 7527046284777389129752) (lf 129749620244522) (lf 1252047979033116695)) (node (lf 8389107765) (lf 9298086850338686091310) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 107762944606250) (lf 16711885001) (lf 16711885001)) (node (lf 16980599021) (lf 945833992576647182) (lf 16980599021) (lf 16980599021))) (node (node (lf 34636696870927) (lf 7379481341585722294300) (lf 8781596042767016542276) (lf 34636696870927)) (node (lf 178126521466949) (lf 9150512912042392404040) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070935) (lf 1157562559026380908) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 9224281845351552991252) (lf 3440925) (lf 3440925))) (node (node (lf 128104447385737) (lf 7379508364282998194206) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 945844441561317384) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 7453367386077380771848) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 8781397861293667696666) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1613973) (lf 3244399) (lf 7453367395972985421850) (lf 1613973)) (node (lf 130303739076749) (lf 8043699237328807100446) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 88520081686540) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416012) (lf 8559928838321111941132) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 927837191354318991) (lf 8043618164838932889616) (lf 8707809048879858073636) (lf 927837191354318991)) (node (lf 105015642742935) (lf 7600842279266732589100) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 88521021145114) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654621610198) (lf 9224263826554996965388) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 7969822190145161576596) (lf 7896107267041817853976) (lf 1126010965704917034) (lf 7969822190145161576596)) (node (lf 8523341879) (lf 9372026952319524274228) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 111061479538738) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 8707754993589701623822) (lf 1056881) (lf 1056881))) (node (node (lf 1319071) (lf 8043618171436002656284) (lf 9224434997425697816650) (lf 1319071)) (node (lf 126458200178887) (lf 9298140911126400680014) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810649) (lf 7453160220494521352200) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 909809593067323414) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13490266249) (lf 3539321) (lf 9224281848650087874586) (lf 13490266249)) (node (lf 97318524477583) (lf 9298140884738121613342) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 738678859104550926) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 693631311247785996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850316) (lf 5829873772398985314328) (lf 891803990382493734) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9371873825534146887724) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 141298250367012) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523849851) (lf 675618012786769934) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073901723) (lf 6198817663272125448220) (lf 1126007667169984562) (lf 120409073901723)) (node (lf 499769) (lf 9372026953419035902006) (lf 499769) (lf 499769)) (node (lf 8389369947) (lf 1071964474259128388) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 6051225691885624573972) (lf 3211529) (lf 3211529))) (node (node (lf 1324087980348211239) (lf 8043744272225569259548) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906181) (lf 9372026973210245202010) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958119) (lf 7748371176069194350600) (lf 1958119) (lf 1958119)) (node (lf 3350935) (lf 7748542320551616135190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3539327) (lf 90163309264932) (lf 1155085)) (node (lf 7583703081) (lf 7896026211044618059816) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 725164212334313492) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 8781388846397831544844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295474325) (lf 7895918115857467949080) (lf 7748542329347709157414) (lf 14295474325)) (node (lf 104466222637210) (lf 9150422825756193669166) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901717) (lf 1157532867514368038) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663316666) (lf 7748371179367729233934) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736230924) (lf 6420223628153316507676) (lf 1062977062656868402) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 9298140900131284402234) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1157554860163170378) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 1125981278890704916) (lf 3211543) (lf 3211543))) (node (node (lf 89464347826477860678565896) (lf 8043537107742221467678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128656686547147) (lf 725162012505718792) (lf 128656686547147) (lf 128656686547147)) (node (lf 136905372803241) (lf 1044909887320309768) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227975) (lf 8560027925209495666714) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13758734477) (lf 7379409277394614468624) (lf 1125990074983792676) (lf 13758734477)) (node (lf 1482805) (lf 9150512894450206359592) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 1157509776696098838) (lf 119861130461395) (lf 119861130461395)) (node (lf 16913465556) (lf 1062926485121482764) (lf 16913465556) (lf 16913465556))) (node (node (lf 118209782210711) (lf 7822203197156533583896) (lf 909834881834975274) (lf 118209782210711)) (node (lf 12685107381) (lf 9371900848231422787630) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 141300532297770) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980484317) (lf 882783596854001678) (lf 16980484317) (lf 16980484317))) (node (node (lf 86441664369572614550798358) (lf 8043564128240474112028) (lf 7748542346939895201862) (lf 86441664369572614550798358)) (node (lf 14295867589) (lf 8855419050058031251528) (lf 14295867589) (lf 14295867589)) (node (lf 14967038159) (lf 630578717978099720) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 6051225692985136201750) (lf 3408159) (lf 3408159))) (node (node (lf 8560118005452542083208) (lf 7600878300367170224158) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871749) (lf 1071945231127920648) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 9224263824355973709832) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539287) (lf 891797393312661530) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 22541666230281) (lf 3441009) (lf 8781532969282489057306) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 9298086841542593069086) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 909815644810723340) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 666609713483513868) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 7822320286348798918672) (lf 9224434976534976888868) (lf 44531361898509)) (node (lf 855785096552431766) (lf 7822230229749414133804) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14295802005) (lf 882794047985975322) (lf 14295802005) (lf 14295802005)) (node (lf 139653413519542) (lf 8560235083095773691916) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 2080612379) (lf 9371864807339775852568) (lf 1126015363751493674) (lf 2080612379)) (node (lf 12819325111) (lf 9298059833138968330294) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 141302814277682) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 8781559984283183562766) (lf 2105585) (lf 2105585))) (node (node (lf 1351717) (lf 9371783744745506291740) (lf 9224444021117626990696) (lf 1351717)) (node (lf 57729259986953) (lf 9372026966613175435342) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 693629112761401352) (lf 1777873) (lf 1777873)) (node (lf 3457325) (lf 1071939182068580374) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 9224317877447106904090) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 9372080983420424912926) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491791) (lf 141296773971982) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762366017742) (lf 7453178237092054122508) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190542357) (lf 6862891440528599253016) (lf 1062940778772709414) (lf 46731190542357)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 909817295487451172) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389615675) (lf 7231817309306648477710) (lf 8389615675) (lf 8389615675))) (node (node (lf 119859250954395) (lf 6715326497336932417564) (lf 1062958370958917682) (lf 119859250954395)) (node (lf 1056825) (lf 9371846811632964010042) (lf 1056825) (lf 1056825)) (node (lf 6241820701) (lf 945864784204152902) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 7453178241490100633620) (lf 3375377) (lf 3375377))) (node (node (lf 161631833538599) (lf 8855419025868775440412) (lf 161631833538599) (lf 161631833538599)) (node (lf 7969930299079227113608) (lf 9372063014101892137072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892519) (lf 747672308289945608) (lf 1892519) (lf 1892519)) (node (lf 3473729) (lf 9224281846451064619030) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5167620109) (lf 7600743184681767469072) (lf 945846087204552740) (lf 5167620109)) (node (lf 11879702673) (lf 9297996775047603634216) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 88520618491924) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107210014928) (lf 7231871351402665394188) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 6715371531134182948888) (lf 8781596026274342125606) (lf 1237015)) (node (lf 137451571470490) (lf 8855337970971087274030) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901657) (lf 1157552658723962918) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 7231871352502177021966) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117288054694580748428) (lf 8043537106642709839900) (lf 1126030756914511922) (lf 8117288054694580748428)) (node (lf 2105521) (lf 9298276008120105762874) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 1157554860700041298) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 1044916484390141972) (lf 3326231) (lf 3326231))) (node (node (lf 128104447402149) (lf 9371720695450234617886) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 88519813185544) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465768) (lf 882780298319118344) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490121) (lf 747682203357724698) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2080514063) (lf 6420223621556246741008) (lf 8781532974780047196196) (lf 2080514063)) (node (lf 12685058213) (lf 9371900844932887904296) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 88520752709654) (lf 1744981) (lf 1744981)) (node (lf 16913170612) (lf 891789696731332620) (lf 16913170612) (lf 16913170612))) (node (node (lf 963870386419859607) (lf 7379517368183718068248) (lf 1071964470836232234) (lf 963870386419859607)) (node (lf 12685058205) (lf 9298140893534214635566) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 141300800765994) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093889002893577273406) (lf 1044913185855258638) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 122606218076311) (lf 7379508363183486566428) (lf 8560235114981610897478) (lf 122606218076311)) (node (lf 1468220762757857351) (lf 9372081006510169096264) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 5682236760618164142088) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 9224065673668950442006) (lf 3178789) (lf 3178789))) (node (node (lf 3959791659) (lf 9371765731446508404766) (lf 3959791659) (lf 3959791659)) (node (lf 130305886871693) (lf 725160913262510092) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 9224281838754483224584) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3408225) (lf 1062934181702877210) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1220745) (lf 3539297) (lf 909811792090644506) (lf 1220745)) (node (lf 59926403964941) (lf 8855274911780210950174) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629901) (lf 1157509776025010188) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 9224434961141814099976) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863553039) (lf 9371720687753653223440) (lf 8781541981979301953572) (lf 43433863553039)) (node (lf 31339772796951) (lf 9298140890235679752232) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544200349672429617172) (lf 1044923634303172630) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16711999703) (lf 1071933684510507020) (lf 16711999703) (lf 16711999703))) (node (node (lf 84628054252200188107210760) (lf 9297978751853001097240) (lf 1062958370958917674) (lf 84628054252200188107210760)) (node (lf 9298010295745849426076) (lf 9372062977818008420398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 121510733439179) (lf 129753177489450) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114816703) (lf 7748515294555805351950) (lf 17114816703) (lf 17114816703))) (node (node (lf 8191210140627843104910) (lf 7896026204447548293148) (lf 9224434995226674561094) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 9298276018015710412876) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 7748272096877392019464) (lf 761937) (lf 761937)) (node (lf 3326245) (lf 9224110709665224228886) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188989886728896521) (lf 3252619) (lf 8707755000186771390490) (lf 1188989886728896521)) (node (lf 25841409253391) (lf 9298113863140357341214) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 1157552656979132428) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648379043718479918) (lf 6124994649384040972300) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82208726765350394861289480) (lf 9298059812248247402512) (lf 909818389160345638) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 7527172396562072010796) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 1157540563290570778) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070709319761976) (lf 9224434963340837355532) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 50031738724379) (lf 7896161310237346398232) (lf 1126030756914511914) (lf 50031738724379)) (node (lf 12819292319) (lf 9298086854736732602422) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 1157533969039278148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 9224317870850037137422) (lf 3416479) (lf 3416479))) (node (node (lf 160532187676709) (lf 9371864809538799108124) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595147973) (lf 9372026969911710318676) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445732885817342951584) (lf 8559982879317617229832) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277107) (lf 1044917583901769750) (lf 3277107) (lf 3277107)))) (node (node (node (lf 614413) (lf 3539325) (lf 9224443978236673507354) (lf 614413)) (node (lf 1450033) (lf 7527055300772736909352) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1157533965415399438) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 9224065668171392303116) (lf 1974385) (lf 1974385))) (node (node (lf 1243039680132513813) (lf 9371648634557661675544) (lf 8560172046994641551398) (lf 1243039680132513813)) (node (lf 67624193450011) (lf 7600878309163263246382) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976533143) (lf 1071946882073083940) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140459) (lf 8781343811501069385742) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 51129237069845) (lf 7822131141761518780444) (lf 1062960569982206002) (lf 51129237069845)) (node (lf 1564849) (lf 9298086856935755857978) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 1126008769299300422) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 7748380189865518874644) (lf 3522833) (lf 3522833))) (node (node (lf 126456052383911) (lf 9372080982320913285148) (lf 126456052383911) (lf 126456052383911)) (node (lf 1663051) (lf 141302814277665) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8781397851398063046664) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 6125057707475405668378) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217805837) (lf 6862891436130552741904) (lf 882795691481907236) (lf 42334217805837)) (node (lf 11879653521) (lf 8043681228427855724584) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 909815645347594260) (lf 14027432081) (lf 14027432081)) (node (lf 1007699) (lf 9224119711366920847372) (lf 1007699) (lf 1007699))) (node (node (lf 1252030385236410391) (lf 9371702677753190219800) (lf 111055640870954) (lf 1252030385236410391)) (node (lf 8389107771) (lf 7822347324439237607470) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 10804936746) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227422780) (lf 882783596853936142) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 17044242358287) (lf 8043555121041219354652) (lf 9224281871739832057924) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 9298077857433082495048) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 1157562558757945448) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 9224263830953043476500) (lf 3522841) (lf 3522841))) (node (node (lf 128104447402121) (lf 9297942726354516951070) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 1157533965012746248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1062924286098292744) (lf 16846266603) (lf 16846266603)) (node (lf 3457359) (lf 7748380193164053757978) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1351821) (lf 3342697) (lf 1071941381091901466) (lf 1351821)) (node (lf 130304007577765) (lf 7896107270340352737310) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 76968632786956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 639588116256112652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95668115996815) (lf 7822239221555506102288) (lf 8781559996377811468324) (lf 95668115996815)) (node (lf 11437260579666835849238) (lf 9298275998224501112872) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14832804051) (lf 1125988427595989014) (lf 14832804051) (lf 14832804051)) (node (lf 17114652855) (lf 9224254819355742208012) (lf 17114652855) (lf 17114652855))) (node (node (lf 119309428007063) (lf 9371783742546483036184) (lf 1044946171204288554) (lf 119309428007063)) (node (lf 4228341791) (lf 7822320306140008218676) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 137449758998570) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056895) (lf 7453376396575170412558) (lf 1056895) (lf 1056895))) (node (node (lf 270365) (lf 7600896313666168111132) (lf 9224317903835385970762) (lf 270365)) (node (lf 117661570236615) (lf 9298122896727891165262) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 7453151213295266594824) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 82466727870486) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490069641) (lf 3449251) (lf 8560199061995336056858) (lf 13490069641)) (node (lf 61026049777679) (lf 9371909846634584522782) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 725160913396727822) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192058063) (lf 9224047653772882788364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 79724190736521) (lf 9371900831738748370960) (lf 1071947978161602598) (lf 79724190736521)) (node (lf 12416639157) (lf 9298077842039919706156) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 1157516374705487908) (lf 14564384979) (lf 14564384979)) (node (lf 16712016089) (lf 666610813532012558) (lf 16712016089) (lf 16712016089))) (node (node (lf 6107389979) (lf 8855419023669752184856) (lf 1044942872669356082) (lf 6107389979)) (node (lf 516157) (lf 9371900852629469298742) (lf 516157) (lf 516157)) (node (lf 9224371956382669815962) (lf 1044942876494856260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 675621310784782356) (lf 3547567) (lf 3547567))) (node (node (lf 98967590600869) (lf 7896161312436369653788) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107668906183) (lf 9372081014206750490710) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 7231862342004387381256) (lf 1908967) (lf 1908967)) (node (lf 3359031) (lf 7453376400973216923670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 352283) (lf 3441023) (lf 7305658340891777351716) (lf 352283)) (node (lf 3288702993) (lf 9297942731852075089960) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 1125988427059118094) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 7453223273088327909388) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12147957909) (lf 7379409281792660979736) (lf 7453376409769309945894) (lf 12147957909)) (node (lf 67623924883483) (lf 7600896323561772761134) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 141298384584742) (lf 8120901719) (lf 8120901719)) (node (lf 138004481663163) (lf 738668407570071566) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 85837127537679366701088780) (lf 9150296715071022415900) (lf 1062964968028782642) (lf 85837127537679366701088780)) (node (lf 1548465) (lf 9371909862027747311674) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 945866981079924810) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 909808493555695636) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 7379454321087469649950) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 725157614459142152) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 891787497708011528) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 7305649328194964455450) (lf 3342661) (lf 3342661)))) (node (node (node (lf 95118293082253) (lf 9371648630159615164432) (lf 1044925280483164196) (lf 95118293082253)) (node (lf 3691421747) (lf 7822347321140702724136) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1157554856539291668) (lf 1728595) (lf 1728595)) (node (lf 16980582581) (lf 909804095509184524) (lf 16980582581) (lf 16980582581))) (node (node (lf 100615985504407) (lf 7822194189957278826520) (lf 130849266090026) (lf 100615985504407)) (node (lf 4094009373) (lf 9371873826633658515502) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 141300398063658) (lf 16711884953) (lf 16711884953)) (node (lf 16980599005) (lf 1044913185855193102) (lf 16980599005) (lf 16980599005))) (node (node (lf 52228882915343) (lf 7600842270470639566876) (lf 9224317900536851087428) (lf 52228882915343)) (node (lf 117111747322053) (lf 9371873840927309676616) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 1157562559160598638) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 9224317874148572020756) (lf 3473693) (lf 3473693))) (node (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323595) (lf 1157540562082611208) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250187) (lf 8560172030501967134728) (lf 16846250187) (lf 16846250187)) (node (lf 3539285) (lf 9224119719063502241818) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1613989) (lf 3285391) (lf 7748515301152875118618) (lf 1613989)) (node (lf 846773498580074636) (lf 7822347315643144585246) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 882794047046451212) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399415980) (lf 8781289767206029213708) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 113261375897743) (lf 9371783738148436525072) (lf 8781596025174830497828) (lf 113261375897743)) (node (lf 12819292327) (lf 8855220876281263800364) (lf 12819292327) (lf 12819292327)) (node (lf 14295916693) (lf 141297579278362) (lf 14295916693) (lf 14295916693)) (node (lf 139654621610166) (lf 7748542315054057996300) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 7969822190145161576584) (lf 8043681219631762702360) (lf 1044950569250865194) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 9372080995515052818484) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 141300800766002) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 9224263827654508593166) (lf 2105599) (lf 2105599))) (node (node (lf 1319069) (lf 8855274910680699322396) (lf 9224416987425234813010) (lf 1319069)) (node (lf 1646665) (lf 9371927887421373104206) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 9224047651573859532808) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 945838390623158294) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 8560235090792355086362) (lf 92919001391241)) (node (lf 105015105872015) (lf 9371927861033094037534) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717199) (lf 747686058359308302) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 693631311784656908) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252833928) (lf 6346382606463792283672) (lf 909818389160411174) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9371900847131911159852) (lf 12416622761) (lf 12416622761)) (node (lf 14564384919) (lf 882795697723179044) (lf 14564384919) (lf 14564384919)) (node (lf 69827377979483) (lf 7453160223793056235534) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102265185861787) (lf 6346391615862070296604) (lf 909835981346619442) (lf 102265185861787)) (node (lf 499761) (lf 9372062982216054931510) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 1157555959272161348) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 693635709294297108) (lf 3293449) (lf 3293449))) (node (node (lf 1324087980348211239) (lf 8855401011470265925660) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595131529) (lf 9298276025712291807322) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 8560199059796312801302) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1946296333) (lf 5829855753602429288464) (lf 882795691481841700) (lf 1946296333)) (node (lf 7583703057) (lf 9297978760649094119464) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 738678859507204116) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107185) (lf 9224110704167666089996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 8043492068447412797464) (lf 9224281855247157641254) (lf 117110136348821)) (node (lf 137451705696443) (lf 9297996778346138517550) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 1135045110511911098) (lf 9224110705267177717774) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 86322065875085) (lf 7379454319987958022172) (lf 1071984262045827122) (lf 86322065875085)) (node (lf 1515681) (lf 9371927876426256826426) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1157555959674814538) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 882786895388885012) (lf 3227927) (lf 3227927))) (node (node (lf 97318121824421) (lf 9297915704756752678942) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491853515) (lf 725164211529007112) (lf 128657491853515) (lf 128657491853515)) (node (lf 132506789159081) (lf 1062924286098227208) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260743) (lf 8707601877799440515098) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112711552966797) (lf 7822131135164449013776) (lf 7453367401470543560740) (lf 112711552966797)) (node (lf 33538661834789) (lf 9298086847040151207976) (lf 33538661834789) (lf 33538661834789)) (node (lf 14363033811) (lf 738678859641421846) (lf 14363033811) (lf 14363033811)) (node (lf 16913465524) (lf 1071933684510441484) (lf 16913465524) (lf 16913465524))) (node (node (lf 100066162573463) (lf 7895990173451506008088) (lf 945863679390810154) (lf 100066162573463)) (node (lf 12685107373) (lf 9298122879135705120814) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 111055640805409) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980484285) (lf 891790796242960398) (lf 16980484285) (lf 16980484285))) (node (node (lf 86441664369572614550798350) (lf 9297942725255005323292) (lf 8560199086184591867974) (lf 86441664369572614550798350)) (node (lf 116561924391109) (lf 9298239987019668127816) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587351) (lf 7453115184498247565320) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 693636808805924886) (lf 3440927) (lf 3440927))) (node (node (lf 8560118009301034123400) (lf 7822239229252087496734) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 112713566560397) (lf 1125988426656464904) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 7748542312855034740744) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359067) (lf 909811792090578970) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 40133852274697) (lf 3457393) (lf 9224254827052323602458) (lf 40133852274697)) (node (lf 1062952877763625100) (lf 9371873817837565493278) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61029271330831) (lf 1157536164304470028) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574799) (lf 666609714020384780) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854089) (lf 7896107262643771342864) (lf 9224443983734231646244) (lf 26939175854089)) (node (lf 3825655849) (lf 9371765739143089799212) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 891801247240732698) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2039929) (lf 8707809035685718540300) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 7896134288639582126104) (lf 1062977062656868394) (lf 32437673631771)) (node (lf 12819325103) (lf 9371846809433940754486) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 141303082745906) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 9224281842053018107918) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 7527172387765978988572) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 9372062995410194464846) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 7231817306008113594376) (lf 2105561) (lf 2105561)) (node (lf 3506477) (lf 1125982378402332694) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 8707908122574102265882) (lf 900812294652559497)) (node (lf 1071953480082833550) (lf 6420241649148895789096) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125297862) (lf 88520215904270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017710) (lf 7748326142271943819276) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801155093) (lf 7379400274593406222360) (lf 1071947978161668134) (lf 46732801155093)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 14430134471) (lf 1157536165915082788) (lf 14430134471) (lf 14430134471)) (node (lf 68727731871803) (lf 7305604285601620901902) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119859250970779) (lf 6862900449926877265948) (lf 1071965570347876402) (lf 119859250970779)) (node (lf 1056817) (lf 8043699252721969889338) (lf 1056817) (lf 1056817)) (node (lf 8389369933) (lf 1044943976006484038) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 9224065672569438814228) (lf 3408145) (lf 3408145))) (node (node (lf 100617059377319) (lf 9150566931048665137180) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560226109437932765320) (lf 9372081028500401651824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 7231871349203642138632) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 9224317875248083648534) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5167751181) (lf 7822104113566684741648) (lf 1044925280483098660) (lf 5167751181)) (node (lf 16174686383) (lf 9371783751342576058408) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 141297176625172) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014896) (lf 7453232280287582666764) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 30238650343447) (lf 7379454317788934766616) (lf 9224317884044176670758) (lf 30238650343447)) (node (lf 137451705688218) (lf 9150485876150976970798) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384981) (lf 1157554857747251238) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 7453232281387094294542) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8117414157133615939732) (lf 9371702679952213475356) (lf 9224263857341322543172) (lf 8117414157133615939732)) (node (lf 2105505) (lf 9372062984415078187066) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1157562557281550418) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 1125981278890770452) (lf 3375385) (lf 3375385))) (node (node (lf 97318121824393) (lf 6862972508620426952734) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 88519813251080) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110232232) (lf 891787497708077064) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391821) (lf 747682203894595610) (lf 3391821) (lf 3391821)))) (node (node (node (lf 3154255887) (lf 7379454313390888255504) (lf 9224254832549881741348) (lf 3154255887)) (node (lf 12685058197) (lf 9298122875837170237480) (lf 12685058197) (lf 12685058197)) (node (lf 46734814781461) (lf 141297310842902) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555109834932) (lf 909804095509250060) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117659959279767) (lf 7600878297068635340824) (lf 1126007667169984554) (lf 117659959279767)) (node (lf 16980091061) (lf 9371927869829187059758) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 115454224187425) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 1062927584633176078) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 105014032031887) (lf 8043591149838238384156) (lf 8707809067571555745862) (lf 105014032031887)) (node (lf 1468220762757857351) (lf 9150566957436944203852) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 6051171642093026263048) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 7231862349700968775702) (lf 3195173) (lf 3195173))) (node (node (lf 1342104577880981547) (lf 7600896314765679738910) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130306155323589) (lf 1157506477490077708) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639371844329504812) (lf 8560235080896750436360) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3440993) (lf 1071941381091835930) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1351817) (lf 3178857) (lf 945840589646479386) (lf 1351817)) (node (lf 59926403915789) (lf 9150422816960100646942) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 738678858970333196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 5534662810227242549260) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 7822203192758487072784) (lf 9224263839749136498724) (lf 43433863667727)) (node (lf 34638307680279) (lf 9371927866530652176424) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368595) (lf 1157552657650221078) (lf 14564368595) (lf 14564368595)) (node (lf 16711999671) (lf 1125976880844259340) (lf 16711999671) (lf 16711999671))) (node (node (lf 84628054252200188107194376) (lf 9371765728147973521432) (lf 1071965570347876394) (lf 84628054252200188107194376)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 141303082745898) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824383) (lf 8707745986390446866446) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140627843072142) (lf 8043600157037493141532) (lf 8560235117180634153034) (lf 8191210140627843072142)) (node (lf 127007486189767) (lf 9372062994310682837068) (lf 127007486189767) (lf 127007486189767)) (node (lf 729169) (lf 8559928836122088685576) (lf 729169) (lf 729169)) (node (lf 3162407) (lf 747680004334469142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989886728962057) (lf 3375481) (lf 8781541976481743814682) (lf 1188989886728962057)) (node (lf 61026049810471) (lf 8043744273325080887326) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 1157554856002420748) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 675616912738271244) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 82209907429036952849072140) (lf 9371846788543219826704) (lf 945847186716180518) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 8043699245025388494892) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166656897046) (lf 1157552657918656538) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13872528070709319761976) (lf 5682263785514463297550) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 3959676955) (lf 9371900836136794882072) (lf 891820483057057842) (lf 3959676955)) (node (lf 17114325175) (lf 9371873831031705026614) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675162) (lf 909834887673495620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 8707908115977032499214) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 7896134290838605381660) (lf 99517413531813) (lf 99517413531813)) (node (lf 110514274869385) (lf 9298276022413756923988) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 9224065665972369047560) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 1125982378402398230) (lf 3309875) (lf 3309875)))) (node (node (node (lf 221199) (lf 3359103) (lf 747687700915863588) (lf 221199)) (node (lf 3288719401) (lf 7822203205952626606120) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 1157536164438687758) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 6125057699778824273932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537345173) (lf 6198817661073102192664) (lf 8707745999584586399782) (lf 10537345173)) (node (lf 32439015923739) (lf 7822239238048180518958) (lf 32439015923739) (lf 32439015923739)) (node (lf 14430036119) (lf 1125990077601628196) (lf 14430036119) (lf 14430036119)) (node (lf 139105067163867) (lf 9224065669270903930894) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 33537051025421) (lf 7895918118056491204636) (lf 1071967769371164722) (lf 33537051025421)) (node (lf 1564833) (lf 9371873833230728282170) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 1157562556476244038) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 81367216242708) (lf 3178773) (lf 3178773))) (node (node (lf 126456052433063) (lf 6420223629252828135454) (lf 126456052433063) (lf 126456052433063)) (node (lf 5302231115) (lf 137449759055994) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 9224119709167897591816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 738675004102967322) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9887797121271134814221) (lf 7379400270195359711248) (lf 891802890870865956) (lf 9887797121271134814221)) (node (lf 16174686377) (lf 8855337967672552390696) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 945844442366623764) (lf 16174948553) (lf 16174948553)) (node (lf 1007667) (lf 76969169731596) (lf 1007667) (lf 1007667))) (node (node (lf 1252047977422454807) (lf 6641602569237720039448) (lf 115454224252970) (lf 1252047977422454807)) (node (lf 4094074925) (lf 8855364992568851546158) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 17247387690) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 891790796242894862) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696870935) (lf 9371720694350722990108) (lf 8560235113882099269700) (lf 34636696870935)) (node (lf 178125984563269) (lf 9371864833728054919240) (lf 178125984563269) (lf 178125984563269)) (node (lf 6375989279) (lf 1157555961956515948) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 7748542319452104507412) (lf 3375389) (lf 3375389))) (node (node (lf 128104984289445) (lf 9371729702649489375262) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 909815644542287880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1071931485487251464) (lf 15906726091) (lf 15906726091)) (node (lf 3195219) (lf 8560036932408750424090) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1613965) (lf 3195245) (lf 1125984577425653786) (lf 1613965)) (node (lf 130304007577741) (lf 8043681222930297585694) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 88520081621004) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 7453124193896525578252) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113260302041231) (lf 9297978747454954586128) (lf 9224281854147646013476) (lf 113260302041231)) (node (lf 101717107859607) (lf 9372080988917983051816) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785941) (lf 1157562553255018518) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114521783) (lf 7453376395475658784780) (lf 17114521783) (lf 17114521783))) (node (node (lf 6789122479188201341064) (lf 7527172385566955733016) (lf 1062960569982205994) (lf 6789122479188201341064)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 141304022384682) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 7748524301755060109326) (lf 1056893) (lf 1056893))) (node (node (lf 270361) (lf 7822257242551085383708) (lf 8781695125257353756746) (lf 270361)) (node (lf 126457663258823) (lf 9371909873022863589454) (lf 126457663258823) (lf 126457663258823)) (node (lf 2105567) (lf 9224038644374604775432) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 882787994900447254) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11342651529) (lf 3473785) (lf 8707773014585280905242) (lf 11342651529)) (node (lf 61027123585039) (lf 8855419026968287068190) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717255) (lf 725164211931660302) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058031) (lf 6051225687487578062860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114908697059469) (lf 9372026932528314974224) (lf 1125991174495354918) (lf 114908697059469)) (node (lf 12416639145) (lf 9371864818334892130348) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 90162772344865) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712016089) (lf 7453151216593801478158) (lf 16712016089) (lf 16712016089))) (node (node (lf 120407194837147) (lf 9372026936926361485336) (lf 1062957271447273522) (lf 120407194837147)) (node (lf 516153) (lf 9371909859828724056118) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 1157552660737228868) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 7453160227091591118868) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 9150666044325327929434) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 8781541974282720559126) (lf 3424567) (lf 3424567)))) (node (node (node (lf 614427) (lf 3473791) (lf 7748380198661611896868) (lf 614427)) (node (lf 7583703085) (lf 7379508369780556333096) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 1157562552718147598) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 7748371178268217606156) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14295441557) (lf 7600770210677578252312) (lf 7748524314949199642662) (lf 14295441557)) (node (lf 138001394393243) (lf 8043618181331607306286) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 141298384650278) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663447770) (lf 7231862345302922264590) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 85837127663781805736280084) (lf 9297870667660967264284) (lf 1071972167417741362) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 8855419042361449857082) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 1157540566511796298) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 945837291111530516) (lf 3326229) (lf 3326229))) (node (node (lf 57727112241161) (lf 7822176178857304195102) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 725160912994074632) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608430249) (lf 909801896485928968) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 7453223280784909303834) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 6198817656675055681552) (lf 1062939679261081636) (lf 112711552868493)) (node (lf 3959873587) (lf 7896134297435675148328) (lf 3959873587) (lf 3959873587)) (node (lf 1522266157846528083) (lf 1071945231933227028) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16711852213) (lf 945832893065019404) (lf 16711852213) (lf 16711852213))) (node (node (lf 118208171548823) (lf 7379481339386699038744) (lf 137447141163050) (lf 118208171548823)) (node (lf 8389107757) (lf 7896161322331974303790) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 108856349114401) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980598973) (lf 1071934784022069262) (lf 16980598973) (lf 16980598973))) (node (node (lf 52231030431771) (lf 7822203199355556839452) (lf 9224434994127162933316) (lf 52231030431771)) (node (lf 13758963909) (lf 9371900862525073948744) (lf 13758963909) (lf 13758963909)) (node (lf 17114587355) (lf 5682227753418909384712) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 9224416953340374351892) (lf 3490077) (lf 3490077))) (node (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 1157552656710696968) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9224254817156718952456) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 84665751126042) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 882795696851353736) (lf 3375473) (lf 8560172040397571784730) (lf 882795696851353736)) (node (lf 1062952877965025444) (lf 7896134291938117009438) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 52232104534031) (lf 1157532865769537548) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135037413930401964) (lf 9224011624975863758860) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1187857) (lf 7527172381168909221904) (lf 9224317882944665042980) (lf 1187857)) (node (lf 12819292311) (lf 9297942734051098345516) (lf 12819292311) (lf 12819292311)) (node (lf 14564368581) (lf 88521021210650) (lf 14564368581) (lf 14564368581)) (node (lf 139654621479094) (lf 8560199054298754662412) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 7969822190145161560200) (lf 8855337958876459368472) (lf 1062964968028782634) (lf 7969822190145161560200)) (node (lf 8523341871) (lf 8043618185729653817398) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 141301337702450) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 7748542316153569624078) (lf 2105597) (lf 2105597))) (node (node (lf 1319065) (lf 9150422815860589019164) (lf 9224435001823744327762) (lf 1319065)) (node (lf 57729259987013) (lf 9150666037728258162766) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 6051225685288554807304) (lf 2105565) (lf 2105565)) (node (lf 3244331) (lf 1044917583901704214) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 8707809043382299934746) (lf 110511187435657)) (node (lf 131403384938639) (lf 9298239963929923944478) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 1157516373229092878) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452463) (lf 7231817308207136849932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 6420169582758764707864) (lf 945847186716246054) (lf 1220629)) (node (lf 16711622837) (lf 9371927868729675431980) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 891802896977936420) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 693632410759413774) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119857371906203) (lf 6420178592157042720796) (lf 945864778902454322) (lf 119857371906203)) (node (lf 1056829) (lf 9372080996614564446262) (lf 1056829) (lf 1056829)) (node (lf 6241820749) (lf 1157562556342026308) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 7231817312605183361044) (lf 3326217) (lf 3326217))) (node (node (lf 161631296618535) (lf 9298122869240100470812) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035209) (lf 9372063002007264231514) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 9224110701968642834440) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 8707773012386257649686) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3020038157) (lf 6420151563962208682000) (lf 891802890870800420) (lf 3020038157)) (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1157515274120101908) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856721) (lf 747674506776330252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295670933) (lf 8855148807692109463576) (lf 8560235097389424853030) (lf 14295670933)) (node (lf 1126004373065261210) (lf 9371783754641110941742) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 1157533967026012198) (lf 8120901705) (lf 8120901705)) (node (lf 1144052309766652090) (lf 747675606287958030) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 121506572230797) (lf 7822176177757792567324) (lf 1126027458379579442) (lf 121506572230797)) (node (lf 2105529) (lf 9298239979323086733370) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 1157562556744679498) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 909808493555761172) (lf 3277079) (lf 3277079))) (node (node (lf 101716168335525) (lf 6862963501421172195358) (lf 101716168335525) (lf 101716168335525)) (node (lf 128657491869899) (lf 738678858701897736) (lf 128657491869899) (lf 128657491869899)) (node (lf 136904835670185) (lf 1071931485487185928) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 8781388854094412939290) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918828892453732493) (lf 8043492064049366286352) (lf 7748515306650433257508) (lf 918828892453732493)) (node (lf 29140480991253) (lf 9371873823335123632168) (lf 29140480991253) (lf 29140480991253)) (node (lf 14631469267) (lf 747686058896179222) (lf 14631469267) (lf 14631469267)) (node (lf 138555109834932) (lf 1125976880844193804) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117658348617879) (lf 8855220865286147522584) (lf 1044942872669356074) (lf 117658348617879)) (node (lf 12685107357) (lf 9371909855430677545006) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 111061479538730) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513899808129212) (lf 909805195020877838) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550765582) (lf 9371729701549977747484) (lf 8707773038774536716358) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 7748263089678137262088) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 7305604289999667413014) (lf 3490079) (lf 3490079))) (node (node (lf 8560118009301034107016) (lf 8043600158137004769310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960629963) (lf 1157562552315494408) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 8560199052099731406856) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 945840589646413850) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 40134926082057) (lf 3482023) (lf 7453376403172240179226) (lf 40134926082057)) (node (lf 8707709976289488437388) (lf 7896161313535881281566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 945844441829752844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574767) (lf 7453151215494289850380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 8043681215233716191248) (lf 91262820892710) (lf 44531361898505)) (node (lf 3825655833) (lf 7527109346167288709164) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 909811792090505242) (lf 1761367) (lf 1761367)) (node (lf 1693423836756508760) (lf 8781596011980690964492) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 50029859676187) (lf 8855364980474223640600) (lf 1071984262045827114) (lf 50029859676187)) (node (lf 12819325087) (lf 9371864823832450269238) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 141303216980018) (lf 138003407855771) (lf 138003407855771)) (node (lf 3252619) (lf 8560235084195285319694) (lf 3252619) (lf 3252619))) (node (node (lf 1315079681447624741) (lf 7896107269240841109532) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485861384) (lf 9372081009808703979598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 7305604282303086018568) (lf 1777825) (lf 1777825)) (node (lf 3522861) (lf 882787994900512790) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122893) (lf 3441021) (lf 9224416956638909235226) (lf 122893)) (node (lf 1071961176731410574) (lf 7527046293573482151976) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8191291231262545068174) (lf 141296774037518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 8559982881516640485388) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801187861) (lf 7600761203478323494936) (lf 1125991174495420454) (lf 46732801187861)) (node (lf 33539064487963) (lf 9372080991117006307372) (lf 33539064487963) (lf 33539064487963)) (node (lf 118211661586583) (lf 945846092506480676) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523833435) (lf 7453178238191565750286) (lf 8523833435) (lf 8523833435))) (node (node (lf 1286173) (lf 7379409283991684235292) (lf 1126008766681628722) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9371864826031473524794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241755165) (lf 1157552660871446598) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 9224110708565712601108) (lf 3440913) (lf 3440913))) (node (node (lf 127005875314855) (lf 9298140883638609985564) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262138234951729288) (lf 9372081032898448162936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 7305658325498614562824) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 9224416954439885979670) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957921293) (lf 9371630615761105649680) (lf 1062939679261016100) (lf 24740957921293)) (node (lf 11879686313) (lf 7527172394363048755240) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 882794047583322132) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107209818288) (lf 7748380185467472363532) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47830836387863) (lf 7822176175558769311768) (lf 8781695105466144456742) (lf 47830836387863)) (node (lf 4094124085) (lf 9371846805035894243374) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 1157555957258895398) (lf 14564384969) (lf 14564384969)) (node (lf 68727731888189) (lf 7748380186566983991310) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414157133615939724) (lf 6641602571436743295004) (lf 7748542345840383574084) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 9372080998813587701818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 1157554862176436328) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 7453367392674450538516) (lf 3408153) (lf 3408153))) (node (node (lf 128104984289447) (lf 7379481342685233922078) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 882794046778015752) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129196200) (lf 909801896485994504) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457357) (lf 7231871359099246788634) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5301739535) (lf 7822176171160722800656) (lf 7453376408669798318116) (lf 5301739535)) (node (lf 12148056213) (lf 9371909852132142661672) (lf 12148056213) (lf 12148056213)) (node (lf 48933972254741) (lf 88520752775190) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800359) (lf 945832893065084940) (lf 17114800359) (lf 17114800359))) (node (node (lf 1253401) (lf 7822239225953552613400) (lf 909835981346619434) (lf 1253401)) (node (lf 12684992669) (lf 9150666020136072118318) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 115459526115370) (lf 67626072629275) (lf 67626072629275)) (node (lf 14093889002892771967038) (lf 1125977980355887118) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 122606218076303) (lf 6863008536317934354460) (lf 8781596043866528170054) (lf 122606218076303)) (node (lf 179225630408775) (lf 9371927886321861476428) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 639585916695986184) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 7453223278585886048278) (lf 3227941) (lf 3227941))) (node (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 725162012774154252) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399271468) (lf 9224317867551502254088) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3473761) (lf 1125984577425588250) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1613961) (lf 3211625) (lf 1044919782925025306) (lf 1613961)) (node (lf 90673421238059478307651596) (lf 9297996769550045495326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1157515273583230988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 5682236762817187397644) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124972175) (lf 7379508356586416799760) (lf 7748542328248197529636) (lf 113810124972175)) (node (lf 30239992635415) (lf 9298239969427482083368) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 1062938032812687382) (lf 119311307530389) (lf 119311307530389)) (node (lf 16711868599) (lf 7453367388276404027404) (lf 16711868599) (lf 16711868599))) (node (node (lf 84122774184073) (lf 7379535382582227583000) (lf 1126008766681628714) (lf 84122774184073)) (node (lf 4228341815) (lf 9371765743541136310324) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 141303216980010) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099197104318) (lf 8781532962685419290638) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1318945) (lf 9297978754052024352796) (lf 8707809069770579001418) (lf 1318945)) (node (lf 127008023060679) (lf 9372081008709192351820) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 9224011622776840503304) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 7453232285785140805654) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10268844169) (lf 3408249) (lf 9224263834251578359834) (lf 10268844169)) (node (lf 61027123585067) (lf 8855401012569777553438) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858267791) (lf 1125988426924900364) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090799) (lf 7231799293808627335180) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907429036952849072136) (lf 9371864802941729341456) (lf 1044926379994726438) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 8855355984270085161004) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656798742) (lf 1125988427864424474) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2040041) (lf 6051198666989325418510) (lf 2040041) (lf 2040041))) (node (node (lf 6107160603) (lf 8855401009271242670104) (lf 909834881834975282) (lf 6107160603)) (node (lf 12819226783) (lf 7896161326730020814902) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 1157536168062566468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 9224416950041839468558) (lf 3482023) (lf 3482023))) (node (node (lf 12148088997) (lf 8043708243428550230044) (lf 12148088997) (lf 12148088997)) (node (lf 128107132035271) (lf 9372081013107238862932) (lf 128107132035271) (lf 128107132035271)) (node (lf 1917158) (lf 738665108498317320) (lf 1917158) (lf 1917158)) (node (lf 3326259) (lf 7453367393773962166294) (lf 3326259) (lf 3326259)))) (node (node (node (lf 352271) (lf 3383707) (lf 747687701452734500) (lf 352271)) (node (lf 3288719377) (lf 8855220874082240544808) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 945844441963970574) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184944) (lf 738667307521572876) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 99516339658901) (lf 6420178589958019465240) (lf 8781532975879558823974) (lf 99516339658901)) (node (lf 67623924949035) (lf 8855256906177794457646) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191327264458147414166) (lf 1157562554194542628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067032763) (lf 6125057700878335901710) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 51129237069837) (lf 8043492070646436053020) (lf 1126010965704917042) (lf 51129237069837)) (node (lf 2105535) (lf 8043735281518988918842) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 945866977925742625) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 882786895388819476) (lf 3195157) (lf 3195157))) (node (node (lf 1384489) (lf 6715371534432717832222) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 725156514947497992) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621357445551554600) (lf 74770146476040) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260741) (lf 738675004639838234) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10537279629) (lf 7600761199080276983824) (lf 909817289648783396) (lf 10537279629)) (node (lf 16174686353) (lf 9371846801737359360040) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 1157540562887917588) (lf 14027399313) (lf 14027399313)) (node (lf 679987) (lf 882782497342308364) (lf 679987) (lf 679987))) (node (node (lf 1252047979033067543) (lf 7379472332187444281368) (lf 127550328553514) (lf 1252047979033067543)) (node (lf 4094074909) (lf 9150512897748741242926) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 107756703268897) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498287898684) (lf 909805195020812302) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52228882915351) (lf 6715398554930970476572) (lf 8707809066472044118084) (lf 52228882915351)) (node (lf 178126521434181) (lf 8855365006862502707272) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523603999) (lf 1126029660020228204) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 8560199058696801173524) (lf 3391773) (lf 3391773))) (node (node (lf 128105521160357) (lf 6862999530218191224862) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114897932) (lf 1157536164036034568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 1125974681821003784) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 8707610884998695272474) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1351829) (lf 3244397) (lf 7305793443383040573466) (lf 1351829)) (node (lf 130304812884133) (lf 9298059819944828796958) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 141296639754252) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 7748272099076415275020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113261375783055) (lf 9371765723749927010320) (lf 8560235096289913225252) (lf 113261375783055)) (node (lf 12416639143) (lf 7527055302971760164908) (lf 12416639143) (lf 12416639143)) (node (lf 14295916741) (lf 738678859909857306) (lf 14295916741) (lf 14295916741)) (node (lf 15503909047) (lf 7748524300655548481548) (lf 15503909047) (lf 15503909047))) (node (node (lf 7969714099905612644488) (lf 7822320290746845429784) (lf 1071967769371164714) (lf 7969714099905612644488)) (node (lf 4228309023) (lf 9371873829932193398836) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 107762944606258) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 8560181040999756775438) (lf 1056889) (lf 1056889))) (node (node (lf 270353) (lf 7896044218846057807900) (lf 9224416983027188301898) (lf 270353)) (node (lf 126458200129735) (lf 8855419053356566134862) (lf 126458200129735) (lf 126458200129735)) (node (lf 1826977) (lf 675614713715015688) (lf 1826977) (lf 1826977)) (node (lf 3408169) (lf 891795194289405974) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13490135177) (lf 3506553) (lf 8781559990880253329434) (lf 13490135177)) (node (lf 91277957943850287122137102) (lf 9150566932148176764958) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 1157509776159227918) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 6125012663782550487052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059465) (lf 9372080975723843518480) (lf 882796790993535014) (lf 114908697059465)) (node (lf 12416639129) (lf 8855364991469339918380) (lf 12416639129) (lf 12416639129)) (node (lf 14564384967) (lf 90170758348836) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 675618012249899022) (lf 2056315) (lf 2056315))) (node (node (lf 120409073885339) (lf 9372080980121890029592) (lf 1071964470836232242) (lf 120409073885339)) (node (lf 516145) (lf 9298239977124063477814) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 1157554859760517188) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 9224047658170929299476) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 9371900838335818137628) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 9298239996915272777818) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 7453223270889304653832) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 9224263832052555104278) (lf 3522871) (lf 3522871)))) (node (node (node (lf 614443) (lf 3506559) (lf 8781397866791225835556) (lf 614443)) (node (lf 3288670225) (lf 7822239234749645635624) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 725162013311025172) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107241) (lf 8707601870102859120652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136316053) (lf 7822131139562495524888) (lf 9224263840848648126502) (lf 117110136316053)) (node (lf 138001528610971) (lf 8855274920576303972398) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385289) (lf 882796797234806822) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663447738) (lf 7453223274187839537166) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 85837127663781805736280076) (lf 9371657643955939688476) (lf 1126015363751493682) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 9150566947541339553850) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 1157552661139882058) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 1044916484390076436) (lf 3162391) (lf 3162391))) (node (node (lf 57727112224777) (lf 7895963155152276619294) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593524939) (lf 1157506477221642248) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803273) (lf 945830694041763848) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211591) (lf 7748371185964799000602) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13758603405) (lf 6862900443329807499280) (lf 1071946878650040356) (lf 13758603405)) (node (lf 1378133375436881971) (lf 8855364989270316662824) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 1125988427461771284) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980287669) (lf 1044912086343565324) (lf 16980287669) (lf 16980287669))) (node (node (lf 118209782161559) (lf 7600842268271616311320) (lf 891820483057057834) (lf 118209782161559)) (node (lf 8389107741) (lf 9298113871936450363438) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 108862456250410) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 1125977980355821582) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86440483642843358226989070) (lf 7895990175650529263644) (lf 9224444001326417690692) (lf 86440483642843358226989070)) (node (lf 14295834821) (lf 9298122893429356281928) (lf 14295834821) (lf 14295834821)) (node (lf 14967070879) (lf 630578717441228808) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 9224443974938138624020) (lf 3359007) (lf 3359007))) (node (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793849541) (lf 1157554855733985288) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 7453376393276635529224) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 882790193923702810) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1122313) (lf 3408241) (lf 8707745992987516633114) (lf 1122313)) (node (lf 1062946280693858444) (lf 8043708244528061857822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028197556239) (lf 891801246301208588) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399170220) (lf 5682263784414951669772) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 26939175854093) (lf 7600959357463881646096) (lf 9224416962136467374116) (lf 26939175854093)) (node (lf 12282290327) (lf 9371729710346070769708) (lf 12282290327) (lf 12282290327)) (node (lf 14832804037) (lf 141297579343898) (lf 14832804037) (lf 14832804037)) (node (lf 136354878636214) (lf 9224281840953506480140) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 1269787) (lf 9298059816646293913624) (lf 1071972167417741354) (lf 1269787)) (node (lf 8523341855) (lf 7896107283534492270646) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 127554154201138) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 8560199055398266290190) (lf 2105593) (lf 2105593))) (node (node (lf 1319057) (lf 9297996768450533867548) (lf 9224444009022999085138) (lf 1319057)) (node (lf 40136939708425) (lf 9298239990318203011150) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 693629112224530440) (lf 1810593) (lf 1810593)) (node (lf 3391789) (lf 1062931982679621654) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 8781596019677272358938) (lf 110512261177481)) (node (lf 855780697969049742) (lf 9372026940224896368670) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532684431) (lf 88520215838734) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 7305604284502109274124) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004497941) (lf 6715317487938654404632) (lf 1044926379994791974) (lf 29139004497941)) (node (lf 12416524441) (lf 9150666019036560490540) (lf 12416524441) (lf 12416524441)) (node (lf 14967038163) (lf 1157533966891794468) (lf 14967038163) (lf 14967038163)) (node (lf 8389615707) (lf 693632411296284686) (lf 8389615707) (lf 8389615707))) (node (node (lf 981886983952629915) (lf 6641539521041959993372) (lf 1044943972181000242) (lf 981886983952629915)) (node (lf 466993) (lf 8043681238323460374586) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 1157536168196784198) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 7305604288900155785236) (lf 3244301) (lf 3244301))) (node (node (lf 161631833489447) (lf 9371909845535072895004) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443769540) (lf 9298276037806919712880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892551) (lf 747672307753074696) (lf 1892551) (lf 1892551)) (node (lf 3440961) (lf 8781559988681230073878) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5167521805) (lf 7379382255796850196496) (lf 909817289648717860) (lf 5167521805)) (node (lf 11879702697) (lf 8043618178033072422952) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 81366679298068) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856689) (lf 747674507313201164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087519273109) (lf 9297870665461944008728) (lf 8707809049979369701414) (lf 954862087519273109)) (node (lf 1126004373065261210) (lf 7600959373956556062766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 1157536166049300518) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 747675606824828942) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 7895963154052764991516) (lf 1126029657402867762) (lf 121508719730843)) (node (lf 1450145) (lf 9372026955618059157562) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 1157552661676752978) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 945837291111596052) (lf 3293463) (lf 3293463))) (node (node (lf 92919941079177) (lf 8043555122140730982430) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 74769609531400) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465800) (lf 1125974681820938248) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3342663) (lf 9224110711864247484442) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171471) (lf 9297870661063897497616) (lf 8560172045895129923620) (lf 1171471)) (node (lf 11363464596172608667668) (lf 7896161319033439420456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14631485651) (lf 82466190925846) (lf 14631485651) (lf 14631485651)) (node (lf 16644735156) (lf 882782497342373900) (lf 16644735156) (lf 16644735156))) (node (node (lf 117659959230615) (lf 7379508360984463310872) (lf 1062957271447273514) (lf 117659959230615)) (node (lf 12685058221) (lf 8855419035764380090414) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 111059332055082) (lf 67626072694859) (lf 67626072694859)) (node (lf 14093889002893577404478) (lf 945833992576712718) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 87421577519247) (lf 6862999529118679597084) (lf 9224281872839343685702) (lf 87421577519247)) (node (lf 47834058006599) (lf 9372062992111659581512) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 9224002615577585745928) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 7453178242589612261398) (lf 3522847) (lf 3522847))) (node (node (lf 3154485291) (lf 9297978755151535980574) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 725157614727577612) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868428) (lf 8707773004689676255240) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3375457) (lf 1044919782924959770) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1188972293469110281) (lf 3506545) (lf 7748524308352129875994) (lf 1188972293469110281)) (node (lf 1433647) (lf 8043735266125826129950) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 1157540562351046668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 9224038646573628030988) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361882121) (lf 8855337954478412857360) (lf 882796790993469478) (lf 44531361882121)) (node (lf 8120639543) (lf 8043618180232095678508) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587159) (lf 909815645750247450) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693423836756508728) (lf 9224317869750525509644) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 3959660571) (lf 9298086838244058185752) (lf 1126027458379579434) (lf 3959660571)) (node (lf 17114325179) (lf 7822347328837284118582) (lf 17114325179) (lf 17114325179)) (node (lf 138003407790235) (lf 141304022384690) (lf 138003407790235) (lf 138003407790235)) (node (lf 3285391) (lf 8707809036785230168078) (lf 3285391) (lf 3285391))) (node (node (lf 160531650773029) (lf 8043681221830785957916) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912455614661) (lf 8855401042256591503444) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105553) (lf 7453178234893030866952) (lf 2105553) (lf 2105553)) (node (lf 3457327) (lf 909809593067388950) (lf 3457327) (lf 3457327)))) (node (node (node (lf 221197) (lf 3473789) (lf 8781713113267584204826) (lf 221197)) (node (lf 8781505959783715618958) (lf 6862972514117985091624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 882794047180668942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762097385646) (lf 8707556834106585333772) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1243022086335823893) (lf 7895909108658213191704) (lf 7453367402570055188518) (lf 1243022086335823893)) (node (lf 67624059232283) (lf 7379508373079091216430) (lf 67624059232283) (lf 67624059232283)) (node (lf 14430134423) (lf 1157552658589745188) (lf 14430134423) (lf 14430134423)) (node (lf 8523833403) (lf 7748326143371455447054) (lf 8523833403) (lf 8523833403))) (node (node (lf 15944730714125) (lf 7526983236581629083676) (lf 945866977925742642) (lf 15944730714125)) (node (lf 1564861) (lf 8043708259921224646714) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1157554859894734918) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 747678904822841364) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 9371927859933582409756) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769480) (lf 88520082333708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 7453232278088559411208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 9224434968838395494422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 1071946878649974820) (lf 42333143965709)) (node (lf 11879686289) (lf 7600959370658021179432) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1157532866306408468) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464106941382832) (lf 8560036924712169029644) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447000599) (lf 7895963151853741735960) (lf 107756703334442) (lf 47832447000599)) (node (lf 4094124077) (lf 8855355985369596788782) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1157562554328760358) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227553884) (lf 9224119712466432475150) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8117414157133615890572) (lf 6862963500321660567580) (lf 8560199085085080240196) (lf 8117414157133615890572)) (node (lf 1613893) (lf 8855355999663247949896) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1157555961688080488) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 9224254823753788719124) (lf 3424537) (lf 3424537))) (node (node (lf 101716168335497) (lf 7822203200455068467230) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 1157532865501102088) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621220008) (lf 945830694041829384) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3490125) (lf 7305658335394219212826) (lf 3490125) (lf 3490125)))) (node (node (node (lf 25840603766799) (lf 7379472327789397770256) (lf 7748524313849688014884) (lf 25840603766799)) (node (lf 846777897163456660) (lf 8855419032465845207080) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 51132995510293) (lf 882794047717539862) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114800343) (lf 1044912086343630860) (lf 17114800343) (lf 17114800343))) (node (node (lf 13745439023113) (lf 7896026202248525037592) (lf 945864778902454314) (lf 13745439023113)) (node (lf 16980091053) (lf 9298239972726016966702) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 141301337702442) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114816751) (lf 7305793436785970806798) (lf 17114816751) (lf 17114816751))) (node (node (lf 122606218043535) (lf 7379517370382741323804) (lf 9224317901636362715206) (lf 122606218043535)) (node (lf 179226167279687) (lf 9150666036628746534988) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 639585917232857096) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 7748371183765775745046) (lf 3260709) (lf 3260709))) (node (node (lf 24741897609229) (lf 7896044219945569435678) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 1157507577001721868) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 8781695088973470040072) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490145) (lf 882790193923768346) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p30233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c242cf859506b60d3c05a815b13121a94596813f105217c42f7872515362c7439e840b00da223c129833788aa02a2063d2590e261c5c59987190e2a166c2ca861106c6031c26884d509b22cac58d890506d6126c0678672818f32fc05a925d0bda1c4c38b8b330e322cc438a8b350e12167c1ad8359018e26240c5853f05de2cb43738337054e0aa441c884114aa24143918729102e1db4326815108a211540288b1b111e00e405940c7997e02d438c871524b21844309925d0bda1c4c38b8b3316621c2493286a5104e20a441787230e4a1ca441c88190ec2031c482818d020a005c2c2888f0193094c22a864c818f1c543898b350e1203240638b2b160e14dc174c2e90dcd499615482a3120a031c5834cbf8e321c5492c86110c261c4c2ca835b069e32fc92fc98900e6057a65fd25d0bda1c4c38b8b330e322cc438a8b350e12166c1ad83550a7e0bbc3738b2d10720cdc15382a90e4629544828817022a193401c845116352cb6177853f0d4a1b9c4138387907620e21b1c7190e2a4964308861324ba17b4389871716662cc459a87090b2a0d6c1a78cbf14aa0a9c1288363016a0e1c352882710521c8c3928839103219342c184550dce223c177806d24bd0e1e1b180b50e261c5c599859b06b60d5426a84d916362414017811486c71c4c38b8b33197e2954153846b0e2a497459a870924ca0d8c93483870d4916162cf835b06b2499a1c3c7090e2a1c4c59a8717166649742358cbf14aa0a9c932836316561c64598825124b218442f6859f0b36161426584d50c9a2cb458d881906d61c942d38791070e074400b83b8a4d31c4c38c8b3104a21c5c59982a70e2a4964308861324ba17b4384859f06b60d64414882d0e4a1c9c40c87930c9a074422a8017111e499e03680b2a4cb134429b86a5090248344134363997e1c6438a92590c22184c0fe925d0e262cac1b1849318d1498e930836886c71c4c595871707ae1c5438c85df07260dac1b18c5f84e219ca1b1c363236a317a1b1c36324c31f2c8e281a2997f1c6438a92590c220f5c30981fd24ba1c5c0e386710ce6169c23c848f04e206942d5819c8e43473c0db419d997e34b4390819c8f931e043c1c7f50f911c863c1872106d1497692c87130e2e2ccc38c8b310e2a167c2cd85bd0b8216fc52a8b1b0c261844338925d06d60eda3b1c72b0ec5497e0af8988a4bb1c5c38a835906aa169c33985bb24b706940f652598e2e169492bc7130d25495668c8d01058e358a929c7170e2a494613e8672a49f1264338524d8246492e35d8ca89acb0dac338463f9a0a30940ff8cc08c7b18fc2d2863c99b734146b2822519b549266a284111ad52dee38c871716f617bc5d652478e321c542f08610a48b16c431c52438b660e42920c177026948fe2cf859b001a00041e0523d8f0a1cbe419872ea3931c5438986cd0a3a46a23c6c78d23920dfa91dc4bd072148e63328d1ca46f1c4c2bb85a2a46b09740d281eaa45f117c9175233868e16340c152318b0e1be442287f6918f020c04088c6a45f0dac1dc46618e3211943304c15982630541ae522d86d61524203522b8b9a169a914c7190cc1315662a8c5306b9489e466807f11dd48963da833ca447199c71952218c8a188a90fc0e111f548761e38408a4371be4904d209067948660d281f4a42f1cac401521583760a62909c725105148462c3876710761fe23cbc83b0f2d483e0c9854f00e60572906c83b0fcd1ffe39487ff0b0d482e29d85f504120f9c3cd87df90021f7a904c7b3108b211c4224751906a1d42903c723104e1a82902c5bb0b4d480e2f18614a40316e42d34c05980e30141ae51ff84ba0bdc0d28212998b3314663835ca3fb0654089859b06b947ee41587a8a3f316bc2d3410d832a04328fbc5e30b4d47d66728ce306b933266648ccb06b91d56072871f8eaa1c7c3e9837ea3e70c6416851f1891e11d262dcc5918b60d72089c195022547be2f384a0a3cf0bbc8f344a18b62169a24fc4a1093e161a8f6c49308e947ae37f85b10d3147a62f385a68dfb1c2c37e51e78e1a14fc19e81510f6a479641d8766a3c70cf440d881d0f7117e638687110bf11fb642387eca3c3205442387e0a3bf16dc34b51dd90261d528edc7190e2a1c4c5ce861d172d4766112822b18712b8638c87150e262c1458085ef15c1475e2cf8595000e4756000840aa3a70d641a78013001a08723eac7f50fa947460da81a1239f46e43c247218e421f2a8e6c7210f19472e3c6838123931c843eb51c78e321c5c2eb85d90726071c1be81b50fcb1f543fa878a8f9f1f3c41a87e4a38b1c843c1474590661d12590c6210c3a2c828d4d1a90e2a1c4c1a7834705a21b3a8e1c49d0d2147061ca837ca37f1c5c3898355068e1a4434984bf053146f638c87170b3e166c2d683b90bbd46ee2478670a37320cc3bc51b78e2e1c541aa834f0ce609fc8dac7170e2a124c33847a390261e8a8d5c0ab011d2a5638c871523562a528d8cd53009e341a8d4c5eb235246c40268c92a36720cc3e051b1809e46a28d7c7170e2612ec34851ad88de19c28d5c7190e2a17cc2fa8afea35332840258cf8952b2a542f78a92a34f0f641b451a58e2e1c5433951a3906a1f3a3cac8230f291c760dc871d0f11468625e84768f0f20d43c3519f88220e028cecd01044a357a8cdc5b90d25) (q (ReplayFast.packedGroup 6 0x161468d822d19821c4c54d8b0d04ea12646354a9b86aa0d3c24c827e94d30da452ac7c90341268e38c87170b5e078c2ec47438e561d0a48cc359045a1c4c2c28715170e1c645c0834f043a2ab42f8863e806308b42c28031120b0d3c1ac8214914f00645f6478f8f1e1cf2018c22d0b0a1c4c38b8b850e2a2e1c38c8b8106b20d5455685f11aba16fc2e08b6514d200c40fa481b8b561762116c00b04591e4619e87b70f1f1c9441486a0845b16141ac834f04321c4c38b8b850e322e0411685bf16ca1704534878f114e161438a8b870b2a0d6c1a78aad0be2309402e89a3001e057a3c7c59f06b60d6401b80b2845b206c447871310762c340cc8717170a1c6413e890514d2177c2ec85a9054e1c4c38a8b87069e16541ad815f13460bbc29f818b0b360d5452a88a7045a005c00c8115123108b638c8713170211541288715170e1c241ac834703a21e3c3c887230e4a20e439e87b710321b9c053833d0c9601dc116823f15c1295638c87131702094438b8b850e12167c1ad83590166005c01a81d112321e4c26c8727105a1a92482c7131076069c586488f8e321c5c2d781d90bb120ee38b871518bd206e2c287130e322e0438a8b871aba17c45568717035219ca39dc4cb0d49161638b8713170a1c645c08715069e0d1c30b8585234a18442d285e323fe176453482d30b82495459e467b86ca191e3e4819e8b0b469402887150e32185c10885ed0e261c5c1aa834f0c22178c2f286710b0a268c069827e8b9b1d9c41d875c8b0b1c4c38a8b870e1216542c6834f068e062c29f82ef0dce2104394876d029e045c16b8527167a048c5be453b8e4e206a1e4c359069e06a41b1c00104390cde38c87170bb200e42eb419d97c62f7c1ca8bec8197004c00381f4818f0d641aa807383da00140f9406ba4b21c4c38c8b310e2e2ccc0658b1b0b7e135422880c70e2a2cd4384859b06b60d54339806b153609342f882ed0c9a205c40c87230e4a20e441486e70d4a14fc29d82a913122c7448280d3079101ae03987170e2a1c6406585d70ce616bc2ef9259018e1c4c1ac8355069e48d40d28017043a01ac48280cf04fd01ae02887130e322cc438b8b3301962c6c2df84d508a21c2415486a510521c940ce818d0e7a2624035888f04a602a20cec0510e261c6459887171666032c58d85bf09aa1c5459a8709165a0d8c2f7888f00da2c72039d25908f21c4c38c8b310e2e2ccc0658b1b0b7e13540638715166a167c2ca8d5d0be217bc54d8b1d066e102c028806d00e6223c4c48363054e0a8c52a8b07034a067219bc7130e322cc438a8b35018e1c5c59980cb163616fc6ae85ef163a17c454d925909aa0d541a78499066e01440368073111e26241b18673054e29540d2827e866f1c4c38c8b310e2e2ccc0658b1b0b7e31a438a8b35018e35742f78b1d0be22a6c2cd859506b60d641aa834f043a057c4c48337120a0f268eb8114866f0664389871916621c5c59980cb163616fc26a8709055202dc3528b07105a06943938a550f26094400e81d081971c5c38a867106de1c4c38c8b310e2a2cd40658b1d0bde0cdc00b80c70b3e0d6c1ac83c90b0a02cc612888f00be03444c4458580120f2619b80170b36167c1dc87130e322cc438a8b3501962c742f780c70b2a0d6c1aa8c6b022a126c48280ff191212f407b40cb866e005c38c87170b3e166c065925906d60f048de85d881970cdc00b859f0b36032c2de836d0781032e063859f0b2a49641b5840b018e032c6ae85cd066e005c389859f0b3616541ad835506d648bc202800918d6045424d890501fe169c64483c92475032e06387130e322cc438a8b350b3e16542f88a9b019601c420543638e2a1c4c59a82ef0a7e1c64598845504a6063c38b8b330e120d6c352882710521c8c39287670e7a1fec0a780a50b0e045c0b58077246627e2065c7130e322cc438a8b350be22a6c0658337002e1c5c59987090b3616541ad8355069e0d7c1b58b2b09a214dc1b185bd0d4a209c39187e7090602d408a89050172497a1b1c7150e262cd41b587170e322cc419b80170be22a6c1ac835506c607d219bc0c70e261c5c599871916621c5459a859f0b360d641aa83370b7a170452a858517de0f040fa85f10bde2a6c58e81a506d619ea2c2c7130e322cc438b8b33066e17040188a5486c7069433d4337818e1c4c38b8b330e322cc438a8b350b3e165432385f10bde2a6c58e80cb24b21614205805100da01cc4478989031e094c29f82ef066e1cec3918767029e05441b184d9120a475c65f40cb8e261c5c599859b06b60d5415482a324ca241458380cb0229496638b8d3f8e2a19c219bc05100da223c0c783368c8f031c389871716661c64598870917de35741d683b324b2191c40c87251052499469f8b2b09a21a9269fc7130e2e2ccc0638bef24ca35741d683b31a5e34fc1c9847924ba132c935c37f24d30d9c933d1b30f99499615382a914aa00e4482525d818e2fbc6ae83ad07661c4c38c8b3124b2191c40c872510521c5c59987090d49191e06387130e322cc4384859f0b2a16343268647089a112422a8619163a2c94447840b0156110292cc25104a6295401b888e997f166c1ad8355019a04522c2c0c70e261c645988715166a0dac58e85ef17de0ecc6ae4363822e031c389871716661c645988715166a) (ReplayFast.packedGroup 6 0x25e3898719068e163401980d906b6060408c8a3680671c54389871917760bbc29f870900661c8c41c921101da00cc391876724ca1c64389859f0b2a102c04b91d70132026c5d1836b16e9025e08387130e3249941a78359012e087455c8203040a32c2083c7130e3200cc39188390e2a2eec177853f0e121b9a076c09724ca1c643898359069e00c4076821d157216140318c2481db025c9328aac812f001404b40eb88121614018409d854609da04bc7190e2600cc39180991746167c1ac835b24ca02cc45688390ece1c545dd82ef0a7e1c242cd83550dce17b404e80b5022a24b405b8b1101d6025c1e0836b0062017c2c28bc9034a006454440eb8e261c641ad83550b3602d408a892d016e2c442cf835924ca02cc4568b751036026c0d2805d1571027638987190b3e0d641ad9265016622b438a8bbb0a7e062c2ca890500be2464205836b16ea126438987190b3e0d641ad9265016622b42cd8355022a2f3c00d892c81331c4c38c859f06b20d6c93280b3115a20e43f387670e2a2eec177853f03161c5c5dc87090b2a134437385ed01322414241805f06be102c48c40998e321c4c2cd835b06aa02d405c809881371c4c38c859f06b20d6c93280b3115a1c545dd82ef0a7e062c2cd835502a22f2405a801b0133045449640978e261c642cf835906b6499405988ad00661c8c3ed87670e2a2eec177853f031616542c6809706be0dac018805f089e053c1f1811723520f0c614852719b9025e44787130e32167c1ac835b24ca02cc45680330e4620e43b3871517760bbc29f87170e12166c2ca83b90b5a176404b805d00be2ae448c81a508162c442f682e8812f062c2cd859506b60d545ff8151016a045424d84bd170a03da019c7150e261c645dd82ef0316499438b8bb90e12167c2cd835b06b21d744138097162200cc49684d90552040c0808017017202cc5d188ad0032006c5448b75013206640d28ab900ba026c92883c08137092c1af836b0062113c90540998e120d641aa925103e900ce2cd835b06b20d541a783470066044400191fc8067209c93287130e2e1c645dc87090b3e0d6c1ac809b1752132c04c88ad0166299c0198a89054e1a8a04cc7130e2e1c645dc809b1752132c3fc87710e2a2eec29f818b24ca1c24089832d054e0a7c544806b01da03ac0838a370ac2161c0ba809d01322f22089c7130e32026c5d488270e261c5c38c8bb9099649c2076c35b06aa166c016811481371c4c38c80971622209c3da871517760bbc0c592650e2e2ee4384859f06b60d6407680ef146e01ac14f830f067a026c08380cf01662e8c45684d1049e092c3528a89157216f4660409b8e261c643b8818b24ca1c5c5dc859f0b360d6c1ac8355022a026c08988ad006602c453385df00ee31a4611813f02dd044e38c8713049e00b4544409b8e321c4c01a8039115a093c54440978f6a1dc43ae87150e261c645dd82ef0316499438b8bb90e12167c1ad8359054649bc49692730afa132c26884d517522e8c5ba811301da03bc51b806b061e0cf40ba8077016222b404b809a8227166c1ad8355019a044204bc7190e26166c1aa832f049e025c5448175007228dc076811281371c4c38c8717177249cc26a8b7509962ea42be875d24de24b415187b50ee21c545dd82ef031649943848bff01da03bc51b806b061e0cf40ba824f01362a2401c8bc8a4e71c4c38c871717720a8c41392718e121a82533c033006a299a937c2a30316136405b8100a4970474925526d8e2e495a8ddc7170e2a46ea3afc82b0ebd49961aa834f0016002492fc27f23491ede3db833ca4bb10dc31e52558b56175a3c7c78f015149462de86a2a49f063408280a924331d7c415873c99bb13f45d847af8e561eba423c22919b91eae42387aaa42317b437351bda422053a8cec8010ec134ce124864c99ab34cc66a8395233a336266accd519e208946a04d3399d634cc1128cd096ef1c6438985b5046a18ea5b6c39908222f9a58ecd3d1a9e10446af4ae185460ba42c086a4920b0bbc0a847798e2e1c5492787170e26167c2cd83b915c206743bc8b76833b24140ce8d23073234b23bccae10ef20d641aa8b1d0e26166c2cf83b916da124c5708a671a7f3464599c6671aad299e38c871314ce16fc5994a678e321c4c5338b7499830d641aa9218914f17044534cbf8e321c543094c5f8b0e029439387fc97c71dbc3fb473f8ebe20ac3fd47278e4e1cfa3bcc71708f234fa3b7c8470edd1c6e38d8779033d2e0638b871317012f7e5c287170e2616dc3494b858e2e1c4c1aa8347053216dc5c0c4c50d2124160ce839b12092b862cd859f07721c6438b87150bbe494411645858e321c54389858515c22eea5bec7170e2a19cc06a867096cb317c0d04b3d8f920d9a599c5c515112c7638b871524a207d258dc27d0012084a533c5c114cd034e38b87150ce6034c3384b0d8b0e1a9490987fa95c317cc55e4aad8e321c541ac834f0426185a2c2c7190e261612482c3971a79206e38c87170bbe1c4c5dc892d15122dd42e2801d17d916162f785f5157108b638c87170b3e166c1ac835503d60ee42d785d6806308b42c287130e322e0438a8b87006217c44828aac80632b840e380310e321c5c40d4ae195c24962583ca5506c92b862c2822d19821c5c38a847915c234bc62f8a6895c3))) (q (q (ReplayFast.packedGroup 6 0x107638b871506aa0d3c1b8801304fe19d2043c59507c60d3c1ad815f083a021c27987170e2a0dc4338408786b60d542cd8111069e16540af87190e2a1c4c2cf83590062185c2c28c6b191230940438063000e02cc5f780ff10b9018e2c28d5918d61c4c2cd8595093634bc23d89af00c62aca20ec3e3013a1c6438a858d06b60d1c8dd84f30062185c2c28c251a5e0f6c6a8851b026a10740c244f38b3e1654203840b0bca32fa1f1c34f06b2034c109416f8a7e0bbc373814d02bb2104076c8010ed9034e0d491a4813b46a41a3834f05ae0272067c0cf137e2664094894e819f034c504811d16a502762ca834f06b6057438b87150b3e16341ac80cf07c6149c29282a301da19cc00281a902de02cc04e43e3819e16541a7835b02ba1c5c38a87130b3e16341ac86cf0b4a17ac2f186710a46102410c846f013a0e3c01580b282df167c2ca83cb197e46ec20540ed869e0d6410980330e2a1c4c5ae8aa10be203b431f83cb197d033e06787150e261b42067c595069e0d6c0ae87130b3e0d641a3850105462d4c1f180b12466224c504811d180630bc02e805f00fe05bc48c80cf0432181c902823687c71c4c1518b530b2a0d3c1ad815d0a02166c2c68355068e0f8c654841d16fa328427b8ca3234204440c08c711216282406e84bb1695107638b87150b3e165421783cf07aa16942f2838d0ce20dac20543e380ee1c4c38a8b5d05de14fc5a9837500661c242c6835b068e0474504818123420f8c6ad86e309f213cc41b8d550e5a10bc3f08b45089210721f1c7170e2a167c2ca84fd09f6353460f842f079e04fc1ea8c670bca494c33986711536102a151c2a307c60b241658ce48a031c5438989c3137e266435d82a307c734341628d1e85ab1cac3bb42a3992632a41638c9682df1c543898abd13b22ad49258aa0813b1c6438a80310c2e161404e4113a3c61932075c0330e2e1c4c5ad85c114b5034e091811b1465033e38989750e2a1c4c5828afb249a2b5204ec71306b20d3c6128219012f021c43580631105021e02f806112c900ce3898719006627041a792650b2a0d6c069815e8067499438987190b3e0d6c1ac8355069e0d1c01980d9012e02cc8fe88ad125a021c018805f179203fc5be8bfa8133185c2c28c24810f167c93280870b2a10242f687130e2e1c645dc8359068e0d3c1aa803301b2025c8fe892d0552136438a8bbb05de14fc38480ea812f021c38a87130e322eec177853f24ca1c5c5dc87090b3e165400b80971746027449684d90552026448c8113081102660c587150e261c645dd853f05de005c04b8ba30132033c0a7926506b20d3c0318ab904321c4c38c8715177614fc1778017012e2e8c04e892d0e2e2ee426c82a90e12044e2f680eb82261b9a067c7670e46209c3898719002e025c5d1809d125a1c5c5dc84d9055249c204ec099010e00cc06c87150e261c645dd82ef0a7e062c932871717721c242cf859b0b2a0d6c1ac8355069e044406780b5162205343b4876d0e4a1ca43d48841013a1b9c0cc85ed043a03aa04cc0870066036438c87130b3616542c6835b06aa0d1c08b8181146e04745d8852302de24b48da8110812f021c01980d90e2a1c4c38c8bbb05de14fc38b8bb90e12166c2ca858d06b60d541a384d1012e045c0c08a37023a2ec429385230d5e11ac371883d0e4a1fa424080b501720b5204bc7130e2e1c645dc8715177600cc06c82ef0a7e166c1ad83550a020a8a043c03301b21c54389871917760bbc29f87171772166c1ad8355012e045c04c8017010e2e8c280892d07c60442280c4d103160aa405c81050b9a05321f1c0030131021e04c80970e321c4c0438bb10a36166c2ca800716fa126a04cc7190e26025c08b809907c62e8a04cc7130e2e1c645dc8359068e0d3c1aa803301b247f449682a909b2167c1ad9265016622b438a8bbb05de14fc0c587090b3602e404c814d0e461da43ae88270e4a041435287e9003616f42418b7506be0f021f1c7130e320d641a3834f06aa00cc06c91fd125a167c1ad9265016622b404b80871762146c28f83e316ea006c5fa866317d513fe2db838c87c71c5c38a859b0b2a0dbc174c49b01aa19ca043c7190e260ba42aa8ba9006603642cd858d0aae2e641a3835b0ab628dc0c2842f098e11ac38a8bbb0a7e025c08b83c30afe01dc04388ad01122c0412383e30e5a1fcc28086af09de04f409c834f05a50f8e01980d90e2a1c4c38c8bbb05de14fc0c5835906aa0d3c1a387390eca029c0a6801701fe47f449642e98e2a1c4c38c8bbb05d22d5c35d83e285d30ba4265c34f068e0b4a24cc355068e16e414c43e3812e045c1e187150e261c645dd82ef0a7e1c2427f87f30e5a20dc37142e989de1c5438982e885ab044449640978066036438c87150e2616341ad8347030228dc04b8bb1023a0b5465482e98bd61b3216ac7150e261c645dd834f068e1abc35d82d516ad025e01980d90e261c642cd835b06aa025c151c92d16fa044204bc7130e321c5c5dc84d9012e1c545dd82ef0a7e062c0b78ba3017205343b48c970e4a199c3f4848082df1c4c38c83470b1a00cc06c835b030228dc38a8bbb0e2e2ee4384859509b20aa406e8ba908de149435782ef0a7e1b8c089d2071071041e237849a81db0d3c1ac82130e321c5401886170b0a18fa04dc5ab0b4d) (ReplayFast.packedGroup 6 0x1c5c3898695093a1f0456382870ece32323e0c5a50e321c5430d8645070235a43e6861107e220cc1eb8d350f821c8a3edcd630b4a1c6438b87150e26167c2cd8033160619142df8d6905af0b5c56e47b5a47235aa3c7c68f0932057e0bb8133011603d403380c502bd01ce2dc807285af1f6c30840738b621e3c1ac8347047216f41a782d70e321c5c1aa82a30f6a2b4456785c100e628fa3dac5b10f6a48e4112866519991e4e2de87170e26167c2cd803316b61e4c32285bf19b62ce43edc3f1076d1ed60258ca88f1f16ac3c7471d8e3a20423d4c7170e2a46b23c9c033005e169438c87150c2200c42f78cda8f1f012c65247258e4a1e3c61c85b10b72341c67c859f0b1a0d641aa834f068e332411c85b719e201ae21d84110e8231ec38c835906aa0d3c1a391f509320a1c0358b2115851d9e0bb876701151e3e392804f188a16e42d88d530b3e16341ac83470472335c11285b708761d046408d55069e0d1c1698d1309320b1c1438ac08f1b167c2c6843b163a34641638aca8eef29bc53885bf14bd1db66b5822519bd1d9e2ca834f026603cc03380c50b091d8638c871715ce2b942df8ad68e8305dc049473da39606e239cc49d07011cb638c87170e2a17d42f98729976e2a1c2e28b728d7f1b0435d802e8d731afc35c802e8e4b16542c6834f068e0b5c293872d0e4a343467c8c9309fa16c42db8d0719f21c54389859f0b1a33c421d84110e822e4c35a8b908e4b16542c68527069e0d1c16b87150b62013c6aa8ca105961ca4392873c8e530d641a387288e5b16542c68527069e0d1c16b87391a1a33e464984fd0b62341c352872d0ec22cfa396c59f0b1a1cb23b0c6a50e26476c35a8b928e730d3c1a382d70b62013c2ca858d0a4e35546508d53059608943528cd70e721d0638a8713167e2d143598b428e7f1ac45a8473d8e2600bc57d86bb15a91cee549861b15211ce62cf858d0b6a16ec21d472d8b6e10ea395d1bb1a991ca62dc82388e4b2b343598ad28e470e541b246a58c42187c019469f8102020c4f0469d8cc633fa325cad716d618745b343bd831602e4152810487770eec2cc83bc8c8f117c2a185a28c0f1c4432545df849219222c2c19302bd15fe17786e481df03bc157841c8afb13742b884590b4514062f0864089f3161c5f1817489e7062c175805d02a1127e2c3873f02011076270811087c7357c1128cd886df1e340db42a78e321c5c2d683a30bad0876323836683a3084c2038616813b16dc8d74063903e00e64008740806b094c22a80a4805f00e400b80350b7a2df438a87130e2e2ef401987190e120d6c2ca834f000246940af89c3031600bc5bc85df08a213540168029125e22bc15482530d4a20a4415873d103202a4064805d0bda0f2455e402f8e2a1c4c1a78b7d0b2a0d6c000815f1386062c0028017006a16f438b8bbd00661c241ac802f005624bc45782a909b2094c22a86a5105220ac39e88190152032402e85ed043a2af201cc0390b3e166c03183b906de4962031c35516fa0d3c031800b24bd026638b87130b561a4201cc717006a1c6492a403596fa1c543898717177a00cc1ad859b0b2a0d541a7803502be00e408a892f01322de42df8bed0036019c457409986b62df41a78595006a48fc0af4039869e2df42ca835b006a00040af40358e261c5441d8b1316fa1c5c5de803306b6167c2cd835906aa027401a8115078224bc5bc85bf07c62fb201ac09d0e261c544e1818b0e2e2ef401987090b3e166c00b80350552136401c85bf0b822de454683b7006e018c457805104a611543c7403980721c543898b7d10762c4c1aa834f018e075c13f40398e2a1c4c38b8bbd006a0aa426c87090d4a20b440e879316fa005c41d8b1300660d541a78a8d04a207440cc827e806b005c04e87150e26270c0c58b7d0e2e2ef4019870906b6167c2cd8355125e044420e83b7006a00e403188af151a014412984550b820a9c05480990e8212f44008bab105e1cea20ec7130e2a20ec5898717177a00cc3848b7908a216fc26a841d151a094415386a5105220ac40c864d0bda0f242c291d7170d10763898715005a24ba04cc7150e26166c2ca849b01322e9a04ec7130e2a20ec5898b7d0e2e2ef4019870906be02745bc84510b7e135420e8017073a1f64400882f0d39107601987150e261c5c5de85bf06b6166c1ac8355022a2fb449783e3803a2a340d381f4813b1c4c38a89c30b3e166c04e83bf001a018a0aec7170e2a359204ec7150e261c5c5de809d054e0aa45468039125d027600b87150e261c5c5de80330e12027449784d902ba17045468037115e1a84019845504a61c543898717177a13640c58829105e20ac400873d0ec202a4082805f01722e1c1b58ba682bb1c543898717177a027449784d9074a005c8dd818b16fa00cc384859b0b1a31a46ab86a5017220a44178ba7105620041b587fb0ec22e1c081844d0a7a036424f84c71755027600b818b0e2a1c4c38b8bbd00661c2401a8039115e2a3412984550b821a7c414867110560dac39e8b8700be02a204ccc691a5a11ec6ab4097898e126434a40878a7e24140ae86e680c72df41f1809d0e321c54389859f0b2a0d6c1ac834f02be021c20e80310c2e026404b80b1016605dc3898097000e009c03184bd01e9107620e84f281331c6438a80990061)) (q (ReplayFast.packedGroup 6 0x2ae2568c48f08e52b3e22d865c959719142e34ac783ba0702561c135032605542d14ac1873e0e3255ec5ad07460e3255cc1c9033d2ace2d68ab2956b088c0dc4ab387460e3a556c20103452a861cc837e9527071c0e14a91873636722a8c2cd059e0d72180c55106021612543c3870dc52a160e981c0950308045314a7f84e219da538c39706fd29be22d82652451299e1ec847b06d1298e0e7819e918f0a040e248ad84921eda41ac235038120ce3e288050bf917de36b86430bed20ae32488238a761fea043c18b010d20763868b2c90271864456416f831605ba407c70f15c1201e46392269003062c8f347f580d6471a1dec4d30779177e38885de8aff1c342bf47d98e2234ca3dfc2ad24291a8e38786a2829f062c0a7414d831605320a4c18b0291052e0c5814a82a3062c0a846f98e161be237dc70b0df51bde38586f68147063c05146a18e1e1a82370c70d0dc102a60c780a8814b063c052464d8e221932082c18d020904060c681008207063408146e38e1a1b8a373c70d0dcd1b7e38686de8dcb1c3437246498e2219223cec7bf0f391ec640087d88eeb20043ba47a78f621e9a3acc7b10eb11d363d8874c8e6b1ec439a47578fea1d5a3a5c7f50e951cce3fa87328fc720743f147dd903a1f723cfc81d0f3d1e6640e87988fdf20ac3f747ad90561eb23a4c8130e912016411880e8e6f208c39b4803906a201a398c8350e611ff641988048b0f200c2c347fb8ffa161a3fcc7fb0b0d1fde3fc85868f771fdc2c3433d8f760cf23dcc7b90679297e38c806b0e2618e20b8c18902e105ce0c48172814f063c0534175831205d2151c5eb054510760ca841c806b063c01a40c98e22032219bc06b066d296e0358b809493138c9174a47856648d251fc45f2459276635291da8167065c059415b8326056a058c197016105660c98158938301ac8df4185832206120c0c1910301197e38c865e8cbb1c6432e465b8e32196a32cc7190cb104560ca8114821f06540874111832a04420c1c19103051c1e38987068deb1c5437a40ef832a03ba4dfc06b24d9268e17e920e8f7b0cf42c392170f791ece3d9833c93330cf43df87bc92cb05dc04642418b6610dc1c8423b84760d0c120491987b20d92485c47906cd08b6447806b0e321c5c2ec89a3045924168d1877a915f1c5c3898033173616fc5b548ad86b610446224893a4ce0dfa441c39510d749a41be485d8e2a1c4c367481b80661c6438a881a908f0e641b7481b96821ad45cb478d80d6169a151c7150e26206a063c06b0e2e1c4c34986910502127439e406b8b6e16e4151806b0b7a031c3c64839834a19ca3e0ccf11a020e54675478d8b7220e415185b700d50a8e3c685a5239101ae03585b10b1a167c03b84410f1a1694423834f068e0b4c03585b1102216342cf807708820d6411b82a3159616ac3e048479052211a41cc5b706b20d1c0358077046e16c440880970b7a20e23bbc7190eee21742e285c116cd217638c8717172a170c5b448478b5601ac0248d4e907707340db48398f1a167c2cd91bb076d20a628d83d4904f033407a478d8b6e16e43c647c19a7a10646af478d80d601dc2d287150e26167c2c68359068e16c42d58441047e20443c686cf104e0d6c3f987611a7d1e3603585b1102201dc1a38359047e16ac1a782d310521fcc06380971ac634043e0878c90530d3c1a382d300d616c4408807706b208fc2c6859f088216942ca82a30a4a2b2c1ea835a8f6b1ed46b140978e2e025a3bbc7190e2e1dda413c5a50e2a1c4c1a7834705a60b4440dc51f0d991fce2cf859b076e1fa600383be8e531c5c394435b8fe61fa46a04097812e0d6c52485bf14811ca63948a810b7e298a408c811044608ac6834811908e332a3f9c417083234da3f4c4131aa51f9e1ac8355034e07b23f0c7170e2600cc5da85c115091f6e38c871500662ebc35a8b4c8f6b198c6ab47938eda1f42325c7190e26192a3b6c82310211d9e3c387c28e531c6438b8b71175a171453f47258cca198c68a46959a3e0b5e3338d5a812f1c6438b82d680e72e6c573861d172901ae0398097187216e42db87130b4a1c543668359068e0d541a78cc92352147c67c859f0b1a33c42d8823900d6341a04bc359068e16e42d882390b6e1c4c2d2871500e61b3c36687170b3e166c2c6834f05a2147c28e843b0d2a1d0404b4695809e311224cc04f1a9d01ce03984988d1f1c6438b87150e5112661ac834706aa0d3c686866523e90d6e2e085c315b50b5e57e8a470b8a2b62039c5b70b7201ca0afc17701f501ce1a7834705a601cc2d887250e321c4c2cf858d06b208e43da876d05ae1a3c24c815f186a110461e8225058e2b54567861b1595057e1ad8595069e057a16bc7250b6201cc1a7834705a60d6411c87b50eda16ac3e087190e2e1a5416b8ad1159e17040638a3e85af169438c87150d7e0b1c16b86b515fe2be430d864515d2346c1e3861085af169438c87170e2a1c4c2cf859b00662c0c32285bf05ae346a34ac7130e2e1a5439285b100e60d3c1a382d306b208e43da876d0b561f0438c87150b3616341128c35199a0b1c3c9861d16aa1acc5a6851b0ece131a3e0c7150e2634641f182c715aa2b4c3598acd0a362cca3c7c17702751db63da835b0b2a0d3c6268cdf0eda351468f85ab0fb61e3c2d58d630e32) (ReplayFast.packedGroup 6 0x1c5438c86af09961ae45aa40eb81d616fc35787170e260d3c1a386b90d620b4c5ad40eb8b7e16f404a87170e2a167c2ca868f06c203ac2f98b8301961012075c0eb012a185e0278d0486c31c5438b8abb012a0d641a7867305db069410a40eb8b7e1abc1c985bd012a01ac38b87150b3e16540758b651a4e10141cd8be7071e0bb45c18361174a203c0178bb285db02546a886af0e2e1c542f885ef155200c43598b7b101e0f2433a40eb8cc61caa04acb930c2e02540758d4e812b025403585a70bc6013c1768d0c8d4b072c0da468f87261c5c38a868f0b8616fc5454095809e185c04a87c10d4a100435b4617812a0e4c03587190e2e175a04ac6bf10221c6403587170bae0ecc2ec80950c2e469452381bb137d204635f80eb2376355c3c685e30cc6358a36ec90b0ce11afe07586bf1a022e4c24c46bf812a087c03587190e2e1c542cf859b06b20d1c2ec85d7038e1afc11683b9047207a42f086dd248e184c20683d703fa204433d8cab0fea32da408c22d1a461fd466846bf8e2e1c6403585d9012a1afc0dd925681d716f45c9809500d61c5c38a87130b3e166c2c68359069e0d1c4df86910ce21e342f085e3047206ec169880f01d6355468f86671ab602748dd83b7087649243bb480f8b2a163423785208fd333fc3338ce48fc3473440546dd80d61c643898b7c8c2f1c6438a815d0c2d03ae36e80ea8d7f025403587190e260d641a38239046e178421b863881d703ac35f87e08dbb1c6438b87150dba1afc3598b5516b2170452c46dd8e2a1f6c36e85c115061ad452b46dd8e2e1c545d986b5169d1a9638c871506b20d3c30b8013001a084a151c34f068e217415182d08d3b49841b2461b839606da228c22b03690e761c387f685db027434e4095812a01ac2d385e305da0b5e68f809d05ad0bb604a809d0e4901ce30d87190e2e1c4c03940cb86b20d5406541d18492177c40a881f104221144cc87ff0dba1bea04cc37f093a026204bc35b0d4902565c0839d012e1c6403587170bae2e4c38a8359069e11440e883b3012a223c10986171492496204ac451012a0bb43b082250d6f010c60742ed8fd2025c04a82ed06b20d541a783470fea1ada3f4cafd01291f6620b841118851af61ac8355069e0d1c57e804f18723324352c8110fe9074638b871900d617642eb859f0b360ee40f481d088a31c5c38c806b012e17640e385d71726167c5c0858d0876114435281e923561f648ec81b50d7a1e1465b91b9152d1f6622880950ec30d641aa834f068e1ade0278cc88d4b1c6438a859f0b360d641aa83b903d61004108861688a3025c006822c812b1c5c38c806b012e17640e385d70726167c5c0858d172610ec1ac834f1a6e33e422886b704261d843528229188a46ac0478be7012a008c3d8c37d0ef31cd43eb4761869e2e4c04b845106b21adc1098d370e32167c5c0858d08761c5435e8cd7045a100430885e30e7735543328d128d7b1c5c38c806b0bb20d641aa81ad0fea07ac8d588128d6f2e4c04b8451197633e438b871900d6175c2cf8b810b1a10ec38a859b0c2e1adc0ff8c1b080200041dc46b78e321c4c39d445199f21c5c38c806b0bb2175c38a859f0b3607a41dc84510c2e100435b445184221ada04bcb93012e33e422886b78082306a325d1c306fd114600686bc87c70a5c0e24097812e1ada1cecd1d160619946b542ed88222bf204bc6bd0b3e166c5c0858d172610ec04b87e90c95089e0278d0c812f2e4c2cf8b810b1a10ec1c98afd0822025c3b08221809e340204bcafd08221af41af859f170216345c9843b00d6025c68083e303820884581881a844334041108227178627642f687170e261c242cd835508a218743ec8b9b103e208440b881909aa1ec41c39213073a203c00b8b0f0ef2330408a8ab112420bb415489989037358c1a783471035025e2cf8b810b1a2e4c21d89d915fa10441c98097073222bc30e8b030d621c641ac834f1a1a2fd41148225189a337c8d581d71852084c66381ff155d2c0e03591f690370b4c40d4afd809e33c230dc6a50e321c5c3898afd0c362c0a35ec59f170216345c9843b0b360edc35b864b0d7a2d966a78d37072a349a56ecd451a6a0e546b146bd8b36167c1db8b810b1a2e4c21d86b70c96013c3e046b797262e048d8402f8d6e1af40174a978e2e1c545b241d18e321c542cf859506b20d3c0e8473b95ba1cec54b4add8d4a1c643898aaf0c3a2ac256cc5e507f20f4204bc0970d4a1dda325c7190e26192c3528ad90c362b725c9c5e50f192e461ca8b8786ca2e16933837c970301ac38c87130bc218ea5bec5e10c712de62f283d096eb21043734b718a82149a044c08916e12dce12d865c96e30c9c0c14b6b987e31042d14b698a3a11d25b3c093011a096612c80b2918f087c4634b5d990a320c1ae4b5782f608cc0494b53870e48925a5c479234d2d1623c8472968716a42d34b418a3a11da59cc18101252cce2d9838c965b307c60e835c9643107c8f08606963b098432e4af98b5e2be2589cef1072e35fa588c6430b8d2bfe1cb8da295f7116c1c64af983b20702573d2090df52b8625e923b071e11645704ae588f211d2570c38f08ee0eac56a4adb88ea11cc2548ad4896b0e9c1d58ad508ee11d425a848b0b451236246847495af127423b4ad58a0a14442d14ad3a372)))) (q (q (q (ReplayFast.packedGroup 6 0x57407780cb0e321c5c5bf80d30eed05762cf8595012a088420287170e2a057433a8a9b0ce505762cf8595012a08840ae84048443032c07780950e321c5c1ac834f16fe08543bb40cb81b200c404a859f0b3616541ac835504420a9c00891d3001a001c00980cb022210240598237044e1c644748881154e229c51e42378442003404c80ef07ba013c60742218062027438b87150b361654174867081970a9c065419d928a036c45f40eb9272037445b40c79342284408d8b3a812f147409a40639266275c09189d480671c9c3b5403180661264031873b0061018e07581ad01321c64389859f0b1a0d641a3843d046e18f4110835b0d7900c61a78359012a085407581ad0066026403587190e2e167c2ca835500ee025c11085d90bae1a3c0f580170766101400087bf044e2a3c4408031154e092430e84550c0e018c053409781d600cc04c821f012e06740638d3c812f03ac0d68347012e0d3c16989c1012e00cc2ca858d0a421ed41a78359012a085407581ad013201ac38c87170e2a1c242cf859506aa17642eb868f03d60cdc1d9840500021efc113888111d22a940188a9d15522aac553818f0896094c26c82a90aae14c418682e30f79025e0758033013201ac38c8713012e1ac42f3863b2392087c2068d3f033b1fd457e4097812e067407581ad0066167c2c68359068e10ec11c808f09321a3e03587190e2e0d641aa85d90bae00dc0f5409781d606b404c859f0b1a10f43588221009e33c404b8c3886b702643ec835b1891067639d80330d6e02542cf859506b20d3c3f9800b000a004c2048219033a1a3c551473b80d61c6438b859f0b3617642eb81e900260ee2395c0ff12111ade04a8d5d01320f641ee8d2d001a308a110c033093103ae019809901d60882358c5e714bd1a3e2cf859b077e02540198d5d013216542028d2d033a1a3a075c0eb0ec20262075c22d0132013c358409981321adc0198d4f0e3201ac38b85d7012a223c65d83930bb2071c6a88cf90402067c3c0878301d513563c1836681331cec1ac83470472026426a872a81331cec10f8cd700d61c6438b80988e77335c03587190e2e1c4c39d87d11a6e00cc67c8d4f044a17642eb8d53038e0e4c31e840d06fa1f5c8e687c1036d1f4666b87d10fd21cec6a9822519f11fa638c871324b91cee66b806b0e321c5c5ef80999a6e00cc6a785d90bae071c1c981b50f161f5404c472b8e761caa3e8c7d118891f9e5a8811b13791f460238cf88f830a0434947bf86b20d541a783470f7e0f7460a83d90f7f025469783db18491ea610083d90cf51dde38b8715170617c4554473b8cc63552396c7ff105e1a82395c09d1a99126624c8d008e5320142fd46bf83920dba35cc51b07a5192e4ff89ed01be232230bc6b314110de603480b280e70fcc1e8403380e6025430b8073006616f404a87190e2e1c542cf859b0b2a0d641a783790c961ac42028ceb076e0f645af8b611546170410a883914b9192e1bc85bd0b3e166c32583b70d6346ec3f4464b86f201cc01986b10cea0dc42de864b01961cb2358c0950b3e16542028ceb0d1f0f64325c7190e2a2d7c2f88b6286f3013c039c073081a34dc019837900d61c5c389864a8c7312741bf437999f201ac38c87170e261f343eb91b3239a1a4c14080eb19ae06e410f82250c7a354a075c71700d61c4c34986910e2a166c2c68297098e46ec338890b1a4d01ce67c8d37012a3544019806b0e2e1c4c0398d530d2212741bc87cd0fa21ff43b68acb2442071c10f82250382335a039c73b0bce1ac2019c06b0e321c4c2cf858d0d1e03ac01985e70c7618e410f840d087a2ddc03986b19a2647243338d4c80e72bf41ac8355069e0d1c02780c7199100ce34780330726025403587190e2e1c4c2cf859b0b2a16341ac8347087646c403982390d221a4c07781bb052e19143bb84c70d6210448dd84051a460f645bf46b18d1e163403587130e2e0d641a380330b3e10ec8d8807304721a4c1c981bb0eee16f45b28d37000e2db2075c68f01d51a5631e8d6a89ab01ac38c87130bce135431c463f898a0e3a2e2c3170df1135603587190e260d641a384370bce08dc31d43c9812a0d641aa834f068e35a466282011a190d8654387f680671a3c01942278c7e089c6588203180d089e1008205181d00ce01984ef0b7a16fc03587170e2a1c4c2cd858d01d61b3434986910bce03bc3388673044e131c8dd91b7000a0672113c0950b3e165414b822706e21012113c359068e08e404a8719044e067466a83c9152a2b7a113c013153503be04a86171aa103ae2de80eb15ba03568dd869480671a3c2de80eb0d62089c03580d50e261c5c3488693006646d407740338b3e1a3c2c685bf0b8a01ac06a85a70bce10ec38987170d2212fc349803309aa03ac1c98719068e1ea4394892b171e1efc154856315ee1a8418a882501e3211437c40d580d61c4c38b86910d261a3c2e283930e2a166c2c684c7052e03c4338867306c21ae4035859b0b2a169c36580d5001a002424d40d58b2a0d3c06a858502651ae62de87e70e510d8638a87130b2a16341a783608d632d948dd86b08d1f1a3c35bc09d0d6335343338d128d1f0d641aa834f068e013c04e8cff0cce47d21b0c52323e61b42075c0eb00661ac41b04675812a167c2ca837309970034204436181d6) (ReplayFast.packedGroup 6 0x229c60848b7a36646e41b380bb034121ee1a9834d06ae0d14007887b1809229e05b826e9073065c0ca81c7003200ec5e341bf9026304c0cb81910326065442b88bb119606cc0d3885d11f223b40df829717fa20e424e838f182e128c60e847308f249a41be819703221034040808d17ed20e6073807923ba2fdc3e988a68eb306440c982bb023604cc60041a783660a040d381c70b9b16e40e141a7832a064414080f317fa17340d98813182620e40eb800f034e2f1c5fc80ff004a23dc39880bd0eb120e60ca8191050203cc5fe881318260d4c0cb834d06ae0d1460288b7178e000c5fc88e910ae232c41c80e11222041c48780bd03421dec8d1890b80f2229c5fb48e9817202dc11b48b79026304c1a2835706a60d34602819503220a040798bfd002e005443d91a30e62009406f88a7115f2fdc0238c0c914f065c0c8808d081a30341bd804f182e10bc60c487b832606543bd87c3114d17360c881951396036c46d41b39026304c1a9819703220d341ab8345032a30240d9803b178e17345fc800f180a072443d89cb11b6217445781b10502036c0798bfc915f064c0ca878b0f0a1e0c8dc88a786ce068423c827101ad21760cb819110b917360cb8195036600ec5e38c090b9a236c0e68c21111f16ac440c6a70bb9041e2ce8597020d20e60ca81911196064c09a8913023a30022e6c1b3032e065401d8bc71812204c05a85cd0b3a06442cb80b901fe2ff407a849d10720064530836f093612f460b48398b3a065c2cb8899097e126a2e6c191032a17320d9cc090322065441c8bf90366173614080f317fa0a1c60841b3838e065c0c881950b9a215c46581b310bb087c03f808b17ed06ce4098c1306a60d341ab834510ba2f1c0028c0503661e2c3c2878323720d9c05e81a090bb009491e81b08b9b071c4098c130b3a0d4c0c8834d0b2e0d5c1a28195017202dc11b8c05000a069c5e38b0b01fe17345fe80f5093a12f41b78c1690730d4c1ab800f000607aa41ac0171026304c1a9819703260d5c0ca8865117600644a98819043e206c14081bb03d6302400781a703622fe44bc878b0176135240dc195032622ec0c8893d01e625fc06d8bfc9033064c0c8893d032e2064432481386a6065c0c8819306ae06540098007001a00445fc8bc71026219449e88bb01fe00645fe895301e607ac0dd88198116206c4b44813800e00345e38819038e204a40cc007001a2f1c0088bf900260d4c0cb8191069a0d5c0ca881901fe02dc5fe80f304fe221c4f48a4d03d606ec0458abf103701fc5fb4819801a00440098818902b0f3428d83c70fb6131a409c00d00260044409881510332fe41a2835706a60d34602819504fe304413a88f6902b2fe41a98197069a02dc00c827f110d204e5fc8353069a065446d80b704fe293202cc1970326015c02c886490230e6c1ca8be08a8f0abc0e1421b82ee1e3c09985470b09085e10b834b0435203e20c91c08c0f094c22a8606814f0aa426c81032432029a0f9c2ad04ae06ec0f947f585521a823f9c4e309b60e3a107c20f041603523f4c5e50b4d1f6e21783d08c7b0e44346863c8cc3198457d92288fb316ec2ab839109ba0f023e8c5b510691f062f4843307a11efe14881c48f6b116c32c441787820e3a209c413082e10648994413a28a104c89d478d8a8a1bd224cc5b509311dde1c683910c8f15a432347618a9e16123acc7c306cd1cee232865e8e4b16d411a81c48e331c240114717a26e0e5c8954715898a03da389c1d90b5e070a2bbc5770e0d1c2639a87ca8dbb0e5c1b246bd856e03ca35bc5bb03891ac607f80248afb15f42e446958baa07d2347c51908ed19d60f181c08c8f137411343a187de0e8407745f58b5e1772069c5b701a51736007849a8b470b4c099459f839206d456987848b37199c67145958b3a165c0038003093516361ca85c706fa15f63ea88088aaf16ec1c6455181d20e043ac87d68997136c25ac57101dd126631d864114de070221ed1a30e621e1c1bf8025036e127407e828101ed10ee2f38b42879312fc239435d8a7e0e1c8f287970dca053c165820686b70fc45bc435989d60ae408a4355839a17243f081b6822313ac088434f8b9a04021a3c51907a50cde2a1854908e90ba60f082db851e070a017c02f09690b660178ae085af00bc56142a7805e2b6a151c02f15a908b60178550844f00bc3234221805e15f2077c02f0b450356017835c80630b6419f82da805f00c401785eb054502761eb840d07a102563f38a3080d704744cb402f81aa00c404a806b0e2e1c54389834f068e00bc33286911a361c9404e89c10f1a46ec338822d0bd211bc1698d191a3a19143ed40d581aa34d4110806b0e2e1c4c348849d1a3e199c6ad809d1a8a2b741bf926701dd088606a82d71a1a351438c806b0e2e175c1c985d9038e0884116877b19be468c3c38227081a0df211bca5506cd089e38c8713036a089410f8694844301ac38c87170b3e166c2ec85d7038e0ee40f48cc70792067a077c7170e2a1b72065c42f07a9026614b81c28063032c018809914b6013c63d40d3898a0e42065c0ef012a1c6438b871506b20d3c06580d3044e2edc2f982211575089e07780d30196025438c871706b20d3c2f785f5156e088610c800b042905762b383172461034e2cf8595012a034c265840481a7)) (q (ReplayFast.packedGroup 6 0x33f20a6c19103260d341a28d490297025c2d14149829233d40258c9e829301340278c9082671a9c339410799de0e5c5ec40ed829a05c43b7876480f716742c785a10b2e2dac23d8c468067065c0c88193032a204c0d3800b00120004019886510ae21c403d80b9016e2264443866d0cde228445182a909b20bbc29f80ed020e04d444e811d029e32645e98c8f0ed223a490981cf0d4503b60cb819110e2065442b819310ca0d4c1a68357068a03d444d80dd18e62f4463f88e9038e073c0e48b5d0bea31d203dc197032200cc438819510ae064c43281a70012204c03d8133020e03b444c8c4f0a72134c0798149029605cc0b885670d1a22920b9c197032221c40c9811910c905463af87b682971dc43b991e50ebe0544198810082930cac196834f02a104ce0cb819110e2064c4328135113a047462840ed8326065c01988651026069c004807b020e226429c819110e2065442b80db111204640a587650ede03b434688a50ace0c5c0b940ed834e002415d407b832e0644438819510ae03d444d80dd189d00ce0d380010012002c4098353069a0d5c1a281b1179a317462a80ed003204cc0df85830a6614e411b821d05ce092c03d807902320294019814880f72f3400c835306ae06444e5807b141906fe0d3800b001200040d880ed026606440c98405037e04d4506812118a110160d3800b001200040d880ed026606440c981bf026a04646284133979a00641a9819103260d5c0ca893d12a607ac09981bb01e625fc06d8c4e8267064c0c8893d032e022c0998968837f069c004800103622f34076801906a6002c1ab8813032206fc4e5807b83d616742c78353032e06441a68357068a065403d81bb01e627bc62780df14160aec615808d18b6012c0278c51102a318a15dc04718b101ee0cb81910116277403d8c2a837f31741a6835306ae0d1462a81970322064c2d0859700f20464615814b011a1dac3cc87dd037e19ec0fe82eb049601d41e3840518c617b40278206837f0d4c0cb8193069a0d5c1a283d7089e01d462d8215009e17b41f240ed8322064c0ca88bb11960464076413380fe30aa076c193034e00240d8819118a204d4076851b18c6013c62c40ed832606440d38009036231440998135032a22ec409859d0b1e165c24d890f0a72052c0768841057606fc29042bb8d5e1b1c48b82ef0dc506fe0d88193034e0024632819118a204d428f866318dd06c60d380090016204c2ce858f032e06440c985a10b2e06540d888bb119601e408c82bb037e2dac64c8759011a31fc674804f1a4a146c2178d291a42131c2518910857706540c881b11196064c45d8813034e0464004800b0576323c09a87a5121e11ec3d08cbc8f4b06440c981350b3a165c24d87a18a3632e40278cae857706540c881b11196064c45d8813034e046400080090b3a165c15d8bd3026a1e9448787a109351e9623d8be90f43146c5f2804f17b10aee0ca81910362232c0c988bb034e046403c800900160d4c1a682bb06ce1f0c3e587310e9a0094060824f05ce066c4738071121a14f4227814f006602923acc195032622ec1a98191069a03d4083890f057702f413f88f6836716742c78197032216842cb821f00fe06ca0dfc1950322232c0c988bb026a244c08e8c988363069c00080090016204c0c8819503622f7407f801918fe03d40798281057612745ee80ff18fe16741a981930b2e0d5c66781eb06de254c69080b9097a126c53041b381162daa0d8c1a7032e064c0058009000206c40d980b701720d9c3e591c5034607f403a81bf0032065c0c881930eb22f2c0468bd90096013c5e98be5078e04d23acc04717b113560cb8191043e01ec0458bca8367069c0058009000206fc00c81b106a6064c1a681b317b506fe0d883530322064c1a68357032a23a449e895303d606fc0dd80f312fe036c13f819312f209d463e41bf8326064449e81b106a6065c1a6808b12d201fc61d81b384fe09d44bc41b186a6065c0c8819306ae06545ea80ff003231cc07981b1127a254c0f581bb011606cc4b441b1832a06445ea80ff18e603cc00c8353032e0d5c05b81b1149a27a40f581bb01162afc0d9c07f186106c61a9834d04fd069e0cb8191036221c40c9893d0366069c4f781bf1072272c0dd89dd011601ec5fb42bb832a064447641b18322064c0d882bb0266049460041b18eb206fc4098c13032e064c0d88865034e02e460888a709aa1e920d8c759037e204c6098353069a0d5c1a2885d10721e8460481b3103620d41408bc7036200143c288b718091e860df88390eb2204c6098353032e0d341ab8345032a1e845e380050076301447488190376206a3d0c75910f606fc0c8819501fe2ff407a849d12151d6643d81bf032206545fc8003178e20d40d987590f4221fc5fe88ed852e03ca43fc0dd12151e865fc8003178e20d40d381b3001e21fc608834506ae0d4c1a68c0504de1e843988023038e23e243fc003178e204c609800f0326065413880d708f221fc38c836690ff0d141ab8353069a30140cb819b042621fa43dc1bf06a6065c0c9834d06ae0d140ca87d30f4621ec0e38839007621945e381b3034e1d644768bf9001e301447cc1cf184216bc440487b8fa61e8c8d187cd037e204c6098353069a0d5c1a2887b17f222dc6028005178e20d40d3875911db) (ReplayFast.packedGroup 6 0x26140708c7889eb06440ca80f913ea289406f8c7889e306440ca8597069a1abc37a8197030e064c2d08357140222445a8899112122d2458a870d0a7e0bbc2668561053a0c3c3539229169a094c22a87bc81431abc2c783450e0e165c1a686f50322061c0ca84f109f613d4396860700d61c34050811d0e7e192c4ff84cd094b1fe43f784a481431c340c8819501f2065c0c381931276218c4be898f01b60a7418784cd094a321c3f887ed0db61d8c3d987bb0142040a396c19103261d9215fc5a30b2e0d3435786f50322064c15f872d0ecb04a409186bb12991cb6357858f068a1c1c0cb81930e861cb439f811d10c6115422589930c5e262a396c60709b20aa42cb834d0d5e1bd4035870d09ea13c40c3872c8eb3065c0c8886f04a6280a3a1c1910326281408e899480d706440c9806a8e7f065c0c8886f08aa112c501862f13f5181e0c88193032a22e408e88c8857f1abc2cb834d0dea065c0c881870b420d5c0ca860724521cfc15f8a0111222d444848b4f169a1c34315c2ef05521364129862b0e861d8c4cc816902ca1b6601a813f02010afe0cb8191030e0afc16186b3023628bc51888750db228b239fc197030e064c0ca8991137a26ec43488c113720afc16186d98e1a0aa426c868d84a61e42315c8310d41181e357858f068a168c3838597069a1bd40c881930b7a18ac16482bf05861b64303866f9376046c51746078d66065c0c381930e1e0aa426c86a3104a20b441887ab0a76266439f866f0c0e046c2b2856102ce21a44d389b10512091c31b868d12cd181e30c8197032221d43038247145a18c44f0473f8c32065c0c8873f023621d4303844b145a18bc50b473f8c32065c0c988690c0e112c4dc862f134d1b661658597069a1abc37a819103261b1c4de86d91a051b1e08d853f14611ace0c88193032a234c08d88c08cdf1c3c15484d9161918ae30c81970322061c0c98195140222445a8899112122d3c386853f05521364351882d105e14ec3038b4d0c5e2cfc2b2844b0ffd176e2d083570ba248a22d1c1910326033c2cb834d0d5e1bd42cd85210e7d166e0c881930d821ad404a45218322064c359806b80d6281a20bc405082d13be2b484c6892f097c0594495892a125c07744d587e20f4a265d2430c8e2cca236c2970e4910161c7845907210e961e9845707a90e262f186e90da50d3e1cd81cf14c6171c19bc8030ef508fe315845b0cbd07f61d2838e8367146c23b414b8ce20ad433c411988ae0cdc23b84cb08e901ee2f483d480b31d243bf40538296014c02c40798b5a0e8c2ed40598b36013c3338d1080a7014c006834f00f6065c029800d00f201642068191032a022c10f811901ea03cc24e8281052e1cf4604411980f6064c029800d000e2f1c0088bf900f20dd40a5846b0b3a163c0c88195098e2ff425180ff11a222fc3318119184e147c600405389de052c02c83cd078e01e40298041007e1012029c40d0366127425183750b3a06442d0819501ea2ff463f800107722f441cb805283670dd42ce8353069a16841ab83450366305400083b917ba014c1cc809b1a5506ce1ba859d0b4206cc00480010772014c1cb8bcd08f60e043e7846c83670dd42ce85a101360edc610839500a501ee020803f192201041c4814a80f301e41a781bf0b4501e603c8059079a014403d81bf0a4247e469d407b829601ec3338c3a80f7016403c804700f610b4677407b80b20f342c785a1240a110203cc059078e0f341a9834d06ae0d1433787db00f230cc0238cc880f301641e383cd0fb610b40a5834f06ae0d1411f846b0b3a0d4c0cb81930b2e003403a81fd0016002400081eb09361b1c03c8c2b18a62f340e48ab9239e114203cc197032a01e46188cb317aa08ac23d8a4511e200644424079832e01e403d887d110a07241158bca80f711ac0cb807b08f608ac5ee81c910f101e62358191036601ec23d822b00f22f740e489c4836706440c9819509aa07244aa88dd139a29143ac88e9036513560c88bcb09aa01e44ef4759832a2374522801b09a91b1e235859d0b2e126c0cb81951a62330c6368bf1039211ec43e88dd00360872337c14b0cde334c235859d06a6065c2d0859706ae0654028800d1a42002c004800103d632d4630849b17c20ee40e4847b006621f400d88dc8cdf052c60b803f1936147c3318d428a4316f42ce85a1182e00341db8d2100022044019405980b214822fac6ff2489168e6778041182d14860a58521186e012c61686630a3e312a290c14b008a011c202cc910713147c3318d0a869f0d3c457405380a600ca1a7c041007a30da15dc1c70bb901660cb81910119014e0cb819300b22254029899a837f065c0c881a7885e02320b9c4bb0711053e8e7819e829b0e5c0e4867a8297052c0a7814d034e012c02081bf001605ca0dfc353069a0d5c1a28b2d0a3630020b9c59d069a16841ab800d02e608541fc85e50fb600041dc8033037e326428d8d28837f06c428d8d39072e2fa20d8cc9b072e2f4a0d3c14f029a052c2ce834d0b420d5c67e851b192200fc606800d19d2069c0b9821507f217943ed80010772041c0194173832e06440c9817300e9069e28d8c91007e002c6064173878e02320a7c14b008a011c648851b19f905360a58c47186e146c0258c2c829706440c9834d068a05240a6804f0296))) (q (q (ReplayFast.packedGroup 6 0x2d1c373866916a105162d180a08283006c0cb8891032a24240c88a01026e02842f6818703260ce414e82a905420d8c2298b090d02033c2b3866b0cda02545a3853f09a602e437380871082017402f87ff153e031c22a860d1699006e09b80a106620ccc175814505ce05041778a9f16122d443058b4d0036065c4488455032a242492784d309b22d1c336845280372a7c05086051612065c448819512120d4c1ab80170032006c52b8b37034a48ac0fa411384a6115408941638b1e0d140f4870681af115441180c8813f06440c9813701420e242f780f1023a13c406785590e16065c43785330c0e061c0ca86690cd6035c4fe89e709a602e4150809e81e304dc2f7860701420e242f681970322061c0c9819510c624ec278855b019e1c2c07886690cd6035c4c689770a5a134c15080bb013f31bc27e84fb18c612042f281630fd648345fc87630fee027c08240f18322064c49d83170ab601ac290853101e21b7a2f7c0a1071204dc2f681910326048c09484f1019e1b042ac830d0bde253417186e101e303c441b45ef832206540c988b10cd219ac06b8943126e02ec63745db8322064c4dc811b1459168e2d083570d4e07a432f44f18b1e0d14383867d09af17842d34453826e114c5a74095826e06440c9809488a706440c9866e86c704dc0c88193162a27b408e897c826f02841c4813686c312ec23b42ed8bc22d0a03dc43300f50a262d08357068a18b432f85af0471093e129864883d3178425041b184a6115441541698bca058e1fc83d2826f06440c9813702c6329a050c191032604dc0a48191032604dc0508c9102d2065c0c88051001a00040b581a702db011c616416b993216742d081b100670ee40194169808230020b3c6a70bad059635385d882c7199464a412b82561aec35a8a328257185c50040a78c6a169a050c0a702560282053c0a10322064c05381211275029e09380a18322064c0f48a01014e2d3405083170626033c1b18acc8143064c0f48991032228042d08357014e2d3432e922902c61f9c177853f0c320654484824f169e13641548453032e2244050818702ca033c2b386fb109e21443ff89990896091c59f8633159905962d083570cba065c44881911402061c1b1862f159a2cfc123856508961ef20b1c34d0b2e10ec37a40a7832a07a4484824f169e13641548453032626440cb8891032228040c3834d0b2e0d5c12984550c561f9c37a80a7006a0b9c1758141028a2c2454f924f00320bb452b40a7832a24240cb8891032228040c9831702d20594189830f019e029c5668b150512005c00c81f314ad00d60b3845504a61ef419e8143028e00e48ce803502c604020b3c25302da05ac0b3833d0072467436c424f88a607a40ca89090326065c448819114020284278824f054a0a741508a57162a2c242ed8681169a033c22a8567032a24240c98991032228040c3866d0cd62d1c3f3853909a60d82229c1e90322280405081930b420d5c388870b0e1a2f145a680cf0fce1b0c32e86290b4d093e0f484f509e2093c0ca8909032626440cb8891032228040508187067a48948ce838709ae295c00c83bd08a62d1a26bc1e909ea13c41278197112202842ed84d708aa2d3227ac1911402064c18b830f019e1a0458a44f1832607a44c8819114020b9c1778b090cd61f9a26bc1951212064c4c881911402061c19e9225233a0e1c2298b470a72134c05c87bd02ce040215fd19d0072135c15f44538cd21f9c29f86e2849f065c448824f04a6295c2ed8b4c87670644150866d13d50c2e0c888430cd20c2a15ec19103260c1c18689f50d02033a0a8c2a5049e006419e815100720af21b1c5a106ae18c432e430b8dc628c215fc01b08a6041415ec13f015107a608f81e884ef17ac2d341e98d660d4c0cb8191030e064c1ab8195128e21a418581e9137a0af4335866912f6035c4d682dd054202ec2698bc102a225642ed89b904a61edc3af91fb020a09dc00b801b03321a544cf41518032093c0a88104857b064c0f489bd0322251c18586b30b420d5c4dd82a909b20afc91489b906c60b7c16e82bd12c625ec1d989590b82345a1d9c34d06ae0bb21b1c193032e21a412984d905521c3c0c3899910621fd215fc19313761c3c2cb834d0dea06444a3830b032e21a40c385a106ae16f421d86a30cba20c44dc825313320b7c16e896312f60a2436a85a505da1762144c6c3013507a60c88193128e0c2c35982e303d226ec15484d90e1a064c0cb8869014206440c385a1051216f43518825106221144cc824b048e094c4b1897113722c7431886190dee033a144c70d0326065c43481870b420d5c914868d137107a6171870d0dae06440c989470616065c43486b30142061c2d0835705121b440678d6703d248a46b089b90c8a094c37b884910a20e1c4cc86e3054214dc4bd866d135907a60508d670326065c4348191057e26e42f785f1018e258c0f48bf3003600644cf85d512b107a62d0859703d20ecc8ea41e9832e0d341ab8195007607a41b142bf8326065c43481950bb6173c4ac803b00322fca144c2e30e1a06440c989470616065c43486b30142061c2d08357032a1a0433f898501f2036c14e8c8b0dfe19744dc8c7904a60b143d987ab051102860c88193032a168c15f86810cfe03e405084f105961acc27a811b1362) (ReplayFast.packedGroup 6 0x14c4297894d127e180c053858f068a1c1c34591f6818f064c0cb819110be0d5c1a2805d0c9202a64988619015102960c88193026e028c0678039003601ac0918195025222c415484d9032e217c38780a10bda16742c781870b420d140528821018e018c16f824b0192160c298852f0a5a253449f89430c12252408986490b7a16fc30c893d0e0e0dac8fb85b7076d032642185ed0322061c0c985870dca027c4a640c78326065c0c8885f030e031c2c3844f08aa24fc3068948818f06440c980c8814b00e409b801b00d6048c0c88195032604a445882a9032e217c38780a1030e031c03180a5019314c4297894d0c1e24fa052c1370326064400d806b0252061c01c870f0246065c42f819511620aa4063806309b202842f6835306ae02944a6809f0ff614ec302860b1292094c06b805d0f7a16f449882dd126e06942d385b903d9031e16f824b1331029601c8137003601ac0918191032a064c09488b1055213640cb885f0e1e02842f6818705c61b944cc884104a6092c3ff894900c6113c306893e814700e409b801b00d6048c0c88195032604a445882a909b2065c42f870f014217b40c386c10ab20c34051894d0a620b8c372884110861ffc4cc844f08aa092c49f89490c1a018a051c06b061a006c2ac86c1007204dc0918191032a064c09488b10552065c42f870f0142061c051852f127e1824307894900c6094c16f921a8147028409b801b00d6048c094809f061a15643608039032206540c988b109b21c3c0c39230813f064c0cb819110be113c22a893f0c122522035c01b026e0484035409581720414241920d0eb901ae09b801b0322064c093893a80bb1704064403980ba006c09b8039023a06440918a050a6602842f681930b420d5c1c48163013e033c03585590a420bbc3738837108a025419787590df6174430c865e812b00e409b801b024604740c88a05013e01ac1778533014217b43738837108a064c1c48163019e14842ac8095065a1be204ac039026e006c091811d0322281404f806b05de14cc05085ed0dce210c0c9838902c6033c385805d030e266404a831106c502563858191030e0d5c1a28999062a276c0dd81e90471017600d8137007204740c88123140a0654464819710de14cc05085ed0326272400c838902c6027c067806b0a420bbc3738bf3107a1d7c1de89fd0cda279c05b8c6f23da165201cc01b026e03c40c881930e8604a44a5401b8326006c4c88137032204944a340358cfa169a00dc137014217b40cb819100361acc08d8875018e050401a832d05860af422984d900720254363857f107a20fc3af872700ba041409f80450145017609b801b023606440cb88750d66031c0a08035065a02842f682c300721b1c04a857f10820afc506883f0a760c244f0830713ea005c00c89d103e616f42e980c90bb500e609b801b0d66046c0638141006a0af422984d90322064c18680cf0612278418389f50582065c43a82e1014217b42c781870b42050c2ed845500ba018c3078a1100be14f40a2881f00721f7c3ff80a507ca105403b83c3142e18dc21f4145832e064443a845506ae0d14326824f0b8218644e880a9837608e202ec45500ba081c3cd87970072205c054864d002e00642de81f313a1050e0c8819710ea064c304860b142201d402f8c0c8283065c0c881370036046c43a80a103261c4438685db146218243058a1100ea017c5df412b8c621b4c38340c7832e064409b801b023621d412985db0142064c12580630c02091c4f082890b4d00d60c881370036046c17086b3030e064c01a8581099a134c26c8a25143e114c33f83b3019e266418586690b3500d60c881370036046c35980a10bda064c01a829d05520a844fa845313d61a04067866b012a1b1c2cd857f106e211437c855f0d0e289201ac197032204dc00d811b10ea0b8435980a10bda16740c381930b421ee44cc9225067a1e643ee853b108647948ce82bf141a00d40a8814102561ef4363853d028614e40638105143e182400b836b0bb60f042de8112825704dc00d811b03222744506819710ea0b8405085ed0b420d5c2bd81450c92176c2e9865f028e0254372812b0c5e18c434f8a16828f065c0c881370036046c43a82e10d6602842f681930c1618240318a1100ba082427988e907cd051603b8191026e006c08d80a10b1e064c2d083450c32106c50b844107060e14512855f019e47dc3834141830e006c1709225006a266442187b90a761c9c0cb8191026e046c43a80a10bda163c0c98345028e02942bd805d00be018c063860f0c1a02542ed86e5049e1abc09586190e0d00d60cb8191026e006c08d887505c202842f68193089e115406385db0c12183404a806300ba0d7200dc1370142065c0c88187032616841ab819514022424448801b02820514229870f09b20e240b180cf062e00d45a682e70b7a197c2f08331167e08fc2d34331830e04dc0c88a01032e22440ca8909028a114c38784d90282006c0c980a10712058c0678317006a2d342b385ed089602040a3824b153e182c04a853f0ffe2dd20a3c7b90f7a1c9c0a380a485d714fc37342e78e1e17b440e86a316a220c4305899904962a7a0a2c13709ea050400d8197112206544848191140202842f6818703260e240b180cf0e1605145a68253006a26642c084d31086)) (q (ReplayFast.packedGroup 6 0x42b23f8c5eb07a914962c9858b08be14941e747eb8cc6451a3f3c66721c51f7e33390b28fbb013c0248ed48f9f013c87347c5809e427216ac6fd02ea0b5442847bd8cce198c87647b98d4e19da095c1bf085e04ac3ed40c181fe09c406047098e121ac23dbc73f1f991ece833804f20a11ec6331909a8f4b0134025905683df17a40f7479d8f3a19943d0c04f227d1e76027918a8f37446433290e48f2f177408983a70cb91b5602686d48f1304dc07787778a160f3a3b8c6651e791db635386908ed7013c7fd4769809e3fda3b2c6651f7118de34b86910c6e0e423b1c04f00923ba2091c437046a048c39241f58bd607d23aec04b21c91d660228ee88e3b011c7914623844a0a1c38e86228e87013c82c473f809e3f1239cc6c50ce11cce33390008e5b199c87f4729898a09021fec04b1f210b0e1fe82c28e4f080455c46fb8d4640b2373c0ff01811b96026861a8dc70e6c3584695809a1a5219bc33715950c2e1cd830a8dc3073c2bf442d8cca434a0f7c1ef085a014c1ea46db8cca3d4221ac435084e03ba36cc4c1086a0e4236ac04b22111b1e1cd81cf15951b067f0804f1fb11af602790a48d77013c7f846b5809e4392359c0ff122905a628f81688d4701340278ff88d3f147c1e9469580964432346c66722651a2e02790e08cdf010471c466d808239ea335c04721c519a60208e068c9b01040258e368c970ce41b446498cc644f2323c667009e3fb215fc04f1e890af60238eb683eb0af428a8509057d053e0e58225029d00de21b82350fa200dc0fa808e806f10dc11a87d1011e00dc1c642bd87aa0af41e946318fb610bc0df86308c7b0b248834637864a15da1e3c3c70aae191c01c4635875612bc1c746318eee0f52317c39901fe0734012462d839a06d2315c0411c5118a6801861b8096438a30bc04f21e5183e02790de8c17013c7fa46098c8a0282303c66722b912962ae84a48c0b062c0c680be8c0700fc7354601861a073c398877b0afd06961cb80ff034917fe33390868bfb010c73645fb8cce41622fac0410b3517c63328fba8bdf15e40c045e1881a1ce22edc48103961e148dc857e8b8300fc7f645bf808239da2dec1cb029f053c35245a38cce437a2cdc04b1c65165611a84988b230f84391458788f20cc22c1c51f07a9160602590de8aff09d40d0457b8cca465a2adc1c90ab31c840d0428d8dae0a322aac04b1f8d14f6332804b1fad14ce82885318cca4182297c04b1f9d14b602390588a57011c86f43c187ae0f02294c04721c9148602390f289f741a4332909489eb44a4332916a89e74524332919289e3011c7fa44d5872a1f5c3e5837d013a1c8a1f1c3d707c5132e0258ffe896b1a6c2e4448384ea2ab2240c2870c3507d613181f488ab0a3c0e2445384e20682227c397170d112e5c286dc887f0e546d944238cca41ea0fac1c1038a0ab40fa441b9f8e105602590508807199478943e78736073c33d4289851217ea1f2c6651e4d0f8e1ea83c1881a2e421decef70767199479143a18cca3b4a1c2c6630cce3bf21c1c47b04ea29a21b1c66720c9016602c80c086bb11ec1b34357872e11ec1744353872e0df21a8c3990f620c321a3c04b21fd0cf602590f286731ca43e24331872e21aa050c62301421a92197c04b21dd0cb63228201069d0cae23d8319839e03fc1cd80a90e12009218bc04b1ef10c361cc830b839e1ac2184c32703010ba61b3926705d10c1e1ca91b923661ff40cf87230be6171a174c4a306fd0b9e23d82e389460b861ca926a85bf136c24d42dd8b12164426342d9838e08da161c40301dd0b06027804d1d690afe09b80ef08420f4215ec42b026d0ae617b821485530e6c0e7823683e30e540f842a18e661e02146c1a30bfa0a26402877c82b704bc0ad424f86521a4a125c31901a904de1f6813682b70bd40ad424787aa0e9425a4209851a1af40e141df83be070a0f9cebd1d86104475d41f1872e36120f7c42d07aa132c1e841b1844a1a920d2c1c90049065e1128ee8832b0eac258838e830f15042a483d282df0e541bf41678e6a202a0b2c42302c70fb41e8415d895a11ca0a8c519019e051e08c83d4828b1d9c1b3414383960e5411b4141872e072411b413787ee03ba095c64707a902562698094825306240ae41278b5a0b62091c5b30c7904861cf83a0810f0bbc043411d8e1a05ba08dc5ab02cd044e2d581648223179426a410583e20d440f740f18bce17d206bc5ab05d1033e2f58346819314fc2bf40c785720442054c39b06cd029e1ec8b90814b0d0c1a88298814714ac2c4852881431db43c4409f8b720f8a035c351069609fa031c1af02060a2c3d5875a80c311641e8405d8ada1c1a01cc5b70721006e0c88193026e028c067801b00d604a409180a100ba00e42aa89450d1247dc0b1405d8d5e058a01cc191032604dc05180cf0072006c0358123032a04a445884d9032e217c38780a10bda163c0c38345014a0cac1838309127224d4053805d129a1b9442087ff089e115449f89490bfe04aa02ec0a100721c3c09b801b00d6048c0948191032a064c45884d9014a0cac05180cf060e24e41848935014e03243ce82c1065e065c42f85ed030e0d5c1a2809f0ff614ec063893f00c2018c305894903620174054406180c2081a063c09f0bda06440c98609018e2522053c1910326) (ReplayFast.packedGroup 6 0xdf404e8364892312445b4498d897612fc7d5489389262da22c8c395112616424c5c55f0df1261613282ad01a918ee8fb82188acf1bfc2f3863a8a1317ac284428b853606bc145449f831a14e405c849e85ab159c042862105a925fe2248b2092fb0c3c2b2817492f7122423a49799e6e3dd47e590212002176c7ef48eb89ba03ba472c6630cce403229fc49308e50bae17782ea873b062c29f839d019102f635680ee816f02dc47280b9153102de05e80b711d525de4648e2d1f8a080c7e944f98aca13e20c2c31d0309237e2a4845f01dd23662318192918b23144bb88df01c223624bbc0db01ba2942462c9cf118a037c4e3441f8aba107a456c711115903b62b080e101d925c688091030c8a44124b4c457243922e676e88b92149259e178831b01a90f7610283dd12c71914144464f8c9e2df219bc1cf066e2a0222ec45d0d41258686e81cf209d25766ec83951bb525660e58dbb072a36f221fcdad087e36aa38bc71712ab0e641cd912492a72cf40d145098a120f4a4a5c2550471252617982d10686084a4a3c6671cfd24fe33390b89277199c6e349118cce42421edd12d07b6450a47cc66721d1239e3328ea29193232410281ff1ff1232671f82011c611e7e3338e7a8f1341643a8c66720a11686726859d8cce39222cbc6671cc900e62dd8039080a15ac077416b81ea03ec273816a8b1f05dc07a4497809e010472d44958bd618c2174c39705d10c868e581b48037006c19041878036061a21ac01b11cd051e00d8146878f006c488434d803623e2125c01b04950b0e00d82c2868b006c3c442d780360f1a157c01b086907d600d81f482a3006c0a84137803604da153c01b0929083e00d820e8233006c08c412180360482017c01b005d049e00d81268547006c153422d80360a8a113c01b0459088600d8226837f006c11040ef803603ba06ac01b01a906761f483d0832701b424b419182fa2d9a0b6c01b0b6e150424d84bb080a23241c8416b855e0452029c5e32401006e00d81910326014c09a414989762d02083c19d1305006e00d8149001a041a0a4c01b001a0522072c3f10bca184200dc0531276006a019c4d101c9006e019801b020f30040208c90803700cc00d8051000205ac0df816d192100ce0258045186e0b5c00d81490002012c0df810700650526025803f1819006e0a4805300350b5e1a287508037006c2ce858f032216842cb82d7080d0d161a28d29127e32640258ce8868b199c687401b8f3e006c2f5805307a5006e1a6834505a6006a49fc51b127500ce028859d0b420034019493d897e11da459ca4b14e602144e940bb92ba22cc05d8960927706440c98134926f0dc423a46cb8d96169a499c48f079124c62d886930c4a175a00dc053003520b64168b1701ba27ba416c0df01b6282a3cfc1910326014c09a81488f33178c04d478d844616f23a8cd25009e33a23a3c419070105b6025816c8dfb138c1dc41c58386095c0e241db83b608c40e046f58f1a0a7c37a44e189c2139c23946a184c602ca2f9c65f03d248a2117c22f0f3e213437e441f86ee107a2efc5a50c2116363338ce0889b11343a3453b8cca3422268c49d08e511363a880e285cb0be42c2429f891611d2103c1cb072a2e442c685f306fa21ac22687cd0fae46e43fe91cd034217240db81b505ca0a7c268805b040e20b43504207849a1e6429d8207044a177a2f9cb910be61632125c2ab049524ae11281b4922f16e448ac23115090e2637485e307121b3c2b685410a45244e41d81cd247a1b8a488c5410ada03ba487c1c923a1091e25b8476830f061c123490d88b618cc5b9490b8a86149a2f7c08b0bde023a428c4690cbd1ebe3d78850916f1cbc0e488b700490c86190825b01a9051e2d2814707a5091e26d824692130da4102926091f3150426d856901dd23de469909c91db199484e48e988ca1842473c3a5246e0f5246ec2ab056219ca469c6672149232e15681ea919315ac07748c1874e2bec2eb48bf8cce427245dd0f90456427a45cc22304524362457c5ad0b4d1fee2db85a68df710bc2c146bf872e1afa2d9c5ab0ff500de2d980368a4b116429240958a720252094c70b02511a5634a86fa82a317ac0a840878e1a021a434c5b910d118d62d686348583012416041958b5a06520b2c5e902c918fe2db863e83a31c340e8466184ca1982453c5e32409229617982d091431ba4366489d8ece02a244cc1cb0e4122562328b1c912316bc13b48898b5e078c0e14887885e0e42440c6e924051e4e910879306f921fe0268f9090fb1044441487ba4ce467a43ac7cf22811a7e2f5869e8b0717ac2c148718e061b3a437c39503960dba434c29304660712432c6a710c70f3c42bc11b0bba118442b485d8236177442bc2650cb9210e2f2809a90831a9c338483f809a43f241ec5e50bd2197241cc5e9094120d637486109063071c440482f8a82126a31bc6a70c6d20ae1118f20806f00dc3278122904b1ba433c40e781fe039a411c665231520860208e0c903f19946fe46378b6e18da40ec54d09351c86390819e9037198c8724819808a3bba144c289033d016602c81a0902f072440ac7210afd1f163e290b28d6b1ad489f48138ae61c1a2a5c6a70f7219cc2a5849a9023013c770428d84e20a323fdc6a7023617741328ace8ff31a6c53f47f58096))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c124861f035d03ae07084c911f6240c48080dd88921fda06dc8fd124603844674095854a025406e8a1d01b62c9a05cc2d1104a0bdc3748671056a03542f186cf063a092c2d48543134e259c04880b9020e06a410981ed080223141db803b105a10fc00e895901d902e641286e90ce20ad42f186cf12ce0b4417b80d5063a0b3c4d1824b1636020e04880f9042201fc756804f1d5102061f583f501de14544df403585a20d0c37486710d52178c308803507fe0fec07787010d9e16a428b88a480ff024409780eb020e201c03f80b901060202097c09101be05c409781f3027e38340e8c04f1c1105c60b8891b243e23320b8c46101722e2203fc107100e02e44a0886700fe25aa040c93501022182097c1070172201a041c107100e021404180b910bd03b66e880471b0900d637486710bc603b401a86ce823b13243fb40ed8bc6169c0b880ed05a2097412a820b041a1ba433886a90bc6184441282f7056a17b4357867d0b6e1a1434185a9076e261c286812f134e045c203827f088602d408e8ba116de2eac4da84cf025104760c4811d12ae26744d28983135626cc4b789b70536133c2b2830f0c3e07420b8c0ed05a2083437486710d52178c30885ed0d5e47dc33e85b70d0616a41db89870a1a04c409789a7080e289c50a89451456282c5148a1d08861c442b184cf073903b637486710bc6261c01a882505a20bdc3748671056a082c13f80b516d2045c12f825d04aa090c35485e30c2217b435785a909d2143428b812f01de269c110844301da1a142d340ed93521324076837702e2111c188898b109221341c387e3066a283c4f18a1910ee020c310841e86ef13240c4856101c21fdc58c8a5316462b24597888d166a0ddc310807f0b8625fa076c4c901da111c0c485610fee2c8c56483131669111e223893881db03b40b883111316157c264884910960e1c3f784a7066a283c1bb8a18866b14dc36f4171947204744a740ed899206242b0830f0fee05c416a876f0a7203b419a87ba935326a42b089c301c20c3c0b887730eea1eb4427898b14f20a2c57849c39302047459449a99286047451147f78e1a14dc3fb498785a20d0c45248e9856a0354125831f0d3122a6130865e876f0edc22f88e8910b199c73b48598cce3ffa108c2f7042209fa3fbc7f7070e1b7a080c4c9020121562f186e904c2089c43880d4817b02f432f44e98bc61ba436785a90a8615bc0988522876f13a41db48538cce3e7a403c315100e284c03f8ae2900f020404189de862b22a418a8884820f201c42c8853010a2152075ceb3009e3aba06fc10701d6038406f88b092e73cac4a6c04f1e590b564d489c3129a25cc4c3831105a9184e008801304fd0b462f185a70bc61ba433882d10cfa1b3a230c0b901b90b46374867113a21aa4168444793e227bc4fb855d088e1c341ce42d19102150c41282f10dd219c42f186130b96118407785b10a2e0b424e8c5e3006a16a2445c29b111526d629c853713690b46168865e937f1c042d442d186860b422fbc8a11bd6072c6dd411b908217dc08d41738b6e05ca2eac63f0b5a0a5c04c85d5137d273e149828f01a9272e36185a6939308a425949c7815617ba4e2c3951595244e1438912938316ec0e049bf898a477a4cac6671dd125863318e7c87c7033c2f5851907c50c260468309011d099613285f281bb037406f89f2915744f4331913486270c4c16a443f914210fc1cd8397210122866d59077039a4122445c70b15cd216e2ae855f14e90c56455887310b6222c18a80db05a91e3e0e481cb1ba11de63bc89611b851de60e481cb1bfd08be831866720e9040605c8100835f06bc11747558abe29b21bcc02b06f11d4e2c58599098d1cde391926702dd109e213839f07150d661f480ee819b0a5c34b80f7019a0d62327c6a70b4a046c2ee826503d516a62f188a088171794205458d9b8e19946eb45858b52193a0cec4210339122624480ee8a7701ac125445988b2119c04644d18136169c2db83be85eb0e544cb816e833710941e84033891e24dc1b9401f803e339c17a8bd703361274019419b831a0bd45eb818f003e339c1cb80210e621f0c0cd42f599c2163467d80011816010c67981510a75066e2c6899519f500ce1cb8032803f001c00f8bd680cb49043c782f50b09007e2c68cfb091e163467d801f079231da019c18d031e0dfc3bc8020803f06340c4801f07261d542c684d119f5007e2c68cfb031a06240098373195a004400683d718ae302c019818d0316063c3a9874f0e6e1cbc3a28065003e066c30244b5896a1a5a418c5ab106126f6397874e93771cc43e186dc937316e443481c501a926c63338dda935b199c6bf47938cce35c2259c4190f25045607984b3022919be3a085e102bd15ae027804b0cdd0e462db829d897611dc2398391080a15ac2a087f301dd040614e80df0201092e178824a934f15ac22b80ee8f2f16b43cb49a18cca44823b6c5ab0ed9130e261842b0715159e2d885668ec311d42398503095603ba243c48702b904ee09d813505ea1d824cfc2a10045266e2f592048f7f1de4012445d8116117404942918f7e0a4419380f2933326641ca8afe93332a448104185826a061409c4997893a26565a2836693270e5c0e48b06814f104405349918736073c583498f8396068204ec7d50f06) (ReplayFast.packedGroup 6 0x7b61a181ec84870fe43e04229874a0f4c1fa80ee844310c40774213890a12ac238410d83ce0432108c77b0e621ac2105c04f008e3bd20f6c2630bdd079e15b854683cb021430441af8c1e449a042c1af010a3b620d7c8bb044608a486341a98a0603ba08dc3d9234e0d9423c83930235064e23c801880bb1a9c3b68697064a01720c8c0eb03ce079406a418f9c1e07fc768418b83160cec19991bc831b0a5c07d40398a821fcc01c418983b2070a0c1c6a70b56044c2ee8465077105d60e781a082e70e2400c40bb83321de205bc0b7017505c64aa895c82b7162c0c8413188be0de2097c5d104c904a62a18968823b10dc599410789c6237a081c5af0ce904062db86d8803f007c67640f98d4e19c417d87b881db1a5c2b9869281d709e4379813281c30e640e687bf1541037e3a9834c81bb012c027902a81b71a6434982dd0ea615d426f80ee8193199c85740c78cce3f1a05cc46300d21022058c2ab0d25025613a81408123013c7764085810a3c1a043c4dd08ce03ba042c2251dc5007604684390039020e25780ee8103371c0208d7080ff1bbc367406384ce214202fc4330b0500ee1a58238806b13ac34b401d885203ba00cc6e90bc619c4168801904c200742d385cb047d007641282d1003209843748671056a0bdc06a808304960c7401a801d08d200ec2e585f28077006441282d104c21ba433882b505ee0354041824b063a00d400e831f0bc601fc280884110a100d641282d105ee1ba433882b50032098406a8083063e178c03f85cf00761cea00ec2d10032209417b86e90ce20ad413080d501060c7c2f1807f00761ba42f1882505a20bdc33882b50032098406a807f003a021c0488083063e16a418288550c1a17b4357865f0b26110c2c5920124b600d42d38683010a08440ad8081118a03e403180b1012a017c05c86f70df218843aa40b994fa2a3442d811c80bf290c4a8805f10f1025671280471c09021e41282d105ee1ba433882b50032098406a8083063e16a42e586ca8107178c374887080ff0ca418d86ce803b0b4400c882505ee1ba433882b504c2035400e8705007716c4280401d85a200643068373104a0bdc3748671056a098406a88550bc6169c2e5865f0b26162c38185b70d061b3c2d480850422056c04080f907a201fc4b98083038e00ec0838045105a00744cc8d9a810b0bdc13e847304262b64291401d803a20b200cc6e910820062040c0c7011e03ec2b7831d0262060a036c6d30ada1b3a01ac189031e21b200cc6e90bc6184441282d105ee19c415a92010d52020401a80d50e061b3c2d482cf0496259c18e8543134e268c2b3925b0032148c11082c301de0f240b98613042618ec231827d0d06031c01d807f010625cc0838045105a266479a4019904a1ba433882b505a2178c90086110d52020401a925b05ee035438186cf059e268c2d48543134e0c744b3824b060a17b435785530ad2006405c806d0192025404280d9010d021626482d5031614e406d80dd14722c145dd80850e22112427c40dd8e161be4425884f0fde1dd43ff84a7081e11240ba8a3481b72c8c5ce8ae90df21ebc145409589920cd441b88450ede1eac3f686f901b602540c480e102ea1fdc253828b081e2baa04ac70d129e28dc04a8a1a81b71c345928989012a2cc2064c2f7056a035418280c901b2036c19a8837108a1dbc37c8b8d14562bd4042817481b72bcc5148bab06262e2a064c2f7010f031c13e8071042501b617b82b501aa0c14043806d143a2e845cf8b271356062438682eb04a20a6c1778b52810f021c14d80c90df226bc5788ba717460bbc14587ad031622b2064c84910960e1c3d6828b12da03245774087965627cc5628313163d01b617b82b501aa0c1406c80c7016a09f4109805100da036c4c080871651036e070829b10e6250c5118a2104a6200205cc0b914ee293c4e680e100c502e605c86f91092213c1c38775066a29ec52989d3116629cc070897c817329f45468a751512256c264870d012b11241ce4019904a1ba433882d105ee0ad42f186110d52020401a80d50e0616a436782cf0ad2154c2c5920124b6268c2a189a7063a259c12583050bda1abc04a801900c602c437c8a7d11c62a3453a8a89099a063406e40b19092212c1c3875f066a29ec16a88e10202294a031ca79139a29141898a6a80331abc058818d00c6005c00e801909a2236444d88971146227c097831480c70a9405c80db02061d6c42286f913f2018c4f240db899a134c50e40b9854a02e406d85c510961d7c08184cd09a62e2206dc2a5171a2bac59284cd00c502e615280b901b602140ba87730ebe1eb4081828b099a134c59340db92ea2c145788b010e1a134c224849e81731714189884b0ebe040c26684d315d902c605888b1116a22f418988c28163037c05888f1124a0c4c46740b1831614e405880db01721324494831311e5037e0c5891f124223bc47d891d05de1874122888a81b71124496831311e902e63fb8129125d02c60b888d0812b2094374867105a20bdc15a85e30c221aa4040803501aa1c0c2d486cf059e15a447485b70aa6162c4b385671346150c4d3831d04960c1490085ed0d5e037c0c580b9032601b4058801723fe101c03b88c506be025406d80ed01d605c646b88d5119a04be224811c81db24a449388ff11e6)) (q (ReplayFast.packedGroup 6 0x3e203ccabd156615c41d185bb138201e42ee825b121a18cc22d80bd054e0ffc1b941e18b72273c06a824f0d6d06464e081130d4e22bc12d86270f2d03b62d586a70136193c2ee8341055a0acc0768693126204cc4e587068037006c333900281d703ac0c880d50cae044a01ac5b7098a1c5401a841683af075c23b401b80363fcc005856a838710f43e1401ba00640a47e6801b081e40742398479049a40ac0f08f3904ea094c0a183951fc208dc1b389530b72071c3e581c30f4e0a0413781f91fe5093600d902908ee075c6cf824d20563f348019029003611cc23c81e11e7209d415482528343035c0d0424d8b56367c80190291f9a006c207901d08e611e40f08f3904ea0934129cad1202109361cb8025028208dc3e58fe1038e1d3404c840683c340a400d853e83af094c081c09b0d921db2012c39706cd006e81484bf1eee103c80e84ab0576006c012849d000a367c03e902b15421f4c8ee80e7001e3ce203ec00503b2004c0c1401b80fa103c80e801b20563f3424e839502de1cdc3e691b923660d9c23c80231b3e400c00180011e7238e413a805b0345008e13387f904f9006e7e68025057612748148023097e0a3c7bb90030036404400380111b3e3ce413a80e70e9e1d1437384790341006e01182bb20520a3c34384b7095616bc0eb81e30206044c2ee801b076a097407c41d786be008c207901d1b3e0e5c6cf82bb205212fc7bb84ab004a12742078183038e077418789cf1e72124c07c4023804601f603e9010804b0aec140802503c2075c2e641e1881e40746cf802505020aec24e871320562a843e687fd086e103c80e82bb0b720a0480186652062014c8f7902d205e2a4c4e24025804a40447e69003093a103c80e80111e7209d40f0902b04fa001c6cf41e18502009480890290022123c15d85af038607840d0c0f904fe1ee203ec00d081500967e6807d2056103c80e83950502400c15d849d2052327425f85b91eee05bc14282830f9a1cbc8dc87fd004a367c0e181c70afe000c79c4025839e099c13e802514c6171c26c824d04e501f67e6828100470aec444835f20061274207901d205212ac0c181c703c2008c13882750f72124c79c40239112367c1cb81a1046e1dec23c91a30e6203e41bd8023137201f475e436f88f249aa15dc439202212747f082bb205610a4801843f1f9a103c1b7901c887f072c40a80111e7110e621482bb2056103c80e8fe1093a21bc7e6836f800a004c6cf9011073607341b744299fc240a4214900281c303fc07042bb85763f82214c287097e3dda15aca71120a0ad215dc5ab05763f34214843780264042214c2bb1f9a103c24e90290956400c25f8f77050e00141af901d1b3e060c1cb81c706dd0aee814849d097e12ac25b8f7720060a1c15d90110022001c79c88171b3d0aee3539029081e407435f8d9f0852124c2458f3901de20541da82ba88531a9c42087b904e2156433281c72062177437583b501dd108625d8ad0883f227441d440f8b6e0a7481440a981521d9c31643a5874a0e32205c56b1fe5030623c80c0881307240db44078dce3dda0cec39b033910160e08b730225100637f858487eb08ac25943eb8a0a0a7a1e9c6651f8d05160a280c71f9d05167e386651fae0f4c7e181cd07d60fd47b8839107921a3c5688fcb08f23f347e4839910d60514208828123d63f521fac53f1e62244c5688fc887d7073424e84bf09763dc47e58287108d0f4e2dc8fc70cca3f5c13b87b6828b06dc1ca814480b309d402c42df88de0b7a1e3c56911d50ee63328d86876f013c6df43ab809e432a1d2c4a9055d0e7e33290ce873b013c8994389850e0dda139c70f04e61e421c3c6651f350de63328fc086ef472c0db436b890a0cca1b0c20103fe3a021acc4f709fa40120c3c475030e11da1a6c5b509ad0cee025804d21e10ce60218e08821f138408743358bca185218fc39f08420c7a07dc4c501f50cce3b0850f08e90ca622d835a864b123c56881bf06e508862128220832f18640cb431f87a216941c64197917208ac0cb417f897205fc0b542638a0625ea059d1c502e900a6131846300d200a4059419d8c8a0672164c2c921c218f47f842c9863e0b24165913c863f4004163902685930b241629106863b136c2444315862a3a6c0ff9090862b080c1778e4c861f039c4de86b0833b18b43f082c282570e7c1b98457158101ce2f5819d019610bc3ed812b0ad2147c039830f000e0962041c4c10105096618480b304b20d0c59c431387de0d62030c06106e50c463ed854301950c3e21784c307d20e2c25880ee860b123c00c422d81de08b425c8476855716b420282ab071d00e62dc8361097600e423942fb8a36051a167c5f711420b3c0e790c285ef174c33042f187c20baa177c205040239b2175c33906c906a628781a885bb0fd41f580ee85ab199c6d442d18cce3ada167c1c911410b0e0e685c6856f1a7410081ff1d350ad60e481a085570eac07741d383a6075406a428d8f720a3442042a58dda19ca14dc5ff20cd0a2e0258e4284fb05d44828aa084cf073c1cc857d1541097e206825e84cb127425a425f843e1d0212ec48b01dd09568d383d91065094e23984770b56026c3b6805d0d4e121431283c7076a175a128c49d02bd092e17891f28493152451f836b08160f52122c4ff0ea5) (ReplayFast.packedGroup 6 0xd8473f814f1d050d1e1a3859686ef004403243478212058c34f83f107ae11c402f85eb013623e433390e7068e43aa0b1c415096a0104911413b8cce3662084c4710976160c34f851f081a058c09d80030982042402088848213000c20690df1b92072426481350a9e08840848f8d09460e22084c1090b1e03cc24e828106ed13061eb844f098201043c944c187ae113c49d413b88e212ec0b185830a3e1a7c260813b0b4512ce11284b28277103409d816102ee010473b84c31c4d13260b081771f1a130e14384a30aa113060b184bb0d3e0f5c2c1840d172210dc0208421128d10de210843682c712ec2388583085e058c25d84710b0610bc020832e897711c420a85eb097638d40908e371c62130470b80031ada0e5c0e4809d0f1624ac8f78e40898317ac23d84211c7a0e540e584d5043a47340fb86a48977010425ac415050512ce14384a30e7912a60208e7888e3199c23844a7808e3bc2238c471093f011c246c0411c151226023866888e310a477042c387320b0a20ac66701961052232c3970139118e2d68630889341441c7c0471d950cf62db82768387011c82a40cb88920e3c232848908e211240e180cb0bd60024006833d0002118c0e48397013a012c3c0857f1e9911c6224838f08ca11c4244c519042511c60e1875c88d3089430444658bd611941e883d50a2a04da232c431044204dc284438f838605441c744638096373a190c40d043e0c82230c09b1bc1070e33384490012070a22dc0451dc1070e224800d0892032c210845b0b0211ec000804b03860d5c1738dd0838700041ba878f1f16371c38b81c30049116e0258f44889300fc224804b02a239b2224c03f0096165a223c397157202743c044438a3247c221fca7124ce009221cc49d08f20b82050c5b1014110de33390e6885300f473244218bd6026a1dac6671c150d1e0e583b486231e2c49541218b6e18c2065c04b0195045e2d6827681970d1c08b80cb092a01143338ee0819716dc08b40738bd6032c28a8311085e1f6c03981210715103e01f804b008a3822205c2010f190ffe87780471dfd0cbe33390e0822f17ac08b85a6841b011c77941638cce39e208bc163022e00fc3268e6882c7058c02583fe82c7003419785ab001a18640d68001020a0eec02585eb1b961e3c880839b041a25c453287b502c619621ffc5b122090f4e33383bf9de6011c870434784ee16dc1a3420d87f2083456c43b5840a258a1a3c151068d083637488810bbe083411f438f80961d6219fc20107cd0ace2db8038850b0a146d04299871e406a07ec49d07b21cda02cc0fd00b1077614c803900361edc159804f03ba3fba159c33f009e0acc2dc8fd885670dd43b485b105650e9624e8022867f16dc35d42f7839e0f7214cc5ab00710a261cb8353116e1f32142c0011c7507e6021804f1c61078647281f88073006c01c81dd809e010c0068e308113027c14b80d301f615e4044419183221a9c0ee82a503c100e6142803884e708c45634123823a048c17b87d0807300e41394237876a101201cc0390531049e1e98fd68127468c1a94039824e024c11b801b007247dc3b482890bce1bfc2ca82c08513006c35183d91722006c208876a807300e435d42378036024c39f801b007247dc35186bb009e04cc1448253119210448d18353074907ce282848c8127024c36040a18f0e468c37f85e7036e06d4140821f23d617843204093850a006c305823707fe0284049800703e509363328ec483e709348f883bf15a1024e00d80a107fe004424783c90e7e169c8f491f7012625e20a5c2130d521ce2049c48f003647c456885110d8a1274006867902960124464827104fe068c19f834b0ef6060411c91a30702103404981f2877f12dc25583bf0b26149a11bc0a1046e006a1ffc28507fd101e80487271b310ffe05083ff03f20ffc247824d10820ebc56884750a8a0f1a1a0c3411b490ffe00d80b10c150e960008d9681630044353848f01f221043dc827f139602c21d1c0ff021e236a1c7c6651ffd0d9e81e8665200d0d0e6d286651b310d060008e4285770e5c45b42a383960a8a159c1cb1fe23fec151c39508220df4103871b0f99028605082998036013c1474293a04e1994800428f9ffa19947f6428d89260f22050c28501410a2621d876a850b191c00d42838cce3fb2050c01b0142182a078c3950e462e443e1840d10062c4407842738c16006a12ec64504020a22093cfef009e006a050c01b024e1cfc14e91e90b4e178c12e9017201e405480c80a11fdd097612e83d90ed2072c13982010cf60a241ca8645204909ce7f88ffb04cf10445c8425da07640fc8118ff904b710441128255840e16f2093c01b024e182a129c7c3101a046a099c3d9051a11e412a92630dae09c40994127803647dc8f481270e7e093c02786a30d4e3fbc7f88f331fda3fec1ec8411089e365c1298f73050e20540e381130bba190c232839305d6012432e8b7312ee3ad41a189c684a712fc0eb424f8136124c8f686c51081049e04d86a7024e12ec3b686970e061b0c46e8298849b123c0198ad106e615a448540a18c8a104411280a0846f1084305412b891e04ac15141f9a07219948024189874a0e3a075cd99000238ca05ec5b903b2062406b8191052603aa03cc6a70b722acc03c88c101ae13040ee81e1054e))) (q (q (ReplayFast.packedGroup 6 0x39ea1e9d0df001a39921c7cd8f000238921c4c06903ba0e0e026837780d2438a141c7631e2909ae8858f4b0bb63e420fac2d11ec90446141826b03ea01a408881dd0cce0ddc02782d11e290dde1688ee8868f013c7854283808e09ac034811103ba0a0c02482d122110ce687f82d1891e2da2135c1f500d204440ee826b05a2013c78083391e16199c78a8b41093a010470680091d5a09d415a80011b010ce633381491e290c462de8f1c85a30b441358ee303ea01a408881dd05060c4419c8ee916d2002423c8ea904ea05040008d7c867f0a1c158c815038e0ac493543119dca052477442d184d601a4773426b808e09aa167d18708024622135c06904d60124878426b809209aa158c393111d0a167a681491e9109ae034811103ba09ac0fa828504ea199c8848b41093a00046e682b5029243f2142c26b00d200247a542838cce07d2135c04700d200f40248e6a84d3199c884425d897a2d02111c04f1de907d60fa8811009207d60348ef500d219aa0f2c6671e29067624e8b450049065e3f28352832b05ac239412b8b5a04aa0b4c49d0a7d053e7db8481231905163339126822301a4022804d022104660278ee28223012c77340cb8cce450a042c5b723ed01a60a8808500d2032c088814502321084847814f1f9e160c34f851f00be05a42068071212642447bf86450c45053e02580ca828b01a404280cb008e3b4208cc08500d241a2088c0cb010a01a4084c0411c99032e042806920b1021603480850196160c34f851f00be103421783d70232042408883f302d210840a2916922ce11a48b24145828a2e4422780011bf505168bc917d22f6072c12e41118212032c28f85830d3e0464042840d00be01a40a28421029e04440ca8e9d1d3211a474d4195808204220a7c0411d11051608480cb0a3e160c34f811907ae0214217840d00d210840a78b910289053e0208e8e8213032c28f85830d3e04641eb8085085e103403490ff02120fcc879844f024300046e74109810a032c2c1851f0d3e0464034814f1cda0424879811107de44541bb82051f260a1c39081c9000e373a084c0850196160c217851f0d3e046403490ff07ae10345c881208197054406580690212404c7fa8041001a38ea084c085019601a42f58ff5008238ec084901f062200046d041099c7607bc231842f206e40cc56c81090509053e0428069029e160c34f851f023243940ca912907e606120cac51f0b061a7c08c842f226a0f5c20685eb1722026c8a44185808239f20a7c151019601a48024109844a067481a408582a2021406580690bd604240a78ebf0b061a7c0b4840d07ae0fcc78f8ee91e0608040c28f0d1722026c78e4185835a07bc7908001032e360c0e4890f04d61c820a7c06901960214278869f07e6148403480cb010a13c4023869f07ae160c20681690bd6061487f8b91029d061688a81ad03de445c0cb8609029f026c88941098a523bda042c069029e1a7c28f858302320424042414f81961224065806902a23fd20a2c0411d31048621091128213011c0208e0e810b3ba401e8e6c80d3042409085830d3e147c20683d707e601a4042814500be01c40a7905320c641e42598f7a829f000409d41458cce01a41c787508277199c2278da8810b01a40908583068e01a408481210d3e0fcc04290530217011c76640858cce01a409081090ea205a4765906d20ca088c0f78001022e41bc6d4819d20d501a608481210d3e0fcc2c1840d02d217ac034808500be042c2d18667225a44bc1128609013644aa085c69f07ae160c20685eb089e2e44000866708c1021634f83f307ae160c20680850bd6042c3338b91008e026c77c410b972210da042c10b0b4501a6084812100d2160c217805f02d2000419786672272376c89d8201029d01c6037924080d30424090869f07e601a403880850217199c25340858bd60f4c0008009115e021433380471d623aac1958ef8810b199c0238d7e80e301a4090869f0a3e160c084832f085601bc0c240698212048434f83f302d206b4000813b020a051403483ff059e07bc11d808500e228ec10080471e0901a60a2813b00021a7c1eb851f02d2160c0d681e503de07d4258823b0f6a01c4034806f04d204e4113810b01ee0a0415881950f861e1c55a8409135907964d880471e220cfc78741458276000434f83f307ae160c206851f02d206b40a2878f03de07d4258823b0f6a01c4034806f04d204e4113810b01ee0a0415881b70f161e0c0ca90f521ee079487c419586ca0da41c9847909d904ee09d83d2828b00048778dcb21c207241c180091e9104ee0ca81f4824310540908109000236542f5814501363f42090c109001a105408482d10242216409d828286230e5c1c4413b80020dd42f58421133202743c0813b0cce101c121900a827704ec1cb831082430b4420a85eb02421cca168c4b5082a011c1684389813a0724223878b06c307dc0da4311813a07241884163838e190c089414f83922ae48e7892a821304240a7847106c2058c2c1869f00be147c1c483ef06ee103425180411ca212cc71044a3808239221c4c109029e058c34f8583081a199c1eb906317221084835436182121d420a7c4710212053c2c18347885e0d8a0a7c471021210542f581211f950426238810902c61a7c02f83f1068e17ac020809b0cce) (ReplayFast.packedGroup 6 0xad47d182bf03ba14745a08b69093a11e417091f11f390afe15a8069009a3e7a15ac25d00b6044403482bf03960ad419fc1dd0a3a2d045b4849d01a2019a15ac05b04ba0afc02581cb022201a415a832107060ce60ee851d16822da424e80668643002473242b5822201a4028803f05690afe00f806910e90ad60ee829d8a3a2da4032c0d100c9097601a83fe83fb12f45a0842080b7016c03481fd03ba097428e804f21c246847c5425d80b6013c01a90e483fb013402d419f9cf200046ed405b806a01a430d81dd227e3e7c12e913280af013c0fe40358cce00d202ac1cb00d243c46e6839b00aa0f9c0cf8057133d015602d80550e320d9212ace7f000237820d7ce95000237d20c4ce6f022700046e84035806a01a4089804f0155046e74081e91d05044e1af90e300860f4a01ac113009e046c089803521be010c732818900120cac7a2411b835e044e01a801f00d2449c8719141008239ec089800906563d5201ac11b009e00d408d81ff801a0d820fec0431cdd046e01a806921c602ae006866c806b046c307811b009e01a401a811b009a07740fe804302223e2c73280ab1b8e0f1420041fd823606be00f87ce823700d400f811100d2438c7cf9141224e072c1ca81af1cf60e240558ddd0012046c21e847b0f860092055c17701562594045840d043e09520d7d12703fe19ec10e83e103260f6a01ac01f022201a401a81af009e3e7c8999141098a18fc39480850b6e07f41c9914522860cdc6ee41af806a007c088806921c63e2c87090e7001a1ca404281cb1cca43ac1ee90e8806b01a401a81ae8257013c89340358256007c088806908f600d40278f9f2266450431f872903960e4c8a2821d044a07fc0548112806b438c7c590e121ce010c0c48469083e0a0401a412b82560f7c15f418988d2371a095c0690312046e0348f54822711c46ee402f911e2254089401f803e046c449802e81a30344920402f803e046c28e91f10256007c08d811100d2013c5a08b6909b611e424e851d053a00bc190833f04ea0ad46f481c9102a019c1438fa6856b0dd424e82b5097e364414383390ab10cfe7ae843f1b150c86190827516822634143855b029237ba190c1491ec100be5b48479168212748938ddd005e10fc899429d96d211e45a0849d0a3a0004032866d075a0504058829d05630104743429d867e18aa0a0c0411d1904ae00f811b0a3a47c4095801f02362d045b484db093a1474088806902820a7415883770392019c19082870d7e20547a343219f1a3cac13a82b480cf05dc920806500ce022c190808c86ef0dd46c484bf1b1e0a1c40a8339838e060a158c111003e046c28e8b690002019400b80691682127409581410672044400f811b0a3a2da40008b41093a04ac0348141053a11e414380431cce0ac470c433980860e3a14ec47921be0d84000843f1b8d050623c90f11e96438c13a81411b9a0004032833f1f210196920854d00c904ae00f811b08d60a740958338853b0a7421b8111003e046c14e837716d211e4268802f039243bc7a4827514d20f642d591f7220513460a48dca886f046c088800109920eb61d684368993010c7344377805e438214ec11b08d601a414e411b823601a41bb84c9099f013c266c00d067513261bb811b00d24424263c0430987003473644c1850e20521bbc66706ed12ce0218e2486ef046c1bb804f06be01a4336805107dd0dde08d800d1cca0b3e02183768237046c16780690966199c02784b48977002473644b5801217f2259c6670963122488444a580123a4a244c00906750b3e08d82cf07bf013c1e2c00906c3010c73242cf80d20626871811d801219b208dc18900d20474244811b0c2e457208dc06902360d8416784b104ea0a241e28992859f3d948848d4b1a8e09d4144890f081a0f7c11282ce823701a41b081c9094a12cc2bf87810efa013c3c1880521fe16b48fb811a896701a425284b1809e3d32252c1c91eca44242bf877b0f0e24ac8f79188891304741ffc0690d690d866e7804f1be50476333811d0c1e01a40a2411d831204741b0866707fe013c200c1c91e8a11ec144802508221f0c05090ea87ff013c6e343618cce01a42008f5508f60ffc0e48397116e08743c2836087ff01a46ee411d823a013c333811d031243846e38f45039211ec3cc90e907b20ffc534411d831201a42008667022201a48998ddd1eaa072423d87992286080455c821d0ef60e4c3c3811d1256451220ac4c70ed9062620a848900860622244c4150086013c33384698002399220ac069082a11a40008e9288e3000473d446980021e7a20ac041080309a48714189809e000473640b18082387200fc01f031216ac058433b80823a4a00fc01f00d20774034833a803f01a40ee804d03121054200806903ba0dd4234804b0dca007c67b8dcd0b5647dc34a83df049e3d2a1efc1c9051209d440a899302820ad414383df0a6a11f425244698002118e025860288c31f543c1819d14e1111e239849d14e1065e20881971255062620080690daa077208dc11b222900be2d683eb005e062221bc5ad07d60622215c069084301340ee441580d20774026806908020774025829c848309044c687291f610a7688490fd0b5a0a72204c069080f012c0ee44018cce0e2603481dd00960e221ffc63504e2152a1f7d127001a)) (q (ReplayFast.packedGroup 6 0x257a1d8c59907621ab442e43db87a217ec332815120c10f461e8905087a717ac90043ad87a60eb400680411c890f4e1d683d300d201040068e5287a70eb433283d18082003472443c58cce42521d6d051208a01a4298435b87e2098c1ad40a9815220e4833436b808e41820b2c5e902ca06a60c3836b03510d6e192835a8153419c8238069059e02a21d1c0411ca50e6e3319060815302a483343359b5e00040208e4a8153106c823906920d641bc828851b23e2418c11280a91b52000425140a995ca02a2177c51b23e10b862968ed080c3123c030833285bb179411082dd07a10b7e11083ce84ff1a1c354841684bf010c0278e1884a7199c09941b984be06e2099c3910e8603ee027839104fe013c2dd83350722373c3cd82df222a03ec87991e900f2445c88981cf07ba130a07dc391222a0cd46e785bb07b20b84889843b0baa1a9c12981331f2603ec42e873105de10141c98009038e1ac47a642e187220f9c4c882ef04ea00247a6427f85c24292074c63501ae0e4431b86a70a96466c07d827f05f214ec04180f90a8204e201bc03701d10e2e1c5839b21c60004336439b809e00041c58360871f198c77e438b8cce0cd41c8910900020e4419d43898cca3a7a19fc6650cce45aa19cc66521b50cd6333804f0002010c1c88e6c863f198c8ac42e1803e1e6a16fc391114e1e6a167c66320e10a7e3328e2a850b013c13ec0431ca909ae24b90a284bb013c0218e6682af055c09c411b8462046c4e0425b807e006a0fcc04f03f1095e0278628849304b403a4241808639d2116c5e50c6108a63328fa8843f00f40238e3083fb00f40238e5483f3012c00d41f5a22207ce33290e283db10b485941e7807a3a5a0e8c04b1d6d06c628d91ec835f19948464197808e415a0c8c6651e35062676d801f1d9d054e7be801f1f0d053e0f3841c829719947774149808601240e84119809204620a0c6651dad02f6453819080bb16ac02e407d817a01f2091c45f0491046e12b81ec822312140a5406187d2018207dc5ad118103c62f2822881d316ec09140df809a07e206ec54105bd03361f88334816b11bc06f40a187d20c7a04cc5b90131007e0cc801e812f16e406640678cca447a02dc6651f050166283829e80ab010c72340358e86007e00f806900aa0164885805900aa007c04b805b085600d45a08b690922000c24e847921ea10fc6e8405b812e016402a805b003e044401a842b0a3a2d045b4849d1e9e010c0c481c9102a019c1438f94812f016402a801f006a0e44880403580b2015401a801f2225016602a8035003e01a4027918500b2025c2048b4116d21244001849d08f2457c21f8df4812f00d400f806900aa013c8c2805b1ece10245a08097097e3eca04bc287102a072402081ae80b3007c02a8069009e45cc01a91850292037202ac11100d2025c05080b501d201647c88009053a016403480a10012077402a8003007e35ca02ac01700d2016405080e9001239ac008805480b303a4050805900d23d2a074c0b5022203c40748009053a03a400480690ad503a607880e9016a072c088806900960ce2078c0b50142016404b80691e5a012c44981dc81d3046c03480b501f603c40f98487045a12f408882af07160ea4213800901d2028402a8e6a823703a4050806921f903c605a80a100b203c207dc0e90142025c0348f9081d301a404b8059014202d407480f1001205048d0851d0ad503c603483911ec103a61c88faa816b00d403480a100b212c47b240a18396044403480a1016a03a4026833e81d3025c0278059016a3cac0088f8d054647bc7cc40b5816a028403481fd016a013c0508059051a3d2205ac04f0142025c1c88f8e8143016401a804f096a3d3202cc09700b603a407880a10396205414084bf08e603dc23c80588143028402d80b5003e01a413540f180d200d40748097221202860348111003e00d402d81cb0afe1dec07d80a101e21e1c8d188150d4a0a04025821f03ba19bc4c68b4081431e1c0a780a104823eaa078cfb101e2462207dc77b0f0e06c2078c0a10e5245c2074c04f01d2016c0e5857f0f021d2c13a8097022201a4026804303ba14745a08b69093a11e4061813d24820e3c0a4827d1f1d03a60348111006a016c04b804d03ba072c2bf804f1f2605dc3bd8787234620543528281043e03ec33790fe812f016c00f806901b2176c078809701d2054c0ee803f023639aa0a9c51d23da3d2a08dc00904d503a604b80f1006a01a4884409781e2016c240878b0eae1f5414385db006a01a4026804303ba046c5a0849d01d2058404b8153112638620a9c15300020a145508d88823712ec7a640f180b60a1c44c85db006a01a4020804f009607dc0ee80f116d211e408d88931c39046e00080091b1607d40548f5c81e312947b2405b81e2016c1678069009e0fba078c05b059e0f4a02dc2cf04ba0b841ba805b003e01a40d6835f01e2065c0e583950236000408283bb04b6013c00480d907463d5212dc3950396377412d87a91bca07a46f1411b872a072c73d825b0f52046a0cbc255228207241cb81970f52454c0f4915081e30b8400f806921c6439c0e582a321d603c41ec838383d243a2167c041059d0dde021910885c30b841c8825c85c30b84034839c85c3097415fc39121c10ad602190e280b7016c00f806904ba) (ReplayFast.packedGroup 6 0x43fc08dc04f22e103a60268462816f0e8c834402b816e00ac0048185016e00ac004866501b70db488c40d3818a41fa05bc02b0012056a05ac04f1cf5028e2df90de814301d405a876c80eb21a40e080d701f20352037c667104500ae07480a101d21e6c03a803100de03a42dd808900560e2c15980a3021a1054099914f1bbe0d647d082cb0e5500ae43480890202060401b8707085e069c08d85570056119c098822f079e036c1b7407581d201d4050c41b1ed501d6074879b009e03a4037803702fa03a420a80c100de03a42dd822d085e221c2ab80d3095e02840a7810109ea02dc0b682d70a16020c04383a908b2023c00a812d046201d415c821505fe19e205bc393079e0f5c09b845f02460adc18a821701de09c42a780b681d31ef40748667009e1faa074c06f0b7610bc443855709ba03a429280890202046c184822f026200ac1e7836f02da0682074c06f046e1ef433180e90cce3d6a074c6630b76221c2628037085e2d5c40985570142199c8988fa5008203a4742915500020cac6f3423780de00dc06087b080df01bc1d8823700df0d5c037879a883719947ab43578f7a01be1ab806f03f1105e3de879a86af0d5c3cd83570f790fb61f682e686af0d5c037879c882b462c332913e86af01bc1ab80010813013c1fbc6670cd90d5e037804f022a0fdc00684090cca3e7c7aa8ddd06ae449a204c04f1bf23ee48b183571ed10fde33183d487db199433643d5809e0b9e0208e9680df0b9c3cd806f0096078218fc667063d0b9e3de806f00962392139cff71fda3ccc3708d96838316bc13940e78e3e039a037c06f005316d4014406f80de05f418f806f0cce05f2014c433046a00a43e0417d8af64532037c06f0809027e332915a80df16e404f8001022a0034060806f05ce13d4279879b072a1fa40be866522960cdc6ef417d9bfa0cdc8ca406f813e003430c8843034201bc09ac0dd00b9036e0d080dd0ed901be04f800d0002045430c806f084a068437e85b280df16e443483d5079e01bc1f683f7005204d4118817d03821c1c0dd80da813f027c202c237076344d4332917e846f199c32441859cfa0104872409fa402027c3cd80f38762061204fc0f3000e027c11b82e78cce198c8988fa522aa0b9c7ad42378bca169430c81e383c608dc44740f381e61794060815b09e61e6c1d8914b1bbe10061cc8336876319941b6c0411d3d056e33386631d0a010487640f3802a17942d2809f0c3221a41d880f3086215dc20a40f38b4a17941d8815b0e0e03cc1e784ef0ed903ce2f2836d01e60c4a04fc619013e04521ffc395072e37d21f7c5f11f410f7e13c8678838320f407786ab0bb100a6047802903810f764cc836487a3091c0d940c18c320302170c043211908be2178007001a0962050c0a106da1ddc04140c181820e44062822f20aa0e440a8818c841301a40c6c04f20f9030606084490182199c17040c18182106c104818d045e199c1d18069209903060c6822f0df61ecc117818d0df60302104c18d045e16ec24a82090f650a4602790668413063411785bb092a030633383a2817b035c0d080c1017906360628290822b16e40bb8297031a082408a422f818a0f7c1c8822e874704cc843436f8aae14943ec433588f21b9a14dc665210908be117908485234194333907e845f1994832419b89ca1a420aec3ed033504fe00084bf079205dc004816a8213146c0c340f38b561aac42b40c5821203cc82f80c502a20f42079c0c5021204fc079815120ae1044829815d20ba178c00c809b08f2220c82d415d82a2415c208905307b2113c6d3800100a90426079853280e301c4084402d897e0a5c04c802d012d0566242815c81e7013c06280f302b208bc19a823d872e05540fc422f835e419a0e2c6a70b66218a0acc0c502b215540a8853c82b303140ac8001094619940a883a282b3031428d815101e60564332813b1b5106ce28d82fb00b21a9c11080ef079e117c42b41598a3636d409dc39701ef11dc09d8474805b00b407b415596822da409dc49d06dd042e1d08eca80e3146c0389240812f12fc04b83c88213146c032c06508e903ce062813f01e641ca07ac5b3079d03ce83181510845031e123813680e301c40aa81b3079e12b411040c5818e416406280010211031e3a880c5000203d204fc297013e02642dc80c7038a00b414881770479031e14b8099005a03ca062c789009e0314297804b018d031614d813f018a08bc0858009027641a46d8815906bb160c34f82d5881a05e61eb844e82770b540bc85830d3e10341eb813a82f3198c7c183571e79042e08480f580821672062c13f07ba031400480f5081a042c0bc839706a61f3402391b31da20d747534179808e35ea07ac58307bd03161ba801507de160c34f851f08ae11040bc8571026a031407a43ef82b2128a128c28104a10fa6034815887bb01042d083dd07bf13ec167c667059d0f7634f851f00e10f46027908a827f04fc1e843db8b5e47da09fc13f07b6415c006805487b7013c1ed813f0cca012c84682d103b90f6e2fd813f0cce0f160279086875b0a5c0af413f827e179490083ac827f0f441ed813f12220bbc0258fd2858b199484c413f87b60f441d6813f07a6056633283c4827f003410b815100220bbc006826302b200c433281271e7a394c162813f0406)))) (q (q (q (ReplayFast.packedGroup 6 0x47c47c6887b234d015601580211126008408a80c50b7201548fb802b00b602dc000804f0b7209dc5b484790a3a030c05e8f5d00f2362a061d16100f237da05ec27510d2080424187810e961b9c0618de9027a254c09c821707fd016e168802a80ab008408a80c50b7247dc015802d0b7209dc4a6802b16d200b42dc8055009e016a05bc02b0a3a2da45a085b9002a076c0ef81390a9a0c0417286d10cfe19ca02dc27504ee2da423c8fb51f4e0804931807907c236440008e2880ab123c015403182b63ff2010c66500620004010802900aa09048884055804200c4000802907a900c60158055005a008402d87d1038e00a401891111bae02dc87d8241072e002406a8f50816f00a4888800d048100c60158055005a008402d87d1038e00a401883d50012013c6fc91631ed20e5c06a4031804200a4027803080b700a4069804f1f3500863328021000202dc02d8e970082444205bc0550042001c01580010b7221a40448003016e43ec73a8f5122420f8401f8275040a498c05e8ffc816f21a42dc80890006000400b80b70096010474583411c3e146c24184770ef612748d1816f03c63a82069c0971f7100863328021009e034c208912281a70084015809700aa013c0698f9b0086375c73a90fb00120e5c7a88351017e447a069c021001a016e027824080431994069805b0042444206ac2110afd034e02d802100aa00ac3328df90062458c1cb80411d2e00247b480bf0c02463a05fc07508f204d456b926a8063003417340218cca00ac43485b90112008402a8dd701a643ec1cb8031001247b473a851b019500c66eb80d90b7200ac1c88015021a3d4413a80ff018200c414780bf120e0eec03a8485091604d452482de817f047c1368125089a02fa069c00d1cea0bbc065c03f051d00863328020817b146c572402180aa00ac05e804b008200848b68e0320820e5c03bc51b01ed00860158021001206c47214021805601dc00a80cb01a60e5c0108f6f1e760cdc28d821307a23db2010c397040209d4241877b0f021df48d187310e961e0c40286050bf203fc1a986e70dba02fc1bf8021088a157423e847f0316317a069c0c10681032e80d80c18a3601641098247044204dc1e740bd80560034025804105de390a05bc0411d45016e02a802b00b600b41c3405b8056016c04b876480b716e4015886900b602262f281870a06143c16e87070b3212ac0cd833280b700ac016804b0082016c3328fc11f7e364c7d48f79072e146c19b824708ee3ef425581b280b7003414f40558112016c000805480b7031405b805b084602f41a682c4817b031404487d1038e0f6402780551b4e00241cb86dd0e121dc202dc46d00b502de044800d00ab013c02a4089818a00a40d740838e2e0df203fc0c1210501e61cb8154806f19948bb402b805601fc4538083005601fc2dd8495006e461c099914a806f01fc01585bb092a00dc0418089016e04c403c804f1f6212241c5804f1be644fc7b284830ef61e04398874b061602f48c24089a2ba04cc8944083810623e403f802b0b761254041804f0195020e069807f00560224041804f01aa0024333836081ab0224015807f0b761254069838b0106013c03c812d1f163d146e38a6706561f2c873874d0179020e2dd84950fce16ec24a808300120fda041c5bb092a0e2c03c88690202199c6ee8f9f1eaa0cac8a081c101ae18d406a81f902420aac04182af074e0912044c089028a01fc01b825321bd05160278088825b094c03f4089806e01fc01585bb092a051203cc089098a0eb201bc02b00fe16ec24a803700f2013c0984079806e00ac03f85bb092a13348844037805601fc06985bb006e12540068667071601e409681ff21ce43ac73290e905ee371a0ffc02b00fe16ec24a8157809e04b633690e280f301e403f41218a1a089c0ab40d38cce01fc01b80a1818241ba04cc25f1e9501b62f180190dd201b4153407f813200ac0508099045a01fa04cc099045a1ad404c822d025a00ac04c822d01a6445c8848411098e43cc0218e6d03fe006423c886b072e04820ffd117082216e488a83d9089e099c6e781e32225034e015822d0132034c0ff80530056013c8c4918722ba08040208e93045e4614322834f000237ca117c5b9045e01d40f18f6508f237cc13a839712a507fe04c822d099d04be027833a80ff08d43e88725005601fc09741158b6a47a204cc09900a600aa04cc02b013202862f387d10e4a08d4434846d0ace1bfc4c2849901421bb436640998cce00ac11680990d16199c015822d0132013c87590e9082216e40ff90df07b2099c22790e703c6371a04cd0e304ae419c8719143040245148998231224e010473d8237022a45041ca82e3043a3e7c0e38098822b449c2dc81e3045e377408a82e910a508de23d80091ea908c68998007046237742009140825f05cc374824b0ace19cc328812e80ff16d411a84550fa21c942f188690ace1bfc03f4231800e004408a920110d2070406b86a701aa089c15282f902721b24050422f90d2070406b86a701aa09ec152407f8ca62614113807e83bf16e41668227139e077a116c3d30055033606688a901c9085e16681c101ae035210ac479004906162f2920082fb030484d40398b7200e20b6c04b02b700fc73a414f8cc601043338e84826343940999108825b) (ReplayFast.packedGroup 6 0x2f404180391afe3bdc0498b131de202ac1c24093817a020c77b8039070a1a7c1f98e0b00823b82041c0490072062c04181a1011202f40bc81910cd6179401288290f861034049419181d6449a0bcc0391bba03ae2f281088157160c34f840d07ae112a041c049017a020c09e866a8107068405e808900720dd40418179036206448938413072e03ac435880908f203e405541918a3611dc24e819107020dfc20c8397225d06463e691b3004a14aa0bcc1b102a206ba041c0bd010606720bac31f2299020e0d080bd007202241ba81910362020c8a2912f02f21a7a041c0890cd60dd40c888910d3e1c5c041817507ae1f340e78b910ffa2b2c89641b1808e371a0d7c079224d06860248089017a00e40c58ad1091e0044177849d1bba008c0d09140831702f40c5819d8a52011c3de410d821a377a0cdc7eb227d062e05e818a832310342c18412831716e413b866a82eb011c87340bd82ea02f401c80890322013c0c5814b009e35f403c8ee2832305d405e8191091e013c01c8b69029506460ba80bd0317013c4ca417582ea00e405e8089031636040cd8f0100f206420cdc48f16d206420c5c15105de146c23a847708f212741dc8665087e3c220bac175017a079405e80890cce360c1d9811500a622447908f1f08023c720bac995017b012402380b70072022433280bc81f31a9c33880f90de903ae1cb87d50f0606741bd40bd81d602f40c5841902ea44420c5c0eb017a444428d847521f6161c6eb4175827a448a05ec151017a43c2075c2ef091e00345b4866503cd02de023804901d602da0b1c03d1cd504c6333881e81d70f4c13440258a362b94012403981d600e409882bc82b7455c331914a8263012c075c0391fda116c01cc08906ea03ac0ad80390cce093475f8d791122146476091ed23e23a9475c86e10f9204c20adc0eb02b607e41608ee682b703ac0ad80890096058c0a541678bd2026a0b1c519112247c477583e31dc5056e075804b132905563328f28825b199488840eb81d6011c096413191220f741eb80ce825b0114096808902aa3fbc09e8d971ff604c414787cd0a3222448dc91ed04e50556006821e828b199487d413d8b6a17a42d3413188320d4a096c0450cce13c2075c045007102fe3328e42811302fc1df80bf011203ac20141258956060a08fc17505420c2a075c089017e19940239106817f02fc07583911dee02241c7411da262198c894410d8cc6379a075c04701d602fc1c8881a81d702fc04490ec817f199405f40d9809e208205fc0bf072202243338f22817f011c05f40d38cce0eca05fc391011202de333879a8113022405f80b71de5022605f8089016e034a06bc0010919034e2dd8277044502fe1e980bf011202dc1a340c387e21a7a05fc99b016e199c1c881331e2902de0238089811243840448ee11336012487140aba28245148a191270d8e3772044c0ab01123b9402490fc81130e4404440ab9336054439640898cce04c202dc15121f901563328fae804300842dc802b00aa09dc02d90e3022a43ac20880c5005a3e2c15a8e65000200240068dc71e8a030c1a890e907b6439a02dc04f0056015401085b904ee010473d8001001a3774893807904ad0156010802b005a015402d87250fa200a47c58281038e438c0448e65000200240068dc71e8a437c1cb830f0d62127439881e908e61f0c5a590e88113008401482b480b7015402d802b005a008405b808901563e2c8758e6521be104400080091b8e3d141cb8351017e439a061c02121d6399486f841100020f642278dc68157010c044c0550042030c19080c30042015404490e9016e016c01580ab1e8a43ac73290df0002371c1cb80bf21ce073c18681671389030e0108055011243a405b805b0186000c10290df1b8e0f841cb83e705e219ec0b190e6818701440108055011243a405b805b01860052044c5b910d200ac04490e2818708142f685b921d6437c1f081e321ce19141ca82ea816f0154010800d06c2003402a80211cca015401f80210056438c1778fec815700ac0168f8a80b700848284055809e00ac01080550052016c893811d005a00a47cf87d1038e1c941408f55008239ec0008ddd072e0c3c358849d0e6211cc3e1821480b7008401480aa80ab012c01080c500560154055811d224e00b47cf8f55008239ec0008ddd072e02fc8a0831908f20e942394055804203142dc802b10d2022402a805b20123ffc05b8009092614fc7198075093a164480340b7a0163ffc02080eb072e0cdc05f900680b721a428d84770956127412385b9011201040608e770a3601640d982211cfe0f3c1eb873680ab00ac010800d00aa146c0208e3280ab091c23b8475126e0c7421283ce804316e4010827700aa077402680210b7209dc02a81dd00b60024074405b8b7200ac010827700b60454062805503ba02dc7a58275018643c407480011b9a0e5c300910b0722026c0d0811108f20b640c140c3801a03a205bc02d0b7209dc43f405b804216e413b81f900ab00ac0108115018a015444985b923ee030c01585b904ee0454016851d168212745b4847900b60b4405b800101aa1f3406990f700f2374a06ad19f06fe37541cb90f881a71d148d991a71e8e372413a86e6818700ac28e85b904ee47c405b90f1000202f603c8dcc80b73e448fb8f991f2e)) (q (ReplayFast.packedGroup 6 0xe348a584af044a0804020804b0b7a39f40f080c709e503d61c887a081df013c6fc40c7874e0d12054c01f07a9028601e80a1007a02a2051c03d02f9016602c80a3018e007c45540d3809e45da063c03d015f41fc01e866301a5028e02c820d014601640208e790182087a051c39d00b302bc0bf80590146031c00f8195003e03bc100815b15b2210c20680090002081c7ac8289021903be00f80ef02ea08942cf8001021903be00f87c107ae00040a6810c818f05fc00f81af0147028c057805901de063c28d80f707260e541cb851b030e17a4075805104aa031c07a40ef8416028e02c80af02fe03bc0608001003e028c078804b03ee080404181c281df002407781f881e307241cb8ab9043a1dec23c91a3088d03be00080ef0336072402781f71eaa03c40da419b800204fc0778ab9009e1dec7aa8f9f0e620692077c04f1bb901660bf805901dd065602383850779063e02381d080b3127c057804102ae17d407580590a360bec03b807b04260e4c1ca822110ca39fa0bfc03d018a02a60d680a9007a0a42054c3c302ce02a2055c04701550496092819681e30aec3c240e1807a07a406240af815e129c02380af01e200f4049801f1dfa0384177800d03b503c6057822281c300f404986631072066c0708f1f001a210c0c7831081c3066c01e80930402167c0038d82815f0384057801f01e20472057c0e1007a419405780c481e30034077c01f039902be83484a10bce0b3a056c2dd0a0603c2032c05900c90076000805902ee065425c84ad01de02b400e406580ca05dc289815901de02bc00e40e181c205fc2df80c1099505fe24782ef06b6003401e883900fe01a4568800701f21274020804b0c9a35b40118e3c81c30384095c01f007a47bc03f40e18256001c00680ed15a2127424783c90022013c05880411ae638a474680e11d2903b68f88ad1091e03e401e81ad01da21041d786f1078d05ae1e484bf127a05fc0b5817716e108de0258292818f146c10980c68463006437485e50a3208c424584350b5108d632282ea84631aa42428670845f199c3328f6a845b199470f42278cca441c0238f12843f012c80041b9a34606e41288a70807b002c01e42178cca3a2a108c6651d21082602381da840b011c78441ff899243f20f3c51901bd00f6002803c83cb1a7c1e08582825f1a242d440a380960d0a01ec12f007a004c051412f802604ba0f1c4b7062504be3328667007a078c87990fb02a204ba0f1c03d03c6199c0f2804102a23a220f2c66500823a2a0f1c03d0361077e0d8812e83b7012c33440b1809e02c20d3c4bf032906762598f90825f097487840cb83de10bc0d3808f064e252a01ec0cb007a04bc06d81db067a06720edc33d02ad04be065866703b60e440978e6d067a0dda097c1db01960cf40ed83910cce04ba0edc667019600f40ed8e6921fe016e021805a83b7199c0e7804102a23a3a0e7c041009e3a32065c03d0196036c1c88417039b0104073c9611d09036e25490e08197199c33280cb0722036a065c665220e02d60208e90810312fc0cb403d810200f405a8d6f1ae219946bb804f02a235ca05ac03d010202d402080431b9902d60a880410b1900f6040803d019602d403c80de816b033c05a8665009e3a5a065c3970196033c07380770be9039e33280770515033e73a86651cc900f6040803d00f2037c065c519019e0b543f8403d8102003c020803d056a0e5c03b80ca807b19947a8803d0086444201ec3970cca00f401f8eef051e01c428d80e71f35065e02e847681cf11dc143849d01cd02060a78081039a04bc0cb41cd829e02040e681cf008235d20e7c35d0082012c71d41cd9cda373c1ae803f1fe90206333808108120672040c6670102199c1ae85f50cce1704732414f882e03ce0a780f28373468c3c381b906a5070e8038843201106861ca81a08383199488341b38a3601ea0d8c04f056106be027806e83430e5c6e84083810618b20cec36121c5065e2fe91088293065c40740d981b205220c8c6670321066e112882a80df01bc0cd41978fca11420b1c041009e38a2074c0471ded037e07480df003505260a481631dcd04862d881cd07320994550410b8692048205ec10b0179047619f811c83230e441d1418b8bc620d20c4c28504d505e603481dc81b3011c06c407f818a01fa085c045043d035e015904c8043008401240cd83320092015c02b0049024e0498ec90126035c01280cd1d8d035e049810a819b01a402781888127024c06b852c8127009404980472089024e0668069012503968f780c481af0e440e1809310720312041d1cd0105034e1049084819b011c1cd40bd881e3ad205bcf61066a37ba059c0b309a902260728329019900960128449004a02dc04483a0816f0094044866506d5024e02481968113022401281150189020e3e587d705e900e63338388804b009401c8093010600e401286651dde01040008e148157012c7624083810600e4012800102a2052406c8ee6810700e404180250127035c77040838072034c01c83d30cce0a0a01cc039004a024c3328083004a011c01e8151000239d2049c047009200f40008e6a810702dc01cc0250002011c2144025804a020c05e8810804b02f40418ef50072022405e80831afe024c28d82ef16263bc401287c3234618e423b40938112) (ReplayFast.packedGroup 6 0x1340fa40db81b641120c5c1551df505ee09a80f882df072c1ca8307138a1f34404816f0f06265a0bcd07d003e00da0aec01f1e26011c0bf4131800205740d4813082c707241a983310f9a11e48dc84530f71053633280ca8297198c06540e79cba00247a140cb82c6053485690db0196010473180c1049d032e0258fea8163052c0e680cb0fea3faa055c0ab041102660588098807300e4073410d826204320a9c16702a505ce01a817282db00f40bc4167807a07320b1c14b0399053633390bc819742b402080470196398a0a5c04f215904be008909e8257004485741298022437a090c1dd03f220fa065c0cb023104762dc8277023903b60058e6c81d30a64332804b21f503760208e5c81b700f482b81db20a1030e0208e56817303941c3408f84f20a92046c1630339021e02080011cb101b60258fdc80c300d403082231c5d018601f804b1ca900d63cc803480b300f402c9050806b0214043805300c201b401e801f06c600d2036c08d216101a602781cc80c301a4029806d216e1f1403081e5215d01b6333805300d201b434f83d70b0610341058b9121a901a6029801f011e199c01ac03d00d200d4122408f807a094a036c1cd03120066333801900da1af200cc00900c214740c9850d011e0dd400c80dd0936139c02787dd0002163c12a408f810a014c046c667219a021e28e806d9682178c09785a680c701b41fd824a80c3014c061814b23de47dc3cc805300320dc4440818b04c208fc031808d011e05ec11c4033807a199c7a0401180220e44009800d0066008433280da8067003401980110cca06240ab8361014500ce568848f04c60bbc006803323e20dcc1928569010e0f2418480bc8067018456883cb006613740f140a38142438a008c0a3002202e40068013072211ac01091770086084a05cc06105de098c4998011091e47c423980130796143c1e6802506e6021c18440118022028c05c81cd05de00340a640b98022028c00680e88147004405c80a30092024205cc0a3088607340098024814700342478b6923e211cc1f58511017206fc04380a2817347c42888151091e2da41f5830506e602e409480a387920c22008c391025606b41c880a30022028412040118722028c0088f63091e0484076819a82430e4401e90850bb60f247d740a3814603b600380ec8147123c1e480a30242001c6c9412182ce028c09080071c01048609080a30022176c0038d8c8243028c01e80071b69028e090800d0145048600b80ed0242059e05090ec8243072400b848f00220d7c1e4816704ea205414082871f7a07441cc87d710160df4161890f0c3e04847e041679eda3cbc1cc828706aa1fe42ad40a3891e05b43eb803d0146394c239849d1542425c0b382e082db001c0768011091e0f240b680070e6a0d7c12e81d104b63d6a12ecea1207a010c177918e83a300f412e81d11b6a176c6c9425da39a471401e883b050e3cbc3708f8284b7123c1e48de71f4a18bc8aa4257814242c212ad0a1213e36dc7c282e92149094e0509050829709240a54251809a07320f6c51d214907360f681878fbe43440e6818683db07b485f424b8316195403641ed83da092a0e6c0010311061e1c890cb1b7e0d7c8598665039a061a127c04702310936028818883db07b40068e5b05a2096a125c7df21a107c6062904a80770c6c01d82d2831f007c20b418783f2428a0a5c18f0233046476e86671dad050677080910295046604881411dbd02461c8824b01223c2c0278ee4812302440c3811905a20b020c3c24b1dce3c0416881f88123061c012800504960244773823d1b0102460c380250b72169c088807d000a07c41268091082221ac23c8b690581093608a81868407191410183e10c95092e1e98187849205440c34249807a007c049424780520092122d0d1007a007c843424182fe4282104c8191ff902f610480bc844701047ec40d18a3a2da414e80d10039087e09f829c843b11b401242139d220e4474f420d807a01a2072c01f007a01a407290568417054406190c0840f19943338fb91f6201e41fe801a83ef00ac82240cf81ca010c06741db81ca064601e853081cb064400f803d01c9064601e801f0d5e05fc1e1819083a337b40088d8c8387012c7ed41b58cce02820d7c98f039609c42e4869b0ced066e01e9081003e46020bfc03d20aa007c88341758cca028209bc0411c4504060bf839111a605fc2db83910332199c07a8133092a05d2065c1010b6e221c21784af071a0d1409b846708b20f3c065824882ff000400686650cce05fc85090cd219e05441d5417f8cca199c0cc819b1b6e427c85290ad02fe01e421090a28337066c3328199035e012c0da81c3009e073685f807921a5070e0a8851b027643220dac1dd02a23faa0d7cdc502a20eda0cdc66701ea435c86c8dc1080243542d5804f04ee43420cac04b1fc5063e02387dd2145061e3ee8eda82ff0544856417d8926093c07c4175808e3b720adc665230504ce1c8813321a105367f5803f1cc503d6333833881d3010c73140c7808635ba050c0e90142007c02c839101ea065400f83910b6e1fa40ad820103de05d41128663020210bc443838d095e0104742804b0b7a0784063915481eb028402c801f072206ba074c05907220284074801f072216dc08080f503de10bc3f48887229a))) (q (q (ReplayFast.packedGroup 6 0xe5c026866501ee3f640f680ca80f7016c03d407780b601dc097807b809e02e203bc01900ee031400f808080f3007c040801880ef00f402d812f007a016c00c80470082012c027811902ce002c0388e2e80b7006404b802080ab0594001401980320154010800b00b501d60bc802080b7016c00c8055008200fc03a807902a200842dc87e9000a01dc0bc81a080ef01dc147407980ea016c02080430032015401080df000a373403c812c80eb006402a802100ea004c0ef407580b6006402a8021002601040a8814480b7006402a802100ea016c0098e6680b701d402d8e6f00aa0e5433280f71cea14740f3405b803201540108391000a076400891f900b6060c088812480eb006402a8021002601d40d88151042d01d600c805500420014332804f009601d41cb807b02a201dc721407b809e08f474b40759ae605446bb405b8fa217a406c40558722016c03a805502a2084202ac00b00a901d602a805b072201d400581ce80eb0e440058e6880ab015400c839100fe091c001405b808201d41c8805a80eb0e4402081c080ab015413a8075016a0544020804f00f502d603a804100aa09d433280a987223a440048f6280f70e4474680091ec1015600c80750b72015403d87e90cca0e44069407b80ea010402a8075003203341c8807b058e0b2474880c101a501ee02a801900ea0e4403d820102b501ee2dc81a30efa1dfc3ca87a303f6231c1374055803201d42dc805523ee05440cc839100f608040d1804f039e04843c0800100122da43a580b680f70e44027917480eb0e4405481ff072202a487e8019019a01540068001001243bc6e58f4904ea047c88080750dce1d243e391a722060f6c03d407588f201d2054c39102a2070203dc391038100661c8807b033a0064054807b017e08341c8804b0cca0a4c0ae80c1016902fe106803d07220a6a03dc01101520064106807b01d2199410690fb0082011c74580c11e1101ee06780a90032083402a80bf05f6146c03d866501ee0e4c1ca911f1072071203dc03d0a3601ec106804101ca03ba03dc09300f60312077c2870cca03dc7518393072a080475088310e410396023851b041a199409d80c101ab00046c340bf819e02a400c820d007a015406a8041009602fc00081270cca0d0c820820101e1035610680d50063199401840d5841a0644000820d050e07943328dd71ea205a435f40cf8152006410685e5019e0fe435c80d50cca02aa06ac019015201540678665050e00f406a800d0bca083409881c9036e1e2c40a846500123d7a06ac09304860312067c665041a033c73a804b01d6390a067c041007e03ac7fe40ad8a1e02b205cc66501b502a600c808d82a2053200cc08d00d2023400c83910152199400f80d281530e4401e8019031a023600c80378722067200cc08d031200dc0468019000236da046c0370032039404686650002375a046c037007a033c0a94037803201a401e8003018a007c3328037000203ba01bc665007a02a4062401980aa00dc001804f0022005c00c828703b6072440a81b70f161f543c180d5093a14fc23982151e8d006600880170722427c85583970822013414283531fb200243e68f3f0e5e46cc3588919038e42a400c800b024a03141a890a6806f059c0e68055050e004401b80c5039206dc3c5846121e205d40e840558172023409b8d9100aa00441038fa6826f0544008822900aa02e40a886651f36364c1cb8077062d01561c8808d00a902e60c98391011a02e47d688391f5502e60028193004202e47c08f89003e0de205cc02101720564000813682b302e40008665000608340ac4193832602e61c88f8f000a008405c8f84832702341c8819300ab3eac0a880548327186404686650002001401080c501b6007c0acc0411c55036e0e681510195023606d83c30016023206dc04f02b200847c283c301b6007c1c341598722013c7c7406b82b200441c884bf0d4e060c0be8697055a07ac1a5806b0dea19ca08ac003003a025e0028096803b002c01e8188802b004400e80650029000e01b804f000503f605090ae818f02848234003835a00440638037035a045406d8003037e064c1c881a5033a06940fa814d087600d45a090a701fa42a20fac0e503ea0a1c1c341f581ca1b6c0f2c0e504ea156c0f1c0010b1906967c58f45213a0e0c1c890e107b200046e389bb034906fe1b080cf819e09f2063d09f21be03940a24003822a06b406d8003001200dc063853f093a002424980370722078c17681be83c714fc24e8009092600dc0be8391037f13240118056835b04541c8802121c247bc0e04115806e04540c3c0430016399208ac037032619940c381150086002c73a4187807a00441c890a1213e032c21d8b4116d210e4853417983b2061a01bc03702f2059c08a81f4830f01f407c84e3111d05e601b90e302a70044878839121fa00840c380e5025900de1c881ad006e07340508179002206b40c98037039a02840a9866503a206fc449800905cd0746839801f22c506fe05082870cca06fc00f8f69008209d474b855b000237e20dfd08d08761474844839501ed054e01b81cd0142054c3b24037835a0e44010913323de00da0d6c167022a002c1f641938326002c06f41a98722095c870419d8cca09020c9c39103260084090419383ba1e940258251003e) (ReplayFast.packedGroup 6 0x12fc00b81030101005e008801700460e44013803b00a6014489c9125227644dc0059065065a067a029c03b004e005c1c884a88077009c00b82be804f00ec00c801707221994029805d004e08da02ec03b02a2005c00c866500a6087c0fc403b8032005c01d86af0122011c029c391005a090201dc0170722089a00bc06b007601740298017002200b400c802500460e44778912d225627240028170807700440358053002e0084005806d002e008c01d8665225900ee0358021000a005c03b803b00e244aa03bc03b1bb101c602e864500d600841cc803b001e0e441dd806b0042005c0118f53005a245c7ce810f0cb61aca036c04103be0544745406b80a601ac062803d049e004401e801700d901ae02e8053002e008c03580112186431420080871b7501ae0298017014200ec0088665003e081202ec053002e004402e90c7007a02840628665003e45ba02ec02d003244ba029c01100a6031400b803d213e00b400c90de80a7014c00b805d0332008202ec12f003e004403890de80a7005c00890f4802f0e4402e805300ee447403590a7007a031403d823b1dd608ac089803d06be005c0e4839707760414520407b80ee017401d90e680ef01dc02e807b02a2011c01d83e480f701dc02e803b008e013c78b407780ba028485b806b8042002c029c05300ba39bc73f803b008e384202ec06b00ba014c03b807b00fe028472b407f80f601fc01d80471c2501fe03d83951392025401d811880f739cc04a8e5480ef01ac029807b00ee399203dc06b072a017402980771d06029c73d80f70a36166a035c07b00ba01fc035808d0142022c0008db90802020a046c151011a053404ac03d02de0312046c39501ee012c332851b2085022e05090ba80ff01ec0a8805d06be008c035800b018a01fc038810080ff42740b790ea80f7017403f806b072a022c0e6807b07ea443a045c3d900920504133803b21d501fe02e806b00fe01240b381cd0816031203fc06b00ba01ec02e800100fe020e00580c480ff0f641ca87a904ce02ea03dc167039a03140b780a300763c62035c00b0041019e066811880bb014c02e8067004601dc0058e8080cf00f4011800b1cc10176029835f00460314010805d00ce42e40808e6080cf008c00f806700e243a2033c01f0046028401d804702a90176011911b22a200ec0238f2480a7014c00d8023008243a202bc0412151014e33280770032006c01f802300a612fc49e8b410a36010c8c8405380463f9c0b690408037010c0298057092600fc1af806708de006c28c88390269006e011801b0a3a16ac02e81d7022a000c10e806a80cf014c02b849307c211e41b487c32346010402880671e9601ec08a90e320ae09d4484407b809a438a033c839009a43ac41c8477093a122c24280230e8e050411083cf028e048c353885680a7010401f8067072a010c0298477097e006487340678086010401f80f700b7019c02d851b03e5019e00d8519051d015e1f0805706ca1f0c8d1863908e5015e02b8395008211d401f80230086014c07c86c50135015e1ca8041007e014423a884100ae014a02dc51d00b5014e885851b1fed008e02983910046019c0d4807b007a0e7a03dc02300ce06a41c8819d0046019c0d4801100a60e4404f839100f6008c03381a900a60a6c020802300ce06a40298391073e0e44029802300ce06a41088019079211e403f819b000202a46f88275055101fe01180670cca06a203dc02300ce06a400c805305da0202033c023072200b400c90e10b72013c3f491328047008c0338077805a0062011c0670046014c33280e10195019e011839100b201dc8238067009e07342f28109001617d203bc1850042019c005815680cf008c828839100b242740c2818721c5008e0118067014201dc87381e921d6004486f80531086028c02184111cca058c0f140778046019c05081e921d6004486f81cb072a0a8c0a490e31dc2179426a809d238a03dc40480ad090a06ba033c1e90cca008c008806700a601c401d8053008e013c05580eb1e3501c60e5803b0cca050487d81492245019e026805300ce013401d80530cca011c7934023804606640108071108601a2011c199004201c403b80c300220664010807703d242ec857802308f200046dc8331081a104456c81cc8047066401090b708e612740118079800236e203bc053029901c60298199004223b406540538bc6014c01e920104620734005828480db00ec8574053806a014c0a887a503b9014e01a8053003e01b4118825080db05440ee403b809a01c4036803d018a007c0138019079211e40088077003e012c0188001001219942c690fb012a3d42018c01f0061009e00c802d097e0f2409f817702be163c41381a7052a009c045803b04720d2c10d4077803e0a3c11280410cca0a641b38083068101b603b801100d901de038804d00f2012c0208019005a0f2423c80771cbe04fc7f2407980e2013400c802d079211e485380778cca21f406d406d803200b484f806d003200b409f829d029901c600c802d079201dc85580791fd204fc038849680f300641e48077005a012c8554077807a031400f8479009a01dc13a8665233200440a1916e80ef00f4062801f0cca124c7b7404d809a00f403c80c480b7146c888404d80ee016c03d808d0312073423580011b6e)) (q (ReplayFast.packedGroup 6 0x6042f7858b0d41009e012800b000a06ac0dd845c804b00840128869041d009614b802505fe001401380110b7609fc3394027804e003c01282f305fe002c00280030ce619e434086a908f2126c2c485930a820964368840d06620432013c02505e60bf409c800305fe003c33986790d5220ba012c00b122e0862010c1d50b720b6a00ec0150032013c001801d0c0e000c08e401d8006047489340198032005c001803d0192430200cc017007a0064065801d004a059c0108015001e00cc23d803d04ee16c433385eb2172022c04d90b7040601b2010c03d0196002c030401d80420072012c04f0029008600280208047011c00a40218006005401e80cb0bd637043fd801106ba065200dc0410029006600b8663000600f433290b4802f000c00a802b018e000c00b866701ad005e00b8003002a0f1400a800307d2028200bc1b5002b005c00a8019007a1d4200cc003002a07dc0058019002e199c20b8e650b7209dc15a40178006005482c803d214a16e400b910904ee105a00bc003002a416402180ec802b000c0cc802b031e001e0018199000e429485a80150266000c19e80f4800f198c003893f019622fc0428014800f000c0038019002e430433380fc800f001c00c80030082003472e40078032066433180cb000e01a200cc00311ed005e00188f7002a006433180b100d2066400b4019800600640cc8e5d216a0054000813303de370486c832d21aa045c07a4019849a000c02090a50296000c10688f6802f07bc001802b041a005c19e81f0802f005c001820d005617ac2d385b7002a000c106802b2139005e19e80030056083400a88d2800f0cf4001820d005647bc0f880030056003410681fd00ce01cc00b80072139005e10680070006234a00ac011009e005c333805d000e03f4008804f002e073433180cb0bd6026c85b8395038600d434f805f21720f5c04582010469001e008804f002e073400c81990cc6032c41c85eb001a0054045809b217242dc20080071b710066008804f0cce005a00ac3f10d3e00544a48880802f000c0e690b5002e0034001805101ce000c86082750cca032c2f5809b21aa02cc0008dc0802f000c06e4015800647bc0b986e900c60222008c003002a004400b80af20a9005e0018015003e101200ac003002200ac85090cd0cce095a008c003002a004408d801700221a3200bc04f002b000c19790fe8023000c01e84050bd609dc00892012161004600186670b724332001c015002e000c2f4810902ca02f2001c003004a004402480a280070044022801100920064001805b1279004600180150281000e0238011004a008c001802102ea080400a82491e12006c07880d51c29000e00a802504920e440018ee502ea3c4a001c0030352011c00180368047005401180250492062c011804721d2008c0128047002a09244d040258006005408c8017009207340b281fc8043005c00a8093007a000c0148015004e024a00ac03b004a00f40108015005a0e4482a8e47003600448294015807e00440268019051a009401e8017007e00440268019002a008401d8030809b00ec0108052807f0e4401d90e1072200ec012866502fd00ee01280210722028401d801f008208440088041005a00ec1008025003e028400c8021002e05d474580f1009635dc0328340807700940508665004a00f40108017007647bc729403b80220094016803d002e00ec00d91ef20f500ee01280a1003200f40108391210a083414e8406805b0094011803d005a417405080190042393c00b803f1fa60344162402d8042008c0168e71007e3fe401d8043221900ee0d98016805b010401280a1003e008401188e6804b008c00180250042015c73040258022008401280210076199400c802d0006005c065815101a2101a01dc003072201dc850402580060094857402d802e000c013802990720732013c01707860452012c0031cae006c0d44021802e059400b85b10002002401091e902d5008602a8016800700b400b80210052000a010c025002e04f408a40178076016400b86af004e0664010804d01b501760238066809b013c0354027807601c406240178076005c0268059004e0174444802321720044857801b00f9017603a8059004e005c01d804d00ba36e203ac07900b2005c01d804d0046004403a90ae80f300ec1af839701ee005c011817d02f501ae02c8027002e00ec026909d00bb1c4c010405980b2005c011817c80b3005c01d804d0142004486f839100b2008c00f805d1b8e05ec09d405d802e00ec02680a10022000402e4027802e00ec026802700d60284094406b804e00ec0358017009a04aa013c03b00d6005c026802300f642e485d801b1cae009c0e683d90822113c03c4027802e00ec026807b00d6008c85c801b00e20d7c1c8815100fa009c09280a5119501f60008e5680f70d7c00b803b009a028402e8071018a007c011817d01f204d409d80011b8d01de01190a9213e006c72a4071807a01ac00b803b009a008c85c8011215e006c036c00b1cad01ae01d8021002e008c8fc807d022205e202ec01700760134029c02321d2437c00d8e648077017400b803b0b5e008c1c8802d00321a9c0279133112205e40cb80f9004a12dc255848b00a611bc16f405d80760e44016801921c1014e0838856807706a400c8027927a) (ReplayFast.packedGroup 4 0xa8003001e0004020800d00710006002800b002a000c0078007001200040e480130022005c3328047045e0cfc2bf8f2309821dec0258fbb03720782004c0150006003c02080090071004e00a8003001e005c00c80130e390066005800f0006001400b80fb00de001c001800f000a16dc00b8887098a00040e483ef000a002c00380150006003c00b84c100263dac02080091d3d00060078003000e0054000801702ea37f2000c001001e000c0a740178cce002a009c6650015003e003801f0009002e00380a10029001e00580070009002e00580030055002e0cc8005800a004c00b4005800a005c0118015001e002c02083b4801f000c00d800b1c1d001600e80170032008400580051372000c00a80f3000616e4007808f0dda09dc35483df093600541a5810b03f1001600282790b7224544e74005804200140ec81ab15f208cc10787d1005d001614b8027000a002c1918025035606ec01481d3037a0584140802d001e000c019803107dd00ce333866300623e92016c1ab038e002c007802d00060014086800f00630b3400182a50dda1aa41ef881d060500b6016803101fe1b8c4de80e28063005402080991c3609dc116402d802a013c0208e7f1d2a09dc3328ea08053))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30233 : (runProg 6 (evenMask 217) (s30233,get4 s30233 0) p30233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h85 h89 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s30233 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3763,(R Z7435 u89 89),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1102,Z5263,Z1102,Z1102⟩,⟨Z1969,Z6042,Z1969,Z1969⟩,⟨Z2764,Z6873,Z2764,Z2764⟩⟩,⟨⟨Z309,Z4804,Z7533,Z309⟩,⟨Z1360,Z5409,Z1360,Z1360⟩,⟨(R Z2159 u58 58),Z6264,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u123 Z3032 123),(R Z6987 u89 89),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z588,Z4998,(R Z7654 u85 85),Z588⟩,⟨(R u96 Z1561 96),Z5583,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2320,(R Z6472 u85 85),Z2320,Z2320⟩,⟨(R u123 Z3249 123),Z7129,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z773,Z5131,Z7786,Z773⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5813,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6740,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,Z7316,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3832,Z7455,(R (R Z163 u2 2) u3 3)⟩,⟨Z1152,Z5294,Z1152,Z1152⟩,⟨Z2004,Z6078,Z2004,Z2004⟩,⟨Z2807,Z6918,Z2807,Z2807⟩⟩,⟨⟨Z372,Z4865,(R Z7569 u85 85),Z372⟩,⟨(R u32 Z1425 32),Z5463,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,Z6320,Z2202,Z2202⟩,⟨(R (R Z3075 u58 58) u59 59),Z7026,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R u5 Z627 5),Z5035,(R Z7681 u85 85),(R u5 Z627 5)⟩,⟨(R u96 Z1603 96),Z5683,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,Z6534,Z2342,Z2342⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5160,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1846,Z5841,Z1846,Z1846⟩,⟨(R u112 Z2485 112),Z6786,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3555,(R Z7346 u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3878,Z7482,(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z1200 u85 85),Z5330,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2028,Z6132,Z2028,Z2028⟩,⟨Z2839,Z6942,Z2839,Z2839⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4916,Z7590,(R (R Z483 u2 2) u9 9)⟩,⟨Z1480,Z5521,Z1480,Z1480⟩,⟨(R u123 Z2232 123),Z6384,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3121,Z7076,Z3121,Z3121⟩⟩,⟨⟨Z677,Z5065,(R Z7706 u89 89),Z677⟩,⟨(R u96 Z1644 96),Z5728,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),Z6588,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,(R Z7216 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5189,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1870,Z5887,Z1870,Z1870⟩,⟨Z2646,Z6811,Z2646,Z2646⟩,⟨Z3632,Z7394,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z263,Z4754,(R Z7511 u85 85),Z263⟩,⟨(R u96 Z1242 96),Z5375,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z6198,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2892,Z6966,Z2892,Z2892⟩⟩,⟨⟨Z531,Z4950,(R (R Z7634 u85 85) u89 89),Z531⟩,⟨(R u32 Z1522 32),Z5558,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),(R (R Z6449 u85 85) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3180 u58 58),(R (R Z7107 u85 85) u89 89),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z724,Z5095,Z7743,Z724⟩,⟨Z1723,Z5758,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z6670,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7257,Z3437,Z3437⟩⟩,⟨⟨Z1024,Z5230,Z1024,Z1024⟩,⟨Z1943,Z5994,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6833 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3680,Z7415,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3799,(R Z7439 u89 89),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1121,Z5267,Z1121,Z1121⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨Z2774,(R Z6889 u85 85),Z2774,Z2774⟩⟩,⟨⟨Z346,Z4839,Z7540,Z346⟩,⟨(R Z1383 u59 59),Z5414,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2167,Z6276,Z2167,Z2167⟩,⟨(R u123 Z3042 123),Z6994,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z595,Z5007,(R Z7660 u85 85),Z595⟩,⟨(R u32 Z1574 32),Z5603,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,(R Z6489 u85 85),Z2329,Z2329⟩,⟨Z3264,Z7136,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5137,Z7799,(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1812 u97 97),Z5817,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2472 112),(R Z6752 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3501,Z7328,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3860,Z7461,(R u66 Z179 66)⟩,⟨Z1164,Z5301,Z1164,Z1164⟩,⟨Z2013,Z6100,Z2013,Z2013⟩,⟨Z2818,Z6924,Z2818,Z2818⟩⟩,⟨⟨Z379,Z4876,(R Z7573 u85 85),Z379⟩,⟨(R u32 Z1432 32),Z5478,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,Z6348,Z2217,Z2217⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7041 u85 85),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z634,Z5046,(R Z7690 u89 89),Z634⟩,⟨(R u96 Z1607 96),Z5691,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2346,Z6542,Z2346,Z2346⟩,⟨Z3337,Z7166,Z3337,Z3337⟩⟩,⟨⟨(R u66 Z926 66),Z5170,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1851,Z5859,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z6795 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z7361,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3882,Z7491,(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1210 32),Z5337,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6156,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2864,(R Z6948 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z498,Z4926,Z7596,Z498⟩,⟨Z1485,Z5530,Z1485,Z1485⟩,⟨(R u48 Z2243 48),(R Z6402 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3145,(R Z7083 u85 85),Z3145,Z3145⟩⟩,⟨⟨Z692,Z5069,(R Z7712 u89 89),Z692⟩,⟨(R u96 Z1648 96),Z5738,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),Z6602,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,(R Z7229 u85 85),Z3417,Z3417⟩⟩,⟨⟨Z992,Z5197,Z992,Z992⟩,⟨Z1900,Z5956,Z1900,Z1900⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6819 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3639,Z7401,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4763,(R Z7515 u89 89),(R u66 Z286 66)⟩,⟨Z1250,Z5389,Z1250,Z1250⟩,⟨(R u112 Z2076 112),Z6212,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2984 122),(R Z6973 u85 85),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4957,(R (R Z7638 u85 85) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5564,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R Z6454 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u122 Z3189 122),(R Z7111 u85 85),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z738,Z5105,Z7750,Z738⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5765,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6688,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,Z7271,Z3454,Z3454⟩⟩,⟨⟨Z1031,Z5237,Z1031,Z1031⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z6840,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,Z7419,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3821,Z7445,(R u66 (R u65 Z70 65) 66)⟩,⟨Z1140,Z5280,Z1140,Z1140⟩,⟨Z1989,(R Z6058 u89 89),Z1989,Z1989⟩,⟨(R Z2781 u114 114),Z6895,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z350 u69 69),Z4854,Z7547,(R Z350 u69 69)⟩,⟨Z1403,Z5423,Z1403,Z1403⟩,⟨Z2171,(R Z6302 u85 85),Z2171,Z2171⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7008,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z614,Z5015,(R Z7666 u85 85),Z614⟩,⟨(R u32 Z1579 32),Z5649,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,(R Z6502 u89 89),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7140,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5143,Z7811,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5830,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),Z6771,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,(R Z7335 u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3864,Z7467,(R u66 Z183 66)⟩,⟨Z1180,Z5305,Z1180,Z1180⟩,⟨Z2018,Z6114,Z2018,Z2018⟩,⟨Z2822,(R Z6934 u85 85),Z2822,Z2822⟩⟩,⟨⟨Z403,Z4904,(R Z7579 u89 89),Z403⟩,⟨(R u96 Z1446 96),Z5487,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,(R Z6356 u85 85),Z2224,Z2224⟩,⟨(R u57 Z3106 57),(R Z7057 u89 89),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z660,Z5057,(R Z7696 u89 89),Z660⟩,⟨(R u32 Z1632 32),Z5704,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2351 48),Z6554,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,Z7188,Z3352,Z3352⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5178,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1858,Z5865,Z1858,Z1858⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6799,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3613,Z7370,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3886,(R (R Z7501 u85 85) u89 89),Z247⟩,⟨(R u32 Z1219 32),Z5357,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z6174,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2869,Z6955,Z2869,Z2869⟩⟩,⟨⟨(R u66 Z503 66),Z4931,Z7605,(R u66 Z503 66)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5539,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),Z6412,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3154 u121 121),Z7088,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z697,Z5074,(R Z7718 u89 89),Z697⟩,⟨(R u96 Z1652 96),Z5745,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6612,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,(R Z7237 u85 85),Z3424,Z3424⟩⟩,⟨⟨Z1015,Z5203,Z1015,Z1015⟩,⟨(R (R Z1920 u69 69) u97 97),Z5966,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2672,(R Z6823 u85 85),Z2672,Z2672⟩,⟨Z3645,Z7405,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4774,(R Z7521 u89 89),(R u66 Z292 66)⟩,⟨Z1307,Z5394,Z1307,Z1307⟩,⟨(R (R Z2130 u97 97) u121 121),Z6236,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z6977 u85 85),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z557,Z4972,(R Z7644 u85 85),Z557⟩,⟨(R u96 Z1546 96),Z5571,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R Z6460 u85 85),Z2305,Z2305⟩,⟨(R u122 Z3201 122),(R Z7118 u89 89),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z747,Z5110,Z7769,Z747⟩,⟨(R u66 Z1756 66),Z5779,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2432 112),(R Z6720 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7293,Z3462,Z3462⟩⟩,⟨⟨Z1039,Z5250,Z1039,Z1039⟩,⟨Z1956,Z6014,Z1956,Z1956⟩,⟨Z2749,Z6855,Z2749,Z2749⟩,⟨Z3724,(R Z7425 u85 85),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3828,Z7449,Z158⟩,⟨(R Z1145 u85 85),Z5290,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1996,Z6070,Z1996,Z1996⟩,⟨Z2787,(R Z6905 u85 85),Z2787,Z2787⟩⟩,⟨⟨Z357,Z4861,Z7560,Z357⟩,⟨(R Z1407 u89 89),Z5436,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u122 Z2182 122),Z6310,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7016,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R u5 Z620 5),Z5028,(R Z7672 u85 85),(R u5 Z620 5)⟩,⟨(R u96 Z1599 96),Z5670,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,(R Z6512 u89 89),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7148,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z883,Z5147,Z7839,Z883⟩,⟨Z1828,Z5834,Z1828,Z1828⟩,⟨(R u112 Z2481 112),(R Z6782 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3531,(R Z7339 u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z187,Z3874,Z7473,Z187⟩,⟨(R Z1196 u85 85),Z5312,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2023,(R Z6124 u85 85),Z2023,Z2023⟩,⟨Z2834,Z6938,Z2834,Z2834⟩⟩,⟨⟨Z472,Z4910,(R Z7583 u89 89),Z472⟩,⟨(R u96 Z1458 96),Z5505,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,Z6370,Z2228,Z2228⟩,⟨(R u57 Z3112 57),Z7072,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5061,(R Z7700 u89 89),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1638 32),Z5716,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2361 48),Z6574,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,Z7194,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5183,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1866,Z5870,Z1866,Z1866⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6807 u89 89),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3617,Z7376,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4743,(R Z7505 u85 85),(R u5 Z256 5)⟩,⟨(R u96 Z1235 96),Z5371,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R Z6186 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2887,Z6961,Z2887,Z2887⟩⟩,⟨⟨Z512,Z4940,Z7614,Z512⟩,⟨(R (R Z1517 u85 85) u89 89),Z5547,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z6428,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,Z7097,Z3166,Z3166⟩⟩,⟨⟨Z719,Z5083,(R Z7729 u89 89),Z719⟩,⟨(R u96 Z1656 96),Z5750,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6636,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,(R Z7242 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z1019,Z5221,Z1019,Z1019⟩,⟨Z1930,(R Z5982 u85 85),Z1930,Z1930⟩,⟨(R Z2676 u114 114),(R Z6829 u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3658,(R Z7411 u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4785,Z7527,(R u5 Z302 5)⟩,⟨(R u122 Z1351 122),Z5402,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2136,(R Z6246 u85 85),Z2136,Z2136⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z6983 u89 89),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z563 u67 67),Z4992,(R Z7648 u85 85),(R Z563 u67 67)⟩,⟨(R u96 Z1557 96),Z5579,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z6464 u85 85),Z2313,Z2313⟩,⟨(R Z3234 u59 59),(R Z7122 u89 89),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z763,Z5117,Z7776,Z763⟩,⟨(R (R Z1786 u33 33) u51 51),Z5788,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6733,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,Z7306,Z3488,Z3488⟩⟩,⟨⟨(R u5 Z1050 5),Z5257,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1960,Z6034,Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),Z6862,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3759,(R Z7429 u85 85),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3764,(R Z7436 u89 89),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1105,Z5264,Z1105,Z1105⟩,⟨Z1970,Z6044,Z1970,Z1970⟩,⟨Z2768,Z6877,Z2768,Z2768⟩⟩,⟨⟨Z310,Z4812,Z7535,Z310⟩,⟨Z1363,Z5410,Z1363,Z1363⟩,⟨(R Z2162 u58 58),Z6270,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 Z3033 123),(R Z6988 u89 89),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z590,Z5000,(R Z7655 u85 85),Z590⟩,⟨Z1570,Z5585,Z1570,Z1570⟩,⟨Z2326,(R Z6474 u85 85),Z2326,Z2326⟩,⟨(R u123 Z3250 123),Z7130,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z774,Z5132,Z7790,Z774⟩,⟨Z1796,Z5814,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z6741,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3496,Z7319,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3854,Z7456,(R (R Z164 u2 2) u3 3)⟩,⟨Z1160,Z5296,Z1160,Z1160⟩,⟨Z2006,Z6080,Z2006,Z2006⟩,⟨(R (R Z2810 u51 51) u53 53),Z6919,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z374,Z4866,(R Z7570 u85 85),Z374⟩,⟨(R u32 Z1426 32),Z5464,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6324,Z2204,Z2204⟩,⟨(R Z3077 u59 59),Z7030,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z628,Z5036,(R Z7684 u85 85),Z628⟩,⟨(R u96 Z1604 96),Z5685,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,Z6536,Z2343,Z2343⟩,⟨Z3331,Z7157,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5164,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z5849,Z1847,Z1847⟩,⟨(R u112 Z2487 112),Z6787,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3559,(R Z7347 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3879,Z7485,(R u5 (R u1 Z201 1) 5)⟩,⟨Z1201,Z5331,Z1201,Z1201⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨Z2840,Z6945,Z2840,Z2840⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4920,Z7591,(R (R Z484 u2 2) u9 9)⟩,⟨Z1482,Z5524,Z1482,Z1482⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨Z3133,Z7078,Z3133,Z3133⟩⟩,⟨⟨Z678,Z5066,(R Z7707 u89 89),Z678⟩,⟨(R u96 Z1645 96),Z5730,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),Z6598,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,Z7220,Z3399,Z3399⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5192,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1871,Z5930,Z1871,Z1871⟩,⟨Z2647,Z6814,Z2647,Z2647⟩,⟨Z3633,Z7398,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z267,Z4757,(R Z7512 u89 89),Z267⟩,⟨(R u96 Z1244 96),Z5377,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6202,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6970,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4951,(R (R Z7635 u85 85) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5559,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R (R Z6450 u85 85) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3181 u58 58),(R Z7108 u85 85),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z735,Z5097,Z7747,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),Z5759,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6672,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7264,Z3439,Z3439⟩⟩,⟨⟨Z1025,Z5233,Z1025,Z1025⟩,⟨Z1946,Z5996,Z1946,Z1946⟩,⟨(R u113 Z2712 113),(R Z6834 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3684,Z7416,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3800,(R Z7440 u89 89),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1134,Z5271,Z1134,Z1134⟩,⟨Z1976,(R Z6053 u85 85),Z1976,Z1976⟩,⟨Z2775,(R Z6890 u89 89),Z2775,Z2775⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4842,Z7542,(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1385 u59 59),Z5415,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u122 Z2168 122),Z6290,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u123 Z3043 123),Z7000,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z601,Z5011,(R Z7661 u85 85),Z601⟩,⟨(R u32 Z1575 32),Z5610,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,(R Z6490 u85 85),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7137,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5140,Z7802,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5826,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z6756,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3505,(R (R Z7332 u85 85) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3861,Z7462,(R u66 Z180 66)⟩,⟨Z1167,Z5302,Z1167,Z1167⟩,⟨Z2014,Z6102,Z2014,Z2014⟩,⟨Z2819,Z6931,Z2819,Z2819⟩⟩,⟨⟨Z380,Z4888,(R Z7574 u85 85),Z380⟩,⟨(R u96 Z1440 96),Z5479,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2218 123),Z6352,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3086 123),(R Z7042 u89 89),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u5 Z638 5),Z5047,(R Z7691 u89 89),(R u5 Z638 5)⟩,⟨(R u32 Z1627 32),Z5692,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2347,Z6546,Z2347,Z2347⟩,⟨Z3339,(R Z7176 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5172,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1852,Z5862,Z1852,Z1852⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6796,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3572,Z7362,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3883,Z7492,(R u5 (R u1 Z211 1) 5)⟩,⟨(R u32 Z1215 32),Z5338,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z6166,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,Z6951,Z2865,Z2865⟩⟩,⟨⟨(R u66 Z499 66),Z4927,Z7597,(R u66 Z499 66)⟩,⟨Z1486,Z5534,Z1486,Z1486⟩,⟨(R u48 Z2248 48),(R Z6404 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3151,(R Z7084 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z693,Z5070,(R Z7713 u89 89),Z693⟩,⟨(R u96 Z1649 96),Z5742,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),Z6603,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3418,(R Z7230 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z993,Z5198,Z993,Z993⟩,⟨Z1905,Z5958,Z1905,Z1905⟩,⟨Z2659,(R Z6820 u85 85),Z2659,Z2659⟩,⟨Z3641,Z7402,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z287,Z4767,(R Z7516 u89 89),Z287⟩,⟨(R u57 Z1258 57),Z5390,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2083,Z6216,Z2083,Z2083⟩,⟨(R u122 Z2985 122),(R Z6974 u85 85),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z544,Z4959,(R (R Z7639 u85 85) u89 89),Z544⟩,⟨(R u32 Z1533 32),Z5565,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R Z6456 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u122 Z3190 122),(R Z7112 u85 85),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z739,Z5107,Z7753,Z739⟩,⟨Z1749,Z5767,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z6700,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3455,Z7277,Z3455,Z3455⟩⟩,⟨⟨Z1036,Z5242,Z1036,Z1036⟩,⟨Z1953,Z6004,Z1953,Z1953⟩,⟨(R u113 Z2724 113),Z6842,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3715,Z7422,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3823,Z7446,(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1142 u85 85),Z5285,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1990,Z6062,Z1990,Z1990⟩,⟨(R Z2782 u114 114),Z6897,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4858,Z7548,(R (R Z352 u67 67) u69 69)⟩,⟨(R u123 Z1404 123),Z5427,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u122 Z2172 122),(R Z6304 u85 85),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7009,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z616,Z5016,(R Z7667 u85 85),Z616⟩,⟨(R u32 Z1580 32),Z5652,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,(R Z6504 u89 89),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7144,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5144,Z7822,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z5831,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z6778,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3512,(R Z7336 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z184,Z3866,Z7468,Z184⟩,⟨Z1191,Z5306,Z1191,Z1191⟩,⟨Z2019,Z6118,Z2019,Z2019⟩,⟨Z2823,(R Z6935 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z405,Z4906,(R Z7580 u89 89),Z405⟩,⟨(R u96 Z1450 96),Z5493,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2225 123),Z6362,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3108,Z7060,Z3108,Z3108⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5058,(R Z7697 u89 89),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),Z5706,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),Z6556,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3357,(R Z7190 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5179,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1860,Z5866,Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,Z7371,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4734,(R Z7502 u85 85),(R u5 Z249 5)⟩,⟨(R u32 Z1221 32),Z5361,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6178,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2870,Z6958,Z2870,Z2870⟩⟩,⟨⟨Z504,Z4932,Z7611,Z504⟩,⟨(R (R Z1514 u85 85) u89 89),Z5540,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3156 u121 121),Z7094,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z702,Z5078,(R Z7719 u89 89),Z702⟩,⟨(R u96 Z1653 96),Z5746,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6616,Z2401,Z2401⟩,⟨Z3425,(R Z7238 u89 89),Z3425,Z3425⟩⟩,⟨⟨Z1016,Z5206,Z1016,Z1016⟩,⟨(R (R Z1922 u69 69) u97 97),Z5970,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2673,(R Z6824 u85 85),Z2673,Z2673⟩,⟨Z3647,Z7406,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z293,Z4777,Z7523,Z293⟩,⟨Z1312,Z5395,Z1312,Z1312⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6238,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z6978 u85 85),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4973,(R Z7645 u85 85),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z5575,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,(R Z6461 u85 85),Z2308,Z2308⟩,⟨(R u122 Z3202 122),(R Z7119 u89 89),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z748,Z5113,Z7770,Z748⟩,⟨(R (R Z1759 u97 97) u114 114),Z5784,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2433 112),Z6723,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,(R Z7295 u85 85),Z3463,Z3463⟩⟩,⟨⟨Z1040,Z5251,Z1040,Z1040⟩,⟨Z1957,Z6026,Z1957,Z1957⟩,⟨Z2750,Z6856,Z2750,Z2750⟩,⟨Z3733,(R Z7426 u85 85),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3829,Z7452,Z159⟩,⟨(R Z1146 u85 85),Z5291,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1997,Z6072,Z1997,Z1997⟩,⟨Z2795,(R Z6906 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z359,Z4862,Z7563,Z359⟩,⟨(R u32 Z1418 32),Z5453,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2184,Z6314,Z2184,Z2184⟩,⟨Z3052,Z7017,Z3052,Z3052⟩⟩,⟨⟨Z621,Z5030,(R Z7673 u85 85),Z621⟩,⟨(R u96 Z1600 96),Z5671,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,(R Z6516 u89 89),Z2339,Z2339⟩,⟨Z3318,Z7151,Z3318,Z3318⟩⟩,⟨⟨Z894,Z5148,Z894,Z894⟩,⟨Z1834,Z5836,Z1834,Z1834⟩,⟨(R u112 Z2482 112),Z6783,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3533,(R Z7342 u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3875,Z7474,(R Z192 u67 67)⟩,⟨(R Z1197 u85 85),Z5313,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2024,(R Z6126 u89 89),Z2024,Z2024⟩,⟨Z2835,Z6939,Z2835,Z2835⟩⟩,⟨⟨Z475,Z4911,(R Z7584 u89 89),Z475⟩,⟨Z1466,Z5506,Z1466,Z1466⟩,⟨(R u123 Z2229 123),Z6372,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3115,Z7073,Z3115,Z3115⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5062,(R Z7701 u89 89),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1640 32),Z5720,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2362 48),Z6578,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,Z7201,Z3393,Z3393⟩⟩,⟨⟨Z967,Z5184,Z967,Z967⟩,⟨Z1867,Z5871,Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6808,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3618,Z7382,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z4744,(R Z7506 u85 85),(R u5 Z257 5)⟩,⟨(R u96 Z1236 96),Z5372,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6188 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2888,Z6963,Z2888,Z2888⟩⟩,⟨⟨Z518,Z4942,Z7617,Z518⟩,⟨(R (R Z1518 u85 85) u89 89),Z5548,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6432,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,Z7099,Z3167,Z3167⟩⟩,⟨⟨Z720,Z5087,Z7740,Z720⟩,⟨(R u96 Z1657 96),Z5751,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6652,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R Z7247 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z1021,Z5224,Z1021,Z1021⟩,⟨Z1931,(R Z5986 u89 89),Z1931,Z1931⟩,⟨(R Z2677 u114 114),(R Z6830 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3672,(R Z7412 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z4789,Z7530,(R u5 Z303 5)⟩,⟨(R u122 Z1352 122),Z5406,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2145,(R Z6248 u85 85),Z2145,Z2145⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6984 u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4994,(R Z7651 u85 85),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z5580,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,(R Z6465 u85 85),Z2314,Z2314⟩,⟨Z3235,(R Z7123 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z764,Z5122,Z7777,Z764⟩,⟨(R (R Z1787 u3 3) u33 33),Z5808,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2456 48),Z6734,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3489,Z7310,Z3489,Z3489⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5260,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,⟨(R (R Z2757 u50 50) u53 53),Z6863,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3760,(R Z7430 u85 85),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3793,(R Z7437 u89 89),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1114,Z5265,Z1114,Z1114⟩,⟨Z1971,Z6046,Z1971,Z1971⟩,⟨Z2769,Z6885,Z2769,Z2769⟩⟩,⟨⟨Z320,Z4819,Z7538,Z320⟩,⟨Z1372,Z5411,Z1372,Z1372⟩,⟨(R u122 Z2165 122),Z6272,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 Z3034 123),(R Z6991 u89 89),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z591,Z5001,(R Z7656 u85 85),Z591⟩,⟨Z1572,Z5586,Z1572,Z1572⟩,⟨Z2327,(R Z6476 u85 85),Z2327,Z2327⟩,⟨Z3252,Z7132,Z3252,Z3252⟩⟩,⟨⟨Z775,Z5133,Z7797,Z775⟩,⟨Z1797,Z5815,Z1797,Z1797⟩,⟨(R u48 Z2465 48),Z6742,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3498,(R Z7320 u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3858,Z7457,(R (R Z165 u2 2) u3 3)⟩,⟨Z1161,Z5298,Z1161,Z1161⟩,⟨Z2007,Z6084,Z2007,Z2007⟩,⟨Z2815,(R Z6920 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z377,Z4867,(R Z7571 u85 85),Z377⟩,⟨(R u32 Z1430 32),Z5476,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2212 u59 59),Z6328,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3078 u58 58),Z7038,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u5 Z632 5),Z5041,(R Z7688 u89 89),(R u5 Z632 5)⟩,⟨(R u96 Z1605 96),Z5686,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2344,Z6538,Z2344,Z2344⟩,⟨Z3333,Z7158,Z3333,Z3333⟩⟩,⟨⟨Z920,Z5166,Z920,Z920⟩,⟨Z1848,Z5850,Z1848,Z1848⟩,⟨(R u113 Z2511 113),Z6792,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3560,(R Z7352 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3880,(R Z7489 u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1206 32),Z5333,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z6140,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2841,Z6946,Z2841,Z2841⟩⟩,⟨⟨(R u66 Z496 66),Z4921,Z7592,(R u66 Z496 66)⟩,⟨Z1483,Z5525,Z1483,Z1483⟩,⟨(R u123 Z2235 123),Z6398,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3139,Z7081,Z3139,Z3139⟩⟩,⟨⟨Z679,Z5067,(R Z7708 u89 89),Z679⟩,⟨(R u96 Z1646 96),Z5731,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),Z6600,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,(R (R Z7227 u85 85) u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5194,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u5 Z1875 5),Z5951,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2648,Z6817,Z2648,Z2648⟩,⟨Z3635,(R Z7399 u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4758,(R Z7513 u89 89),(R Z273 u2 2)⟩,⟨(R u96 Z1245 96),Z5378,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6206,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z6971 u85 85) u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4953,(R (R Z7636 u85 85) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5562,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R (R Z6452 u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3182,(R Z7109 u85 85),Z3182,Z3182⟩⟩,⟨⟨Z736,Z5101,Z7748,Z736⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5760,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6676,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,Z7265,Z3451,Z3451⟩⟩,⟨⟨Z1028,Z5234,Z1028,Z1028⟩,⟨Z1948,Z5998,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z6835 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3699,Z7417,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3811,(R Z7443 u89 89),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1137,Z5272,Z1137,Z1137⟩,⟨Z1977,(R Z6054 u85 85),Z1977,Z1977⟩,⟨Z2776,Z6893,Z2776,Z2776⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4847,Z7545,(R (R Z348 u67 67) u69 69)⟩,⟨Z1394,Z5417,Z1394,Z1394⟩,⟨Z2169,Z6292,Z2169,Z2169⟩,⟨(R u123 Z3044 123),Z7001,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z612,Z5012,(R Z7662 u85 85),Z612⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,(R Z6492 u85 85),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7138,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5141,Z7804,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5827,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),Z6763,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,(R Z7333 u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3862,Z7463,(R u66 Z181 66)⟩,⟨Z1168,Z5303,Z1168,Z1168⟩,⟨Z2015,Z6110,Z2015,Z2015⟩,⟨Z2820,Z6932,Z2820,Z2820⟩⟩,⟨⟨Z383,Z4900,(R Z7577 u85 85),Z383⟩,⟨(R u96 Z1444 96),Z5480,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R Z6353 u85 85),Z2219,Z2219⟩,⟨(R u122 Z3092 122),Z7045,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z648,Z5053,(R Z7692 u89 89),Z648⟩,⟨(R u32 Z1628 32),Z5697,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z6548,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,Z7180,Z3341,Z3341⟩⟩,⟨⟨Z936,Z5173,Z936,Z936⟩,⟨Z1854,Z5863,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,Z7366,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3884,Z7494,(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1216 32),Z5342,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z6168,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,Z6952,Z2866,Z2866⟩⟩,⟨⟨(R u66 Z500 66),Z4929,Z7598,(R u66 Z500 66)⟩,⟨Z1502,Z5537,Z1502,Z1502⟩,⟨(R u48 Z2249 48),(R Z6408 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u121 121),Z7085,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z694,Z5071,(R Z7714 u89 89),Z694⟩,⟨(R u96 Z1650 96),Z5743,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),Z6604,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3420,(R Z7231 u85 85),Z3420,Z3420⟩⟩,⟨⟨Z999,Z5201,Z999,Z999⟩,⟨Z1911,Z5962,Z1911,Z1911⟩,⟨Z2664,(R Z6821 u85 85),Z2664,Z2664⟩,⟨Z3642,Z7403,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z4768,(R Z7517 u89 89),Z289⟩,⟨(R u57 Z1267 57),Z5391,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6218,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 Z2988 122),(R Z6975 u85 85),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z545,Z4969,(R (R Z7642 u85 85) u89 89),Z545⟩,⟨(R u32 Z1534 32),Z5566,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,(R Z6457 u85 85),Z2292,Z2292⟩,⟨(R u122 Z3191 122),(R Z7114 u85 85),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z740,Z5108,Z7762,Z740⟩,⟨(R u66 Z1751 66),Z5773,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2430 112),Z6716,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,Z7282,Z3456,Z3456⟩⟩,⟨⟨Z1037,Z5247,Z1037,Z1037⟩,⟨Z1954,Z6008,Z1954,Z1954⟩,⟨Z2734,Z6847,Z2734,Z2734⟩,⟨Z3716,(R (R Z7423 u85 85) u89 89),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3826,Z7447,(R u66 Z87 66)⟩,⟨(R Z1143 u85 85),Z5286,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1992,Z6064,Z1992,Z1992⟩,⟨(R Z2785 u114 114),Z6900,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z353,Z4859,Z7551,Z353⟩,⟨(R u123 Z1405 123),Z5429,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u122 Z2176 122),(R Z6306 u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7010,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z617,Z5017,(R Z7668 u85 85),Z617⟩,⟨(R u32 Z1581 32),Z5658,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R Z6508 u89 89),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7145,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5145,Z7826,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z5832,Z1821,Z1821⟩,⟨(R u112 Z2479 112),Z6779,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3521,(R Z7337 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z185,Z3868,Z7469,Z185⟩,⟨Z1193,Z5308,Z1193,Z1193⟩,⟨Z2021,Z6120,Z2021,Z2021⟩,⟨Z2831,Z6936,Z2831,Z2831⟩⟩,⟨⟨Z459,Z4907,(R Z7581 u89 89),Z459⟩,⟨(R u96 Z1452 96),Z5502,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z6366,Z2226,Z2226⟩,⟨Z3109,(R Z7070 u85 85),Z3109,Z3109⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5059,(R Z7698 u89 89),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1635 32),Z5707,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2359 48),Z6568,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3359,Z7192,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5181,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1863,Z5867,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6805,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3615,Z7372,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4737,(R Z7503 u85 85),(R u5 Z250 5)⟩,⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z6180,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2878,(R Z6959 u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u66 Z505 66),Z4933,Z7612,(R u66 Z505 66)⟩,⟨(R Z1515 u89 89),Z5541,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2259 48),Z6416,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3157 u121 121),(R Z7095 u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z706,Z5081,(R Z7722 u89 89),Z706⟩,⟨(R u96 Z1654 96),Z5748,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6628,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,(R Z7240 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z1017,Z5211,Z1017,Z1017⟩,⟨(R (R Z1923 u69 69) u97 97),Z5974,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2674,(R Z6825 u85 85),Z2674,Z2674⟩,⟨Z3649,Z7407,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4779,Z7524,(R Z297 u69 69)⟩,⟨Z1315,Z5396,Z1315,Z1315⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6242,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6981 u85 85),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4975,(R Z7646 u85 85),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5576,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,(R Z6462 u85 85),Z2311,Z2311⟩,⟨Z3208,(R Z7120 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z749,Z5114,Z7771,Z749⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6724,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,Z7298,Z3465,Z3465⟩⟩,⟨⟨Z1041,Z5253,Z1041,Z1041⟩,⟨Z1958,Z6028,Z1958,Z1958⟩,⟨Z2754,Z6857,Z2754,Z2754⟩,⟨Z3756,(R Z7427 u85 85),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3830,Z7453,Z161⟩,⟨Z1147,Z5292,Z1147,Z1147⟩,⟨Z1999,Z6074,Z1999,Z1999⟩,⟨Z2796,Z6909,Z2796,Z2796⟩⟩,⟨⟨Z360,Z4863,(R (R Z7567 u85 85) u89 89),Z360⟩,⟨(R u32 Z1419 32),Z5455,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z6317,Z2189,Z2189⟩,⟨(R (R Z3073 u58 58) u59 59),Z7018,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z622,Z5032,(R Z7674 u85 85),Z622⟩,⟨(R u96 Z1601 96),Z5679,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,(R Z6520 u89 89),Z2340,Z2340⟩,⟨Z3322,Z7152,Z3322,Z3322⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5151,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1844,Z5837,Z1844,Z1844⟩,⟨(R u112 Z2483 112),Z6784,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3534,(R Z7343 u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3876,Z7478,(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1198 u85 85),Z5318,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2025,(R Z6128 u89 89),Z2025,Z2025⟩,⟨Z2837,Z6940,Z2837,Z2837⟩⟩,⟨⟨Z478,Z4913,(R Z7587 u89 89),Z478⟩,⟨Z1472,Z5508,Z1472,Z1472⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R u57 Z3117 57),Z7074,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z671,Z5063,(R Z7704 u89 89),Z671⟩,⟨(R u32 Z1642 32),Z5724,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2363 48),Z6580,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,Z7214,Z3394,Z3394⟩⟩,⟨⟨Z971,Z5185,Z971,Z971⟩,⟨Z1868,Z5872,Z1868,Z1868⟩,⟨Z2628,Z6809,Z2628,Z2628⟩,⟨Z3619,Z7387,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z261,Z4750,(R Z7507 u85 85),Z261⟩,⟨(R u96 Z1238 96),Z5373,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6194,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2890,Z6964,Z2890,Z2890⟩⟩,⟨⟨Z519,Z4945,Z7619,Z519⟩,⟨(R u32 Z1520 32),Z5550,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z6436,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3168,Z7100,Z3168,Z3168⟩⟩,⟨⟨Z721,Z5089,Z7741,Z721⟩,⟨(R u96 Z1658 96),Z5752,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z6656,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,Z7249,Z3433,Z3433⟩⟩,⟨⟨Z1022,Z5225,Z1022,Z1022⟩,⟨Z1934,Z5990,Z1934,Z1934⟩,⟨(R Z2678 u114 114),(R Z6831 u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3675,Z7413,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z4792,Z7531,(R u5 Z304 5)⟩,⟨(R u122 Z1353 122),Z5407,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2151,(R Z6250 u89 89),Z2151,Z2151⟩,⟨(R u123 Z3030 123),(R Z6985 u89 89),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z565,Z4995,(R Z7652 u85 85),Z565⟩,⟨(R u96 Z1559 96),Z5581,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,(R Z6466 u85 85),Z2315,Z2315⟩,⟨(R Z3236 u59 59),(R Z7127 u89 89),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z765,Z5127,Z7778,Z765⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5810,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6736 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,Z7312,Z3491,Z3491⟩⟩,⟨⟨Z1095,Z5261,Z1095,Z1095⟩,⟨Z1966,Z6038,Z1966,Z1966⟩,⟨(R (R Z2759 u50 50) u53 53),Z6868,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3761,(R Z7433 u85 85),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3794,(R Z7438 u89 89),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1119,Z5266,Z1119,Z1119⟩,⟨Z1972,Z6048,Z1972,Z1972⟩,⟨Z2770,Z6886,Z2770,Z2770⟩⟩,⟨⟨Z335,Z4828,Z7539,Z335⟩,⟨Z1374,Z5413,Z1374,Z1374⟩,⟨Z2166,Z6274,Z2166,Z2166⟩,⟨(R u123 Z3035 123),Z6993,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z593,Z5002,(R Z7659 u85 85),Z593⟩,⟨(R u32 Z1573 32),Z5597,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,(R Z6480 u85 85),Z2328,Z2328⟩,⟨Z3261,Z7133,Z3261,Z3261⟩⟩,⟨⟨Z777,Z5136,Z7798,Z777⟩,⟨Z1799,Z5816,Z1799,Z1799⟩,⟨(R u48 Z2471 48),Z6747,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,Z7324,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3859,Z7460,(R u66 Z178 66)⟩,⟨Z1163,Z5299,Z1163,Z1163⟩,⟨Z2010,Z6098,Z2010,Z2010⟩,⟨Z2817,Z6922,Z2817,Z2817⟩⟩,⟨⟨Z378,Z4875,(R Z7572 u85 85),Z378⟩,⟨(R u32 Z1431 32),Z5477,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2214 u59 59),Z6346,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7039,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R u5 Z633 5),Z5043,(R Z7689 u89 89),(R u5 Z633 5)⟩,⟨(R u96 Z1606 96),Z5687,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,Z6540,Z2345,Z2345⟩,⟨Z3335,Z7162,Z3335,Z3335⟩⟩,⟨⟨(R u66 Z923 66),Z5167,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1850,Z5852,Z1850,Z1850⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z6794 u85 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3561,Z7354,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3881,(R Z7490 u89 89),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1209 32),Z5336,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z6142,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2862,(R Z6947 u85 85),Z2862,Z2862⟩⟩,⟨⟨Z497,Z4923,Z7593,Z497⟩,⟨Z1484,Z5528,Z1484,Z1484⟩,⟨Z2237,Z6400,Z2237,Z2237⟩,⟨Z3141,Z7082,Z3141,Z3141⟩⟩,⟨⟨Z680,Z5068,(R Z7711 u89 89),Z680⟩,⟨(R u96 Z1647 96),Z5733,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),Z6601,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3413,(R Z7228 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z989,Z5196,Z989,Z989⟩,⟨Z1899,Z5954,Z1899,Z1899⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6818 u85 85) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3637,(R Z7400 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4760,(R Z7514 u89 89),(R u66 Z284 66)⟩,⟨(R u96 Z1247 96),Z5381,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6208,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z6972 u85 85),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4956,(R (R Z7637 u85 85) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5563,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z6453 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u58 58),(R Z7110 u85 85),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z737,Z5103,Z7749,Z737⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5764,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6686,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,Z7266,Z3452,Z3452⟩⟩,⟨⟨Z1030,Z5236,Z1030,Z1030⟩,⟨Z1950,Z6000,Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z6838 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,Z7418,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3813,Z7444,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1139,Z5275,Z1139,Z1139⟩,⟨Z1984,(R Z6056 u85 85),Z1984,Z1984⟩,⟨Z2780,Z6894,Z2780,Z2780⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4848,Z7546,(R (R Z349 u67 67) u69 69)⟩,⟨(R u123 Z1395 123),Z5422,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u122 Z2170 122),Z6294,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u123 Z3045 123),Z7002,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z613,Z5014,(R Z7663 u85 85),Z613⟩,⟨(R u32 Z1578 32),Z5631,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R Z6494 u89 89),Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7139,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5142,Z7807,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5828,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2476 112),(R Z6767 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3509,(R Z7334 u85 85),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3863,Z7464,(R u66 Z182 66)⟩,⟨Z1173,Z5304,Z1173,Z1173⟩,⟨Z2016,Z6112,Z2016,Z2016⟩,⟨Z2821,Z6933,Z2821,Z2821⟩⟩,⟨⟨Z386,Z4903,(R Z7578 u89 89),Z386⟩,⟨(R u96 Z1445 96),Z5484,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2223 123),(R Z6354 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3105,(R Z7056 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z654,Z5056,(R Z7693 u89 89),Z654⟩,⟨(R u32 Z1629 32),Z5703,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),Z6552,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,Z7187,Z3351,Z3351⟩⟩,⟨⟨Z941,Z5177,Z941,Z941⟩,⟨Z1856,Z5864,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6798,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3579,Z7369,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3885,Z7497,(R u5 (R u1 Z213 1) 5)⟩,⟨(R u32 Z1218 32),Z5356,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6170,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2867,Z6954,Z2867,Z2867⟩⟩,⟨⟨Z501,Z4930,Z7604,Z501⟩,⟨Z1508,Z5538,Z1508,Z1508⟩,⟨(R u48 Z2253 48),Z6410,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3153 u121 121),Z7087,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z695,Z5072,(R Z7717 u89 89),Z695⟩,⟨(R u96 Z1651 96),Z5744,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6608,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3422,(R Z7232 u85 85),Z3422,Z3422⟩⟩,⟨⟨Z1005,Z5202,Z1005,Z1005⟩,⟨(R (R Z1919 u69 69) u97 97),Z5964,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2671,(R Z6822 u85 85),Z2671,Z2671⟩,⟨Z3644,Z7404,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4773,(R Z7518 u89 89),(R u66 Z291 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5393,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,Z6230,Z2110,Z2110⟩,⟨(R u122 Z2991 122),(R Z6976 u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z548,Z4971,(R Z7643 u85 85),Z548⟩,⟨(R u32 Z1535 32),Z5570,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R Z6458 u85 85),Z2295,Z2295⟩,⟨Z3193,(R Z7117 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z745,Z5109,Z7765,Z745⟩,⟨(R u66 Z1753 66),Z5777,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2431 112),(R Z6719 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7289,Z3460,Z3460⟩⟩,⟨⟨Z1038,Z5248,Z1038,Z1038⟩,⟨Z1955,Z6012,Z1955,Z1955⟩,⟨Z2748,Z6848,Z2748,Z2748⟩,⟨Z3719,(R Z7424 u85 85),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3827,Z7448,Z141⟩,⟨(R Z1144 u85 85),Z5287,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1993,Z6066,Z1993,Z1993⟩,⟨(R Z2786 u114 114),Z6902,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z356,Z4860,Z7556,Z356⟩,⟨(R u123 Z1406 123),Z5430,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u122 Z2179 122),(R Z6308 u89 89),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7015,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z618,Z5019,(R Z7669 u85 85),Z618⟩,⟨(R u32 Z1582 32),Z5666,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,(R Z6510 u89 89),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7146,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5146,Z7829,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u112 Z2480 112),(R Z6781 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3528,(R Z7338 u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z186,Z3873,Z7470,Z186⟩,⟨(R Z1195 u85 85),Z5309,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2022,(R Z6122 u85 85),Z2022,Z2022⟩,⟨Z2833,Z6937,Z2833,Z2833⟩⟩,⟨⟨Z471,Z4909,(R Z7582 u89 89),Z471⟩,⟨(R u96 Z1456 96),Z5503,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2227 123),Z6368,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u57 Z3111 57),(R Z7071 u89 89),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z668 u69 69),Z5060,(R Z7699 u89 89),(R Z668 u69 69)⟩,⟨(R u32 Z1636 32),Z5712,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z6572,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5182,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1865,Z5869,Z1865,Z1865⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6806 u85 85),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3616,Z7373,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4741,(R Z7504 u85 85),(R u5 Z251 5)⟩,⟨(R u96 Z1232 96),Z5368,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R Z6185 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2879,(R Z6960 u89 89),Z2879,Z2879⟩⟩,⟨⟨(R Z508 u73 73),Z4935,Z7613,(R Z508 u73 73)⟩,⟨(R Z1516 u85 85),Z5543,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),Z6420,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,(R Z7096 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z707,Z5082,(R Z7726 u89 89),Z707⟩,⟨(R u96 Z1655 96),Z5749,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6632,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,(R Z7241 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z1018,Z5217,Z1018,Z1018⟩,⟨Z1924,(R Z5981 u85 85),Z1924,Z1924⟩,⟨(R Z2675 u114 114),(R Z6828 u85 85),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3651,Z7410,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z300,Z4782,Z7525,Z300⟩,⟨(R Z1333 u58 58),Z5397,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6245 u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z6982 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4981,(R Z7647 u85 85),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5577,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R Z6463 u85 85),Z2312,Z2312⟩,⟨(R Z3233 u59 59),(R Z7121 u89 89),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z761,Z5116,Z7775,Z761⟩,⟨Z1770,Z5787,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z6730,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,Z7299,Z3467,Z3467⟩⟩,⟨⟨(R u5 Z1045 5),Z5256,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1959,Z6030,Z1959,Z1959⟩,⟨(R (R Z2755 u50 50) u53 53),Z6858,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3758,(R Z7428 u85 85),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3831,Z7454,(R (R Z162 u2 2) u3 3)⟩,⟨Z1148,Z5293,Z1148,Z1148⟩,⟨Z2002,Z6076,Z2002,Z2002⟩,⟨Z2797,Z6916,Z2797,Z2797⟩⟩,⟨⟨Z366,Z4864,(R Z7568 u85 85),Z366⟩,⟨(R u32 Z1420 32),Z5459,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2193,Z6318,Z2193,Z2193⟩,⟨(R (R Z3074 u58 58) u59 59),Z7021,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨(R u5 Z626 5),Z5034,(R Z7677 u85 85),(R u5 Z626 5)⟩,⟨(R u96 Z1602 96),Z5680,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2341,(R Z6532 u89 89),Z2341,Z2341⟩,⟨Z3324,Z7153,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5152,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z5839,Z1845,Z1845⟩,⟨(R u112 Z2484 112),Z6785,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3540,(R Z7345 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3877,Z7479,(R u5 (R u1 Z199 1) 5)⟩,⟨Z1199,Z5329,Z1199,Z1199⟩,⟨Z2027,Z6130,Z2027,Z2027⟩,⟨Z2838,Z6941,Z2838,Z2838⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4915,Z7589,(R (R Z480 u2 2) u9 9)⟩,⟨Z1476,Z5511,Z1476,Z1476⟩,⟨(R u123 Z2231 123),Z6380,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u57 Z3118 57),Z7075,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z676,Z5064,(R Z7705 u89 89),Z676⟩,⟨(R u96 Z1643 96),Z5727,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),Z6584,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R Z7215 u85 85),Z3395,Z3395⟩⟩,⟨⟨Z980,Z5186,Z980,Z980⟩,⟨Z1869,Z5879,Z1869,Z1869⟩,⟨Z2645,Z6810,Z2645,Z2645⟩,⟨Z3620,Z7391,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z262,Z4751,(R Z7508 u85 85),Z262⟩,⟨(R u96 Z1241 96),Z5374,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6196,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2891,Z6965,Z2891,Z2891⟩⟩,⟨⟨Z522,Z4946,(R (R Z7633 u85 85) u89 89),Z522⟩,⟨(R u32 Z1521 32),Z5555,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z6448,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3179 u58 58),Z7106,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z723,Z5091,Z7742,Z723⟩,⟨Z1712,Z5757,Z1712,Z1712⟩,⟨(R u48 Z2407 48),Z6660,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,Z7256,Z3434,Z3434⟩⟩,⟨⟨Z1023,Z5228,Z1023,Z1023⟩,⟨Z1936,Z5992,Z1936,Z1936⟩,⟨(R Z2680 u114 114),(R Z6832 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3677,Z7414,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z308,Z4803,Z7532,Z308⟩,⟨(R Z1354 u89 89),Z5408,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2154,Z6254,Z2154,Z2154⟩,⟨(R u123 Z3031 123),(R Z6986 u89 89),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z567,Z4996,(R Z7653 u85 85),Z567⟩,⟨(R u96 Z1560 96),Z5582,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R Z6468 u85 85),Z2319,Z2319⟩,⟨(R u123 Z3248 123),Z7128,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z768,Z5128,Z7781,Z768⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5811,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z6737 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,Z7313,Z3493,Z3493⟩⟩,⟨⟨Z1101,Z5262,Z1101,Z1101⟩,⟨Z1967,Z6040,Z1967,Z1967⟩,⟨Z2763,Z6870,Z2763,Z2763⟩,⟨Z3762,(R Z7434 u89 89),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30233 ok30233)
