import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35477 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3473695) (lf 801734202965245994) (lf 2113546)) (node (lf 32438747504683) (lf 6715389545532692463640) (lf 16375824410) (lf 32438747504683)) (node (lf 1515681) (lf 7527055300772736909352) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 8043699252721969889338) (lf 14967038159) (lf 14967038159))) (node (node (lf 9961593097067841052682) (lf 3277139) (lf 1157562556476244038) (lf 9961593097067841052682)) (node (lf 3288670225) (lf 9371873814539030609944) (lf 135251339690026) (lf 3288670225)) (node (lf 44535523139655) (lf 9372026945722454507560) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114734767) (lf 9372026969911710318676) (lf 17114734767) (lf 17114734767))) (node (node (lf 117659959230615) (lf 6420151563962208682000) (lf 6272586616372495335436) (lf 117659959230615)) (node (lf 105015642841239) (lf 6863008536317934354460) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470319253) (lf 9372080991117006307372) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372058511608756486326) (lf 141303619878924) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 17044242358287) (lf 7896017190651223769104) (lf 93468420816916) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 7822203200455068467230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 50033349713947) (lf 9298077846437966217268) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099733975230) (lf 1157518573057687578) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11342585993) (lf 3440941) (lf 1125993376136511530) (lf 11342585993)) (node (lf 11068316686594672508940) (lf 7822203197156533583896) (lf 945849391242690602) (lf 11068316686594672508940)) (node (lf 117661570236615) (lf 6863008542915004121128) (lf 117661570236615) (lf 117661570236615)) (node (lf 663585) (lf 9372062984415078187066) (lf 663585) (lf 663585))) (node (node (lf 26939175837705) (lf 3318163) (lf 141303754948726) (lf 26939175837705)) (node (lf 168228903354419) (lf 6641539521041959993372) (lf 16376184902) (lf 168228903354419)) (node (lf 122609439694991) (lf 7896017206044386557996) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 9372081032898448162936) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576596) (lf 6862891436130552741904) (lf 7453250294686092181516) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 9150422815860589019164) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 9371783754641110941742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1702429936701104186) (lf 891801246435426318) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8191075032088930599054) (lf 9371864802941729341456) (lf 7748326147769501958166) (lf 8191075032088930599054)) (node (lf 12685058221) (lf 9297978755151535980574) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 9372026952319524274228) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 1157560354500165658) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033287691) (lf 3424567) (lf 13288611910) (lf 5033287691)) (node (lf 8707709976289488486564) (lf 7379517368183718068248) (lf 16510124150) (lf 8707709976289488486564)) (node (lf 118760746303624) (lf 7600959370658021179432) (lf 118760746303624) (lf 118760746303624)) (node (lf 9445732885817342951584) (lf 8855419050058031251528) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1220629) (lf 3277175) (lf 945846090828759048) (lf 1220629)) (node (lf 101716973740197) (lf 7600815248872875294748) (lf 16779214970) (lf 101716973740197)) (node (lf 7583965201) (lf 8043618180232095678508) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 765700456466169864) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10404369013426501148682) (lf 6420223621556246741008) (lf 9076464695083194810382) (lf 10404369013426501148682)) (node (lf 1531963) (lf 8855364982673246896156) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 9298140893534214635566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135045111048782010) (lf 9933168660) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12148121765) (lf 6715317487938654404632) (lf 9076545764274534137878) (lf 12148121765)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 9371846809433940754486) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 141300533067846) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10537279629) (lf 3424585) (lf 16509747233) (lf 10537279629)) (node (lf 105015105904807) (lf 7822320290746845429784) (lf 93469628776486) (lf 105015105904807)) (node (lf 44535388921869) (lf 9150512894450206359592) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098281) (lf 9372081008709192351820) (lf 8121098281) (lf 8121098281))) (node (node (lf 1237015) (lf 3416479) (lf 5682236762817187397644) (lf 1237015)) (node (lf 65424767508519) (lf 6862972507520915324956) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410953392339) (lf 8043699245025388494892) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538359) (lf 725162012774154252) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 51131384569883) (lf 7600833256674315042832) (lf 16375726094) (lf 51131384569883)) (node (lf 138001394393243) (lf 9372026939125384740892) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 7822257255745224917044) (lf 14564384969) (lf 14564384969)) (node (lf 139104127525053) (lf 891801246972297238) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1384489) (lf 7822131139562495524888) (lf 1126034057328541718) (lf 1384489)) (node (lf 1056829) (lf 9298140884738121613342) (lf 1056829) (lf 1056829)) (node (lf 16980353181) (lf 9298140897932261146678) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 11141390374) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1220749) (lf 3211559) (lf 11409563690) (lf 1220749)) (node (lf 1342104577746755594) (lf 7600833261072361553944) (lf 1126034057596977178) (lf 1342104577746755594)) (node (lf 2105505) (lf 8043564134837543878696) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 8043735281518988918842) (lf 14966972575) (lf 14966972575))) (node (node (lf 113810124972175) (lf 3391829) (lf 1157560357721391178) (lf 113810124972175)) (node (lf 11879702697) (lf 9298113859841822457880) (lf 108863597101106) (lf 11879702697)) (node (lf 100948774286038799349235726) (lf 6641611587432091074604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15503843503) (lf 9371927891819419615318) (lf 15503843503) (lf 15503843503))) (node (node (lf 31337759285257) (lf 7526956208386795044880) (lf 747687707492532236) (lf 31337759285257)) (node (lf 105015642742935) (lf 7896026204447548293148) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070630109332) (lf 7822230230848925761582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775554745) (lf 725160913396727822) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 52228882915343) (lf 7896026197850478526480) (lf 111060607123476) (lf 52228882915343)) (node (lf 4094124061) (lf 6862999530218191224862) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 8043708256622689763380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056889) (lf 17248239642) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13490266249) (lf 3506479) (lf 891810593559330866) (lf 13490266249)) (node (lf 130304007577771) (lf 9371729699350954491928) (lf 1125993376337838122) (lf 130304007577771)) (node (lf 1646665) (lf 7896026211044618059816) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 8855365006862502707272) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072140) (lf 3473761) (lf 738668413341253640) (lf 82209907429036952849072140)) (node (lf 133603213631667) (lf 7600770212876601507868) (lf 15839346762) (lf 133603213631667)) (node (lf 13893165199) (lf 9297969755648862617644) (lf 13893165199) (lf 13893165199)) (node (lf 16846348531) (lf 137449759055994) (lf 16846348531) (lf 16846348531))) (node (node (lf 17044376608779) (lf 8043483056850111528976) (lf 111060070252556) (lf 17044376608779)) (node (lf 8120639529) (lf 7600959364060951412764) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 8855337970971087274030) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140443) (lf 1157540562485264398) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1318945) (lf 8855391997673941401616) (lf 801730903692165142) (lf 1318945)) (node (lf 16980091053) (lf 7896044219945569435678) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 7822257256844736544822) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 91270472278054) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3375425) (lf 14093533217) (lf 1155085)) (node (lf 26941189349415) (lf 7896026202248525037592) (lf 129755660976198) (lf 26941189349415)) (node (lf 50033081294923) (lf 8855337967672552390696) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892551) (lf 9372026963314640552008) (lf 1892551) (lf 1892551))) (node (node (lf 46732801187861) (lf 3424633) (lf 93467615510536) (lf 46732801187861)) (node (lf 99517816152213) (lf 9297915703657241051164) (lf 9224480031222948347974) (lf 99517816152213)) (node (lf 14027448465) (lf 7527172396562072010796) (lf 14027448465) (lf 14027448465)) (node (lf 1117027414004367540) (lf 10805641224) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120409073901723) (lf 7600815242275805528080) (lf 84671925010446) (lf 120409073901723)) (node (lf 67624193450011) (lf 8855392004271011168284) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 9372062977818008420398) (lf 1777753) (lf 1777753)) (node (lf 1711438235534573660) (lf 141303619944468) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1324087980348211239) (lf 7822122132363240767512) (lf 108861718052886) (lf 1324087980348211239)) (node (lf 17114325179) (lf 8043708244528061857822) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 7822347328837284118582) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 115459728089170) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552868493) (lf 3293515) (lf 16778535034) (lf 112711552868493)) (node (lf 11745452175) (lf 9298059816646293913624) (lf 111061815083046) (lf 11745452175)) (node (lf 130306155323595) (lf 8043735271623384268840) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 9298122896727891165262) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3539325) (lf 7305550241306580729868) (lf 47832447049751)) (node (lf 65424633258007) (lf 7895990175650529263644) (lf 65424633258007) (lf 65424633258007)) (node (lf 133055269994707) (lf 7896161321232462676012) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905775440087) (lf 141298251169804) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 85837127663781805736280076) (lf 8855211853688846254096) (lf 9076743918260092289038) (lf 85837127663781805736280076)) (node (lf 105015911211163) (lf 7379454321087469649950) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 9371783757939645825076) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 1157540563022135318) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920724719606218145800) (lf 9371657641756916432920) (lf 945846092036718618) (lf 10920724719606218145800)) (node (lf 1056817) (lf 9372080983420424912926) (lf 1056817) (lf 1056817)) (node (lf 8523604059) (lf 9372026953419035902006) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 1157533967026012198) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1122313) (lf 3326247) (lf 909820594022334506) (lf 1122313)) (node (lf 102266259734699) (lf 9297933715856727310360) (lf 891803996690890790) (lf 102266259734699)) (node (lf 1468220762757857351) (lf 9371729708147047514152) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 9298122885732774887482) (lf 778329) (lf 778329))) (node (node (lf 113260302041231) (lf 3359063) (lf 1108000967859552338) (lf 113260302041231)) (node (lf 11879686289) (lf 9298122867041077215256) (lf 16376021042) (lf 11879686289)) (node (lf 114912858300559) (lf 7822203208151649861676) (lf 114912858300559) (lf 114912858300559)) (node (lf 131956832059566) (lf 9372081014206750490710) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 84628054252200188107210772) (lf 8043465042451602014224) (lf 909817294078165004) (lf 84628054252200188107210772)) (node (lf 9076653869361651925158) (lf 9371765730346996776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254355) (lf 9371756733043346669614) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302812229816) (lf 90170759168014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550765582) (lf 7600959357463881646096) (lf 135249863294996) (lf 86441664369572614550765582)) (node (lf 8389107765) (lf 8043591150937750011934) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 8043735278220454035508) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 909811795781828634) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261243017) (lf 3227955) (lf 1157540564901183538) (lf 110512261243017)) (node (lf 130304812884139) (lf 7527082313574408159256) (lf 945853789289201714) (lf 130304812884139)) (node (lf 48933166964745) (lf 9371765736944066543656) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 7896161336625625464904) (lf 1810641) (lf 1810641))) (node (node (lf 97316511015053) (lf 3285391) (lf 7305577260705321746440) (lf 97316511015053)) (node (lf 133053390700723) (lf 8855148809891132719132) (lf 15839412306) (lf 133053390700723)) (node (lf 5436465229) (lf 7822239236948668891180) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 666607520298729480) (lf 16846315699) (lf 16846315699))) (node (node (lf 50031738724379) (lf 6715326490739862650896) (lf 135249326424076) (lf 50031738724379)) (node (lf 12416639129) (lf 8855337961075482624028) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 7822347324439237607470) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 1157560353694859278) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270353) (lf 9298122862643030704144) (lf 945846091768283158) (lf 270353)) (node (lf 4228341807) (lf 9297996769550045495326) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 9150422830154240180278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 97867542044722) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 1933345) (lf 24740957921293)) (node (lf 11142112670088899674126) (lf 7527109335172172431384) (lf 945866983428735050) (lf 11142112670088899674126)) (node (lf 1486237360290619402) (lf 7600977385056530694184) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15503777959) (lf 7896161338824648720460) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3187075) (lf 115457848393736) (lf 99516339658901)) (node (lf 134702859460773) (lf 7379472334386467536924) (lf 1126034060818202698) (lf 134702859460773)) (node (lf 16174948553) (lf 8043681230626878980140) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 945844441561317384) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119859250954395) (lf 9150341744470226436112) (lf 91268994875406) (lf 119859250954395)) (node (lf 67623924883483) (lf 8855401011470265925660) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401625) (lf 7600878312461798129716) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534327868) (lf 90170759233558) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 100617059377319) (lf 9371648634557661675544) (lf 16375791638) (lf 100617059377319)) (node (lf 12819226783) (lf 9298113863140357341214) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 9298113876334496874550) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 141303754293366) (lf 3277077) (lf 3277077)))) (node (node (node (lf 112711552966797) (lf 3490125) (lf 945864784204152902) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 7896125281440327368728) (lf 135251071254566) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 8855401018067335692328) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554573168812) (lf 9372081009808703979598) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1252047979033116695) (lf 3441023) (lf 81373255860236) (lf 1252047979033116695)) (node (lf 93696104730989123407757334) (lf 7379508363183486566428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369429) (lf 8043744281021662281772) (lf 48933972369429) (lf 48933972369429)) (node (lf 135805995245751) (lf 10805673996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 103914386186381) (lf 6641611572038928285712) (lf 7748308132271480815636) (lf 103914386186381)) (node (lf 138001260109995) (lf 9150341752166807830558) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 7896107282434980642868) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 1157560354231730198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335497) (lf 7379454317788934766616) (lf 1062940781859618842) (lf 101716168335497)) (node (lf 1564849) (lf 7527046293573482151976) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 7822320309438543102010) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 1157540564095877158) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 40134926082057) (lf 3260715) (lf 141303083253802) (lf 40134926082057)) (node (lf 1417261) (lf 6862972505321892069400) (lf 801734203166572586) (lf 1417261)) (node (lf 118211393167559) (lf 7822230227550390878248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056861) (lf 9298140900131284402234) (lf 1056861) (lf 1056861))) (node (node (lf 1187857) (lf 3359067) (lf 141303754883190) (lf 1187857)) (node (lf 16174686353) (lf 9298239960631389061144) (lf 134156257738802) (lf 16174686353)) (node (lf 122609439695047) (lf 7379508371979579588652) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200477232) (lf 9372081016405773746266) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 101715094462613) (lf 6198808649475800924176) (lf 91268860657676) (lf 101715094462613)) (node (lf 3825655861) (lf 7822257242551085383708) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 9297978763947629002798) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 765700456868823054) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076303) (lf 9150485859658302554128) (lf 9076743921558627172372) (lf 122606218076303)) (node (lf 12685107381) (lf 7822239229252087496734) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 9298122882434240004148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 141303083122714) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2885787659) (lf 3391797) (lf 1125997774183022642) (lf 2885787659)) (node (lf 130304812884133) (lf 8043591147639215128600) (lf 13557334090) (lf 130304812884133)) (node (lf 119310502125705) (lf 8855274917277769089064) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 9371900862525073948744) (lf 2105561) (lf 2105561))) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 84671522357256) (lf 7674566190327676371080)) (node (lf 11363464596172608782356) (lf 6641584557038233780252) (lf 1999084) (lf 11363464596172608782356)) (node (lf 5436448841) (lf 7527109346167288709164) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 90169080553480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738707979) (lf 7822131135164449013776) (lf 9076689873965052117004) (lf 50031738707979)) (node (lf 16711622837) (lf 8043699236229295472668) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 9371900848231422787630) (lf 135804116164759) (lf 135804116164759)) (node (lf 138005018534075) (lf 1157509776561881108) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319057) (lf 6198808653873847435288) (lf 91269531746326) (lf 1319057)) (node (lf 4228309023) (lf 7896107270340352737310) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 8043681236124437119030) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1343617) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9887652997286160605194) (lf 3211591) (lf 1998881) (lf 9887652997286160605194)) (node (lf 11879702699) (lf 9297996766251510611992) (lf 134154512793682) (lf 11879702699)) (node (lf 13826097355) (lf 9371864816135868874792) (lf 13826097355) (lf 13826097355)) (node (lf 991305) (lf 9298122895628379537484) (lf 991305) (lf 991305))) (node (node (lf 14295474325) (lf 3309947) (lf 137448081276936) (lf 14295474325)) (node (lf 9002857885867424759956) (lf 8043555121041219354652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 50033618231379) (lf 9371846803936382615596) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 1157560353292206088) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 33537051025429) (lf 6641602564839673528336) (lf 108861181181966) (lf 33537051025429)) (node (lf 103916399648923) (lf 9150566931048665137180) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 9371765743541136310324) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180221) (lf 1157518572789252118) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1035927981531660455) (lf 6715326495137909162008) (lf 9076689879462610255894) (lf 1035927981531660455)) (node (lf 516153) (lf 9298122870339612098590) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 9150548930943806783542) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 1157518573862993958) (lf 3326231) (lf 3326231)))) (node (node (node (lf 43432789811215) (lf 3490127) (lf 141303620354118) (lf 43432789811215)) (node (lf 3288719377) (lf 7822347312344609701912) (lf 111062083518506) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 8855419032465845207080) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734823) (lf 9371909876321398472788) (lf 17114734823) (lf 17114734823))) (node (node (lf 118209782210711) (lf 5756068777307456864272) (lf 6272568601973985820684) (lf 118209782210711)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429731860) (lf 9298140892434703007788) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372063017957968363702) (lf 909815644810723340) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8117414157133615939732) (lf 7822203192758487072784) (lf 11007066132) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 8043555122140730982430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626206978075) (lf 7600977391653600460852) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889951) (lf 141298251284506) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 828755251310133384) (lf 7895963151853741735960) (lf 108861986488346) (lf 828755251310133384)) (node (lf 1548465) (lf 9371720700947792756776) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 9150485882748046737466) (lf 14967070935) (lf 14967070935)) (node (lf 3522845) (lf 1107976778603741222) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 1155209) (lf 3490079) (lf 1157522972178006058) (lf 1155209)) (node (lf 10994520702001000833034) (lf 6862963498122637312024) (lf 135250265948186) (lf 10994520702001000833034)) (node (lf 2105529) (lf 7600842277067709333544) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 7822347331036307374138) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961593105863934074890) (lf 3293523) (lf 1157540566511796298) (lf 9961593105863934074890)) (node (lf 7583703081) (lf 7896161310237346398232) (lf 137450362978346) (lf 7583703081)) (node (lf 52232104534087) (lf 9298275998224501112872) (lf 52232104534087) (lf 52232104534087)) (node (lf 16174932143) (lf 9372081013107238862932) (lf 16174932143) (lf 16174932143))) (node (node (lf 117659959279767) (lf 6641512492847125954576) (lf 84671790792716) (lf 117659959279767)) (node (lf 100617327796375) (lf 7379517370382741323804) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854716114) (lf 7379508373079091216430) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039929) (lf 1107974028415385612) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 8043591143241168617488) (lf 97866467393556) (lf 34636696870935)) (node (lf 1548349) (lf 8043564129339985739806) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 9371864822732938641460) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 801729254693158938) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490069641) (lf 3457325) (lf 1157562554597195818) (lf 13490069641)) (node (lf 1351112876781576204) (lf 7895990173451506008088) (lf 129753781927978) (lf 1351112876781576204)) (node (lf 126457663258823) (lf 7379517376979811090472) (lf 126457663258823) (lf 126457663258823)) (node (lf 106390194915959185433296928) (lf 7822338331533634011208) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 44531361882121) (lf 3375457) (lf 141304023384186) (lf 44531361882121)) (node (lf 168229171789875) (lf 6715326497336932417564) (lf 135253218738246) (lf 168229171789875)) (node (lf 13893197967) (lf 8043591158634331406380) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 88520216551438) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161576584) (lf 7379400270195359711248) (lf 1098971776962347020) (lf 7969822190145161576584)) (node (lf 3825639449) (lf 9297996768450533867548) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 7527172397661583638574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702428837122097210) (lf 1157533965415399438) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8191210140627843104918) (lf 7822347307946563190800) (lf 9076491721079005593622) (lf 8191210140627843104918)) (node (lf 12685058205) (lf 7527109338470707314718) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 9372080995515052818484) (lf 138003676356763) (lf 138003676356763)) (node (lf 3318163) (lf 1125988427864424474) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885902347) (lf 3522871) (lf 17248600134) (lf 2885902347)) (node (lf 8707709976289488486540) (lf 7527091320773662916632) (lf 16778559610) (lf 8707709976289488486540)) (node (lf 972891882211819656) (lf 7822320299542938452008) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990887) (lf 9150566955237920948296) (lf 1990887) (lf 1990887))) (node (node (lf 29139004497941) (lf 3309943) (lf 1107975677414391816) (lf 29139004497941)) (node (lf 134702591025331) (lf 7822176177757792567324) (lf 137455463252086) (lf 134702591025331)) (node (lf 14027448525) (lf 8855274919476792344620) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 801729253485199368) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102815008792731) (lf 6641584550441164013584) (lf 5682272792713718054926) (lf 102815008792731)) (node (lf 67624059232307) (lf 9298086840443081441308) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076770979996205891734) (lf 9150666020136072118318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052310303523002) (lf 891801246838079508) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 98967590600869) (lf 6862891440528599253016) (lf 93468555034646) (lf 98967590600869)) (node (lf 12819325111) (lf 7600977379558972555294) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 7822338321638029361206) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 111061681578058) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11611021453) (lf 3457353) (lf 16510099574) (lf 11611021453)) (node (lf 96218744414351) (lf 7896107267041817853976) (lf 7453250308979743342630) (lf 96218744414351)) (node (lf 1495245659191222346) (lf 9298086847040151207976) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 7583899689) (lf 7896161339924160348238) (lf 7583899689) (lf 7583899689))) (node (node (lf 30238650343447) (lf 3441021) (lf 738668413609689100) (lf 30238650343447)) (node (lf 34638307680295) (lf 7527055294175667142684) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605361377491) (lf 9371864818334892130348) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672231) (lf 725164211797442572) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 85835946946058649289785356) (lf 7822194185559232315408) (lf 135249460641806) (lf 85835946946058649289785356)) (node (lf 105015911276715) (lf 9372062967922403770396) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885015) (lf 7896044232040197341236) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 1157533965952270358) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786663433) (lf 7895918115857467949080) (lf 765702106941571098) (lf 26940786663433)) (node (lf 466993) (lf 9371927861033094037534) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 9371927874227233570870) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 11141128230) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1351821) (lf 3227943) (lf 17248370730) (lf 1351821)) (node (lf 1342104577880973322) (lf 7822194189957278826520) (lf 765703207124287526) (lf 1342104577880973322)) (node (lf 9445588753034933305504) (lf 8855220874082240544808) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 9298113878533520130106) (lf 17114587295) (lf 17114587295))) (node (node (lf 113811198713999) (lf 3424597) (lf 1157562556744679498) (lf 113811198713999)) (node (lf 11879702673) (lf 9371900836136794882072) (lf 111062620389426) (lf 11879702673)) (node (lf 12322848423588720623630) (lf 7379481350381815316524) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114456239) (lf 9150666042126304673878) (lf 17114456239) (lf 17114456239))) (node (node (lf 48929945329673) (lf 7600743184681767469072) (lf 765702106002046988) (lf 48929945329673)) (node (lf 135802505322663) (lf 8043600157037493141532) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 7896017207143898185774) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641107641) (lf 725162012908371982) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52231030431771) (lf 7822257235954015617040) (lf 115458653700116) (lf 52231030431771)) (node (lf 8389107771) (lf 7527082316872943042590) (lf 8389107771) (lf 8389107771)) (node (lf 104576584816600607743361050) (lf 9298086853637220974644) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1056881) (lf 891801247240732698) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001391241) (lf 3522863) (lf 1157533967831318578) (lf 92919001391241)) (node (lf 103915460059301) (lf 6715425574329711493144) (lf 11946721330) (lf 103915460059301)) (node (lf 5436416071) (lf 8855256902879259574312) (lf 5436416071) (lf 5436416071)) (node (lf 2105567) (lf 9150512912042392404040) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072136) (lf 3490145) (lf 78074452492296) (lf 82209907429036952849072136)) (node (lf 102266796671155) (lf 7822131141761518780444) (lf 16376217674) (lf 102266796671155)) (node (lf 14966972559) (lf 9371756731943835041836) (lf 14966972559) (lf 14966972559)) (node (lf 16577880275) (lf 725156514947497992) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673631771) (lf 9371648630159615164432) (lf 115458116829196) (lf 32437673631771)) (node (lf 8120639513) (lf 7822320292945868685340) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 9150485876150976970798) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 141303083024398) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 270367) (lf 9298113855443775946768) (lf 11007082518) (lf 270367)) (node (lf 16980091037) (lf 8043618172535514284062) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 7896044233139708969014) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 141298385584166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 15944059559947) (lf 3408193) (lf 14094180434) (lf 15944059559947)) (node (lf 34637770743847) (lf 8043600154838469885976) (lf 134153707487302) (lf 34637770743847)) (node (lf 12175256455500821782538) (lf 9150485872852442087464) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1892519) (lf 9298276015816687157320) (lf 1892519) (lf 1892519))) (node (node (lf 1243022086335823893) (lf 3449251) (lf 97865662087176) (lf 1243022086335823893)) (node (lf 134702322573477) (lf 6641602571436743295004) (lf 1098993771355979850) (lf 134702322573477)) (node (lf 14027432137) (lf 7600959372857044434988) (lf 14027432137) (lf 14027432137)) (node (lf 1135041812513849524) (lf 17248092168) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 102265185861787) (lf 7822176171160722800656) (lf 765702106136264718) (lf 102265185861787)) (node (lf 32439015923739) (lf 9298113862040845713436) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 6863008549512073887796) (lf 5973401685) (lf 5973401685)) (node (lf 1711438235534573628) (lf 1125988427461771284) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 161631296618535) (lf 7895909108658213191704) (lf 111060741341206) (lf 161631296618535)) (node (lf 12819292335) (lf 9298086841542593069086) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 7896134305132256542774) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 141301338374226) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11611119757) (lf 3342667) (lf 17249026170) (lf 11611119757)) (node (lf 105015105872015) (lf 9371846792941266337816) (lf 115459861659686) (lf 105015105872015)) (node (lf 130306960629963) (lf 9298113868637915480104) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 9150666037728258162766) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252030385236410391) (lf 3359103) (lf 7453124193896525578252) (lf 1252030385236410391)) (node (lf 65425170161703) (lf 9297942725255005323292) (lf 65425170161703) (lf 65425170161703)) (node (lf 133055538430163) (lf 8043735273822407524396) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775440055) (lf 747686058225090572) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 85837127663781805736230924) (lf 9150359758868735950864) (lf 6567716511551922028564) (lf 85837127663781805736230924)) (node (lf 138001528610987) (lf 7527028273677414498334) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 7527172400960118521908) (lf 14564368537) (lf 14564368537)) (node (lf 9445872510601273245884) (lf 129753177833494) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318121824421) (lf 6420223625954293252120) (lf 1125990077131866138) (lf 97318121824421)) (node (lf 96718788214909369626001440) (lf 6420241649148895789096) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 9298276005921082507318) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 909818394999078950) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 22541666230281) (lf 3424553) (lf 1157536166317735978) (lf 22541666230281)) (node (lf 11678351531) (lf 9371720692151699734552) (lf 129753513492518) (lf 11678351531)) (node (lf 179225630408775) (lf 7379508369780556333096) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 9371909862027747311674) (lf 778321) (lf 778321))) (node (node (lf 113261375783055) (lf 3424599) (lf 1157560358258262098) (lf 113261375783055)) (node (lf 16174686381) (lf 9371909843336049639448) (lf 135251876560946) (lf 16174686381)) (node (lf 14027448519) (lf 9371729710346070769708) (lf 14027448519) (lf 14027448519)) (node (lf 139654084542638) (lf 9150666044325327929434) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 84628054252200188107210760) (lf 9297843639466133225488) (lf 945846091097194508) (lf 84628054252200188107210760)) (node (lf 9076653869361651925142) (lf 7379535384781250838556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 6863008546213539004462) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315055288) (lf 141298251186190) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 87421577519247) (lf 7822320286348798918672) (lf 137448886583316) (lf 87421577519247)) (node (lf 4094009373) (lf 6863008537417445982238) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139083) (lf 9298113875234985246772) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 1157536165243994138) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900812294652559497) (lf 3277107) (lf 141303083319346) (lf 900812294652559497)) (node (lf 130303739125901) (lf 7600869289869380583448) (lf 1107983375874834482) (lf 130303739125901)) (node (lf 4899528713) (lf 7379535391378320605224) (lf 4899528713) (lf 4899528713)) (node (lf 2105565) (lf 8043735289215570313288) (lf 2105565) (lf 2105565))) (node (node (lf 114908697059469) (lf 3375473) (lf 9076464691784659927048) (lf 114908697059469)) (node (lf 1482805) (lf 9150296715071022415900) (lf 16376283218) (lf 1482805)) (node (lf 5436465225) (lf 8043600165833586163756) (lf 5436465225) (lf 5436465225)) (node (lf 16309182643) (lf 1157506477221642248) (lf 16309182643) (lf 16309182643))) (node (node (lf 32437673615371) (lf 6862900443329807499280) (lf 137448349712396) (lf 32437673615371)) (node (lf 16711622839) (lf 9298059818845317169180) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 7896161322331974303790) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857179) (lf 1125988427059118094) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1319071) (lf 9298239956233342550032) (lf 134151425671190) (lf 1319071)) (node (lf 4228341791) (lf 9371783745845017919518) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 9297996782744185028662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 141299190890546) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143965709) (lf 3522881) (lf 1933473) (lf 42333143965709)) (node (lf 11142112670088899641358) (lf 7822257240352062128152) (lf 134153975922762) (lf 11142112670088899641358)) (node (lf 120410416455883) (lf 7822338313941447966760) (lf 120410416455883) (lf 120410416455883)) (node (lf 991345) (lf 8043735291414593568844) (lf 991345) (lf 991345))) (node (node (lf 12147957909) (lf 3219847) (lf 15838806024) (lf 12147957909)) (node (lf 134702859460757) (lf 7527046286976412385308) (lf 1108019662845558866) (lf 134702859460757)) (node (lf 14027399313) (lf 8855337969871575646252) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 134151224229896) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119859250970779) (lf 9297915697060171284496) (lf 93468018163726) (lf 119859250970779)) (node (lf 94905178124558541550665754) (lf 9298122869240100470812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 7822239241346715402292) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245805) (lf 747686058896179222) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 127005875314855) (lf 6198817661073102192664) (lf 135249997512726) (lf 127005875314855)) (node (lf 17114325167) (lf 9371900839435329765406) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 9371900852629469298742) (lf 16980353243) (lf 16980353243)) (node (lf 3211543) (lf 137449960644730) (lf 3211543) (lf 3211543)))) (node (node (node (lf 918828892453732493) (lf 3539277) (lf 1157540566243360838) (lf 918828892453732493)) (node (lf 1450033) (lf 8043699234030272217112) (lf 137450094542886) (lf 1450033)) (node (lf 1062970472298815690) (lf 9150548923247225389096) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131957301805228) (lf 8043744303011894837332) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 100615985504407) (lf 3473791) (lf 9076464693983683182604) (lf 100615985504407)) (node (lf 101717107957927) (lf 7527082315773431414812) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995624981) (lf 9298122878036193493036) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310192311) (lf 9396297740) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 121506572230797) (lf 7379481334988652527632) (lf 9076473705580984451092) (lf 121506572230797)) (node (lf 138001260109979) (lf 6641602572536254922782) (lf 138001260109979) (lf 138001260109979)) (node (lf 9150562459341049888920) (lf 8043681235024925491252) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14093889002893577273406) (lf 1125988427595989014) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 6789194545579406164104) (lf 7527028270378879615000) (lf 93468823470106) (lf 6789194545579406164104)) (node (lf 1564833) (lf 7600833269868454576168) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 7896107285733515526202) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 141303083221030) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1188989886728896521) (lf 3309867) (lf 141303620124714) (lf 1188989886728896521)) (node (lf 26941055131661) (lf 7379481339386699038744) (lf 11409850410) (lf 26941055131661)) (node (lf 127007486189767) (lf 7896017203845363302440) (lf 127007486189767) (lf 127007486189767)) (node (lf 761889) (lf 9371927876426256826426) (lf 761889) (lf 761889))) (node (node (lf 9346855575561) (lf 3391835) (lf 137454792482938) (lf 9346855575561)) (node (lf 8855234388183685070992) (lf 9372026936926361485336) (lf 111063962566726) (lf 8855234388183685070992)) (node (lf 13893198023) (lf 7527082324569524437036) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 9298276037806919712880) (lf 16175177937) (lf 16175177937))) (node (node (lf 101715094462601) (lf 6420169578360718196752) (lf 7453232280287582666764) (lf 101715094462601)) (node (lf 3825655849) (lf 7896044218846057807900) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003799) (lf 7822257252446690033710) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 1157518572252381198) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014031999119) (lf 9298059812248247402512) (lf 9224317874148572020756) (lf 105014031999119)) (node (lf 12685107373) (lf 7896026205547059920926) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 9371909858729212428340) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 134151224377370) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033271307) (lf 3424565) (lf 1157562555134066738) (lf 5033271307)) (node (lf 130303739076749) (lf 9297969744653746339864) (lf 14094205010) (lf 130303739076749)) (node (lf 118761216090310) (lf 9150422822457658785832) (lf 118761216090310) (lf 118761216090310)) (node (lf 1777825) (lf 8855401035659521736776) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252850316) (lf 3539313) (lf 765702105733611528) (lf 7674638256168252850316)) (node (lf 1387141674337476658) (lf 6862945485923151052828) (lf 16510713974) (lf 1387141674337476658)) (node (lf 5436448785) (lf 7600896322462261133356) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 90170759118856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10404224882845128286218) (lf 8043492064049366286352) (lf 1098989369148653580) (lf 10404224882845128286218)) (node (lf 12416524441) (lf 9298077833243826683932) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 9150548926545760272430) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663513306) (lf 747686058761961492) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 99517413531813) (lf 6346382606463792283672) (lf 7305658333195195957270) (lf 99517413531813)) (node (lf 8523341879) (lf 8043681222930297585694) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 8855337975369133785142) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 2105508) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9887797112474236461066) (lf 3260743) (lf 1999009) (lf 9887797112474236461066)) (node (lf 97318524477583) (lf 9371783742546483036184) (lf 1108000968060878930) (lf 97318524477583)) (node (lf 14631403723) (lf 7822347321140702724136) (lf 14631403723) (lf 14631403723)) (node (lf 991273) (lf 9298140910026889052236) (lf 991273) (lf 991273))) (node (node (lf 117110136348821) (lf 3342715) (lf 1062958372837965832) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 9297933718055750565916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 185823237144659) (lf 7600977387255553949740) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537855774774) (lf 1125988426656464904) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 51129237069845) (lf 6862963493724590800912) (lf 111060204470286) (lf 51129237069845)) (node (lf 138001394393267) (lf 9298140883638609985564) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973286937) (lf 7379535397975390371892) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527069) (lf 801729254424723478) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 126455515512999) (lf 6862900447727854010392) (lf 1098989369819742230) (lf 126455515512999)) (node (lf 516145) (lf 9371909846634584522782) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 9298122883533751631926) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 801732003941990438) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43433863553039) (lf 3539279) (lf 1107994370789785670) (lf 43433863553039)) (node (lf 7583703087) (lf 7896134288639582126104) (lf 115460130095146) (lf 7583703087)) (node (lf 1062970472097464460) (lf 9150566937645734903848) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175128783) (lf 9298140914424935563348) (lf 16175128783) (lf 16175128783))) (node (node (lf 100066162573463) (lf 5829855753602429288464) (lf 82472767504396) (lf 100066162573463)) (node (lf 135802102669479) (lf 8043591149838238384156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531274456747122708) (lf 9371927868729675431980) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 9372063017957968232630) (lf 945844441829752844) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8117414157133615939724) (lf 7379508356586416799760) (lf 909817294615035924) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 9297933719155262193694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905995) (lf 7822338320538517733428) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578889919) (lf 747686059164614682) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 828759099802173576) (lf 9371702677753190219800) (lf 111061009776666) (lf 828759099802173576)) (node (lf 1548449) (lf 6641611585233067819048) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 9298059835337991585850) (lf 14967070927) (lf 14967070927)) (node (lf 3359007) (lf 1157560355305472038) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1220745) (lf 3522847) (lf 11408850977) (lf 1220745)) (node (lf 1342104577880981547) (lf 7379472332187444281368) (lf 137449289236506) (lf 1342104577880981547)) (node (lf 1450145) (lf 7822203205952626606120) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9150512904345811009594) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961593105864873598986) (lf 3342675) (lf 141303083515978) (lf 9961593105864873598986)) (node (lf 7583703057) (lf 8043735262827291246616) (lf 7453376411968333201450) (lf 7583703057)) (node (lf 43435743043599) (lf 9372062974519473537064) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114652879) (lf 9150566962934502342742) (lf 17114652879) (lf 17114652879))) (node (node (lf 1253401) (lf 6862873421732043227152) (lf 7748326142271943819276) (lf 1253401)) (node (lf 135801968418983) (lf 7527091322972686172188) (lf 135801968418983) (lf 135801968418983)) (node (lf 990910679573217428) (lf 7527082325669036064814) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872528070710259286072) (lf 1125988426924900364) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 52228882915351) (lf 9371756716550672252944) (lf 7748434233061047418900) (lf 52228882915351)) (node (lf 4094124085) (lf 9297942726354516951070) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 7822347327737772490804) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056895) (lf 1157522971104264218) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11342651529) (lf 3506477) (lf 11946696754) (lf 11342651529)) (node (lf 97318390292645) (lf 8043564126041450856472) (lf 134151828439082) (lf 97318390292645)) (node (lf 126458200129735) (lf 7527091329569755938856) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827037) (lf 9371864833728054919240) (lf 1827037) (lf 1827037))) (node (node (lf 44533509398537) (lf 3408225) (lf 1157562559697469558) (lf 44533509398537)) (node (lf 168229171806259) (lf 6862900449926877265948) (lf 137452242026566) (lf 168229171806259)) (node (lf 14966972615) (lf 8855247897879028072492) (lf 14966972615) (lf 14966972615)) (node (lf 16443662547) (lf 88520619204628) (lf 16443662547) (lf 16443662547))) (node (node (lf 7969822190145161560200) (lf 7600761199080276983824) (lf 97865930522636) (lf 7969822190145161560200)) (node (lf 8120639541) (lf 9371783744745506291740) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 7600959373956556062766) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1702429936633724986) (lf 909815644944941070) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8191210140627843104910) (lf 7896161305839299887120) (lf 747687708163620886) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 7600896314765679738910) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 7379535399074901999670) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 1157562553523453978) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033385995) (lf 3522875) (lf 13557309514) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 7600878297068635340824) (lf 909835987386449990) (lf 8707709976289488437388)) (node (lf 118761216090248) (lf 7896107275837910876200) (lf 118761216090248) (lf 118761216090248)) (node (lf 1982694) (lf 9298140907827865796680) (lf 1982694) (lf 1982694))) (node (node (lf 46731190542357) (lf 3342711) (lf 1125990075923906568) (lf 46731190542357)) (node (lf 103915996995749) (lf 7895963154052764991516) (lf 1098993771087544390) (lf 103915996995749)) (node (lf 14027448521) (lf 9297996777246626889772) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863572) (lf 1157522969896304648) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120407194837147) (lf 6862945479326081286160) (lf 82472901722126) (lf 120407194837147)) (node (lf 67624059232283) (lf 7896161312436369653788) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061472918) (lf 9298239972726016966702) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 909815645347594260) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 7379400274593406222360) (lf 97866601611286) (lf 1368103)) (node (lf 12819325103) (lf 8043699237328807100446) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 9298077847537477845046) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 141300801503306) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13758505101) (lf 3195211) (lf 17248993398) (lf 13758505101)) (node (lf 11745452199) (lf 8043681219631762702360) (lf 97867675353126) (lf 11745452199)) (node (lf 12249052440094493458444) (lf 9371873823335123632168) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8120770601) (lf 8855392031758801862734) (lf 8120770601) (lf 8120770601))) (node (node (lf 47830836387863) (lf 3473789) (lf 6272532573176966791180) (lf 47830836387863)) (node (lf 30239992635415) (lf 7600842270470639566876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089990970954121427) (lf 7822347323339725979692) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672215) (lf 1157509776025010188) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127537679366701088780) (lf 7895981161854204739600) (lf 137448483930126) (lf 85837127537679366701088780)) (node (lf 105015911276699) (lf 9372080982320913285148) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 8043618184630142189620) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 909815645481811990) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833174537) (lf 8043492068447412797464) (lf 11007115290) (lf 31338833174537)) (node (lf 466977) (lf 9372026940224896368670) (lf 466977) (lf 466977)) (node (lf 6376087639) (lf 9150666024534118629430) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 17248337958) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1351829) (lf 3260711) (lf 891806195512819754) (lf 1351829)) (node (lf 102816082665643) (lf 7895981166252251250712) (lf 801732004143317030) (lf 102816082665643)) (node (lf 1630279) (lf 9150368779262130241576) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 9371900854828492554298) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 113811198828687) (lf 3490133) (lf 141303083581522) (lf 113811198828687)) (node (lf 16174686383) (lf 8043744270026546003992) (lf 115460666966066) (lf 16174686383)) (node (lf 12322848423588720590862) (lf 7527055302971760164908) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654084739278) (lf 9298239994716249522262) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 48932092846101) (lf 7822104113566684741648) (lf 11007000588) (lf 48932092846101)) (node (lf 135801968320663) (lf 9150404801462079504412) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716052) (lf 8043591159733843034158) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1153058410315284696) (lf 725164211931660302) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86441664369572614550798358) (lf 8043618164838932889616) (lf 15838904340) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 7822230222052832739358) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439179) (lf 9371873829932193398836) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105599) (lf 1157533966220705818) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187435657) (lf 3162419) (lf 909824992068845618) (lf 110511187435657)) (node (lf 95119232770189) (lf 6862999526919656341528) (lf 891810593760657458) (lf 95119232770189)) (node (lf 44535120453641) (lf 9150404808059149271080) (lf 44535120453641) (lf 44535120453641)) (node (lf 1826977) (lf 9298086864632337252424) (lf 1826977) (lf 1826977))) (node (node (lf 82209907429036952849055752) (lf 3514795) (lf 738671711876186120) (lf 82209907429036952849055752)) (node (lf 133053122248883) (lf 7895918118056491204636) (lf 135253487173706) (lf 133053122248883)) (node (lf 8191291231262545068174) (lf 7379517379178834346028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 725157614459142152) (lf 16577880243) (lf 16577880243))) (node (node (lf 50029859676187) (lf 6198817656675055681552) (lf 15838838796) (lf 50029859676187)) (node (lf 12416639157) (lf 7896107269240841109532) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 9371846805035894243374) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067229403) (lf 134151224279054) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 270365) (lf 9371900831738748370960) (lf 891802896239738902) (lf 270365)) (node (lf 1564735) (lf 8855274911780210950174) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 8043618185729653817398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 141298654019626) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42332338626571) (lf 3440961) (lf 14093918290) (lf 42332338626571)) (node (lf 25841409253391) (lf 9297978751853001097240) (lf 1107994370991112262) (lf 25841409253391)) (node (lf 1486230763086635018) (lf 9298059825442386935848) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577781959) (lf 9372062992111659581512) (lf 16577781959) (lf 16577781959))) (node (node (lf 1243039680132513813) (lf 3506553) (lf 108860778528776) (lf 1243039680132513813)) (node (lf 134702322573461) (lf 6715389547731715719196) (lf 1108015264262176842) (lf 134702322573461)) (node (lf 16174948557) (lf 7822320301741961707564) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982617780) (lf 891801246032773128) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119857371906203) (lf 7895963147455695224848) (lf 11007016974) (lf 119857371906203)) (node (lf 67623924949035) (lf 9371900838335818137628) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401673) (lf 7379517383576880857140) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227422780) (lf 725164212468531222) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 161631833489447) (lf 8043483061248158040088) (lf 115458787917846) (lf 161631833489447)) (node (lf 12819292319) (lf 7896161313535881281566) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 9298086854736732602422) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 17248911524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13758603405) (lf 3391821) (lf 909835987185123398) (lf 13758603405)) (node (lf 12819226791) (lf 7600977376260437671960) (lf 15839051814) (lf 12819226791)) (node (lf 130305886871693) (lf 9371900844932887904296) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 9298239990318203011150) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1252047977422454807) (lf 3383707) (lf 1098956383799328780) (lf 1252047977422454807)) (node (lf 65424633159703) (lf 6715425576528734748700) (lf 65424633159703) (lf 65424633159703)) (node (lf 133055538446547) (lf 9298113870836938735660) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775308983) (lf 765700456734605324) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86322065875085) (lf 9297933711458680799248) (lf 82473304375316) (lf 86322065875085)) (node (lf 138001528610971) (lf 7822176178857304195102) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 7600959377255090946100) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 141303083089942) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335525) (lf 6641584554839210524696) (lf 6272640667264605274138) (lf 101716168335525)) (node (lf 1564861) (lf 6641602578033813061672) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 9372062982216054931510) (lf 6376054863) (lf 6376054863)) (node (lf 3293467) (lf 1157536166049300518) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 40133852274697) (lf 3195179) (lf 945849391041364010) (lf 40133852274697)) (node (lf 12483657899) (lf 6641611576436974796824) (lf 134151560003622) (lf 12483657899)) (node (lf 179226167279687) (lf 7527082322370501181480) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056863) (lf 8855419042361449857082) (lf 1056863) (lf 1056863))) (node (node (lf 927837191354318991) (lf 3473751) (lf 1157562557281550418) (lf 927837191354318991)) (node (lf 11879653521) (lf 9298140881439586730008) (lf 137450899849266) (lf 11879653521)) (node (lf 114912858267791) (lf 6715425585324827770924) (lf 114912858267791) (lf 114912858267791)) (node (lf 139653413453998) (lf 9298239996915272777818) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 84628054252200188107194376) (lf 9371630615761105649680) (lf 1107975677682827276) (lf 84628054252200188107194376)) (node (lf 9076653869361651826838) (lf 7527109337371195686940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907539) (lf 7896026214343152943150) (lf 65427317907539) (lf 65427317907539)) (node (lf 1153058410180837560) (lf 747686058359308302) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 105014032031895) (lf 7896107262643771342864) (lf 7748524305053594992660) (lf 105014032031895)) (node (lf 8389107757) (lf 7379517371482252951582) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 9371900851529957670964) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 945844442769276954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3309875) (lf 1107983375673507890) (lf 1006739467)) (node (lf 130304007577765) (lf 7822230218754297856024) (lf 1125997774384349234) (lf 130304007577765)) (node (lf 12101460473106039095304) (lf 7600896320263237877800) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810593) (lf 8855392028460266979400) (lf 1810593) (lf 1810593))) (node (node (lf 114908697059465) (lf 3457393) (lf 738672811387830280) (lf 114908697059465)) (node (lf 31339638579221) (lf 9297870667660967264284) (lf 135254024044626) (lf 31339638579221)) (node (lf 7583965263) (lf 9371765739143089799212) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028083) (lf 725162012505718792) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 50029859659787) (lf 7379409277394614468624) (lf 7453376395475658784780) (lf 50029859659787)) (node (lf 12416622761) (lf 9371846795140289593372) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 8043735274921919152174) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578857147) (lf 1157562552718147598) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1319069) (lf 9372026932528314974224) (lf 1107975678353915926) (lf 1319069)) (node (lf 8523341883) (lf 7600959365160463040542) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 7822320307239519846454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 1343521) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42334217707533) (lf 3547567) (lf 1933441) (lf 42334217707533)) (node (lf 97318524510375) (lf 7896044216647034552344) (lf 1107996570014367818) (lf 97318524510375)) (node (lf 119860593524939) (lf 7896125290236420390952) (lf 119860593524939) (lf 119860593524939)) (node (lf 925769) (lf 9298113888429124780108) (lf 925769) (lf 925769))) (node (node (lf 14295441557) (lf 3244411) (lf 16375676936) (lf 14295441557)) (node (lf 134702322458773) (lf 7822194192156302082076) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948497) (lf 9150485875051465343020) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 141303619846152) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 9371702673355143708688) (lf 7453250295785603809294) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9371909845535072895004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 7896026217641687826484) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 1157516373765963798) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 127005875364007) (lf 6420178589958019465240) (lf 137449020801046) (lf 127005875364007)) (node (lf 17114325151) (lf 8043744273325080887326) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 8043744286519220420662) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 141304022728826) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1171471) (lf 3359055) (lf 141303083483206) (lf 1171471)) (node (lf 3288719405) (lf 9298077831044803428376) (lf 97867943788586) (lf 3288719405)) (node (lf 990906280989769868) (lf 9298122875837170237480) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138554371571884) (lf 8855401042256591503444) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 118208171548823) (lf 3506559) (lf 738672811656265740) (lf 118208171548823)) (node (lf 101717107957911) (lf 7600869292068403839004) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531274456747122770) (lf 9371909854331165917228) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 135805189939383) (lf 17248124940) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 121508719730843) (lf 7527055287578597376016) (lf 84672327663636) (lf 121508719730843)) (node (lf 138001260044443) (lf 6862963501421172195358) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 9298059832039456702516) (lf 1794139) (lf 1794139)) (node (lf 14093889002893308837950) (lf 1157562553255018518) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 828759099802173604) (lf 7600815246673852039192) (lf 97866870046746) (lf 828759099802173604)) (node (lf 2105535) (lf 7822194198753371848744) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 8043681238323460374586) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 134151559979046) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1188989886728962057) (lf 3326251) (lf 1107978977626996778) (lf 1188989886728962057)) (node (lf 33538124898317) (lf 7527055291976643887128) (lf 891806195714146346) (lf 33538124898317)) (node (lf 127008023109831) (lf 8043591156435308150824) (lf 127008023109831) (lf 127008023109831)) (node (lf 729169) (lf 9150666026733141884986) (lf 729169) (lf 729169))) (node (node (lf 26939175854093) (lf 3490139) (lf 141304023318650) (lf 26939175854093)) (node (lf 1466419) (lf 9372080980121890029592) (lf 115462009143366) (lf 1466419)) (node (lf 113813078204559) (lf 7600869300864496861228) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177905) (lf 9372063014101892137072) (lf 16175177905) (lf 16175177905))) (node (node (lf 119307280507017) (lf 6641530507245635469328) (lf 93467883945996) (lf 119307280507017)) (node (lf 3825655833) (lf 8043618171436002656284) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 8043618181331607306286) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 10805690382) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122606218043535) (lf 9371846788543219826704) (lf 6272586621870053474326) (lf 122606218043535)) (node (lf 12685107357) (lf 8043600158137004769310) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 9298140896832749518900) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 141303619993626) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1812062219) (lf 3506485) (lf 13288128545) (lf 1812062219)) (node (lf 130304812884109) (lf 9371756720948718764056) (lf 1933476) (lf 130304812884109)) (node (lf 972891882211819656) (lf 9371783751342576058408) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105553) (lf 9150548940839411433544) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850312) (lf 3211639) (lf 11006967816) (lf 7674638256168252850312)) (node (lf 11363464596172608782356) (lf 7379454319987958022172) (lf 16779149434) (lf 11363464596172608782356)) (node (lf 7583965257) (lf 7822257251347178405932) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 747686057956655112) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404368998033204142090) (lf 9297870661063897497616) (lf 1108015260101427212) (lf 10404368998033204142090)) (node (lf 16711622825) (lf 9371864809538799108124) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 9298122879135705120814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663513274) (lf 801729254290505748) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 11611218085) (lf 6420169582758764707864) (lf 7748380190965030502422) (lf 11611218085)) (node (lf 4228243487) (lf 8855337962174994251806) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 9150485880549023481910) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 108862657576993) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887797121270329483274) (lf 3293511) (lf 1998977) (lf 9887797121270329483274)) (node (lf 11879702695) (lf 7527172385566955733016) (lf 1126015366570393682) (lf 11879702695)) (node (lf 14631420107) (lf 7896134297435675148328) (lf 14631420107) (lf 14631420107)) (node (lf 598057) (lf 9372026965513663807564) (lf 598057) (lf 598057))) (node (node (lf 14295670933) (lf 3375485) (lf 1098993766926794760) (lf 14295670933)) (node (lf 1499191) (lf 9371720694350722990108) (lf 1499191) (lf 1499191)) (node (lf 185823505580115) (lf 7822338316140471222316) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672243) (lf 725157614727577612) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 33537051025421) (lf 7379472327789397770256) (lf 115458251046926) (lf 33537051025421)) (node (lf 103916399583387) (lf 9371927859933582409756) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901657) (lf 7527109350565335220276) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 1157522970835828758) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 126456052383911) (lf 7379409281792660979736) (lf 1098993767866318870) (lf 126456052383911)) (node (lf 516129) (lf 8855419026968287068190) (lf 516129) (lf 516129)) (node (lf 16980353229) (lf 9371909859828724056118) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 1157522971909570598) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43433863667727) (lf 3195219) (lf 1157560357452955718) (lf 43433863667727)) (node (lf 3288703017) (lf 8855364980474223640600) (lf 15839084586) (lf 3288703017)) (node (lf 1062970472298815628) (lf 9150666016837537234984) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16175128751) (lf 9371927890719907987540) (lf 16175128751) (lf 16175128751))) (node (node (lf 117658348617879) (lf 6198790635077291409424) (lf 7748308127873434304524) (lf 117658348617879)) (node (lf 135802102669463) (lf 9297969746852769595420) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 9150666019036560490540) (lf 134704738771155) (lf 134704738771155)) (node (lf 9150697582724241866934) (lf 1157540562351046668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615890572) (lf 7527082309176361648144) (lf 945846091634065428) (lf 8117414157133615890572)) (node (lf 9224227824150619963546) (lf 6862972508620426952734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626341195803) (lf 7896125296833490157620) (lf 67626341195803) (lf 67626341195803)) (node (lf 17114816735) (lf 1157516374034399258) (lf 17114816735) (lf 17114816735))) (node (node (lf 828759099802157192) (lf 6420241640352802766872) (lf 115459056353306) (lf 828759099802157192)) (node (lf 2105533) (lf 6715398561528040243240) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 7822338323837052616762) (lf 17114587355) (lf 17114587355)) (node (lf 3408159) (lf 1125991177113255974) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1351817) (lf 3162407) (lf 11409825834) (lf 1351817)) (node (lf 1342097980676988938) (lf 7527046284777389129752) (lf 9076743924857162055706) (lf 1342097980676988938)) (node (lf 2105521) (lf 7895990182247599030312) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 7896161328929044070458) (lf 17114587343) (lf 17114587343))) (node (node (lf 96217938927759) (lf 3375445) (lf 141303620386890) (lf 96217938927759)) (node (lf 11879702701) (lf 8855392002071987912728) (lf 9224317886243199926314) (lf 11879702701)) (node (lf 12322848423588720623686) (lf 9372080988917983051816) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114652847) (lf 9298140915524447191126) (lf 17114652847) (lf 17114652847))) (node (node (lf 13745439023113) (lf 7379382255796850196496) (lf 1098962980869193740) (lf 13745439023113)) (node (lf 135801968418967) (lf 7822239228152575868956) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406036) (lf 7600869301964008489006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554777) (lf 1157562552583929868) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 34636696870927) (lf 7379517363785671557136) (lf 108861583835156) (lf 34636696870927)) (node (lf 4094124077) (lf 6715425577628246376478) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 7896134304032744914996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056893) (lf 10805788698) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13490135177) (lf 3359023) (lf 17248436274) (lf 13490135177)) (node (lf 97318390292621) (lf 9297942723055982067736) (lf 1107978977828323370) (lf 97318390292621)) (node (lf 126458200178887) (lf 7822239234749645635624) (lf 126458200178887) (lf 126458200178887)) (node (lf 1827033) (lf 7822347338732888768584) (lf 1827033) (lf 1827033))) (node (node (lf 82209907356971112272592904) (lf 3440993) (lf 76974940848136) (lf 82209907356971112272592904)) (node (lf 102816619602099) (lf 7379409283991684235292) (lf 115462277578826) (lf 102816619602099)) (node (lf 122609439662223) (lf 9150395803058917769260) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662515) (lf 141303753916449) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 7822122127965194256400) (lf 108861046964236) (lf 1269787)) (node (lf 3825541145) (lf 7527172387765978988572) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 7822320302841473335342) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140467) (lf 945844441963970574) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8191210140627843072142) (lf 8043735258429244735504) (lf 765702106673135638) (lf 8191210140627843072142)) (node (lf 12684992669) (lf 7822257243650597011486) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 7527109351664846848054) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 91270471270433) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033517067) (lf 3350935) (lf 17248632906) (lf 5033517067)) (node (lf 1433647) (lf 7822239225953552613400) (lf 945864784405479494) (lf 1433647)) (node (lf 1663051) (lf 8043681228427855724584) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 9298239987019668127816) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 3408249) (lf 91268592222216) (lf 46732801155093)) (node (lf 134702859460787) (lf 8043537106642709839900) (lf 9076743949046417866822) (lf 134702859460787)) (node (lf 16174948559) (lf 9371783753541599313964) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863540) (lf 9127075848) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 120409073885339) (lf 7379454313390888255504) (lf 6272586617472006963214) (lf 120409073885339)) (node (lf 34638576115755) (lf 8043735265026314502172) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798001593970114710) (lf 9372026949020989390894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727731888189) (lf 945844442366623764) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 30239724216359) (lf 7526974227183351070744) (lf 9224173760060007530518) (lf 30239724216359)) (node (lf 12819325087) (lf 7896134291938117009438) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 9371864823832450269238) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 115459727441953) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112710479126669) (lf 3244363) (lf 16778215457) (lf 112710479126669)) (node (lf 105015105904783) (lf 8855337958876459368472) (lf 108862791794726) (lf 105015105904783)) (node (lf 1495245659191222284) (lf 7896161319033439420456) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104396091597) (lf 9371900865823608832078) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 3506557) (lf 78074720927756) (lf 47832447000599)) (node (lf 65424633258023) (lf 7822203199355556839452) (lf 65424633258023) (lf 65424633258023)) (node (lf 119861130461395) (lf 8043708252224643252268) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672183) (lf 90170759151628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280084) (lf 8043555114444149587984) (lf 9076689875064563744782) (lf 85837127663781805736280084)) (node (lf 138001528610995) (lf 6420223629252828135454) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 9297996781644673400884) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 945844442500841494) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2751782921) (lf 9297870665461944008728) (lf 909817295017689114) (lf 2751782921)) (node (lf 1056825) (lf 9372062969021915398174) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 9298239977124063477814) (lf 6376087631) (lf 6376087631)) (node (lf 3195163) (lf 891803996489564198) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 90169886736520) (lf 3309863) (lf 1157533967294447658) (lf 90169886736520)) (node (lf 102266259734699) (lf 8043555118842196099096) (lf 11141414950) (lf 102266259734699)) (node (lf 47834058006599) (lf 9297942731852075089960) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 8043744288718243676218) (lf 778333) (lf 778333))) (node (node (lf 95668115996815) (lf 3539285) (lf 141303620452434) (lf 95668115996815)) (node (lf 11879686313) (lf 8855401009271242670104) (lf 15839150130) (lf 11879686313)) (node (lf 14027448523) (lf 7600842279266732589100) (lf 14027448523) (lf 14027448523)) (node (lf 139654084739246) (lf 9372026971011221946454) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 84628054144109948558278664) (lf 7895891089861657165840) (lf 891802895568650252) (lf 84628054144109948558278664)) (node (lf 7010591510958326464662) (lf 9297978754052024352796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 9297969756748374245422) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 1157509776159227918) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614550798350) (lf 7527172381168909221904) (lf 16375775252) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 7896161325630509187124) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 909815645750247450) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261177481) (lf 3195187) (lf 1157536166854606898) (lf 110512261177481)) (node (lf 130303739125925) (lf 7379508360984463310872) (lf 909824992270172210) (lf 130303739125925)) (node (lf 5973286983) (lf 9297978760649094119464) (lf 5973286983) (lf 5973286983)) (node (lf 1810649) (lf 9371873840927309676616) (lf 1810649) (lf 1810649))) (node (node (lf 79724190736521) (lf 3539297) (lf 81372987424776) (lf 79724190736521)) (node (lf 133053390684339) (lf 8043492070646436053020) (lf 137452510462026) (lf 133053390684339)) (node (lf 1712209) (lf 7527091331768779194412) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 725160912994074632) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029725442059) (lf 6346391609265000529936) (lf 16375709708) (lf 50029725442059)) (node (lf 12416639145) (lf 8043681221830785957916) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415255) (lf 7822338317239982850094) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229371) (lf 141303619895310) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270361) (lf 8043744265628499492880) (lf 909817294749253654) (lf 270361)) (node (lf 4228341815) (lf 9150422816960100646942) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 8855274924974350483510) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3514795) (lf 97867541135393) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143932939) (lf 3473729) (lf 17248698450) (lf 42333143932939)) (node (lf 11142112670088899674150) (lf 9371765728147973521432) (lf 1126008769500627014) (lf 11142112670088899674150)) (node (lf 1486237360156401674) (lf 9371846801737359360040) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577781927) (lf 9372081006510169096264) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537345173) (lf 3539321) (lf 111059801817096) (lf 10537345173)) (node (lf 134702591025317) (lf 6862963500321660567580) (lf 1108019662308687946) (lf 134702591025317)) (node (lf 14027432081) (lf 7896107278036934131756) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 909815644542287880) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952629915) (lf 8043537100045640073232) (lf 1107975677817045006) (lf 981886983952629915)) (node (lf 67623924949019) (lf 8043744272225569259548) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 7527091336166825705524) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227422780) (lf 1157509776696098838) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 161631833538599) (lf 9297861658262689251352) (lf 15838920726) (lf 161631833538599)) (node (lf 17114325175) (lf 8043735266125826129950) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 7896161326730020814902) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 17248977060) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13758734477) (lf 3457357) (lf 1157536168196784198) (lf 13758734477)) (node (lf 11745419407) (lf 7822338305145354944536) (lf 16375922726) (lf 11745419407)) (node (lf 130306155323533) (lf 8043744278822639026216) (lf 130306155323533) (lf 130306155323533)) (node (lf 138554573168844) (lf 9372026966613175435342) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1252047979033067543) (lf 3408255) (lf 9076437672385918910476) (lf 1252047979033067543)) (node (lf 93696104730989123407855638) (lf 6862999529118679597084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 9371900847131911159852) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 9395511308) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 103914386186389) (lf 9371720687753653223440) (lf 7305586274501646270484) (lf 103914386186389)) (node (lf 102816351084699) (lf 8043537107742221467678) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 7822320306140008218676) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893577470014) (lf 1107974029086474262) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 92919941079177) (lf 6715371531134182948888) (lf 91269800181786) (lf 92919941079177)) (node (lf 1564857) (lf 7379472340983537303592) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 9372080996614564446262) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 945847192018108454) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 40134926016521) (lf 3244331) (lf 1157540564364312618) (lf 40134926016521)) (node (lf 12483674283) (lf 6715398552731947221016) (lf 1107976778805067814) (lf 12483674283)) (node (lf 179226167328839) (lf 7600869298665473605672) (lf 179226167328839) (lf 179226167328839)) (node (lf 761945) (lf 9150566947541339553850) (lf 761945) (lf 761945))) (node (node (lf 113261375897743) (lf 3539287) (lf 17248977132) (lf 113261375897743)) (node (lf 16174686377) (lf 9371927857734559154200) (lf 9076743938051301589042) (lf 16174686377)) (node (lf 14027448463) (lf 6862999537914772619308) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 9372026973210245202010) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 5829873768000938803216) (lf 6272640659568023879692) (lf 84122774184073)) (node (lf 1515577) (lf 7600896313666168111132) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 9150404811357684154414) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 1157516373229092878) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 8855337954478412857360) (lf 9076689878363098628116) (lf 105014032031887)) (node (lf 8389107741) (lf 7600878300367170224158) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139035) (lf 8043744285419708792884) (lf 138003542139035) (lf 138003542139035)) (node (lf 3195139) (lf 1157540563290570778) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1812045835) (lf 3326259) (lf 1157560356110778418) (lf 1812045835)) (node (lf 130304007577741) (lf 7896017195049270280216) (lf 13288898630) (lf 130304007577741)) (node (lf 114912455614601) (lf 8043618178033072422952) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 9298113886230101524552) (lf 1777873) (lf 1777873))) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 82472499068936) (lf 6493974569610265067656)) (node (lf 33538661834773) (lf 9371657643955939688476) (lf 137453047332946) (lf 33538661834773)) (node (lf 5436465169) (lf 7379535393577343860780) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320661) (lf 725164211529007112) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50031738740763) (lf 7526983229984559317008) (lf 1098987170125365260) (lf 50031738740763)) (node (lf 12416622745) (lf 7822338307344378200092) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 9298113871936450363438) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 693635715132768276) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319065) (lf 5829873772398985314328) (lf 1125990076863430678) (lf 1319065)) (node (lf 4228309039) (lf 7822320294045380313118) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 7896107283534492270646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 1343649) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217805837) (lf 3162439) (lf 2105580) (lf 42334217805837)) (node (lf 97318524510351) (lf 8043618169236979400728) (lf 1126010968523882570) (lf 97318524510351)) (node (lf 119860593524939) (lf 8043699242826365239336) (lf 119860593524939) (lf 119860593524939)) (node (lf 925737) (lf 9371900864724097204300) (lf 925737) (lf 925737))) (node (node (lf 12147990677) (lf 3277179) (lf 135249057988616) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 7895981168451274506268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 9298059827641410191404) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 1107974028146950152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15944730714125) (lf 6420241635954756255760) (lf 97866064740366) (lf 15944730714125)) (node (lf 103916399648939) (lf 8855419025868775440412) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 9297978767246163886132) (lf 5973385241) (lf 5973385241)) (node (lf 139105067180253) (lf 765700457405693974) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 100067236446375) (lf 6641539518842936737816) (lf 1098987170796453910) (lf 100067236446375)) (node (lf 9371806279240076607646) (lf 8855401012569777553438) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 8855401025763917086774) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 765703206922960934) (lf 3277079) (lf 3277079)))) (node (node (node (lf 25840603766799) (lf 3457359) (lf 134153706717217) (lf 25840603766799)) (node (lf 3288719401) (lf 9371864807339775852568) (lf 108863060230186) (lf 3288719401)) (node (lf 1062963875027697804) (lf 9371909852132142661672) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135039063399170220) (lf 9298122900026426048596) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 118209782161559) (lf 3539327) (lf 6124994649384040972300) (lf 118209782161559)) (node (lf 135802102669491) (lf 7822230220953321111580) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544200349672429731860) (lf 8855419034664868462636) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372063017957968363734) (lf 891801246301208588) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 6936696433977169445004) (lf 7600842263873569800208) (lf 747687708029403156) (lf 6936696433977169445004)) (node (lf 7010609527555859234970) (lf 7822194193255813709854) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 9371846808334429126708) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114816759) (lf 90170759266330) (lf 17114816759) (lf 17114816759))) (node (node (lf 792726454291169416) (lf 7822176175558769311768) (lf 9224173762259030786074) (lf 792726454291169416)) (node (lf 1548473) (lf 7895981175048344272936) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 8855337977568157040698) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 141303620091942) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 10268844169) (lf 3391789) (lf 1157560355573907498) (lf 10268844169)) (node (lf 1351112876781576234) (lf 7600842268271616311320) (lf 909820594223661098) (lf 1351112876781576234)) (node (lf 1035945575865450695) (lf 9371756729744811786280) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1056857) (lf 9372026955618059157562) (lf 1056857) (lf 1056857))) (node (node (lf 44531361898509) (lf 3539291) (lf 135256305745953) (lf 44531361898509)) (node (lf 32439284441139) (lf 6346391615862070296604) (lf 15839313990) (lf 32439284441139)) (node (lf 14966972619) (lf 7822230229749414133804) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011597390000) (lf 9372081028500401651824) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6789122479188201341064) (lf 6715317483540607893520) (lf 7305676342096147333132) (lf 6789122479188201341064)) (node (lf 8120639543) (lf 8855274910680699322396) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 9297996778346138517550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827243499579) (lf 17248141326) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7010483411371519295630) (lf 7600977371862391160848) (lf 84672461881366) (lf 7010483411371519295630)) (node (lf 16980091067) (lf 9150404802561591132190) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 9371927873127721943092) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260675) (lf 1107974029354909722) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2885804043) (lf 3359031) (lf 13288874054) (lf 2885804043)) (node (lf 6936768500368374268044) (lf 6863008534118911098904) (lf 1999012) (lf 6936768500368374268044)) (node (lf 114362699792520) (lf 7527172394363048755240) (lf 114362699792520) (lf 114362699792520)) (node (lf 1712289) (lf 9298122893429356281928) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 909817293809729544) (lf 7674638256168252833928)) (node (lf 1387141674337476628) (lf 7527028272577902870556) (lf 16510779510) (lf 1387141674337476628)) (node (lf 5436416017) (lf 7896044227642150830124) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 1157516372826439688) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10404369013426366930954) (lf 6346436645261274316816) (lf 81373390077966) (lf 10404369013426366930954)) (node (lf 16711622809) (lf 7896134290838605381660) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 9371909855430677545006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663316666) (lf 10805739540) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12148088997) (lf 6641530511643681980440) (lf 1062940781591183382) (lf 12148088997)) (node (lf 8523341871) (lf 9150485867354883948574) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 9298059833138968330294) (lf 8389369947) (lf 8389369947)) (node (lf 3211535) (lf 108862658322502) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9887797121271134789642) (lf 3342663) (lf 2105588) (lf 9887797121271134789642)) (node (lf 11879702671) (lf 7600959361861928157208) (lf 1126035157779693686) (lf 11879702671)) (node (lf 1679437) (lf 8855364989270316662824) (lf 1679437) (lf 1679437)) (node (lf 8121098313) (lf 9372062994310682837068) (lf 8121098313) (lf 8121098313))) (node (node (lf 954862087519273109) (lf 3391869) (lf 1108015259832991752) (lf 954862087519273109)) (node (lf 31339772796967) (lf 6641611578635998052380) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823505596499) (lf 7896125292435443646508) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775538391) (lf 1157506477490077708) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 51129237069837) (lf 7527046280379342618640) (lf 15838855182) (lf 51129237069837)) (node (lf 138001394393259) (lf 9298239962830412316700) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384981) (lf 7600896326860307644468) (lf 14564384981) (lf 14564384981)) (node (lf 139104664395965) (lf 10805755926) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 126456052433063) (lf 7600770210677578252312) (lf 9076743922658138800150) (lf 126456052433063)) (node (lf 499769) (lf 9150566932148176764958) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 9150566945342316298294) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 11140382753) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9961448981879765196810) (lf 3227987) (lf 1126008769299300422) (lf 9961448981879765196810)) (node (lf 3288702993) (lf 9298086838244058185752) (lf 16375955498) (lf 3288702993)) (node (lf 1695823) (lf 9298239969427482083368) (lf 1695823) (lf 1695823)) (node (lf 17114734799) (lf 9298239993616737894484) (lf 17114734799) (lf 17114734799))) (node (node (lf 963870386419859607) (lf 6346364587667236257808) (lf 6125012663782550487052) (lf 963870386419859607)) (node (lf 105015642841255) (lf 9371756723147742019612) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206611) (lf 9372026947921477763116) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957162926262) (lf 141303083008012) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302559) (lf 7822230214356251344912) (lf 91269397528596) (lf 1302559)) (node (lf 9224218816401005428890) (lf 7379481342685233922078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 67626072694859) (lf 8043699249423435006004) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114816703) (lf 765700457674129434) (lf 17114816703) (lf 17114816703))) (node (node (lf 1400875) (lf 6641602569237720039448) (lf 15838953498) (lf 1400875)) (node (lf 1515697) (lf 7379481348182792060968) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 7896125300132025040954) (lf 14967070879) (lf 14967070879)) (node (lf 3440927) (lf 1157562554328760358) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p35477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c9d14ef59de23bd420553dd8c5618b420553db8d520c4a9ecc5d708e91a7e3c9869ea7af114c25653d593be01dc50f53b190960faa5dac4e709d21abc2d94b7f976a01ec03c8b7e976b2ed403b8d248dff4ec41f546fb8df6190c37f53d3862a4f4635682aea79f0d3415253cd8a9e4f129e5c7b1115d4f260e8830ea78f1eac46453c58c461fc447088a497fb30c41df8bfca78716ec9de538fa71e058a9e0c84b103f238440f53bd8bca4ef215cc3af05714efe0da85df00e205ea9dec54b09b2188c27b93bb914a2226470888891571ebc4558622a773493428c925a90e30e5443853b78c4e12b2438c5c90446119c41288ad10e14ed618c86d727670fac9b693b190924ebe47688ea8fa7234c3e953aba4ba160492b42b9870a0c6414f83eb27560ae241cc8e110714eb615f83eb275720e4470884aa75315b438953a790fe1fa645f87e8a74b0d3c93a53a389a21a7a9d0c36705fe3ba635882b09dcf3ba4773840a83770a3c1d081bb047d3f567e98fd508154e7e0db81230c72102a9cec1bb03f94e6e0b59399857e1fcc41dc8cb10754e5e3548644a72b1944322539387420a3c205411f836e047a0cfc1b3033d4e462b384cb08894e3e3fb83eb0f5e21429c6c64b04da1dfc34a538ba00640042054fd99fae3f64205538989be4ce699c87d2a70f22c440c5301889a4c0410453858c961912091c1b702454e0e0d983c7033d4e0699b887ea6ff4b6c432537d8c921912405c08510164dee45f87c0a6f31e142f78774a6ef191c32253758eee191c380537386e2085a9b8c86f116e1fd29b7c7850be61dd29b6c7850ee94dae3c385cd07d605ac425936991c21fc29b3c87f11ab22fc46a53658d5a1912448c8ed112121d647688748faf22c43eb53638c7a18cc001847ca6c3160c99f53198c7a10242038069017530e63c98791187630cc32f8c388f3b1aac98c47978f3a1ac43cb8644a6834d042095359914221723d1c4512602082a3cbc79d0d621e5c3d147a79022137c3d38884a6ab00fc126820a9ef308643388f988f473de49818f9c8f2f191c3cb90648f331e4c3c6881510361e643d1880910d2072c228824708fe1a4a3cbc78f0f1a1e74358873d06821e4c3cb8693048e4d6497788150f3220240e5865d26aa1e74358878f0f1a1cf41a087930f2e1a4c123935925de20543cc88591012073c0e5935f0f22105436b86571d394d7e36a866508294d663ce878f0f1a1ac439e837120154cae995800126631e6c3f447978f3a1ac43c7878d0e7a0dc4805879708fe1e74358878f0f1a1cec2ba873d0682010c998881b0f4621a42289046a6631e4c3c78209043219c482b4797a6aa1924323879d0f1e1e34358873d06e21cec2ba86390c56169429e933126b21e5c28b935d89be21f43cc880910b2072c20a8e8b8f261e4474547978aea4d6480f804300021e5c3cc88092692072a9adc7a710394d663c9878d048e1a4c23f84a3267e407c1268f30a6631e3c3c6879d0d621cec2d29330a6ab1e743589354a6af206c3d0c0010f461e829aac64920f24c0c7e0535388a24c049775351a5f2104a9a7c7a710214d36408841726971e9c42f479d838a1e4c3c8878f0f1a18cc315879d0d52191c39d873d26321a3437b86f90aea0d042d7847f0a1e0b7424d934b054a4c7441790730f32216420b534ba0624cf481547e78302050404287e70f7f234c3df479d87ea1e4c3c7878d07fa409c3ce868d0d26190c123873d06820ddc1068671262a0b9c84c534983ce4d0e76c8fd1800e3f4298ad315039d1e7681381c507ea100c18887930f1e1e341fe847f0f3a1cfc39d834106ee190c357868f048e09a49a1931121263e8483e8f31093600f484493478b024d169838450a6230b9c9889334a6832174450880e8f3b11fc81381c507ea100c18887930f1e1e742d2849b08a619bc83a90650f261e3c3c682e726821e6441782a506821cf4321868f048e073c40787a310ba105c827c517209d219e0f081cc8f3b15d423f9027038a0fd420183110f1e1e34319862b0b5e1abc39e83410c8a19249a1907d1f1a41bc022933510621e744338450a687419499a82e7105e1e649a0c80910b207342098de58f261e4433186651bc94cee99d84169d17198c3328e8aa67f145c99ec41709be4cee42c933991a621f299bc8bf10cd4cd617382a4a6671ac43225331a11e1e443c786390c661b1436382cd0a094cbe28b9078a5e700dc979531f8f261e3c98f532d806e4cae0ab813ea6530b9c28b931ca64f0a8c98d84dca64b2284441532380aa3bfa990c8b111014c7e1178670a63b137c152931b9106228441a53198f221e3420183f50dee1be429c830ea62f073498ac8090f3220bc1524f49818e3d22989c15701994c460e792db105d4c3e1728f70a61b1e443c7840307fa1b1c98682d68f7723443dd530d8f221e3c28086c4a61722c44195309889e4c1e00088670f3722fc3cd4d498dae3522982c047089d4c0e3c8878f05961b1a980c81b25ff228443452fd808a114297dc451082e4be69728864a5ef02bc04952f58a6e109a979c15700bd4bc63cd8000a5df010c10552ed882e4bae42c92e98f324b9e3cb8000a5cb234c42c52e3917e205a970c6f7060e14fa96fc53709d94b7640a92db91a6202296cc7930f1a099434752d783a207d296ac4190875) (ReplayFast.packedGroup 6 0x3943c88e9d0aba02942ba878f1d3e0e5c2e681ad068250dc74080c51f3a059c79c86cd059a1fcc7c287ab263a222c27c40a58f1a1e4c1fa862b022e038420481a317ca0ff40958e1f28963a04a268a9b018a1d3438b80a506f9513608b80e1081218e42018123000a0482a25c78d0f26045c07084090c72100ca1b8a9b02421e343c9943701aa2a6aa1bc78d0f260fd4315811701c210240d18be50c7203940718e8f186213842a086f5289550863d486cf118e1c123a6c78f0f1a1e4c74f83970b9a1e4474e87830aaa1d347a4c8e31d671eac44584fa814b1e343c983f50c56045c070840903462f940958e1f030a060c0d6878f0f223a743c1863908065084a268e810aaa02940908eb31536004407180c5286e3d2461886cf0d9a0a9c18940a58f1a1e443c98e9d0aaa045c070878f1d3e0e5c2e681ad11a21e0c31e8409080e100c1fe83f50182001405f939f289226d454d87a906561f7442588a5022a0fac0528622a89b1e343c983f50c56038420481a317ca1e443c786390c66513406a80dd1536039474784e10b62150428186a90d8d51363c6879307ea18ac070840903462f943c8878f0c7218cc20183fd02422a6c0728e8f09c216c42a085070d520dc416b86c6a843045c07087930f1a18e43198409080600340038121153603947478eb31d0213842824eb38f1a1e443c98e9d0812100c08b80e10c72048454d832b0c7a101c46880bf136a1e3c74f8397035a1e0ca2494210f523b7c759884b01420faaa25c6f10c89237e02b8efe822f1e4c3c681170f52237aa24c78d0f26237e46f878f288f3a7c1cb85cd0f061d42a10c7930f1a18e42048403018203140928a9a822f1e343c981ad11a21e4474e863d0c72102420387dd022e2a6c2ae832b0226004405f89b5064b00542228e48822f1e343c981171b42034c3c687930f223a7431c84090806508208bc78d0f221e4c74e87dd064a2a6c31c84090806045ca10c125004e00946404117880e100c1fe83f5022e00149cf41178f1a1e443c98e9d080e100c08b93ff28410c9619281ad0aba030c08854458f221e3432783050d5a1be2a17c1af285d21361f58113109a1f7e46587de91a3002c4684f498f1a1e4c31c863308060ff47a448d1880e100c00181fd11a1510e42683ea91a3234472f4f498a1a0b6c7408f491b414f069e083eaa88306bc08a80ad287f1f7c46587c8a87b18f431c8407080607ec2218e5ea87713e4446c7af1119210e3d88842907f23b441f54398c721024201800900060492a1bc32b0e0a045446687e3915a1f8a827d04f20c95086a108c80a86b03dc091530f872e05aa821c7910f1a18f431c843d1d964c3c7264ecb9d9610cc821530f880e100ca1086390c7a10f4640c7930f1a4c3c32f8c80a61f1e4c3c6930f1c9150ce3fd88a2a863188c3e5c7df1196229a3d6c7ad0f951fee47687faa85f0454a0e816aa85b1b6c41788bd91a622f298dc4db26360a82846d075211a145c84c542b8132006aa14c7910f1e1a9c16686c6a84f15fc9fc5425817e26d2a11d3f720ad32063328c80a84300340fe530f8cc2313a72fc7930f221e3474e8c810cca392272ed037261e3fea3e7c7b10f9d26864d0878d0f22397c3c98e5d080e100c32f86611c4a316401481fc9343002c4d0539b835a4e6a4d0c7910f1a397c3c98e5d0cc231640de89a0a83f0afc41c87dc93431e343c88e5f0f26397432f8e250cc23164a0f89a127ee18cc20483fd19c63bfc0288b3d001a05f2a0fc63d0812101c01780bea83b1fc447087dc916b1eb445a4863916e218aa0dc23b0ce1506605e80030175505e20384031bdb07d46f4c00703f530c63c987910f1a37a46f68c310cbe3702618c63d0c7211143c687931bd21e446f68661005230c2841c5852105505647088de8fcb1ec43f254138f261e3c3385411801a0912a07c3fd07ea1e5c1bd534b8d5e4d2aa05c6b106e60ac2a00c04108994c0e3539302a7f30d3498e4799a7ee42149fc87992032423402394012816503626f888180022204458879ea8171e4c3c7878d0aea15fc84e868d0c861ceaa04c7930f1e1e3434686430e79501e1b9814aa803143ca0090990a2e41d4a02c649084d500e0c9814ca8031e4c3c686470d191e663c9878d0f321a329ffc63d0c721112468c63d0c72000c22248078396006c40387b591a21ed2974c1cf1edb4ba440447998f261e3c3c686390c56101c20183f50c86191c32586490cde1a4c84c82711fe641d49a5909d0f324ffc0c98f6d0a8a0c5428e82ed09da37740a4871b1b554ffe04893ff00163f329ffc63d0812101c05f80071f991e6684e9019008e1e4c3c886330c560ff41fa8f9906fa16cc2c283511c2e385410586610f314d2e3c7878d0e7616a43cb481190224d2c20a53fd85ca4c529fdc57f09b94fe69fb87930f1a421434686930c9209a483a84851e554fde3c9878f0cdd181e3c686070c814fd61db831907d54fce2e085e527892b6e147939c959f2b3c1c5838715b52b3e567839516454fc6265843ca78b4f140b553ef87ea18ac0d253bb8c464eec27d53ed8f0a16ec38f93e98c464fa43b853eb8c464db49f4d3af11454f9e14481d103f54f9647588ed11b94f8e0da839d0786102a9e9c3cb03a24f4c9e44bb5976a16ba4eac07b00f227529f0c6a30c894f7e42c8414a747)) (q (ReplayFast.packedGroup 6 0xff4204817b0c5616cc1fa837d0f1a162c3f8808910093e767cc85852139267e7cc8351213925d67ce8351214524de4ba899f00fa24da9edc07900f62e0a9ebc63d0c564e7c32484ac8f8306043cdc08500021e6c3e0539f8f261e3420383f50d261a34998c64b04e14c8e0d680c5064e04526a4c6b90c8934ee06c83a702f9345e68b8d491a754c360a984ed0c0a069a220c4d5053202f221fc43f0c6e110296fc3ab0ed147de26193d6a087132c2e88640a00706dc07a81a69e73134c05d4f2f84f61a620bec1b502f93c0606b817c9dff0e5c3a74edf8c4a18a423c4ea18ac21804262864088cf12e42334e9f835612c403e8e9d8c4650cc0c8484b87221e1c13a93f51096387a74bc1370e3a0a7c8fb4e8f8aa610d2740c1ad071204c40b34e6f8aa203940884e5f8362014c2e5816a9c9306b41c9805102d5387e3c385c50ea1368600093310275351e352850109d533fe195855d0f97188c3e58110990f1594090458b8c7a18cc20383fd048611e42c548119022073261ec263042d2f9606285c7285d1f3645687cc96c30a1426080a896bb4c0c11f49b58f1a1e3c3c88ea1014a18f431c8b5d088a26d25aec78d0f1e1e4475080a50cbe19847278029190d2a6e29b80fc936b197c727474d8b9a0e5c3a647f7915a1fda4d0c6a10c89234622284209097505442548c98ce23fca3d5c7ab16ba2c9409b8ab6900b3e643d5c7ab176604b470d47f18f1e1e345b28b5d164a1c7484e47c5893a11723d9c6a525bd19de33b87b3069e0d4480147b3a0460d2c81d47b18f62201233bcf811f4a0d347c2458b8f261e3c4d086770b151ebe05287910f1a38843308c3c8f5704c40958be28de30d44104458b8f1a101c1fe8eff0486162c495805712dd162e029805515b902963c9878d0c6610241fe88d1014a2d840be800511a21bc42c58f008de323443c68793014a2d841fe8633081205f43c8878f01ae0364366458b8b161e343c9863d080e102446880bf136a18cc1fe80a516c205ec31c8ed501363cbc3788a9b002a392423a843d093a11740a280908de323443c68793014a2d841fe86330812033c0be458b8f1a1e4c31e84070812234405f89b50b164fdc31988d107fa10243c68793014a2d840be84072821162e4d088d10f261e3c3c68cff0cee4c8a052d4230c7a234405283258c6611d208bc1ad0de1029608b80e10f1e1e343c98e9f072e17343c88e9d0c72102420180a5024e0c94008858b1d021ea454d87af02411ea62aa81ad06560314378c115283a059a2c5c0a50f261e342c58e970b4e049c3c78e9f072e17340d687830c7218cc79c8504864b1e4c3c680a5064a3a0420384030b163a5c2d386390c664ffc72f81fd001a1412192c78d0f221e4c74e840707ea0ff4201811701c24e7c54d832b0aba18f420488d1017e26d40d68639018a51243d487dd064a04522c5c11701c21e343c986390c5610241fa86f10c22184c2f385eb0bca39bc5f28e8f034e01d4044808d093a26d46a3854504f21b3c2c59445287a045c07081ad0f1a1e443c98e9d0f0618e420484030022001405581210f922a6c3d5832b11921c122c5c7930f1a1bc42f28e8f022e038431c862b0bce39bc1fa84090bd62f940d3849d0a7e135c3c78e9f0b9a029409384470c2601d404489b5011a351c13c87c50f6622642c587170a8a1aac2ba84eb02aa054431983fd06f2084c821822f261a387c28647c5822e03843c7878d0f263a7c1cb85cd035a101c20183fd07ea1f143f780ab02ce0044083939f15351bc62ba80a502aa05442ba80a5024e045c07088d10f261e343c786390c661024203840307fa1bc46d0836f0f5e04843f88a9b018a3a04821850d260608fc33847af814a049c3c7878d0f263a7c1cb85cd035a03040b387f70f5e239c76f504391a218f43198ee588fa116a76fc78f0f1a1e4ca234da1814a049c08b80e102aa18ac20483fd07ea0de422e845b1b421fc40a681a7093a387e00290428fe3045c07088d10f261e3431c84090806048476f87f11535368608b80e111a21e4c3c6863d0c7218cc204840307fa03040908a9b0186368416b931f08f91bc62ba80a5024e111c08b80e10f1e1e343c98e9f072e17340d686390c56102420183f50e2e0dcc2c4873b11321aa435787b3062615043f78c311d1e059c07380c102422a6a052c447022e038446887930f1e1e34315840908060fd40d18be5014a3a5c09685eb1dca1bc454d80e318621fc40618da11c3e3e9439f873b054e4f6a70fc78f0f1a1e4c74f83fd07ea1c5c38e8e1f054e0dea3f8c78d0f221e4c74e832b0aba1e3c74f83970b9a06b446887830c7a102420381670fe21ea43ee88a5022a188c00880a328491bc63c6879307ea18ac08b80e10812068c5f285eb025a1e3c74f83970b9a06b431c840307fa048406081671f3a1fbc3d988990b121c5c38e8e1f28520dea052c11701c21e3c3c687931d3e0e5c2e681ad0f0618e42048403014a1bc454d81211e7303043a6c1670fee1ebc47387508de302943c6879307ea18ac08b80e10812068c5f2878f1d3e1e4474e86390c6603940718e8f18621d3479c8e8109c216c42a086f10e793ce6195855d072e17340d687910f1e1e0c20183f509de03147ce81671e721b3416687f128420c4a3a6c1170f1a1e4c1fa862b01c210240d18be501c6) (ReplayFast.packedGroup 6 0x18e4315840307fa0fd41888377029216a47ea94170a7a2d740818c2d985a3d5472e82e91fb936f664087930f2236ec38d8c391c3a19946fb4dbb8f261e443c78e9a9b5f424c28c8f709a87196436c4c8598e23a2c71d4c818f221e340528c81190a198c7264d3f8e4a4d9c26f4d2191a621f426f4c0f8cc2198c6954c098f1e1e346088c0f0e323022605cd43181619946944d1f8c86169c2764d138326040a4bac19302a5205e28e92ec8f4f190c158479987ea100c18887930f1e1e346908d1f1a261c6468e84530cde3e7223cc4790c7218ac32586470c921e9c78d84a308ba205c2d387990a7a3c04a0b81491a7e3e2240bc81720364c0c7d6481787fa0fd41be8647203e101c201864b1fb24e2c188867705ce36ba3d3c64b0c92191c23c87930f221e3431c862b1e3e128c349845d048e15d440b941712ea169c780853d068205243d38ffb1fd23fc428b84df10fa234c42c84151d1619646394d3f881218f420380fd012230aea1c801f017d1e9e31c862b0a7a3f54a0b84590f4e41f461582dd05da040c7b147a788ba15d422c8c2b05ba040c3c987911a7e0bb47b485170f4e072c7458e3b0cc238f269fcf71212614649ae4c4b91a64f7a615c7930f1e102431e840708060fd40e7880911a6205410282190ce22d7418a80fd26c60244a1c80be96bb1e4c3c88c2b1bca36ec3308dbc92eb192425188171faa192ca0b87930f1a1a4c12384590c861e441fe83f506fa0ac416e89751ffe3df41a88c390cb6195c70e49758f261e3c0e7880911a620544ba820525de3de24bac7930f1e101c1fe905712ea19c42368b5c902f128c22e864b0c92191c20183fd07ea0de418888170b4e34fc6258f551ffe3fec7f48fdd05d23b12625c64b0c8e19241fa8403062230b46d78c4b21020d348154c4b8c8e15d43c9878d0d26091c6258ec58c8e192431c862b0a7a192c1fa840306221e3c6188daf069a1c6c81b90310a2e376a625d0a52076425417385170f4e073a40bc64b07ea191c201831107fa0de43c9878d0d26091c32187910f1e19dc6d78c4b1efa3f749778817117e20c415182b30d8e3fda6d7c64b0f261e446d78db10cc2505c6104c4b8c92191c32594171faa30e40f3934305ce3ecc0038ec4985b397417382ed1eb9195632a8c4a98571e4c3c88c2b185a197c6114fc58c923f524cfc64b080e100c0df81f488f311e43c9878f0c7a18cc4cf90188f33407c20383f508060ff47ec902306f24e2c18882e71a7e1e627ccc643081218e420182ad01f6034c00f81249f13403c80f840707ea100c1fe8fd90f261e4431c862b1eb2151418a82ed0a3a375e6eb8c290cc237623cccc31201e407c3c786390c563d642a2851d1b561c6c6ed44798f3211e2630cc5f18c2197c6204c858f221e346408c849a7f064c048863307fa052c07d8061019e05f268bc7910f1a345c69f86d30da2345269fc78d0f22345c61886d51a7d3e060c980969b674d5c105499f8cde19c4037847490d311fc2284805a69a073a3ccc799208d1fc632f8c728f333e0434482470c924f5c323864b0f261e443c78047100a1e647cc820b103622844348db3282e3f547e6866f08be4c143f88719133e313432d8e4a9b671e4c3c7840307fa0fd41bc83111b663e74337845f260a15fc8328f891fe20b9c8184f898c8618e431584ed02a6064c2a2481d9d0e1c6c7444799a7ae3e041238689100a011c323864b0aea3e247cc820b10362074450884710d2236c982845f0f321c8a7ccc341069a409c780c643081218cc20183fd07ea0abc158831503263c040484f819f02411a780c14b00c23c027c0c7930f1a1a4c23f93d70c8e192c1fe83f520d63e247c08fc51f323f341bc500b8a1e105a74dce9b18fe19947234fd58c7a18e421d4fcda12e4c0c7e64f999f8a100c1fa8f9906223e746d94fc58f261e3c337867108be08642c54f9d9fe6426417390329b671e3c6188dad0e3236ca7c0c0471f0226d638f871d13693e66321840307ea0ac40a9819306293e2602385751f03114443288d310b2192ca0b86490f261e3c82b866f0ce2117c10c858b069a1fc438d899f082640ac7e0930320f1267e3c8878f0cb2197464147f18f221e3405286570ca6321223cc6330c5616cc23c87f12046404c7c08585008a1e4c3c8878f080e100c1fe83f50c96191c3248fd9203e403c80c866f08be113c43288d310b220240e781cb26be195c74948df81f215123f8c64b0c8e1fc48458f931fda42241a88043041620544698809039e3f141739087260640ba3f8c7930f1e011c40287f10cde19c422f8219040e206c4508869260a16147c447f18c6618ac2d98805008e0ff41fa837d0f1e1fc4105881b114221a47cc85851a3a4d4c9828e190d12117c3cc4805808e191c32587930f1e101c20183fd07ea3ffc852909d0ce20864103881511a620240e782e721463f54981903a88f3402c3c9878f08f22014337806f0ce1201632483fd07ea0df4319862b0b6618f431c843b133e427484287930f223e642c28e151c2e197c6fa47f186a23e6223cc2470f261e3434993d70c661e3c31e847908ea19ba2c5c047260111e631983fd081205ec31585b307ea0df431e8407048611e42c587f1040220147ce9084900b2c7446f8e008fe318cc31585b30f1e267c6608cc51f3a1c64845458b8c66))) (q (q (ReplayFast.packedGroup 6 0x143c2748c0d062a0a9c363850d01aa03f2606cfd519022dc636b8b5c92a32dc403b895096cf11e403a862b0d9e190c3c8878f0c722d9c2a28fc5181a0b7407b82a70d8e30b40198ecb20f23b540f38810985b102431e840700c602ea606cc8108f21e445ae81c70da62dc403b8f9912a12d9e7e28f2a810b1924042499f8b561e5a475c58317a9021632580848fe33f543c147999faa3caa042c64701091e0e3c8899e86871e4c3c88c60810b02141fa8403062218e4315853d08f201d4321878f0f1a101c1a1827127ae4e7c3ba873d0fe2302c6048783049a345c3cc834d206d1e0e6eb901e8eeb190c3c7878d07fa0fd41bc83770b561cea1a1c08507ea100c18886430f1e1e343c187f118122d9c10b873d0d12302c7ea941719022d746de86d70bde0eec753907d206e1dd416f88eb11da2124606840f181e0d0c38d83eb05063132607c7911c3a30e2606cdbd0f221e3c716871b186a19847024c0ba1023a2c8524b678fe230240428b6706ea503a604ce5d1ff52d9e3f88c2d01c2303404283f508060c443c9878f0f060ff41bd81271faa505c6408b5d0dae17bc1dd8ea7214a1dd447a88ad100606345b3820d1d892d9e3c88c0b1812303c0a48b668fe33f54a0b87f0985b303404283f508060c4431c862b0a7a11e403a8409185a069c6d78c3108f201d43c784090c7a101c68a8ddb17361a246e58079131202ec63c8215281236ac119871b213931e668a878f0f260d041068e92981b02141fa84030622091c1098c791faa30346408b5d0dae41923e1c7910f8531e67ea87f1181b101c20181bd03e91fc631c862b0a7a3caa042c647010a1fc423c8ffb203e093420383f500ea09c43c88fc5282e267e6058c0f181a197c5ff47f1810a38f48528ffb0f223f14a0b86551c7a429484987910c6618ac1b785b11f424d242c187c398f2195e63d865f188d080e1b782b0810b195c23c80750c7218ac29e864327ae4e7c23f87f11f8a267c16e94171e56375c01f8e5d049a073c40788091142234c3e18815010a05fc7728203055e0b2420486390806001c09280fc9ed3079c5ff420386820a9c1018f598432070a772c7930f1e0904762c671211939767f485171fe1375e80b8517201d267e7e28643055a267c639cb5d18e63b123f8c6570c7218ac29e840307ea0c5420383f508f201d41388d171cba1fc49818ff7049a406a3f8c40707ea11e403a82711a2e1e4c3c8840303ea375c3f884789d13105c97288149bd3102431e840700ce02ea3f8cfab049a0bb47ac42418f261e3c20383fd048208fc236866e8caf1fc431c862b0a7a190c77286571d1237a410a8f4f83820aba6f4c407080608341538de903853a2623c80750c861024158836f27de040a32bcee50d1238f43f886390c5614f420183f5062a195a71ec6430f1e1e343d3c3710e79195e72e931f0f4e18cc315836f0b62117471e8dd50cae427271ec62b0c6616c43c68c851c7a195c7444ee58fe24c7c23c80750f261e3431e86330c56084c10b93730d2608b41b784ad0b623b9278dc2ed1ed24d847a74e859fd20bb47b14e3d8c5618cc2d88791190a1b4c32b8e848fe318e4315853d1f8a38f478d87f09eeb1c6c64147f1880e100c0fa87f09c7b101c20181f51c7a3c6e7e585171f8138f63c987911c7638f43308c449e2f01ac06b817c9d17145c84a4c859ffe0bb47ba47f18f22321474587f09a572efc6958077133131ce3c88c810da61b5c6394ec58f22320436986d71c7911e632584789d2b018c12244798c9211e232bc65721063e5a32bc5830afe3e4a052c7930f1e029474a871b1c2911e623c86430f1e1e3432b873d06ea1e5c78b86470f1a190c3c7873d06e20dd43cb8f7d1ff60fd420183111fd21e4c3c694171faa09a43498c8116ba11fc25186d71e363fb2716cc630cc638b2604c791181130ae23f80968caf3b1423c86571855195632a8dbc9e571e4432a8c848caf191c32b4dbb89be01144404c099812303c605481d8f1e1e3440e89b51c261c64708465784d23cac10b836f0c5618cc2d887930f221e3434994171faa11fc2518dbb210241cc7c685830cad36ee31586330b623de4a0b8dba9f6731e4721866318f53eb601d93449f133fc49b08f7c9ef3429484a8fa521163d762c0933e9e57190c79584ed0f261e34319862b04d21a4c10b84a306de16ca795c62b0a1e1e4c3c8878d0c6609a47e294170d26085c23f84a306de16cc795908120de3d747c64f2b8c6618ac2d994171b763caa7aec5850cad36ee3c88c811eba1c6432a8dba9ebb1e4432bcc790cab194c32b86549eab01142c284509e573e948458f1b808a4bb240ec78f0f1a20747074c2b8c8e30aa749c6711fe64c548194e4188fe117263cc7930f223904749866518f1232610688c898171e4c3c88c0a9e273fcc780d31f1f55393601b92e89c3b19846fc4df785ce0d3c98a4c2b87ea3b1423c83fd04d2085c615837a9b5f36bc726907c9b5f38746d74c2b87ea100c18894171faa37dc204863d080e064c07d8c2b011d3b1623c8f13263e3caa74dc247262911e6323847898e73a2c6394e5d9c3a3936839851b1ec5387628b851d1ed132163c98c848f3f1e7c0004de5808e4d4a23cc64b1bca11e26fbcc2d16b937966f2878d0c861e3c39e83730f2e3f926f2c6490f1a190c3c7873b0e7a) (ReplayFast.packedGroup 6 0x18e4315806f0f1a1e4c346847f0d1e091c36a86b30a7a105c42e88a1101e1e640f081ca814b0d0c3c6806f25b21e443c7822d0f3a1e5c7ee8ff1014a1aa437c86f70e761cf416e850f0c6715d41a0931c814b01bc3ce8fdd1fe23df43c8863d0c7218cc31583fd07ea0dec7ff85b1069e160c0528e170cbe10ec6fa479780de1e343c9868f04d20d0c96c822d0f3a18f4346862b095a503c10a862b0c661e5c2d8845b16ce3eea3d7c58309b908b63c6806f0f261a3423f92d9045a3fa47fd86d50f5e1a8c7fb47af9efa3ffc9b08ff10f071a947fb46d580de1912116c34300de1e343c9868f048e1e5c116907d210240ac6fb8f8c845b419403792d90f1a1e4c34783430c7a09a4a07821507ea100c188840927de18e4319840707fa1e9c28786d502f608b40fa87828dab503c3cb87910f1e1b5461886d11b622e7c6f58b0d0e3604ac7d246d5a81e1e443c682e70dae1b547c28b631c4204ac5f347a780de1e343c9868f048e1a3423f880505ce409a3c1c43b18e50d0e03783430eeb1acc32246779016073a23cc51d082d0d0e03787910f1a18e431583430d5a4b8437c434380de4b643c687930d1a11fc347840904d24fbc32b87750c5618cc2d88343212642947d085831fa23fec31e8639080e100c0fd84431db2079c3e14343848e11e431c862b0a7a040c1a186771fd10d0e16e824700de073c40788a110ba220c1a186450d4e4cbc84744798c7218ac29e86330b6236bc23c9093214a3dc47d0818111d51dd67918f0f1e523cd49b08f308caf1e3c3c686b10f4d11e66d7840307ea0c5431c862b0a7e195c23c86779f123ffa32bcf8d1ec63a140c08b9a88f3201478d8c848687105c83990811f1a09062c184de80df192c03740dd973601e44c4406fa82e192c037408585ba0d04158406f8c92021420383f500de11e403a82710c8e407c7fd824d0fe1021632486cf07ea100c06e8311080e01bc23c807504e2021431593d70eea30d412086771a3e169c22d815302a23f548018de919021e0c5ae8657006623243698fe91d7e10cc1a1424180de11e403a86cf27ae30d406e877507ea100c188840704e21e443d78fd50f062d7461c88c90da636f43318df881bb01bc23c807527ae192461a80850d9e101c1fa806f08f201d413886430c7218cc31583fd01ba347c2d3854509d6116c7ea87831192090407c814d01b201b40be4241810a3f5464085a708b6190c03787930f1e0ab45ae86d30686090433893631d950d0e3c8878f1c961c6472140dd880e0fd4037847900ea09c420483fd27de0df47ea8783119203741a148c9a04609347ff43438f061e446de83430cbe198c4a843439b7a32043c8878f177e34aa120c1c104810376204863d080e5062037c64b010a11e41fe83f500de1a2432480dd1fd223247ee8fc5068612147f68c35181a3ffc1bd8f7d1b7a0d3c61c8663181d232623c807500de03743248fe90d1202143c8878f081238f47e28fff19020d0c2428fed08b230349f788c9042a36f498c89990cc6197c5b849999b7a32043c8878f133123263c9878f1191037632380dd20c926664cc8bbf981e198438d8c4c81bb11e403a83f500de191c20180dd062202149a586490d121e443c7840907fa3f14640834316ba1b4c173903b205612148178459181a0dec9f782151b7a4c644cc866316e33dd461d40dd810a0fd403786490c8e1a24321863308060ff406e836f181a085415882af062a3f541a18b711e5603e478b814a96e33204042934b08f21e443688b710caa42025b8c7910f1e1214207908b1bf21c6c72540dd810a11e403a806f0c92191c34482470c861e443c78fc516e22efc2878c7b042a0ac415782dd01ee073c4078c2d114200cc42e80dd08ba138476586c5082a41e206ec1c1010a4d2c32486430c6618ac2d984eb01ba3b2c0078415046641d263dcbbf0a1e11e403a806f0d1202147e283430c9210249f782470c861e4c3c8878f041a19c463d845908ba4d8c27086c518fa0b740e7880f1142217483c841508663b5263ec7910c7a11e403a8409080e02f4640864916ba1b4c765899898f711e432187910f1e31ec15386c7210e121483c4c7b810a18cc9a5862b0b66320423c879116ba1b4c842848521023e342c28fb2977f11e403a806f0d1202149a58fc519020d0c2f986470c922dc4070840927de135c32187910c6618ac79584ed0dae1b442d98b5d088e11645df82152632266420784b30a9a121c2908877116e22525dfc47900ea190c3c987910f1e102431e8407041a0a9c33886c726c602f44cc840f20f126665df807913310d0e3c9834318f619943308e2898f71e4c3c88e6b0cc638aa5b8cc810c7218ac20183f50a8a0c545b88f2a98f3079c0e6406f80de191c8324c0d8b4e1172037c06f181931868fb866e981b3f143c14b678c7a18cc98f822d08f901be324821708f201d43c9878d0c7a18ac34984ad16ce303431e847900ea18ac3c9878d0d2612b4042821707fa0fd461a837b0b4e116c109863300de3c0423e4c35810a190c3c7878d0b4a1cea606c6cf07ea100c18880852696503c2d38fd51902195e3c987910f1e2d740e382e70da6320c63e86570e3240ea5b3cb671e25230645888c091af22c446b4b67881211e403a821706de4fbc04286cf0426190c3c8878f0c7218cc20183f516ce)) (q (ReplayFast.packedGroup 6 0x3cc629e80fc9b7b1ac41628dbc9e1f14747874f2f82fe03c2795c2c106293ca614c84d50d3d3c8e28b84149e37131c2114f17877e1bfe37f87729e27146c787c2ed1bd53c1e16582ac9db3146c76c4f0183be3bfe16e82a49dcb143c6f54ed985d237aa76ac34b10393b2e2ba8e8e9d8b4c2c3cf4ebf86964cd2753c247039d3a7e1238c849d2715d42878e8e8b37163c2cd86409d1f1abc276417182e2052a0b6c37302d93a2e2288e85a7021372740c76d0db505ce0a681b502e6190263dc58118f539be17681ce9cd70cac4244e5d8fa603c2725c2e71039390e23f817f012d38f62ba8450990f321c20b4e2d849a073a170c2eb05c22122715c3410295388636c866503993876358937c9c0b09341034df998621dca6fbc433082937ae0838de981de1f5c3cf4ddf8f4220d41504dd790d611326e5c193011d36f61ad82ae9b63077c0ed81971b5f0cbc1894d3b8c964f82695c36106da102a690c5e1075605f268fc64b04ba07ac0ed4d17879a069a68ac2cd181d33fe28b851b2359321e23f86db190b1db434a4c839f6a2122640c2dd03bd31f6287847f084d31ee228938117c931ce2c08be527024c12630c26f03b5312e023858117ca0d2c43f931d25c60b74105824703bd30ee04d92f10f7a01725f3c04717cd30e632493e0986b0ef474f4c31915623d2616c2cb181f1ac41b982ae981708b420a4c0998964b9a0b6c16d02a12f9e2c0834b08a20a9441b886a97cb160426f4bbf890a105a5cfc699116a228a5cdc6db09be1db42ba874296e30eec9da4b67835a4f125b1c1ad271d27560d693f291db0ed49f648e1835e33fa469c38f2735232e19793d2917f06b49b548b78aae2f923d4c5c70f511d360d6874c916327549ea48af8aae4c8a456c78b1e5d22a625c8e8e914f06bc73744678b86119a452c7871dfd22860d6930e913b0cd49c94855865e4f220b4c1ad02d1059e0d6816682c706b40b14165835a05920b5c1ad02d51dc63c287708ee71e143b9476f8f0a1dba053c1b1014d1c163c487048e971e1c3a540ad836202b2054c1b1015104560d78114821f06bc0874111835e0442089c1af02251d463c387508e931e1c3a4474f8f0e1d3a34cc78b0d31211642a88449057215441547f990aa1fe243cc8ad1139211e4568878900722b4401478d908e1e3241bc847106d1f6642387d88f73211c3dc47ed91421fb243bc8b710ed21be45b886e904722dc41148939196224a445c8cb1115218646588609083232c420489b91c2226a436c8e110d9226647688988fd722c43f547d191621f423dec8bf0f791ede46987b68c4722bc31148a39152188a428c8a70c45213e45286228f4b228c31143eb90a20faa3cac84f07d500063ca80008f1b1e94000468d8f2601bc3c6868c831b06ac0c6418f8356063a055c1b1015506460d5819096c318148014b5d80d634ea586c5fb23ed26d63c893a8933f1e3c96f499983723ce24a8c1b7190d23ae1c88e1e919306c45b048838b823a0242ec56727e1216626593d8817f06e405f40b9837202e205bc1b9016d02f60dc80bc82f306d40bc40bb837202ea0bbc1b502ed05ee0da817a834f06cc0d341a38366068a092c1b7024904860db81208ed71e3c3b547158f221c52389c7910e251c463c887108e1f1e44387470d8f221c320d0c1b3034106960d981a48f031e343c047698f1e1da23b3c78f0ecd1d963c787648ec71e3c3b1444183721102429c3a7277d204e465881290170a94405820890930fac31193cb10a520ce42483ea904f0fac42a8852903b0a94105880ba70e20ca404c19301211fc632484a9084d1e7628b879c8f8300f43e047c38d4a19123d3c8ed104d1e762bf933c8f3311740a480968f07143c97646778d5e191232bc233042918ae010808e8813098c0ef440384c6191415481de8687026c041422da5ca20ba052c0a500de19143508fcf263e425a052c06f0f1a1e4c96c822d0d1a11fc0528fdd068601bc3c1864486873fa43c7878d1fe2302420b885911a620bc43e84df09b615d41a182a3068226d439f8ffe868713bc3c8878f05661b347fb40a580de1e343c9868f04d24b6411680a50c7a1a3431584ad08fe10241fa865706de3ffc1a186b30b4e0ac4276930d01f2054a1a1cfe90c7218ac29e8ff11812105c40e88590aea3482116c63d0f1a01bc3c9868d0c561a3c13484ad014a1e6496c83f5080608b41888247068641f4840902b05ce073c40488d3105e19da3cbc341262919de1738c310f261e443c793350e36379c3298dea868718f43c6806f0f261a34315868f04d212b40528799045a091c23f87970b4e116c1a1820d02a605440bf80710f3a3cd481d90a51e0e0b9c01a86768f3b0d0c31e878d00de1e4c346862b0d1e09a425680a50f321e5c2d3845b041a4b6420187910c72101c21d8b6703ea19521a1c63d0f1a01bc3c9868d0c561a3c13484ad014a1e643cb85a70c8a1a9411690a30f261e3c338806f25b20d0c85083f508060c443c8878f1f3a30c43688ddf0e3237aa3ccc78f0f1a0dd44cf873e8f2f01bc3c687930d1e18e4315853d0f321e5c106904f045a01bc3c687930d1e09a4346862b0f1e207463083428f3308b48528c0b0f4d1e5e3c9878f0ce208b4846834380de1e343c9868f048e1a3423f92d91f3a2012116c6d50d4e41e436a86b3209e) (q (ReplayFast.packedGroup 6 0x79c2198abd02522da2a3cc1b903660242a3bc1b90366127404854759e4e169c78654738b4e3e2aa38d00700723bd2a37c40107f610141f98efb0b4e3b8aa36c453012151aea35804700823c62a35d011007e3c92a34d04528d200ec0208edd00163c42a34c1b90366519c134808ea8c75194a315467a08a011c8034a9b836606dc54d4f8fa8ce40440218f8ea8cf01140238f7ea8cb011c01c8ef8a8c73bb401d9010a8c306e40d9808ea8bf059c0c687fb0fdd3c7e31d862d0c7e18d478f545d8fbe510aa2dc5f70782063aa2cc2a701f5515e35382aca8ab01dc788545387620faaa28c1b9036e078400980331d55513e23f8090a89b06cc0db8b6901c627c24c3c1b9036e308c5208013130d07ce2008405001a00140f94ef588020fec20283f31dea013e0058fb6809b06e40da804d009e248aa25c33103b9022e264808aa8930cd419681dca88f0e041ac8312a88b064c4ba943f829650f62ea817ca87312149765437865615740898547a87e02aa2a1c5470c4e150aa19c077077a0642a14c4bb0b8621429f3c32f27cd4e0e359943305624e0c1e381a50a6650a2a19c6b3079a4c8c0d294298bfe13b2a12c5670abe1092a11c239046a0e029d1c49d08b13c6e9d18f1b0d3d5086328909d084e15842224c618c963182a0dc64f272d50662518458a82f1ed400d54138612077aa08c51909b5503e68f80b6a81315842a0540187aa182c0d253ff8ba61da29fbc4c9017d4fd610a8217045608949f9c26107014fc6263868304260894117869ea7df08bc339408b8516022c05d53ed8bfa1cdc3c053e987a60f2410b530d87964c329f1c73f0e861a8c3b553df879e1e029ebc3c90f014f56146869ea7a7116422e8423084e4d762fc935ca79708bc33a53c98c0a3f02745c57f1d154f167ee874ea77f085410983c505120e029dac5df02f94ea62ed817ca73f192c13781dea73708ac10a447b8afe137a23bc47b0c6211da9c9c6f90e024e3e2b18714a7170cec07d41f183e2075a9c3c65103bd4dae083801ca687098c325934318794d9e2d28e8ea6c7085c1cd8212a6c30994109535f8c961a529aec56120854d4e3708644a6a308c41af8214a69b174423a534b801205e29a4c651042e4d0e0ed821307860cbc987532f842e4c3c1095323879a03e430281a6a63f18243058694a6330264049530f851e0e6c1c0530d8786085a79dcf7b02ae3cea3c9c1b3036e1e4a981c1b3036a0dbc0a55301837206cc97052ef86e216c2970c263011d417e326905ea5bf00fc3c652d983c210a401951f78a324cf28d6c379029542960dc81b3036e29ec487807913c5428e35984e8a14319c433983a50bba1d9a84ec65108451f6607884170fb2217a84cc55f212f18042055095a5ca1edc96d8415003a07342879093820a0b74080508f8d620aba846c3c70bfe05240d14e9585223a52845c2e521133db40e65087817e0a2c10950858ac61c4a841c5390d5613a2840c33d0e2941f60618551022103ce079812082cb014c0b246f38c060f3c3798780a0f3085c109839b0522091283ac571067e0492839c299017d41be2b88120a0d74f843b55065800a000c0be505f8a76109a55cc5710e2927b64f68c19018a2ae282bc5a508b5413e3549376a08f17442eb84ea9ee30a4405e406f80de3dc20b9c06f02e5166e037859a9a5701bc695504380de410a750c06f1d412276037889c8c8301bc9f1440b80de19021c0c06f08150dfe1bf83ed070140ee1148212a06f01bc10981db03be08a4197840a9c8315d472050338aea1172818c7e717c140be6c98a3b018a2bf2815ce7b1b3a031c54a5027825a2c8a811c0350f41407e76282a4a03717dc1e093e8a0330f043b940eb8f3e1f5c07550178bee0f044245013955a038c4e5500f954603944e05003a75e1dca7ffc5a902992dd654f8b7902622dd27fdc37504293fde0b48ff391923fc63d687f49e03091c7804fed86a2082a7ddc51d05da20425d9c53b06211f9e70c812b16b51e8e06a81008f270c0c07d47918b021372041c03f01051e3e01e87e68dab169c22d468d8e322eca32ac065017d18f600a94408c7312149a8940080df01bc82b4407831a1ec431140a585ce2012037cfbb014a01ba1fec0470f450fd623f8804864b1acc15840a58f261e3ca0d406f80de1e4c3c7832480df01bc82f868d07ea126c05243f589361e3c3c9866f0e2e0ff41fa86d50d4e0de42369413080e08fc3c8863d0c7210ec0de865480df417c835806f27c13fa611982129fcb008c05f4fdda82a213a226c047089930ee1ba82169177114c2d648b9837a08fa459c035187522b61b782168e8f09ec45688b3117222ec9d7882711561d1c3b943258cde18f419247b98f72217a7eac46d08b13f4643b88f29f9f0ccc3894fcd851602ec00180bc87c706c445188510f5a1f7c05583e302293f2e1ce817a9f8b173c2d942c98d620b227e0c3d1034900c6018833b02493c7e78e8f1f0c813ece35785a909d53eae97584129f4b025c7d0c0911f3b0a2c05f4c81848e32027ccc32d0625392e1a58e4a9f2f040c07d8f938aca04927c6d41527613e269ab820885930b241574f858b523a3a7bec2e905493de63cf87eb02793dd60d180969ee30e84143840a9dfb19242114efb9dfa3bec2054f638d461b0c3a04f39a6ae081a79ac4cd0d3d) (ReplayFast.packedGroup 6 0x1f9a5cec1b714ae06d458e81b3175618ec0d483eb27621f8ca0a908116de38242e38557018a21240c2811096df1af43f385cd0e9d2c2e0dc898d050a52dc70a43d9868a06e40d981a9036a2794585812b071224ec1ec86110c3e185c2ab85510aba2f3c5ea8bdf173a2eec3d58be116de3a944134b6f8c7606cc193832316de2e44360908097c318ec20081b311ee23a43b886cf0e221af45f04bbb8c7610043728712973b06cc0da83af076a2e7437387aa87b306cc585812b037224ec1c489e5068a06a40da83d916de004c140832717761eac7518bdd0f1613049ed83af173a1b9c3308bdea7b70c9c140801307d651743e694ca9d4706e40d9893b035219fc3408bc9012a2e0c25b93db07623a8ca5a4bbb93ca0c9c0dc81b3025624ec1408013071206a43c283b528ba209c1f5815711ee1f3405686130ee50f660d98b0b025606e449d89e5068a06a40da83fb0c6a53245dd83d9063a0cac1918b9d17be2e44a5b8bdd09821b9c3d594d10d9e1bb45ea85ef0ee223d445594bb29a71afc3b554d18c76100438946e78c761004373871297772c2c09581b3068a06d45dd83b1075e0ed45c18b9d0f560744a61909b299f18b420083f30f020c44a66c6b10e81426e3bb909aa9870fec31a876929861daa5ddcb0b025606e40d9893b17763a961428ea497772c2c09594c903660e241a2863b0352209c4748bbb172253345ef90810d7e52ec5f0c74f17c15336585812b036652dc3298bdc977706a4585812b29920e24a2187df13ca030c5dd8114a997055c05654c983661e2c752d4b717b92eee58581b3025627940dc893b002a2eec008863b0c7e11125acc04908f92c2e4f281b9036606a40da83fb0c6a06dc557892907662c2c5ad876b16b21afc35e8afb01be2d1c1c28323018e3a94a5b8b57050a4eb2a63c83b057d5176009828128ba0452a62c0e1038a0c52a61c68727c12d660da8b58961706d45858b5996b206d4202863f0d3e194c5ab4b0b8e8a0d1458594b98e7e426a585c7450c7618b420083f316161e0438886a30e812c2e3a281b3036a2abc4f28345036e1b7437386e5161603fc07187411ee50d1631683f30e2e52e43c08647068a530636e8644919f224c2914345a97218d41fd87170ed206cc0da8345119e04dc098871d1569233e38b862d07e61e0436781b9036a2c8446794c1025a248426084b7163e19fc58b48cf93b61574195863507f61c5c3b490270f0e15f42bc81a9119d2ebe0dc81b312660a145d64b21836606d45d7812d1641409e0d981b5204d53060dc81b31266130425b8bad0cfe2e924edc1b3036a06dc4e1812d13b5233e45588cd0e090d1638b862d07e652e43c086cf0c6a0fec3b481b9036606a431f8405036e1a7ca6183451756263470c8a571c2e38543c383970656157414288cf0f9e1f94413818703060d26464815702210d160dc81b303520d141a489e502562f7c5f0893b29822f72a61c1b9035206d40db8b1d16b62d6449489cd16ae0d141a494c18f0e0cac2ae8285104e233e4678704a97f2d640958bdea97704ac2e68be093cb06cc0da81b713ca04ac4e654b98c6a0fec38b8769037206cc0da863f080a1eaca5894af131a52e414294bca97306d458e863507f61c5c3b48e190b9a0e5c0d98bab0bee0f043c281a90c7e1014a5c882711ee4db436794bb297b1a7c70a54bb835206dc52b81b9131a18ec20084c1109215743898e16a97306cc5d585f7078206dc52b81b9131a1e1431d840103520c7419583231b5a385c6b294b71c2a1304389949d0d9e1bb4704936d1c1e152c61854b78c7e101434f54b581561eb43ca54b3906620fc17854b1836606d438f871b206152be0d981b50e32409e8138bb0a95b1ab415854ab865a0c52a54c2870489529e1ac82ae9c0b00fc70254a58ad60492a51c26303b552862ea817a81f303e430281a2a93f15342f6862280e301c49da549d86721b0438a549b852202faa4cc03d0f19525e1348216a80b50149ae8efca92b010c3c65493861a4e7a63dc04518f5524621284c5084d523e22d84c308b9523635187530e81522e5b0856501ea0fbc090548990d61142a43c36f0429520e3058780a8c70b2c35386ca84cf099c12b8380a1330abc19682b091a3189c31488d0a08f0d0410a4fc389861abc82386af1d1e42642754f1f8d461d4c39e86870c89013631a81b5036618b402684d71e3e16bc2d68fc32906518a7e1c1b3036a520c0059007008e3f0aa41c37502953c7ea418f1f08fe01340d981b70aea4cf4287851901fa3d7aa42c49b207d520e81f849b1e3d2ece20081b307e606dc07d8bb301f93b8ea418035007a3b8aa41cedd006e3c3278fd47929063c7c01a8ef0a8ff51fc01954839faa002c91e54718a364c72a37c50f01f951b628b85191edd51a60d981b7061a03ea593c51905ca4c72026c04f28d218ec0dc81b30c7e51eca37803528ea51dca388443131e2c9ca36804ca8e727c40728b68964f520c2d384331d6d263ea399070809b06e40da804d131e012c593548388663b42a38c1b9036651c4a34947b009e51bc01a947525c251dca40c401080a51f2a3dc04f28e251a420081b90366101401e80371dba51dc970947b28fb51f4a3fc00703e951f631d81b90c7e06dc21d8032a8f700dc7758ef70c7610040d981b50c7e101475581fb0886))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea458580290712279419581b9036604ac49d81b520b652342bc87ab076a194c5ab87890cce19a45e28b7500e6014c13f8f050f2a0d44411822080532ea40c38b0b02ba060c0da8b1d00520e1c1c58ad916b619a43298b56805300a40d981b5030e2abc0c1815d20b652342bc87ab0bee2c741d98ba9161606dc4e6832b0aba06e44948789035215f413f82850cb62b645ab8b9d0cd61d2c59c941509761724427457d8f1206a437f4029836606d40c1815d20b652340c385790f562c741a794b10afa00a232dc1b5037224a458e818302ba09fc1428ad90cd22d5a2bec1b7036a273435386b90d762d1c57d80df018e3cf2014c187036a2ea45858401080a1914325865b0cb22b1c597802903f515e631683f30691061e0ae905b291a060c31681b3036a0fcc0c38b7d0e3e1eac1a4c7cd0f01061e0ae905b291a41a40d981b5030e2a942f581b91242060c4ed8ba9164215743c481a90b0a15e41a48b150976213c43684628693060c2bc81b3036a061c55285eb037224844ed8ba9164215743c4815d03520d2446388cd282a22ac2608b1f0cce19ac8138acf0ea10d260c3818313b62ea4590832b0aba057482d948d0c5a06cc0da83f30e0a1b3c3298781163e1eac33394ae830f060c4ed8ba9164215743c4815d037206cc0d4812d0b8224cc0c3902716fa16142be8ba51746199c1a44ba58976014c427886d08c92df60ae905b291a41a20c3c1b30372060c09689330b82276c5d48b21065615743c4815d20b6523431681a9036a0fcc1cb875111ba238c4738653275e4f1c5d687050d9e1e043d581870bd21dcc45583bf096e2df43418ba4975f1b3c3894b57836606d45ab812b17b92ea682d87cd29a12e7e326843a9617060c5858e16973b060c0d981b520612e4e1da877096df145c591c04516371604a064b1782562bea585c1b3036a52fa55dc1b3036e03f2559c64f0c892ac6345873e954f091c04a48bf837206d44b3805315b120a612382168fcf08bc10a47cd8c8e268238ec4a308b91bb635693768dcf10141f993308d330a1434c46c18cf61912346c28509822e7a208c55d1cd50f6e236845a87b33fc40564345802a32da0c5c32728b9029628b80a48313091c0474187830e1c7438d8be2830f1a345d5415d82ba060e0d981b5029e3e1a0aec1b3036a0fec31a834502ba060c09b813103120f643d58187076a1da43b98ab511de16fc1c5818a87b305740c18137026206d40d994b715620d1484d81b5036618ec20087130ca62aca0c5d4150e9d06260c1815d026e04c40d981b50bd21eac2f38aa90d0a17945568bbb156652dc5588139068a197c5538419031241fc9758410830718fc202869f0366060c0ae818b16420d263298bac83131ddc31d862d07f618d429e86af0e820624275418b869206cc0c1815d036a0f641ed818b0bca17a45d48bbb0f550d260d981830c7e10143c5834887b706cc0c181b5154a05744ed863b0802155c2a88ba717522eec3d594b7175e0f6c3898715293a1bb435e8b891726409c1c880c306460eec45f43db836606e449981b5154a18fc31a804900a611f45d143d9836606e4499863f080a13041a4418b82ba06cc0da8183154a17040d488ab109e239c444818a86931a7c5d6418b82ba06cc0da8183154a17044ed8345036606d455283fb0c6a22945d8876b0d7a2e9c06284fa83070fec31a818303164f8c3b4418b83060d14a5c418787f618d49f14183836a0574096863f080a060c34f8b1e8307060c0da815d025a276c1a2863b080206cc0db818703162c843738bbb160203fc0718f730eee1c4a0c5c1b9036a04b44908ae100ee1304142878b026a17ac4ed81a90aba062c45587a510521fec12994330cc2038c844418b836a18ec31f818b0c92197c21d8b12830f060c0ae81b9036a04b449084c10f1617ac4ed81a90d0e1a2c58b80790316061c59086e717762c0458d80e30aa23a720c3c55d030d062e0da83fb0c6a16fc2dd8b23163206266a4876a830f06e40da892109820a143c5863b035218fc3d2862310ea1f3c24680ab0cbe103400884431625060e0dc81b502ba04b4490813513b60d140d983db0782061c0c183bd07721eac5708b010d021b9c58f8b21098250dc00987a11576203ca6181d103923ff43bb94ce82bb0f6431f840502ba52f20c2c5f7203105760db83d914ae1b0470b855d06562dbc0da8b1d037226340d98bab080206a42028285098206140af838f072605640ae8d65198251040088013273a30da0c2c1b714ae06e44c681b31756061c0c183bd077250dc68e8dad0022004c9f38c3682bf0614260828510920fac0ad815f0f9a1f8c464818102210616142818b031206141f587cd0fc60d22360cb6f07b206dc52b81b5037226340d98bab068a18ec5e78b0b064e0c741918c371b5a3594a5b86e71c2a1eac26085f7210206dc52b81b5163a06cc5d581a90d821afc70487e70b8e155c9e24b6f87b206cc5d58345036a0fec31a878b0f0a1e1c7548e150f561f9c33c906a96170f645ea8bcf161606dc52b81b5163a06e44c681b317560d1431d840103520fac9d887e3282a2e7461b8013115e38245b78714973b0f645ea8bcf161606e44c68345296e2e742608e1497ab06cc5d581b507820ee43d586e71b592f3e0da83d9163a06cc5d583fb0c6a0e3c1cb8d6529a6) (ReplayFast.packedGroup 6 0x54963f288f6aa4705ec06f55218fae03c2a82c5752a09547e9718219296d547601d90fea42b485c3509214975309945d44191a6da06443d888f6aa370b745674aa58d922a94363420f8702099c1b4820ea843132ca1055198bba11f25d8c4a904de2ec2a8bc2631751545636586c52a270ce4842550f8e8a543aa88c34b069e48a2a87c2b30d9554363a29462aa170b9497455098c9a4e5aa83c53b0fe1541622f845a9bcb0d2c2c08c4b0a1e109c23f8be719023792a81c86f0fc153ce9ab93548b370b946ef44719fd253cc32b446f88de11c2272c40b0b3613fc272550184320144109824700fd12562538495081553fe2d583daa9a3534415254fd8b0222144358be50a1e109c23f92fc9c9716ac22d468b8d1616ac7254ba58b962e92a5fc7a1297d53ee254826f18c253e4a5cd4b9012553e6254826f18c2024c0178422a9ef1fac0a054f5842653ce1a08e9a986f51dc61b53d3893a51dc9e954c3901e20d4a6181cea9e320a40e754efa11a025a61bd3a3093a427461b8b7ca9db10cc08381e700394c7e98f81a2a9d7079c0e5506b808a41aaa44c045090a5264a4454e9815a1f3c31152fb890a4beaa73c86f114553961238e429cbb397415254e38a322f92a5bc043296d53860748140a5d74baca1b54df8682525aa6ec6090345402e23f900a82ef05dc1ce94db874e0852a6cd49704d2128c3cc54d78fca23a2a6ac0370f41534e46e88990b1102063df8080a9a305043f68834a99f0b749cf47d98a3a0ba43ec54cb8b561172a64c4fd09c9530e41482a4a97f206c70254bda50648141a59294a977077c19781daa9730a54a574e5d9cba20ba99dd33b09b552de1a58208a96b0bec0ef54b190be221472053f98a324fe2a57c1db03be0cbc0fe413390fa4c743e9813301e150b6174942ca93f0c340ee549d86e20852a41c581008a2f8aa2ec519082d504628c933b2821511e1e881a2a86f146420a543385e6077aa14c26503bd503e2af8504a7bb0e049ee863b0a7d11c6238840a9f8b17ec7e254058a1e2df29f9c42908fe42729f6c55f0a194f8e1d0839904292f860d58be0a7b70f2c03753c784da077a9e0c01312f535960a393c097230f0c1c04b8983be36bc0ed4b17a6ea05ca550cb89162e2a840988b90962f04dc58b4b8995de35940968b88a7830e740bc509788ba523c84b538b85f24e2c0ee539d8c4a189c28653758c6218dc286535f8eee1cea9a4cd55170e039451549d793ae2e3c0718a36a6870cc409049d781d2039c4eb5331946a03945c652d787a2069a84dc4930d362ec2843c28b017941f60a585b2a0e709949b1506f895a17ec30081f8847b08f411b8380a0d71604227503189361174a028458a04f0c0c156501b860a0ab280cc341163908869e08220a02f173c2eb845a9fe315a43864fc3808a1e327b9c2e726393c1e082801c9d6714ac2744e41882e390426f4ea986e22c72752c5a520ae3f0c22e4ea38b0201149844e6b86de0aba285c53b08491426285862f0a11392e1ba87429c33011c1044e178a1e2e72414c3411051385616e8b9c9c0314646a4c34f0b064c7268ec5b1005130de9ae845c844f089c12c821297c7220426e4ba583622e92208c1af08212f863c2901696e31e145b8415f835e057a346c1b10d19062e0d8818a97bf0f0ca234bdd808250e25eac1ab20352f3e0218e4a91db17a4476465b8636196a5e4c4b3293d2f160d894289777001ca074bb18c921a42470c78911c105962e58164975b0c8c83e4baba936421a5d4d349270d1d363c3874c907f1afc41f46c3867a1b0a34cc4c10d3107e635984ec83ef07e41ff81f681e70cc40794ba3a6864e7a5cec6a926e92e4e132935e914b173445248a18b9a228242ac3cb10a903e61e680f880e30e9c0384b838ad252725bec651084d2d761ea948296b719442124b578ada420255cc33f15712cbe26a907296430cfc8374b1f87924fb2018c56f00612c7635982ae962b176c5ae499f8bc2267a585c57515b3143c2764acf8d4e3c1a563c22f0386001c10993e705592abe0ee81df03da07ac9f94aa5875227962ec876893b70b440e145b786ae099a2dac5b70c4a16d24c6c51d082924ee327830d03bd248635683070559233635386c8918f0fdc1fc92d6907f0e9419c87ab8ece18bc38a474b8ba61d9a382c28704e11b0e2b487148d770e7c39787668d7306bc19193b08cb70efc2a880e70dae071c08982f1107e1f6a2bec64d084d15e608a84fb030f22243ee41838c461f3c05541618e3e2e4a0afc55d065621320aec5cd0ea100a60c1815d037206cc0d481b5036e416ca468ba9030e2c2c3c480290afa2eac52b898d0af215743d585f702be0e4c1c7816102b20e5c6608d651c321b0c3368e091c023acca14415f830e06cc2be8bab036a060c0ae905b291a15e43d583c117522c2c0db8a57065606e44c680290f1206a40af8cc104fe0144329c7951046088a0afc1870afa06a40c181b3175606e44c68029036e295c5d48b0b0f120cac0da815d20b652342bc87ab078215740af8e150bee19a43358b9d1c0217343a884bb1fb915f60148ba9030e2c2c3c4815d20b652340c181b9036606a40da89e502560e24195893b0af21eac1da865316ae15f45ce94b12976229446e88e9275e209c13c8773170617cc3418bc88afb060c0c381a902ba)) (q (ReplayFast.packedGroup 6 0x18b431a85ad2be946b60d981b507f60fcc7ff91acac230df42d98028ac1f052c2d7507d8c5a06cc0da83fb0c6a0fcc1bc907d0051583631686350b5e0dcc2d6560b8c7618fc2214869880a0fec11f821910d157de242937d207d21a6afb9045200e011c4349337005121a68229007008e06cc0da857510d23e1cb04c14b266f0d047c44869a00e011c0dc81b326fa40fca4492f11e3a4cdc4348090ac0f11fca3c56058c5a06cc0da8635029a052c1ba85acaa830ddcaa056038a3250329afc6a926bd3b6e1b88edaac03079c7d455ff80322432afec14b0b6157d6014863b0c5a06cc1fd863f07e657d2afdc1b9036609bc04755f98aea0d0401455f7abee18b40d981b507f618d41f995f90e721abc1bc907c8e7318b40d981b50c6a16bc2d68739029557e631d862d03660fec31f83f3005205cc1bb55f78c7618b40d983fb0c7e18d41f986b10d6616b401495f582e60df2a34c7390c7618b40d981b507f60fcc0db93950f260ddc7ff94691e6157ce2f0817cab3f07b4160959eabe318042a055ef8c86074c15655edabce077c1e88380abd70b2c46655a58d660f1cad2538fabc604823b5c7650ed6163c2ec95b6a0371accaf4901b17060b2c9c790a2abd31c4c842856909d1579e0ee828903bd57963b293ff2b8e1da2af1c5650ad613a2acfd59f03b957862f083ab0ece002c607817aabbf0a5405f52d5898a4b52aeec55f0bb2102a0d0c3cd020206829d9c5f30f0a0a149d955db8202068a7ccc2a71f315766395878088ef130c23a84770bba19c21adc35b211d226e22485bd109e226c2c4448d881e1232832c5e107564192aebc4cd08e957561d3823eaba7133c23a55d1852208faae7c0071f6957361e18314a7a357249e882af062a190c0ed54c7a98e238a2efc0670bbd572e2f09064ab930c3c189864f03b5566626a9598aa5b408ca9640db854e56dc06d8150a7530e8c9d455c789fe564a9a4c3312691571601c92e69f77079c2198fba97230cb45c855c38d3a42829edc32d293a4f6c9b955c18ea6523439e85fd0b9e16baadfc8bd25b64b9428b82e71c423c8aadecebf00863b12a09c26d282556ee2fa83eb10060632adcc6a7055d50d632181dca6931594a1a49d793ae4d228f5d1eb27574eac2c08583255d4eae95b8585254d47ae90291fd0afe47ea8f3d3ab23d647a42bf91e6a7574eac2c2858324a1100e2018c3c84c30d8c1308216ab6f1acc2755097a02e425aadac5d108a616ca17bc2c105ee568aad9c2cb038556c629c8307020556be3238690ab5b0bcc9c595ad2b3d52ae19294ab16394e269c480f0a9b7536c0a555ad85ea0cdc07d55ab8ba21162ad4c69f0d25569e0a595a5879a0ac2a6ec08f29ba024aacec3852b39568e35982acab4317840bd559f8c860ab2421c84311ed267e4cf85e11fd205ea2efc5df02f556761908832ab370c0c0eb40d181a205e2accc2990175565e1b183710f01565611282550425564e35284eaab230f2c1468380ab1f15b4386558d8d461b2c362856d06721c4a296c52d024a03eaac5c64308b613ac27685d7212f157c84b558988663eaaac3c5cf0abe17e4205558589a219ba385c70b0ae2040407e83cd0621560e19683330d8d4e062b8833f0e2541ae5f2938120d50d0e9bd83428d171a2ca6549a18c9a2682ac0c49d299507260e4821903c2070aa7dd48f0bbe11f2885c0352215035e03680d72769139635784e4986b17d461a4b718bde2dc297dc04125f552d632494fa8d1b1e2c3464bd58f0a2f52185c64f061550a632794b4a603192ca14501b8d56406a285c64d0a152e8e9808ba28e8f1e1c3a3557f868205fc0a9557d8aea054aabdc2651cbb192c0ed4daf8812528c61e8e5d078636ba84dc24d10393c6e9f8868e976319445d88c6121360a5c78d5579804252baabbc6a32729545e9809516aaeb0e6c1bb473b8ea61cea98fc26f09464c7c04b4e5d8c9e098c98094b52ae904de2c1940c826b3db417294f12a7904ce28c82e5026e04cc09c81351cb904de17285190f3e503409b953c9dab011476a5575a946098c185932eaae7127421355718ea619d2ab7c2e71c5955b602285810a2e4beaab5c66f0cf21ceaab4c22f2acf1d4c338552f8d4654baaa2c6a32a8955961178ffaaac70bb471641378fae04dc07841338a3204cc26f5285a83e0452185c30b04d6077a88fd2850076447a390c7850f0e1c82ab0c0451102538aaafd4150ea15576277950fa616235c151950f0e45556e3508ab2a8e30ba4a38552985d2146ca9446f180861bc2345c68b187555663a9866ea9f308c41ae8214a13712a43f8826f29f2108c2b0909b0889555e1238fecaaab134c222555384323e22a7ad4f5042954be3a9952eaaa33b1499a46578466195c1ed846d0e6219d2aa7c34126695536021834b2a7954be36586c7202e54baaa5c23308da19caaa4c87d09b51b363ae86ccaa8f10e421055458ea61b2aaa1c10701dd55062d78028aa7f08bc9b050eb807243aa742c5811d0a41aaa9ec2e5203d54ee0239539869a407aa9bc7450ce954d64488524aa67011c22854f3869a00fca795531a6b653f268ec3f30c6a0fec1bd8d1c8b2b11ac2ca845aaa5f15a4282552d901e07327f6c0431fd954ae1a89354aa5300f40c09521aa421e7aa93c2dd01fd52fe01f94bea9ef00f40c094f70f3d) (q (ReplayFast.packedGroup 6 0x2b944324bcf9fce081610293549567143c55d4987959626ec0638ad489c7138c812463387f60fcc2d28029235a0dda271c4e30c662a6c0d981b7156603ec18680fd05ba261c16e850f179e3e2c14e91ad1f1601d426b862d0c7e0fcc5be898f0b5212b43c08b92979f41ec01e901f179e403403a862d0c7e0d041a7802920fe16942569499172623147404bcf807a0d2c80f4987853a06e40d983fb07e63c84970900d235a3e2c1bb834b00520a942ba88350fda3efc0058ef7265a00347a1485b8c76100431f8405088607ec4c341d583aa1912271cab30c66216c55d84e327092ece1268bce90b718cc1f983fb053a00a45be837b0d5e2a6c31d81b9036618fc0db843b10b603ec402803303a6191242dc633153611341f983fb053a00a45be837b1d1e143c1a0841510b64c2c0d981b71dfe03ea5bec1b3036a0532225c485177e4be42254ab38c660a7420081b307e606dc55d80fb0a720c42402c401037210140db947e8c6706cc0db80fb100a416c825829d036606dc16e8ab301fa143c37a8632956718ec31681b3036e3cc2402d05b20960a740d981b7176603ec07e850f05ba2012554cf870b024112402c651053a18ce0d981b5100a052c319814c953f15d44b0c04d281924be76282a292370b7407d4869837206d404d8157123920169f0862d1a391ce60d981b50c922a6c39c96111c3a5502373c62d036606d431a960f0051162e0d981b7100915060dc81b30a82162c3738057125e01f44ab46e7837206cc0da891b00fa245a2c5c1b3036a015403c8053153d15062a08053155115060dc81b512c2015c49241898d5a162a06ec0dd0a82162c55981888b171aac35496188a83062406e864f10d20c143734243836606dc1218a4113ba03a45314243848636dc0728b948487039c0718bb881bb0374afd818881bb21a40c48007043218ec31683fb0c6a101406e87931d5e194471e854116fa11fc785802906824cccb0982432c364e149c386a70d761a0c337845f1df2162c78c8ec111663bb277ccf251d9e22cc77c4f0b8c5a18d470e85ac9d5f062406e879328d638f47578f0b1eca3d847b3848528da4bb2757c86901ba00340c487931c7a18ec31685450c7e12b400381b51e723d5c7968ecf1d5a3b447578485214a2cfc062933a9e5b3d5c006946b1e5a3d14a1c8f089e5b3d5ca358107214a37ac16e8acf1e593d5e28c851d21213ce67668f2120f63d0c83881070a36429271ec0dd03121acc9c2444d889a40fa06ec18920fa037471e8e898d5e4e1271ec18920fa06cc0da9541029651a40a640dd90d2062420083f30626037432886e7837a077206ed07d28d6086481682470dce19dc06e8e3d1e163d947ab8f67090a081ca368e889c7b51ac43482191c7a3ce480e4e3d8a3a404497340dd8c7618b42a283f308020c4ca3581b9036640a4790907b201a41b47b0907105d2146c06e8e3ca05b0fcc20083130312192c0ef5011800e4b948088df71d5940460038bbf082a10cc7674e3d9016081c1a0881b00524bfc71e4feb8f6e4b9a715c2e505da40d2702c401080a07ea402c30701f51c1631d8401037206d431f8405036e07ec2218ecd124627140098abc889b10cc7644205a5ba38b20c4d6150c7618b40dc81b3036e11340c4808f28f21a2410280fb01fa0c1c3ba853c840b06e40d9844d0312023ca3c868908fe091c1029615080206d41fd840507e606dc83e86772a8203ec07e814b029a0b7428783410aea0ff47ec880520190626b0a9467043206247eb8f530e0a3f6c83e8e051ef655041a594b70d5e2064322930b0c8e3df47fc4e059ea63f6c20083f3061e3f5c0d981b507f610148d693dd173a3fe41748e2a8e0b06247eb9467043206cc0da87052c125842382c1892c2a3f9c7eb844d28ce08640d981b5280e1ac43228f530c8e3fe428e87050682082440a92e52c0e105a382c62d0c6a0fcc3828028831358542269467043206e40d98e05201a1e8440d8189040d3e3e17290349c0b113410281b9036606d41fd83f3011e0244123868908fe3814014814d06ee4cccb084e058c5a18d470296110cee16ba702c575036606d40a5834107fa3d5c7028775235938161a085752c1a4054593900087eb091c1fa4205889a06e40d98189089a58548368feb1c0a3d9480881b3036a081440a881b25b6073c172902d0f4251940268f8f280e57d2102c219040e0864026802906820812702d011043206e40d981b5011e51e4123847f15ca2054103804d029a3e3a572c1b3036e4b9496d8417039e143ca934705a95616ba226c44d1e4a401c7f5824d28d60864103844d1e4a401c7f5824d10d2205496d81cb000e079c767444da00e5854316863f095a0fcc382946b10d2113478e4977836606d40a5444d8432113424294bf1fcd11364bb8ae5260e1132572caa9036e06cc45882190016014c7758ef71c0a093440a92e525b65142554c1b3036a2b9403b8aa892ef06e44bb824d1fc151460e594510852104ab0ad61f2c2a3874b08561fac2a5844aa0961d8d5e4df2b08c62d07f618d41f99610ac3718b431a8649266619142d682a900515856b0a86490c8a1a9c82d5615a35a1924b0a56198c5a0fec31a83f306f216b40144e2b9c56202ab0bc1b9036612a404855418c5a0fec31a83f32a8158560d981b50e73053439c8644ac27) (ReplayFast.packedGroup 6 0x26e20d4c4e30f2638120adc109153604b40d981b709c603ec16e80110f2610040dc8405025e07ec496412f82524222096c05903e6138c981862d037206cc0da8635036e005c00c88f911f604b4095891125de2412084c05903e6138c981862d037206cc0da8635036e042400b81e50032078c47c88fb025a04ac488890506e216c4ad89597122a17dc1e0812f1f7e002c0068940825f1e1402c81a9086210b4097815988963cfa097c15b02b22122084c01109c61e4c200840503f6016409781090f42203c1fa84331f7d0fd6316863503e6138c98181b9036624b40da8919025625141b8812d129e16c40db88fd001a073416e80ff09c2252c0628f3e825f01640d981b5036e00544dc89d3025204bc005800d128204a41388d1d00ee3b740ab8f08825f3efc1388d1d28a9042602681b9036a2464097894e80b301640048059001a0fd40848fbe80373fac00d41098212138c20c81f3260601d47718059001a06dc0d984e301fa143c54d81f31f9250342ba858300520dc47e9441989c6016400681f326063dda084c3f503e6138c98181091f161ce4786410989c61e4c1fa81b9036606dc084808f01f6091c16e87391dee39347f34137a9aa203a084c059001a3c4202cc4e303e64c0c0d981b7009e1c1454d80fd0a1e01640848ee31e4e3c343c68885281a09042ba8f3306e200a2084c7390e0901660d981b709c61c1407d82dd01fa143c2c58a9b009e07cc98180751dc601647ca8f9f0f1a503444288c50aea136c36c802909de1c0c15482a70d923e6a02cc04f03e6138c98180751dc606dc0d9870501fa143c54d80591e8e50342ba858300520dc47a54059809e07cc271930300ea3b8c0d981b70e0a03ec16e80fd0a1e2a6c3c9840107f610141f980591df63bac3d0940d101e073c2c1824726e63c1202cc137036606dc27180fb01fa162c54d81f3260618b40dc81b50c6a026c0ab891711f2248c0008109021610643da87bb124a006c02c805b096209f422f84590b5e00a44949597054e16f44958869071a2f82382c04f07ea138c0f993031dee3e2c7a1815709c61e4c09b801107ea1c1209bc1370016000c75d4137826e0fd481f413789c607cc981862d080206cc1fd8635080a06dc54d80fd0a1e1ce4771891b000a001c09b8029042a16c410b8245211e3c7c16d413789c607cc1b8904b03e6138c9818f87026e41a248dc4e303e64c0c75b8ed1281a15d42c18edb00511ce60d981b709c603ec07e8a9b28f21074a3b86e7095b0aa4322444b801a3eda1fac4e30f260fd422581b3036e12b478a803d28de3022256c44b036606dca3c80fd08fe143ca3d92ec87eb2acc20a885f07ea138c0f99303095a3c440058ee30f1912b620a885f2932112e27181f326063e1a1fac1b3036e246c1fa42719eda072a0f9cef5089600a41fd83f316fa0ddc3c989371f5206cc0db81f301f60b7407e850f126e585c1fa8fbe83e724dc78881f3131e10141f9879304e218d431f804908ea037431685410e7212b249bc44b005206cc0da83fb07e62b943c9893695cb001c0d981b5089605340f980dd080210145728bc383f6070a572c3fb089600a41f98377036606dca2c49419e86055c77b485d97fe250400a89ea83e7112c014898f036606dc07d82a9054e0b7407e850f0b1610141f989330f2609c431d862d036a0fec0a6837d08b6117424d853d2b6e2b946a3800503e621742268ed31fea06e40d981e71022251c5ff8b6900ee3c82572c63b080218fc31a850d0e263bd4024847d0ea61b1a4c7c44b005206cc0da83fb07e624de0a68376926706e40d98936889706e40d9844b126624de25180909267138c3c9844b126e135c54d85a50d66169c1f983fb06fa0ac416e898f156601342ba893328ea3c64799835115c63ab400280031e124cac76e4ae388663022499c93709c624cc55987930896135c54d85a50d66169c1f983fb06fa0ac416e898f15c61acc2d383f307f616941be82b105ba01340dc81b3036e1e8460492ed101e073c0e68e2d00fa01ec760801911f52b8e4998ab309c624dc3c9844b09ae2a6c2d286b30b4e0fcc1fd837d05620b744c78405009a100400380031dce06e40db952d25b23022499cab309c624dc3c9844b09ae2a6c2d286b30b4e0fcc1fd837d05620b744c7804d1e2a3f5c7bd89331ff92a7e75e80071f5124ce1a8893326ae3fb2499c1b903662a7c499807d25d92a7e03d92ec931f40344c78f2120fe0d445e74937836606dca37893700162a7c7e4493789c61e4c49b8ae3009a15d4a06901495c706cc0db80fb05ba10041fd840507e62a7c7938efb049a073c811880e926f01342ba940d1fdd15060dc81b3036a150449b8ae5191a01445714ae580ee01ec5e1444b89c618b40d981b50c6a112c2d794070b59112e8228a9b01ba138c3c9804d0aea06cc31f840507e606dc572900d1c3a41bc1388f191c7a51bc2254e3d837206d422f854100e63bb270ec3f308020fec2718793080a3f6454d900d1a3b06cc0db80fb05ba03f428783f5837206cc04783f501212b962718ae50d665184a3c86890c892b9654d84e301ba1e4c2ba863f080a0fcc83782711e3a2b947f38ab325f52b9654d8575037206d41268ae51a3a4c1422f854100e63bda68ec86510d64b6c9ad8e2d26aa0b741a0832495cb01342ba848508a2)))) (q (q (ReplayFast.packedGroup 6 0x18b431a90072606013c778818908b611642ba85b108fe0ff69818f87006e06dca3b903f25da4cac2878f3f2146140482d41899f0e00dc834862d037206cc31a90450b66161401481b70f1a4bc443587e908a2113c09f847f00ae025410688be809b07540dc81b503fe062477880732bea0864026418983fe07540dc81b308965844822818907fa3c720c4c44b208a100401c906903fe04a421881890d66418c82584db8afe126e28d940c88630754218824d270a3f82225c40103aa24cc78e80391b66091c225847f093640fc09492df10be11e43769062889b00e43d0444b8072554c2a04431807236ca1fecb7d0122023c2ba847f048e0ff2026c04d1f11106e7c3906906a2401a202c2cd20b507561a08029036606d4200840502960c9416e804d1f0e41a41a89007042e075412392e91fc1075610b83250d66075220cc1811ef1105e23f92ec880b00a431681b3036a18d4afe4401883204a481284011fc210144bb83412a7910160d981b5009a0532200c40504ca105c82281b9080a06cc9708f1d0832016420083f3083619449c383132c0a010429a8b7d084e15d4216c47f2689106e0dc840503664b8478e8417208a010420c903f090a2df42ba9344882f409409484050832116c22c85a70aea01348258417048e085c1a0841b1fc210b4b01903e885b085c1a0938705ba407a20dc129164e521220bc4590832116c2d38575009a11fc82584171e3a3edc00580071de23b241a1c34325e1105e0949477082d106620281290c5a06e40d983fb0c6a0fcc1bd80290aea16cc22c821708fe091c8128f8720d20d3c3c78f1d25c24ff47f04417a3ee40fa202c3fb07e60de40d981b502963bd41fd83f306f200a40268575080a40e48008f8306a24cac79e800d1f611016b088029009a15d409481b9036610148108f7f069e53dc78c9477201a02443d0847f25e220d43f482a529c24bb2202cf87061e00a4026857520d2101420b90532a6e1c8a20bc7a111b1101602483fb080a086411f86f1001a206c79f83f58fda4cb2187c34b069a3e8a121c24704e107ce2d38b7c83cb030c53041e383820b5a0dbc0591f0e3c74a7b8f5e821310040dc81b3080a06dc970810928f2078c0f2841b28fd078e33b81b903664b840f181e51fc2023c12380591ebe51dc17287970dcd079608481b903664b84a4041e3821206e40d992e108021014a3e94770dce0dc48124109ac2e04220d4c80f025f00ec3d0412980b23d7a084c109037206cc9708059080206d4202812f2c1604a47a981fb0866079c4a38abd1ed63d44005822f1dc201445f74129889a04a4354960b025e04240dc81b325c20164200840507e607ec0d48243061e0dc4a4e81e303ca3d3cb0041e5836606dca3941e3837206dc4ca8a63002631120d4d60b00b218ec3168401036606d41f9850f0a7e3ffc0d4830f0dea4cca0d4c401080a07ec42d944d2c02002c0f38f7b1dd600dc6044129821204bc0dc81b325c2016431d862d0a8a04a440788350352078c0f28e2b1fb60ba47fc41e5837206cc970840107e6016418a81e483c706a40dc81b325c210041f98059062a07940dc81b325c2537c20083f300b20c540f182a52069078e0dc81b70a3a3df44c48a491fb6004c0e641a9837206cc97080591ede3d4c0d481cf048e4dcc10b954f1eb506a602c81b903664b8420083f3062a07940f14129837206cc970810926b204a40d4944f082d07963588371056106a620083f300b20c540d4815b03c614747c78ff883c701647b78f5305ce3d6a0adc371064904a69ac81b903664b8420083f300b20c5409481b9036e26245248015082904a69ac81b903664b8420083f300b20c540da81a91ffe056c094944f082506a602c946d1eae3d9a0adc0591e9a14747cf4129836606d40db815b1382276409487a082b706e40d981b5002a1e8448f8129126104be08481b903664b8402c840107e604bc187902900b23d847f382e5089a216a097c1b903664b847f3837126e600a4123804d025b1e8440794ea821306e40d992e1036a3af40968fff1d6e04bc1b880290212056a097c0591d6a06cc0da812d1ffe3adc0dc92e11d7a3b0c172812f02b715d42d28ecf037206cc048808f08fe091c0e7937f25f904be02c8eb5037206cc9708ebd1d860b9401483411d36023a096c0591d6a06e40d992e11d7a10041f981b71da204b4014834106e20dd41878ec31d6e0b941528837025e3b3ca3b8ecd026f1464a58412f854a20d499280450b022f94a6880e5149504b609685ab2c0904b6768862d0c6a16bc02c8eb528ee3b3428c81b903660134a2792ec8213016475a82dd05da0b9476b94ad1d850166271858b1576143c096810900b210a427181f3260606e40d981b701f60b7409b8f9f1dae00cc00181e1025e3c0a09bc1370212056c755800b1d75056e02c842909c61e4c4024137836606dc27180fb05ba01642148793100a07cc096810900b2138c9818eb7006e1e8440788c31c4104be09b81cc825b138c3c98a9f02130164271879303e64c0c0848f7b025e056c096412f89c61e4c09781091f51056e54d84331fcd04be271879303e64c0c084801100b2002c0068eeb1e7606a40f1410983e6138c9818f87002201640d981b702122a6c07d82dd025a06a40f1815b002a04bc4e941e3837206d40db8919002a) (ReplayFast.packedGroup 6 0x27fc0628c9e972303240618a0a96fb01dc13c80aa96732df45c88b370b762ce25c8c5bd0b862d1a5bec5c70b9617047294b7981c60c740894b75835612dc03c85f51d3901a631b862f00ca01a423e8b2f0ce12d3e30581a295cb133c0344ad98ae20cfc3884abb8dae1dc2246c5ed09192ace3c385bf0bd21c649e24aaf8c76173c27084cd08b216b2554c40f01ce1492553c5f101d2517a372c6e521092a7e1e495d8953723ac06385c51e91216e260885a922f0c8c48b49d9804202fa4eac01f024926be43084348c7b031c31e498f81ca044a31ec4bf064618f24c4c5bf0ea125de1cc83c506ed25ae32594328817099410b864b26020f0c2054969a99630ec2d583751561259e26495de92c350b47be47258e4a3a7c105495b8f0a15440d783c101ca21324a7c19301f5251627086ca9283079c8bb493788664a22499c2e505ce45ca498d1bb2382145c8de492d87120e4c1c78c969257319c2e18c548927124c1c0492989b241349e141a183420692492d27525060d3c8f9491ba55616049004917818e0452488c87b0915241600b80ac9167179c258889a913b1544427427b84f6514a1a2c3450186031464f8c99194a21a62b487038cbe329a1a2c5490c6e1c0c4348011068a33dc44e878b017a02fc0248b670be217b45bc808919cd0d1600885490c6e06bc2f288b313aa188c02487f9017e220c1a2895a916704143c58cc319fa04c42b480df02a23cda434c549035e21a42f288b30c461e2c1f38cc3117f04c408b48b38ff21f9444181150646325a434c5490c4e06bc6608ca319a233dc191878b022e0454093812b0fc21f945ba87ad1792069467380750112259c42dc28501551c0e2a481af0f120cac38181150fbe21442f28cd10cbe33da381c7890e06143c2a486270c6e004442d804916ce27542f885ed16f2227467380890179216e0d78011017e216c434889d0b8217944598789109e4da445f80c3193200544ac48bf91c203840728167024e068c5ba48b399aa00544b5489d99a200544b3486990d2334c260895c90d3005425e896890b7333c00a896485b30fe41ff82d8905316a4a0580db181d1e8e18685390f46420a0d9c0fd020615ac0d94805832603f23e0c14d073a0de23cbc0470072446a3c9c35d29b51e3e2f083ab02f11ce616e93ce8e0b13a47e284ec805300a4aee46f580525642373c029212d1b66014958a8c7f00a49ed463b8052561a31ac029172118ce01495ec88df00a4237462d80522ea2107c029041d139601484e4892b00a424a460780523a922dbc029206108f6014823c8b1700a4557457d805216da2a0c02917bd138e01493f4889700a4a1142678052099a218c02926b9106e014932e883300a49df441780524c3a205c029206d01be014806e880b00a469544018052410a1fec0291d410fee014860687e700a444e43818052102a1bbc02907010c3e18394ac80d301a4a4d41f39cf639f438d8e08837306647d241b7808212147d541b58326344c07e81b3866204920b9c64f26c905663c6886b090a114209dc38d104d04a63d088351ef904268098b0881bb091c6d940cb8d4e4e5202fc79f0fa2032a026c00908e900a602680290aea06cc0da947b029a3e1a02cc00308e901360148575036606d40a6804d08fe00a47c38059208a2aa42c29479209641a478e86af2bed0166026847f206600a2026c6350c7e013402c84751de200a42ba81b3036a1e3442f8fb700be412c0a6812901ba3c74a3b945d207d037606e8f8680bf3edc31a863f009a016423a8ef103e63e1c02f8f1d01bb04ec0ab800d1e7d017e31a863f009a016423a878d10be00a42ba812928ee40fc23c90630d562b64976405980b203748224059809a117c6eb80290aea18ec31681b30c7e3f0c0b940299dea016482586350c7e0134024847503e6017c81f9477021206dc1a0841b0b4a00a2084c6350c7e01340248475025207cc7c394771e3a060401b845f25ce04ec3df81572a02100479f405f80b2412c31a863f009a012423a81f31f0e00dc3d0881b00be04240dc8159042a0d040db960707f906e602c904b0c6a18fc026804908ea07cc7c380370b4a4d9c287841708b9056631a863f009a012423a8059209607cc20d8933036d042602c904b03e63e1c02681b903660fec1f990250212401c1bb8633061e00a483481b708a62a9c7f6410980b2412c0f983fb07e608541a0837b021206da02fc6350c7e0134024847503e63e1c01b845f00021eec10c805f02ae05620c4c6b30a020b343654059825218d431f804d1dea012423a818928ee40fc28c80590c5a135c31d853f080a258422e4189809a18d431f8ef5009211d420c845303123c7220cc02906822df40db4405825214640dc81b508fe114c9768b4f009626ba0c4cef5006a04a4a06850f0a361464831857d207d05ce0b98f8681bb01342369052809b3bd406e804d0aea116a026c405204a106478e804d01ba392c7c38129036e0d2c803845908fe0622202c4191e3a013406e8e4b1f0e00f409d81b702ae0d0479f8405211d106606e804d025251dca3c845b20ae40fc23f857523ee412a200c8b3000a3b2209dc1290f3e1fac09d41d580ae04fa06ec0dd009a414cab8905a81bb03747db822f20a50626a7b88290f8104ee0c0813b2bf21062027c5852611013602681d50802)) (q (ReplayFast.packedGroup 6 0x23d40c685130ee110f62c3858909b2111c42c8c9e8763325c56583810a1a178c3f793af0ff6226408b832b16e60ecc03c818d193a0ff41fd85fb194232ac651871f0ee2146c2c3432b8bc617fc3058ca319560ed45d441178fde22643fd93af0ff2325c565850d0bc606b44688ca10caa2dcc2ff860b0c12328c6558c9d0f0a0ed438f8771096e161c2888622810f0e941d4802f12b20eac565839f192e0e0c1fc83ed0c4e15242b685610ade15ac6538ca113fe0cac08b8075010e50bc08a80530fc2326c194c7ad10b609ee652815f8cce1a7a08bc0a102ce1fcc3ef8111114e03840d38b728143049c4ea4087874a0ea42b789ff0ada329c19587890ac232841d58acb0ad6152431381ad073e325c1fb838307f20fb403a808700a602840518c9b022e059c44181270256328c5b981a301c223842f685ef193a32ac39495b4822f1fcc3fb93690fbe0fac42788a7076217b45b98c89011a3272043c56f13fe004c5f680110ada329c1958561194215ac2a4816b0fde1fcc3d387df0222039c64a93e703f632240e283b104f2094a017c3ab07520e9456581ad073e325c1c183f907da139c4ff843d0c4e15242b685610ad6329c6508789065600bc00880bf017a01240b587f30fee1fe43ef88a716e6021c0448c89193a09ec2f68ca50c4612c4194402f86561e2408b942f024e04ac02489d516e602fc04381a3005e32240708bed076209dc0af443d874a0ea427389ff00620eac565839f07060fe41c0843d133202fc03a8011005e2fb419386610182129c5c84661992e2b2c286811702ce15443f78ca10ff62342286c12b02622dcc2ff8ca2894f0ea41d283f9087a02fc0178bed006214341d283a907f21d7435e8ca70d3e1984652443d804600c41d283a907560e7c1fb838307f202f4004807507022b2c032843d094e326c30285f90a62234455085050ffa4da431d44a7894e10f2468c5e3192e18142fc8b73154219561d9818e894f129c46844e787ee0fe42b78ad880630eac1d483a515960e7c64b83f707060fe431785dd0bb21d7c2e98c9b194604c431d87f50f5a00c4273865515b300b405f80090249195664b8acb194604c406f815122e9139e5658c9b00e625640298c971596328c0988151220d0a0629b84e6806303045c88125006200440168bed12b2014c25d8281015918ee0b4816700a603045c88959005a04922b5c5670ade2e42208c3a9074a02740458c9d073e325c1d983ab159604ac1fc85b90c2e171c2e585c1193e326c65185fb0c760e04650856b0ace27fc64c80e5065606343ff87df131e004400a865512b102761d483a507562b2c3148637013a172c2e08c9b194610042668bde813b12bc1d4839f074a325c1d58acb02561e240d683f70706058c04e87fd0ff64da43d281670ab2153c2ae80c1193232844ff84cb12a22b6464d409d895e18c464b83b302561e240d6818f013a4da442785590a9e326465083fd09a6327403c8958813b325c1d9812b031e12bc3c4838302d2059c06088cb13fe104404e895909aa134c5efcca50ccb197c64c4163992e04ac3c481ad0706327c2aa884f0c464da43d881670182232c5c8408b87520e7c1d28c9707660eac565812b0f1206b41c183f90cca32840b1808b0fde4da49d787fb031e01d403c8959017a00445ef8c9f0aaa1ea442789ff096600b464c4bdf87520e7c1d28c97076618ec0148ca30c0632ac5d4c71f0ee5058e1d283a90cca32841d58acb0b8e058c2af8c9e81170e941d4866519420e7c64b83b307562b2c0958789035a0fdc1c1816701822ea464f8b910aaa254446580e101162dd44ac4ba9874a0ea43328ca1073e325c1d983ab159604ac3c483f70706176431d855f0052328c3018cab175215744ff895101c214cc6604ba987520e7c1d28c970e3e0ecc1d58acb02560e0c1fc8ba90ee519961d4839f074a325c1d983ab159604ac3c481ad07f2153c33287fb19861e9425a84b117bd0ca61948c9a99870fe41d283a907562b2c1cf8c9702560ecc33287ff1126153c1f685c70b82327c65181630c4e15ac2b389ff1932039420785250d9e1b4465587290f01058e1d483a507562b2c2e08ca30b72058c1c04665831e063403a807901ca25644ff80bd005600b45f6866519312ea60d688ef11ea4da440188ab02d2063c25b804900ea2ea20b1c3a9073e0e9464b83b307562b2c095838307f217e42fe8ca119561b449b788ef11ea4da4401818f031a01d403c80e101d203944ac8c9513fe02ec9a180490182058a660d45f01821412388c6bd0e212b6607083a9073e0e9464b83b3031a1ff49b487b10ff618dc257863107562b2c0d683830b96517c0b480c100a6256426a84d30992329464c8c9d0f162f243d28ca10ab2156c65389ff0d7a2b6429c850693ab04ac0988b73194617fc0d2408b87061ff49b4816900921ec43fd83a9074a03242778b9101820fdc1fc808b13a92f7e64d8b21994a0ca63338f34811718dc2b8856f0aca02fc6538c99194200ac3c48bed17920ca464e8833011609dc64448cb992e0ecc09583f7031a063c0708121023e2c844a885490ade329c6508c9901d232544658959005619945f648cb8f12325c1d9812b03560e0c03b84bf1912213c9b48169013a212419488cb17d92f3e25c884f26d205a40248053175302ec4ac4b919722) (q (ReplayFast.packedGroup 6 0xea41d2804b005e18a431883ab1596326c2e5805d015613842d683a9074a012c653802f0c6e116496a866481570ea41d28ca7005e18a41f68ca1010e0d2465540878a9e1e2c01784af07560ea41d28acb035a0e7c64b83b50da217bc9f5405d87521a5c01786310ce61d8a025c02f0c6e0fdc02e403189863272017c3a507520eac56583f7005e171c64f8031194e15a402e403187520e941d58acb005e170465185c7193e172c64d860f0b720fe42088b730bfe0e042b38665164100be1d483a507ee00bc64c80310096329404383810ebe1c54381408787520e940438cab005e32640258ca5097a00c41d58acb073e0e0c1fc83ed0156158c2b88ca113fe0d14394878101e71b8ca6040ab87520e940178c9900961c0c652408787520e940258ca5006200bc64c80ab070221a401880ab07020ea41d2802f1932012c65284bd010e0eac565839f192e0e0c1fc83ed0e0615240d685630ae232844ff8b910bde21443118b670fbe1fe40248167024e04ac5b981a301c2043c0088015017e2562055c08707520e940178c9907562b2c1cf8c9707060fe42ee85d90ba6326c64f8ca30aa603ca025c03107520e94017839f07f2012c65586790d0219fc10880ab0d3d03e607a895081570ea41d28c9d19320e7c64b83ed0eb21e0432293650dde328420f840f2512022e952834d24ed012e1d483a507f2012c0af8c9a809700c4055838101160ea41d2804b194e00bc64c83ab15960e0c08b85f70be617bc5b98c9d194200a42b28c9f13fe2e4406f80f9192a1b4c8c840f9a64603e4044812712b200543d4411787520e940178c99097200c40558381073e325c1da804b194e156404383ab159606b41c186230f4a1fe49d7936d0da21b4c6508c95005215940b18b9116e6059c09380f881e712e40d681310e3e22cc2f48bcf193a188c03a87f90f6219540b48b7300a602244ac40ab87520e7c1d28c97076a00bc64c804b194e156404383ab159606b42ee85d31936328c25c871f013f17a46fc408b87520e940178c990096329c2ac803107562b2c0d6839f192e1b3c04f83810bba17642e9808a813f18bc36783a9073e0e9464b83b5005e32640258ca70ab200c404383ab159606b41fc83ed0d3e1d64333937719361aac25c93eb0bee17cc2f485ef16e632746518ca10b5a14bc25181a68097021c1d483a5005e32641d58acb035a0fdc1fc869f00961d743338cab0e2a2ae43878c9b0a9215a42b189ff17224ddc37084b9194232542f7831d01ce1f2a045cc9b193e328c25c88ec810f0e941d4878b0f0a1e246528cab194e012e1fc83f70d3e19e43ae86450dba1c3a018c3a9074a00bc64c83ab15960e7c64b838307f21894313850d0062326c043804b0f0a32ac30583fb0bfa3274651814f089211547c840878c4e0ea41d283f70aa6156464f8ca700bb1af438a404b897214342f181ad179e188c03a87b10caa2dcc2ff860b0c12328c6558c9d0e3e226a018c3a507520e7c64b83ab1596143431385e30c4a00bc64c81ad0706117c018895900962dcc1d9805d11ee021c0458623096632741fd85fb19562ea4651408b874a0ea41fc878b04f5021e31385e307520e7c1d28c9707ee154c2ac854d193e329c65087110bf2180c3678ca319561c7c3b8405d87060fe43fc87b102d2195402480750175012e28685e3035a17fc30586090c0a328c6558c9d19421c7c3c283b509662f242a688ab108a1fe447a835306aa05a455d8039054201743dd882c80630e941d4839f192e0eac565850d0bc600bc64c81ad07ee0e0c25f8031009627fc2ad808716e6182c3048605195632746508785081e26bc42840878c4e178c31283b3010e01e464e83fb0c0232ac650878501ca101a043c18f10021fec3d687a507d202aa025c38307560ea41d28acb073e325c286802f1932012c0b380c107ee00c425f85e3035a0fe40458b731196021c19488008117189c2f185ff0c1618140798ca31956328464a871f0f0a0ed42a68c311575021e25f86270bc618940d68079119632743fd83fb0c0232ac65087850a9a1e92025c4bf192e2b2c31385e30c4a06b43f787f9022e4ebc1958b7300f232741fd8601195632843c2854d0c4500c664b8acb0a1a189c2f18011002a27fc091812501c203040b387ef275e1fec1958b7307660632017c3ab07520e94565839f192e0fdc1c18031005e256404383810a1a0ec40b38169018201240298c9b009600440928b91273a1d7423e404b87060e941d4839f192e0eac56581ad006200bc4ac8087070214341d881690096014c64d809f0bc6022c655860b07f62dcc64e83b3031e12dc40087ad10b62df465286811911022e1c183a507520e7c64b83ab159606b4018802f12b2021c1c0850d076205a402580531936027c2f1878507fa17fc2fd843116e63274650945b011612dc3fd8ca70f4a152c2a88c9f087b27fc35e8ab887fb0e0c1d283a9073e325c1d58acb006200bc4ac8087070214341d8816900a6326c02485e319461c7c1fe8589087a111c6508edf0c0a1d743ac814f24110ff61d4839f074a325c1da887911ea1dca04fc0490702178c04f83fd16e617fc3058605194632ac65083b50e3e10f444f8879108a23d41a98abb1bbd0ff61c085e3076601e464e83fd07f617ec6508cab19461e1438f843d113e226443c87b10f4a) (ReplayFast.packedGroup 6 0x85c10a930d00dd101e32881dc87fb0b9c63c43fb8f7200721f4c53307010f9e0478967012d0f8e7d985a91ff60dd458a815084ab0854109836906ba09521ecc375292d095612a8376876714047d943b18012548a1c4c0370f3d0d560fc86e72b6d0d4e1819386868b0abc84c806e86571ac4a05863f1cd50ca61ea8b4e863f17bc55d4285873e572a13dc297065e0dda095c38902560394a2f41919c9201441ec418f8eee1a3a0bcc12b02cd05a618d81c705e1058e259848c82c31e141c2871f0dfd057e3b3899f06fe0df435a83c3055905762fb807d032104861b38743079e0ac208bc5cd072e05a2087c37b06fe0f14109410d85ce377a07cc6430c8e1b2c36282cf0e2503d61e1837681ab0f0c20b40ab897e156c00a832301865102053c3e307ce0fa4050c547022902761ce814702f605e47ea85b501331a9428084e8810f0f241a44073872e057202ec5f3009712cc4554031835a17347ee88a4805f154c9dd402b87520e941d583f7159600bc31b804b0062256426a84d3194a326402e80c117220494015866317d901761d483a5005e00c44ac804b193e133c26a8ca50f1613241c183f7073e325c1d58acb014e171c31484af0c6206b402e862310a21fe44458167110613dc0938ca309ae11642d7405d87520e94017803112b2132464e84d31932135404e8ca48063012c01783a507520eac565839f192e0fdc1c183ed010e00c430a805d1932132c26284d11936327465280531cbe17cc2f685e7050a1fd46558ca119461eb439486e511921bcc6538075192a0c7c05083af16c501761f6838307ee0eac1d283a9073e325c017804b010e00c45658c9f0b8e017405081670fea21bc04c8ca501563274261807281570e941d4809d87ee17cc2f68cab19421b94381409987060eac1d483a51596012c64f85c7073e00bc04383ed192e017405081670fea21bc26680739936014c233405d87da0e0c1fb83ab074a0ea41cf8c97005e012c04380310c2a18a43188acb00ea017464e85f30bda179c6558ca119461ca437286f3194e325418f83af0cbe329426686811936506464480530b6609e40938b6280bb130c2638c9b194a014c7f98e5e80632b2c0538c9f0b8e18a42578631035a017406f8073194a1e2c5b387a50c46014c43a87f91936059c44184cb024e04ac0508ca319322dcc03a81a301ea2ed465084470062103c244407381322b2c64f85c7095e133464d807300a63bcc5b3405d9596029c64f85c70c6e017409289ff013a1e2c7588ca5002a134464c409d8c6e12bc0d68b670c46014c3fc8c9b02ce132c0508c9900ea02741f1405d9596327c2e384af035a00440558ca50f16228c31187ad0ff2216c02e81668157026456584cd193601cc02990f0810f02641f6838307ee325c56580a7193e171c31b84af035a03045c88121024a00440558ca5098e133464e8c9b00e603540298ef3010e188a055cb9107ee18dc0608125002204841f68383192e029c64f85c7095e06b43c580ab00a6326c26584c31932327406a87a511461fec43188cb16e603d4650840f086903562f685f5194203d45b940ab850a1e2c64f85c70c5212bc31881ad010e02b431187c726d205a4093812b026202845b98ca301ea32845da85ed09223272053cc9f0b8e18dc30885530aaa155c2a58c99194e27fc65084cb09a61b9464d895919560ed4053863b1cbe04ac06080f916e5029e3f793af175e4db2025c02f07520e940258ca509a2326405385590ab610f465340a787560ea41d28acb005e012c65284cd1936172c2638c9d09aa25642688c990c5212bc0d68383014e030472f87f50ff21eb40558623179217cc2f38ca11956328c3948aae81570eac1d483a5159600bc0258ca5099a326c26a895900a6134464c84af0f120fa465380ad0d7a1b0c00b8bec814f0fb41c183a507520e7c64b83ab159600bc257804b194a13544ac84cd1936014c2e583f70c6e134464c809d010e131c64e8631035a4dd428286bd194e1e243118bc90bce32842708ca2810f1fe43e78169014e017603a80a0809700bc1d583a9074a2b2c0d6839f192e1e2c02e8ca30b82012c26584c3193232740438ca117921fe444180c10cbe4dd435e8ca6813b004400a812513fd021e1d483a5005e012c2658c990e060ea41cf83a5192e0eac565805d1946021c44180c1005e012c2618c9d0bce133c4ac85c10f1618dc2578631035a0fdc1c186bd0e221b9428386cf0dbe32ac29c83b5271e4ecc9f5810d13fd021e1d483a500ba328c017804b098632742f384cb19320eac56585c10f1618dc25781ad073e325c1fb87ef26d24ebc4278559194e1c4437286cf02c232aa025c3a9073e0e9464b83ab1596017465181310b8200bc257838307da326c02585e50bce17ac6508c9d16e6132426289591932014c14281691fee1fd403a87ad16c202b400a89fe80970ea41d28c9b073e325c1d58acb00ba328c09885c10f1600bc25781ad0706012c653809d16e6021c06a895900a602ac0b493cd194103561d283a9005e134c33240ab8f1606b402981691fee4da403a884f291615744ff40878b8206b4060888326d2213c2ae80d513fd017601786370c620eac1d483a51596012c653805d0eaa1ca465580ab1936172c0438ca109c2140a02ec3a9074a012c653802f00ba02ae265866480bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec1db8c108ccb0e3464146618b86154c451886f08cd188600b90bc875f015431e433f871a2122177cd132bb50b6616c95ff13250b6600b801314c105ae63681c71ba5027e0e1800d05b100ae04f9397013e1b3c41f86450d421ab436f86dd0dc22ae419f86670cd20ebc33083ed07060fdc1cf83ab0e2a189c2a485690ada037c31086d3005605ac8c780c9018e272a0b5d05902d603248c7416b85de05ac59e89c7160a031c35d42ef966a2c0c58982ef138905ae2e184b902d627445888b25018e1c420b5c7850bde4fac1da83bb160100ae82c83ab073e0e0c015816b0da219946c18a3d1ab235dc02b873b2a06119a0b5cd7d15f228dc6b885c300ae0314233937102d51b4e06f86d30e52363a369c6d3160e2d145a689c916320bbe18c86b50776039c14f88f110820bba369c7030ebe030c3aa86d28ebf06b45308a8b14de294c25c87850bde172c1da93ea8eab030c3aa8e570d76370a3aac0c30646172c02b816b285e1fcc00887df03f62eb428688a7273e03840d38b988e072a0c6e78e0701861c42368caff15e62bc43c285ef0da21c0a332c5c70f0a17bc368936d11de23c49b487df0cca031439d816b00ae353a332ca31145e015c332473b818a1432394ca351af62bdc6a98d951ade06bc2e583bb0de71e142f786f28e230a7c8c147038b861bce25c93ea8cc320fc3b3862f21021982369ccb10d7633ba361d5250d691aee35a95250a191ad61dd93788cc30cfc3348621838648fa1d7c3f907fe1eaa19fc69f07f21d9215cc05111a5027e04f870f0d6a191204fc3ff07ee0c5c19f8339067a0ccc34f86670cd219140e186b52b1e1c3431785490ac615a43b386bb0e2e1c9c35786b10e5a198404f82b90c4235a460f8d771b06367c6ac8d951b360e1c1d7827d097216f42f284d9209a2122310c6211b82371c6f18dd3149e377434bc4b9018e24a2310c6971c1a386c70984d924750ae60d78a4f147a296c14f8fae813f0ae404f86210d861b4c36b909e8da706bc5238a4b09b23f1a361c38d0bde1e14361827d16e21b4c6d68da71b5228fc25c80c727851b4e3c283b520065672361c7850d861dcc47a88f7104e09d436986ef8dde16f42e18c688ddf315c2dd8c528da71e14455805d097231443418c008d870ed41dd8c208c4317bc3c286d10ee623d431086c3183a30542de84b9115518860d7861b0c421b9451546c384fa17bc368877311ee1e144138387145a006436146d1876a0eec6a546c38bde1e143b988f111ee1f7c4138113070e039c6a5409f8f0a027c13e86c31b2e35f451b8d630bd216f425c81af076a0e1c424409f8f0a30a462a892b13f231bc1dd84b9035e027a361c38d04fa1b0c6d58dd514920ed42f481af02c11b0e3c283bb0d2e383c6ff8a550bd216f425c81af10911a5e14f922a85731e1434b8db71ae238c45318df3188a06bc063827d05711a5e3c285ef0d2e35346ad8c13145e0eec1c3827d035e1bfa34bc6971866308c62186d1188d1a5e1c6827d0da61a5c6da86c314c11b4e6dc8a650d8706bc5b846978bde136492d8fc70dae36941da81608cc31bcc34b8b390cc21b0c5c8892d035a1b4c5068bf719e232fc00c88be8da71e142f786d309721bbc4288a0b17ea1f7c00c81148de732d46558cfb19ea331c677829f09b24a3234bc6970d8732b46668c99199e32dc3688cd08d2f1e1434b8a0d19d22fdc66f8cf1194206bc00c85c3097217a4a1889168d2f1e142f786d309721b0c06086970ddf12e43c285c30dca280465981af27851b962f7878507761b5c83093ea8d8757cc02486c28da733746708caf1972326c368c4d90dae0a7c94b46c38bde1e1425c86650d2f32c45058ceb07761b5c0d785bd27d5199625c905908ce170ca734661959a2b4c5688add16722b5c1dd84b920b21e142f786d727d5197e39893fe8cab0f043b840d78746035a2e9cb910ba5183e35983030c1e0ab231dc56917063f3c15646358c8e1bf2318c5fb0bfe025a30ac6a30e7514a635585288c1f17ac192460b8b320d52304cacf1f9e57aa2f5d5e703be51244bb45e789c2051c06f419184fe06422ecc6a50e6225122e9c6c920ea261a2e0c6430d9115e62ab8578898b1314269809088871aa4322864d088515ee2bd85ef09bd16ce21295f108450236304808d25ad1626295811d823a04022c3d40312ea0e740be44a5820241d437e4493894a124a2b5c2cd28ad159e15682af06820b7410244418bf216ca17dc64f03da0bec0ec40bd888202f426786728acb3e048058d128abb0c540f583768ab30fc417f81fa8aab0bccacf45518c6e4eda2a7c0410f4115362ff854d0b6216d404695aa8a9b17fc7e04081806a026c04092e68a8f00dc99544798d6211e20b8c17f0a1e040a058c19301620ddc20281708163097c058808e8a6b011c242845125be21aa294c64d0a6a1486276842789d2109ca4885fb0b9e50941c0451384fa0e341f54511873a051cad0450d863a039c0884507878a105a281c1af113913de1cc863489cf17b42a881af0966103c3d288910a411356061838f175a50740b344bd8bf6130c1c044b7844a4fa41bb44a784b6075a0c7c647031d1226242841288f30dc4208c2af08220ac221ecfe92a961a0c7ea422d88f208b47be44358d5613ac274858d0a520e02218c153029a0e749da4411865a) (ReplayFast.packedGroup 6 0x12c4ae783bf0f0a4e041d88849102615240f48fcf038e290209dc27d04ee322a056c1af27021afc35e801105b20c840568e2319923894691833f071a1f7c1d840ad835e4e0435f86bd00220b6419080ad067e1f7c09d8d251c5e332c1c683b082770cfc3f285c30aae06bc258813b062e34b209dc557035e0c8409d83170572336218bc7850be6188a056cccd015a015c8328b2a827706bc3f28317067e38e466683bf02750cfe2ab8916862f1e1430f89171c710b666b78a2f1a0635dc64c8d6d1ad6155c0d7832704ee0efc3c284b10be6170c4278623109221b43f2838307260e1c08a8af11ab603042f095f31aca01246b981e5889211920c5d0bd03ce483a056c321071a088c4128821104620ec0568e39018e0afa056c1af0f0a1e541df8d271a4634942ab85c3096217cc455406d80aa1c0c36f86470d7a1afc9c0864307e209cc1fc83ff05260a3414c90850e261c3c0e180330c5e189c2a480ad0cf20c5c0f2818b06420b6450d8a0514c2298c4838a6b077e0e342f787850762209c41d82bf018257cc0368a5d0976170c31142d9867e0ebc16c433f88e60ae419f895c88e70c8471c8d27199a38c43c283bf0cb60e342898db507621f8c4098113298a07a219fc9170fb61f7c9d782b9199e336464585ef0f0a0efc5e2860519910ae6190838d067d062e33c80ad1ade28bc6818d7112f635dc64c83bf0bde004c3c2818b018257cc024806d1ad612ec2e194e88317004c193811503161f7c1c38bc51ab635ac33384730cbe19ec22e41e583ca0b6415c93c1145d0ae619083af140a241c4e280c90b8e0ae21d7c3210026031c4ce897312ba1e141df838d275907960f2890712f60ebc4ae41e581be174c0f28d6f145e2bc4193839300a222da0f2d0ad03ca2cac06389c483cb03240f245d381be281464c8cd91916174c5688785077e0e3c0c545798b8615e230dc32114ee281c50e83bf0a250c5e02a864727021afc35e870307fe421436f829303860a6401987130c5e189c2a486210cf20a4c14c80ad051a0fe41398317064e006430d83af130a25fc4b889810f0a17bc1df863d0182031448e95f3009201b44be84b90cc118f63c28115005e1f6c4be93af0c09186e4b1895912ae25944b780c7122e1e142f783bf0fb64ebc017895f0c0b199c3698768805f12e42e1802e87631e141df9442875f0c9c1c6833f12f24a1406080c3124e1e3c10990bb0402262c54f8143135a24e44ad89a4867f031ca0f8916862f0a64146829307f209cc487890311fe2404190838d0cf21a7448a87690bde0efc38b80aa815b06c40d789071d7210cc0f38fbd16b63e9a02ac7030dbe191c35e86bf27021b4418b83ff05324214389862f00aa06c40d788fc80ab0a64146829307fe0fe413983f10e52015419f80ad17ee27e460d83af12990cfe1f8827307f20ffc149828d05320154394833f13f2315460d894d0cce2d6431e433f85320a3414983ff07f209cc1f880ad8d3a1da433c867b0c92192c38b861b015a2fec60b8c1f067e250a056c7170762186c39480ad17f22fac49f83bf002a1dcca9289168763186c4fa89fb13d623f419fc4b300f60efc2468fd10ee502b61c680330646031c0568c6512aa103c00a90da815b186c38b803301561ab41df831110ba300c607840f076242c2055c7850dfd015639489f7180a30645fa8c6706460e3402a8c530cce1da433c867b0e2e31b430d87851e2d01564a58015097e30641918bf500aa510405580ad01822b0c3e4878f0fbe044c4c780e101ce2db4613814327a10c5e32393810d7a1b7c38186d10e521afc321869f0cf6199c33486790cfa19240e183170c5e189c2b18605067e314c63689f7180a306462d8bf518ce12e43c283bf0bde09d4191840f071a209c5b886bb11ee21ec61386ef0ee6121c1998717088e57a42d6433fa7021af430287290d7e0cfc60a8c0113e631445f88c5918aa0c8c063827509660e343c283bf0d762dc4a2185c7184a1f7c55f8333114e0eac5b58619879a0dda19fc4b90b8618643728c7717ee301c60d8c5d0f0a0efc2f9833e8dcb170c25c9237081e2fcc6328c03182e0e3413a83230d75186e2f685ef18c918664fa89f9081e48da302c1af13ea27e4207903c862f4e0435e87290d7e1c4c3868fcf07ee0c5c3ad83810e2212e430c8715035606bc30d89d313de27ec30286e513f118663c2861918da307c4fd80c70af210cc82047158972178c39487150b8600bc33080c1009205f44f680c7019226e238ac5e30d5a31b46028c1917ea0e3413a871510911ca62a9855b13ed1c562e186ef184e17e45b8892a8e23178c3568c53182a30044f98c5117e2309462c8553035e12cc13a838d16e21e144248c550bf21bba381c56d0c9210ea36fc2970c961b72368c6470d7e4e044f88c13035e0c8c3688c3f0cce3cd49ea827307f20a4c5ff86790cf62fbc6278c41071a1e141df8833275e17743b485f30da71c5c3b946d18c8e4e044f886bd1886155c0d786bf0b861b4434f867b0cd219e433e86d28d7b1af47f846bf86721afc38746dd867a37b2369cbef1882313c5ff8c1313e217cc2588785077e0cfe13a8323067d1b4613983ff05260a3414c8297210a1c4c4da8bff17de31142a485711826251c4f88323071a06c425d86bb0cf2313a35dc785077e17bc42446ad97fa)) (q (ReplayFast.packedGroup 6 0xa122adc5bb0b8a170c72d45138bde2a32288c511146e28e426c904905b114460d784730c2612e49b68d711a9a35cc47884d901ce233a239c78503ca4fac2f48d9688cf118c9b688f10fbe119c0d7833f015a12e46ba44679522045454a84d920920792231c5e90bde3a1a224cda31c9e3a440d7869687bf0f7c6c18a77081639821efc3df1b02396453a8dc50d860cfa1efc3df1afe29cc205c33f29ae23aa1efc5e90e324db447788f1282a1f7c3a788eb07be35f45188d4f01ce044a07ac0f5001a05f21d7c1ab035e27821d5cb37168a2d343798b2a8643271419f8af0850b0a5c142869e85b328c451786f314790ae6005823d278e07d2142c2970442001c91f422183f607f49e3844a82d71e142f781e5174a12e411081e91335057e0b5815e844312e4110427984a209e413ecaf916a62a6c4e542798bde07949b688ef282a09e40af88eb15e509e625c84bb124509464e88aff15362d92111c1b1035a249a10fcafd1aea087c6cc42219aee25ec25d81e4843f12e423181e510e628f46ac87e50e7507a6064874c83cb17bc056416b872e05ac53b8a71148628744848a3104f22dc20b5c0c50e99057e6c08a751cb22cec6e280e709a9050e09d81430b8a171c59d414382762cdc2e68e548277170c2e485cb1695045653a84b914d103d60fa840b047d02b63c293ea80db0ef40ae4055852e07d2015c02b0c8e1afc35e86df00aa01b434f867b0cce19a433c867d0c92192c0e180ad027606bc193855b003207a407a8143193632ac64f8c9d0972170c142831700921f94457811505b22b2a0a1c6bf0d7a09f400c855b064e06bc0a1815f0f0a0efc0b58cdd19ca12e42f9821f1092228c1c7838510de2b5465e85e11a42359402481e519d5087e1df87850b7216f42e58ceb15aa35943c78cbd024e0514ace8b770ff601f4a2d416b8f0a156c0d7833f0fc61f941f5838f070a05ac66d8ad3197212cc18b85e11aca16ec670416b818e15e20afccef018e45e20a1c55b035e1af435f93810182037c08a87db0fba1f7c3f293af10da22240a18ce3089233ba0a1c3bf07620e140a1815f197232ec25c85c3062d057e3c2815f19b612e42e1846710a201242f4851119cd057e2f083ab096617cc18b87730b8616ec38b815f19c1050e2f083ab19ba339465e84b90be60c5c3b985bd0e2e057c67540f583d21afc35e827d0032156c19381af02860e3490781c7057205ac1d880f50fbe030408a416b8d7a05ac7338333210a1c3c73c875d081e0ddc1e182111c1a080490e40f5871a06bc3c283bf07621ae43ef881f022a088c10f80c3009208046908b19160e0e7c19980f4828700642ad8327035e1af435f938104a235ec6ca8d8509721e141df85f30642088418b88490fca0e4c1c3811315ee3584070878f075e050c9988d8e844316e42de85cb1b222bdc6b28d211ac201241c3820104410c863c281af0182037c08a83ab0bc21f6c3f187df275e0fac4288773070e16f438b8d6102be3642128c0190ab60c9c0d786bd0d7e4e0419087db0fba1f7c3f293af10da222412880c101be0eac2f08473077e0ec41c385131af2357425983170be616ec3b98d7f0e2e057e0a3815e8a271e1425c85c308ce0c5c42880491abe17a42888d8888e7360c224c5c309f509462248d8308ce015c128444987620e4c1c3825108ce35e45798d5d09660c5c2f08d650b7635fa190c0190ab60c9c0d786bd0d7e22bc08a81130182038412883211b1a35e43c284b90cc20ebc2f78d868643156c08980e1035e1af435f832107560ebc22482851afa039c4c78d4f17160ccc30c44498966360c6cd85ed081e410433043af8ac615142a1870d0bf2564a142c4b305090c862598af315fe0a163c285f30cc109460248d2115ea2bfc57983bf0f0a170c25c85f3062e2144451884910562184437821d1152118c242825083d31afc35e827d0032156c19381af03d20a146888d091a0a341c3c284b90b8617cc42886610fbe012402b811515be0b660608d20850b00642ad8327035e1af41c682b91a5e34e469884b90f0a17cc14281150182030c57383ab0bc205f40248223104a207c02e93b10b7a0ed469a8d651a350a163c2838d0fba1f8c3ef881f0a26214411183b50b7a172c0248d1b1a6a144457341e98ab606bc0f4427d8032156c0d7827d04ee07a66488c8d191e3224649833f0972170c3f2831682774e0409d827d04ee27f209dc6bd0d7e4e0409d8a21142a28a450e89fd143e154c19087850972170c2f986651f6a19841dd83b500ae285c50c89bd0666190209dc18b0d7a1afc9c0813b13fe281c5058a1314120c8425c85530b861e141df85f31f6a21241c7838513760a14501413b8d7a1afc9c0813b146a28f45188a330f0a12e42f981e91f6a19820f4c05720ca26fa09dd38106420e3490781c705b204ec5458a4714f21e141df83332b9e209c9d8908510f6207c0f48a8285b3071c1c68321270229dc5368a430f0a0efc19995cf0c364ec48428847103e29c40f4c163049a087a09dc553270212e42e18fb5246e3ee409d8a4f15020ccc2079085152504ee1df8be10d7621242f185f314f629144ef856311bd02b636f86470d7e01b434f866903861c0c35e86670c9619f433c867b00aa4e040c5801105b20c8409d80ad143628145308a6b14be29741c685c30be6) (ReplayFast.packedGroup 6 0x4e7c5ad867500162eec23a810108ba069c2d88127022e050c1ce81151cee2a0c5a280c30e9904561d7815f022a29844e481311416243420780512271050e1d7814315162a245308a830262294c53c871b081e4b220a1c1151cee39e47038bcd1b9e1c6c071829f238d0456095815f022a33346da8e390286264a0afcce51cce268c6e4814384fe2dc2095c0e501ce2e6208bcd6f1b1e36144eb8115881e472207ac68127be077a029c33d01e900be19e8053005e152407ad08100d71f343894053867a26d43e68b56805f0a5c34f866b067a00ac142802f02ca1b2caa286430d421a9c3528713210a18bc313938100d603d406f814300a6364c6bd8a351ade363c57b8787072e1d440d784b911ce22ac2f785ed1b2a19fc6c24053852e1a7c3358115022e014c5458a8914c227245418a6f14a61e1438d85ef097200c2029c2970d3e19ac0a1815f070a059c72a8e371d062d2c73b84b90f0a0ed436b85ef01862d9c6e8812b0092014c1108bd113561a5404480ba82cf0e143a888dd11c64ebc3ef883b02ce39e45a2871b0186464a0b3c167169a0ed438d85ef0ee5059e1c2832301862eb43a682bd0a360d3c8cd415f82862c647068dfd1c0e382c6f8838f0f0a17bc3a884b9282a140a08bc1430cfe1a045ae93df08b216b40a7811702be37f47038e0b174e380c68d80e50f0e30d20afc38502be20f441d87f711c61d445e88b4b018605e20afc38506460afc15d80c3053e2c1a08ac66b022a19fc5ae93df08b216b40a79191022e030c5838b4b15562c6474b8b46822f2a244f08a53148e3a5c54241158cd604544e4875f150504563358143035e04540619190822b2d341d583b5163103d60b295450d961a9c19e80d50a0e190c07a93cb06fe049c20b83ad078e0f2435087130c5e421408b83af02be01ac0a183ab022a2a2c5308a830de629ba0b2c33d0d6e15a49bb871282bf364c6bd8b8d1ade36542e485f7097202b208bc33d01aa105c1e485070d9e1c4c842862f0ad201ac36595450286190c35380f527960dfc0938117026204546c78d950dae354a098ca8b15061b5c5234117960e2d1436b8b4c822b0c8c1c780c3026100be14282970d3e19ac19e802b09de1b2caa286430d421a9c35293810e2642143178627022e01ac08a802e82634e640b3411581aa141c0de80f583be07d2035c3a700d603d2017c4ef01be050c0af802f022a05945288a7503d2049c09885b114e5059601784ef01be050c08a817b14e205ac72c411581920e3c08a816b02ca384427d9193043e460a0b2c0c9071e06b40b28dfb03ca13e48cd9185043f223c1a787f902cd079626c851b1c8a135409385b082f7032427d918b111e146c3f28bac82cb12e40bd4115819206b40b28115152205ee7a093bb0a2a462a0b2c0c902c900be0d684ef028600bc5188a3b145e28dc3c380730972238c47388ab1116145427a402f89de050c062802f09de037c0b28da316ba4f7c07f89d722d900be06281ad09de050c3c2817b1b0235d46cc85ef005d05ee06281659e9201ca0afc4ef028609f40af93df04a21e142f7816515e62bf457889bf15de12e41c5955f0a0505963c28165035e031c0b58b3b005e2cca0b5c0c7064623ac1c894c682cb1e142778143138e27144e789c3097223ac38d90671fb9057e13e84ef01be057c36b82510cfe2d7420f845901fe16b40a7816502d627344e789b71d2e270a0b5c0e7018e45bc28b917082bf27045878a9b15d9045e19e828500560a5c34f84ef0d961a8438986270c5e42149c086a50c8655143358117075a112c1bb841703ea0e9c0b5939f03be1a0c22c85ad02a206840af416b89de0a5c1d68377074e037c34f86270f02105c110919102d603240628a15077e28f20b5c251076a0efc5704117867a0a1401582970d3e13bc36586a10e26189c317908527021a94aa28117043e4f7c0b583a702f6002c119827882d700ac14b869f050a13bc36586a1067a421408b95450e26189c31786a52702087c2d880d50cd6116c0f28377079a057e0af816a84f307f4001823e83cb13bc06f823903ca07f2110c6f50472231a10fc0d5052e1a7c335821f0b5a1164341867f042e088411e844b03fa575400281e583ca4642110c0d507da0f340a5806b1171079627781430022573c0f280c9018a0b6451b41e589de050c128827d0bde07949b688f10fbe0c8425c8af3018e271a10fc153079a0ddc1d38150822f0cf4142802b052e1a7c27786cb0d421c4c313862f210a4e0435286432a8a19ac08b87810cfe2d741e483ed08b216b40af8153067a1c4c31786270b5a4e040b5934b02f505ae27780df2322059406391eb139905968f58afa82bf13bc0aa80df029e464406480c523d628e208bc6270c5e0a5c34f866b09de08842d885ad024e111ca0c84590d060f5c06f82b92322050c13c81ad02be045c062816a822f06b42e184bb00a6119443987f9022e0594064821e82d706b42e1891502d6243a13cc279036206bc47c42b9852e1a7c15c80ba87af0e9c0a3814507ae0dda110c2210022156c1ef85130816119c22485b88817102c28885e911d64f949b6440b8b72102c2bc8d9a8b732a4c2bcc4d92569144e2ad83df0af2144c54b8a9b1b3d144e28888eb11ba238c9d787df26da0cfc28945798ab6119c74c4285867a1c3c32393770dc2))) (q (q (ReplayFast.packedGroup 6 0x1646b1416180a6158c0d787850d9e4db447b8827063a35540afc6e126ed019e0d7878500ce17140b58d711a161a0c6c385f3022712cc9f54067835e1e1414b813119d2363c7188d3306461a0c73185f309664dbc05688f70b9217344138e51168a09fc4d286dd00ce09bcacc40f5877603d40b593531b9d03d69a98d54813b1e145418a3714c62a4447585c511ba239c9d7809d07ba0efc02e8a230d0629ea04ec6cf26da1dbc2fb85e90e2e1c6c4f18a8d14aa01668468149210616c2025c2970d3e014c2b685710ad2158c2a48627005e0cf401587070d96551436e86750c861a9c35280f500b2012c061809d146e298c54888eb0b8a237447393af02c21a0c0898a2302be2a320b0c7850d2a29ec137805d03623f34487409d852e030c33a85490c4e18bc0b08cf31b3238fc1c680c703ca1a5473481d104da376c1bb81e90b76171c7438b530b6202740a2816f1c2203fc5ec829f01c645aa0f4c3bb096617cc19181af0f0a017418b93eb107a1f9415e82e90221079619180c7071a06bc3c285490d06044c69e8e87077e09d42dd8827111e13ea0b0c1af0f0a15242e2816b194235c41ca8e1f11ba239c9d7805d1b0e1a0c0898d0b1b2e057e1df85e90e321dca061ce911b3605ac549404b80560cf401782970d3e014c2b185690ae215b438386dd00b2189caa286cb0c8603d45ad81c50d4a1a9c2a4862f01861a0c0e8826d04de0ddc1c1815f02f207940f4804b1c9e3a646d18e710b5a031c2f6844703e61432025c1af0f0e171470f816b02c2239c6c685ed009507a66ac816b1bdd07961bb83830bde05ec0f281e91aae05946e68de1018e0c8c2d68111088e07ce3ed8875028507a63c281af0b8a387c0b588e700ba35420f2cdbf02d635320bdc6d707760c74073816710860bc20bcc17902f629045348167030f4f9470f417b8bde05ec46e8e1f149a2a540b385ad11e6111c43b814314fd05ee2f793af10ea059c5228a4b081e12cc2d68447090d05e654b8a9d02c22a042d685c50ea217b420784b3088e237443a848682cf1b5c35a415f86ee0e0c2dd84d90192057c3c2816714d2293453f86d7081e4b1a0b3c16502ce35d42738d8a82cb038407280e7034e2e820afcdef1b462a740738166819313642dd8164818719d40e285490c4e1a540ef8113018616ec26c815f019205964c488e3111613d20b0cd7702d629aa064c4d90b7603246ba8da314761e140d781610c82037c817817882c3343c654821102f6359a064c15f09b216ec0b280c906260f0c1e6821102c206bc063832302ce13e4072888b17d22e1413a83b082c32a740c38a268193057c2f284d90b7603840b38a9d14d2289c3c2816107ca03243208211030f29640bdc2010e3e4a1a064c4d90b76037c4e780c902f34ef4215919482c316ec0708167144e09d41df878502c219044e781ad019250ec1f54161944e09d41df821114b20804802816082cf031c19184f9030e04420b2c4d90b7628446808cd7035e031c1918785277a13e425f888f12da1f94453811116f603841e68089034d057e1c183770786057c0b2838d070a33120b2c15f19520e1c6b3415f872a0e441c58c968187030c0af83950722328a0afccf9071a3672061c0c32056350454a8e9919f236741df8275035e0c8c3c293ac818715243c385c50ea22374a0a93af0f4e030c6b98a391a1a367c65181af077e09d42f7884f04a612fc03a89830aa211b405d40c382d6289454b8a0f077e09d42f78773049e1c6c0ff8a5706fe190409381e91399016614b86270d3e5514365864301ea2d6c35286a70cea152431780c303a21a540898115026201646758a851cf6364473e8d35035e1e1c19185ef077e09d441380ab11d207cc0398641168d04c60988ced071a364a098c3950722327a02cc131035e0162098ca8b02622a2202cc6cb0d4e057c6778e831b2a34e43c38989064609d44748827075a0ef4189805917a5057e2f282970d961a9c3c2813119da364c69b8323077e09d41f581610fc6382c1e1864106262d2c0708bac8263179436586a70e32262446e93af030a1dcc1d683bf06262e0402cc0e100b1045673b8ce91b1e39e45418d331ce60e540d78323077e09d42f487190155044e313862f1175016614b83cd06ee0e0c34f86cb0c861a5433a85490c4e18bc02c81fd001601a423a844708a6128c0d28127022606c40d7890c8227044c0af85ef0262059408a8a851c6600544d341659c6e2a2400a89aa80b30f3431795cf02ca128c02c4165802215243138b0d0aa2000c0d284472b32049c089813102bf3a0c73e89ad0f0e17942df8989282a38e425f884e82631e142f7815f022a33ac54281311a69057e3c28ced151234dc098c323077e09d442641158b7e1c64a6989888227364c6b78d951b2225fc25f8ab281870a5c07a869f0cea4e7c0ef868304da0ddc1c180c303fa045408981178202069a089cb5b01fe044c6b78d851aa6275c6ca840f0dae4762089cb5b0226019405d4113875e00440af800308ea111c22e85b1024e044c530813113c22434207807922cd044e2f683230256044c3ed88750ff6045c0a1c40f0966121a08bcbb71c720f040c64115802239dc6748d8f1cf22a0c7188e631b9e1e1c0d7832309660eec5598e730b5a11b4acc89a504fe04041f581a70fc62de45e640c38706) (ReplayFast.packedGroup 6 0xce4089404daa8a0e6435187530d8a19c419c804d06ce044a02ec5490ada00aa026d5712a8a1a8c3a986c50ce201342ba8399068200b4287833905ae01742b887070d3a19ec324837709ee10141e380ff00d100ae01580e901ce277c4ee89b700d6279a015d00f015217c4072802b14822914526878501a312cc01840a9972e2e545d0806b8bda12cc3c3803080d3189c287800b000e01a402584e900d602a48b890fd0a8e4682054c51d253901ae8b491df29ee481a02ec75301f100b63a986a30d8a551419c802d00a3413c389402d8ea619c43519545005a0e6439e86790c8900b6aa286a30ea61b14338802d009a191435187530d8a158c2b685710a9255c42e886712a8a0ce438b81170e7a359402883770cf613dc4bb83c700d639dc73c8ce91a6638c45418b451cc6373c5e6839704ea173402e406b82b6050c02a8b5316aa2cb44e58ad715d22cfc5848aad072a09d402ec4b3063a2f8202ac1ad018a298c5498a9114f61e143a4805d11cd01461398297051a0a6402a815b00d638fc6798a9118ea26c45a98327003201441c980c5285d01ae3c3874911c62394474888b0f5a13e403589cb15ae2b1457481af072a0c9c41383bf16a901ae0628a63141a243c4fc8051097e241202ace77044639e46748c671a662a0c5a28787072a0c9c1df8f8d1149013619c8615291a0f241cc8112805b1d4c35186c52a8a0ce40268549005a18540888712805b013430b86110a92551416980c12ae21d4c33884cd0d461b1419c87170ba20e042fe85ff0bf200b473b8bcd1cf21d2446e93af0e261b3c32a402d899a15242e883810b3e17e42ff85a3097a187430b83390d461c5c2a98557005a1d2447288e70f5a1fdc23a80491142015406885df141a278c53d890f00f209fc0544055965a19145cf89b4805b0ce471f8cf3152226d422180d1005a00445a9819113610136035954505aa0b4c06095710ea619c426686a30d8a0ce438b81150ba20e042b8856309d2191408b873d009a16bc236864b0d3a19f4a50805506ee0eb41e381310286056e2e385c516a5050e09584f8826334cc1d78e77179a39e46338a8319d209dc1ca85f7064e02aa095c887111a4ebc473874917b20614748404d8ba216ac02641178ea619e43384115aa8a0b4c3a986710d461b1419c8615291a0f24089c69d06ed0446371864480d7189c3a986a30d8a551419c806a81eb0c1c29c95a30d66428c5c1863481e7056c31f8ea881c70dbc45683450429034e18181932b5a03ec07180d306ca0ddc253825b052a023a069c0d30555038e0b783590295032616182c706ed030e2d48fb3181e0dcc7b140bd859a56e404c85011a8e037c00485e70baa3f2a056c5a508a902761b58376811309a41098ae50125019e05794dc80bf041c02f40598012002c16b405385ce0732025c091288e024a017c6ab26ed00ae52780e913d10056015833d052e1a7c01780530c5e189c2a485630ad215c42b6804b0e1e1b3c32380f3002a02242f7809d038a2d6c02c80670d060744136826f27262e743558101034e02b405e8a4714f229844f08167081e03a447888930a4902f60bd812b1b9236d420791d6815b0ddc1c180ad02d603240bc40ad870617bc056818726d902b61e083bb022e2e1a02cc0530ada027419e870f002a022432386cf0ae215a42a48627052e01640e285ef0d060744136826f015a0eec0b3817b11e228ec420831905e2038407481a713cd02b66e88a4d1aae37346df81650646031c20781110a4a22443ed409d852e1b72044c33d0e1e005407986470d9e014c2b685710ad21524313829701122a747278da31d0601643418e710bda103c04e87db10ea22440b18aa90a4a01d46f780e101ca0f2c0d38be8813b031c19f850d00224f9c6f74089867a1c3c00a80f30c8e014c2b685710ad2158c2a4878701122a2c5358a3d0b8a23ac47380670d06107c54085ed081e12cc83b88aa81130cf438780150c8e014c2b48297011204c402c80530ada15a40798e390d9e1524313862f052e1a0c73385ed013a39f436e9377209e07443558dd30b5a2aa4223889510ee050a04ec4b3081e17b40d787870b7e140c3d2941510ea22443a781430afe147a044c1af0f0e0cf438780f30d9e014c2b685490c4e18bc2e2816b195635dc1ca80670d0636342f6840f0966140c3d2941510ea22443a781430a3e1c5c22384d709b216b46cf4067867a1c3c14b864700b3057c0ef86dc802b03cc02985710ad2158c00a80c31cf1005632386cf00a615b42b885690ac61524313862f013a016473b8d991c7e00541dd93531bb5005667981af0f0a1db414b808917b200540338d3d1d0e118c34185bb022639a2044c323071a031c0d787850bee4db447888f70fbe209c19f811104ea00440718d3d27ce376a033c323018e06bc3c2876d052e005469e868307a239a42f984b326de02b447885c70fbe2d4c088814501c2068a00ac32319e60e340d7824704ea1a541f587e3067e004400a89b1011202f202cc0530c5e189c2a485630ad215c42b6809d035e1e143b686470d9e03d4033824702c204c46748d8f022a09d41918833275e4db43b785f70e2e1c6c5e680591c0d058602985630ad2191c07a81af0d9e1524313862f0b8a05ac650839504ea058430985f708e62e3c0f2874f27ca1dba0f2c7170e36)) (q (ReplayFast.packedGroup 6 0x1c5c01687132702544cac686370c4e1524054806f0182005c02c846d2996214c019801300d60fcc9f481ba8027214c009804d035e0064331803100ba01442f684b301f201a44d94051968201447364069835e17b407c8b5f1a8a171c062807b014d01765a88e8d00a322bca6b88a4806326a45a48e7f1cea399425f87870061013607484bf009a27245438a89150629e43c580318bda00c2026c4bf0362198c54c8a8f009a29f2009c853002603a45308a6914c6299c52f81b100a100ce14880bb06ee0f5404b4013a70a06bc429803300260f54194940106220bba009c0131c6a264c7188e271c6e349c5db878b0b9a0172009c5c7018a004c4cb8e3b1c8e38a46948bbd0f0e01761de80e516e9004e3c5801312e6264449a84b5077a01f44ca81af0bda039474e401385060c9c0098b7f09820282019c92316622ca45968b3300a22caa00bc0c12a8a1a8c3a986c5067200ac054806f005a1c4c2a486272b1a544c9c0866f07421c5c85182cd28c6191403880d107920a9c1b9837102120fccaed95d10c961924019806b00d2005c03989c512462cc45948b2d16662cac0d78051898201362f68050802f03fc00b801900ba013485a405d803203143318e75218633fc8604017812a03a402e8017215103463a9866f0056551416680710d461914a3186c5005a544c0608339015201bc38985490c4e18dc317958d27020e8438b8741022e11b410b81bb2ba200cc325818b00d501ce089878700e604440688906822729a40628e368223238c47287df116a1a645338e35002622ba035c12700d6251c6268c45189231042e6811080d701ac08984bf0f0e01cc01888e5116a1a6463885ed18bd01ae4a6894900d6254a093cac1157a24645618ac5159217b425981b101f1045e85185af28160f3c11e8474822731ac63a8c6318fe171c08840d1818a26944d189ab132617b406841118bda1a32074c90f11f2242c483806b12250166aa2802b07421a8c3a986c50672016408a40c181521a8c342864481531a8caa287530d8a0ce4015866f005a544c389862f0c4e1cf430a958d01d202a49c080c107e208d4114828f052255d401982cd001d030635195450ea61b1419c802b0cde00b4a8987130c5e189c39e861501d202a41d0837706d60302074c6150ea61a8c39e954500561b1419c85ab080a08dc08a40c1838208fa054c46d09d216ba016c7530cde551401583a10d461b1419c8707015200b41bb877b0e7a25dc0c740a988d211ac1c0859f0ef21852034c941215900b635187530d8a00b4088873c80a3152c07c402d8d461914034802d00560a3c1438235046e1a8c3a986c50e0e1b3c337954507420ce438b86e30c9a1bac374861500a2044c2cb8147097a049c1b9847505ae12bc06080a91cee38fc748815b0aa62f52054c1ab0e9a2b145968b3f16122d145a88ae916aa0c6c2a985f507721d1a034c02d005608dc35187530d8a1c1c337871727c21b8c32686e90c2a014408985970292051c25e847517ae2f1c5568bdb17722f645e684af0f1617cc2a98030805b1a8c3a986c50cde143c08981112a8a00ac1d086a30ea61b1419c823506e60b5c0608fb3024e0a4414782870e0e1b3c33787170c2a01a42cb85a3028e0e0425e8401095e00b4036c6eb0c8900b608b854b005a01b409580a907760c7c47788f3282a21dc0988bc1170a2f2c49e807b091901b62a581ab0be203a407c8dbf185e198c6f3402d8a9600b405481ab0be203e46e68d1900da37ba054c0a9154500b6016812b07760c7c2f7854b11de23c4a0a88930a4a04c45e0840f179504c62e2874882572fa43a68ab6805b152c0d585f1077203e40c6802d0ff6171c55383e10f49045e08b85f1025603a41dc818d0ffe200c42088f5063e31b40b48d3882572c1c3a68dd0822f2aac3a68bd081f31e1c2e280f8822700ac114823707e21a8c3a986c52aea428c9b281130dc6185208ac62f0c6e11d2028c05109965612089c5d10b5e18a423a4109874208ec11e836705ad03e642794150e9101be1e9806e81cf1d4c3518293080a0ddc3bf873c80d31d4c351873d0c2a17442ff81490b5d01462b6843a805755143a986a30d8a0ce4015805080bb22c448588fb00fa2402026c109201e03a407389b6805b2d0c5b28ab515d62c3c1dd815c80571a8c3a986c50ada15c43139571009a18542e8873d005a135c338954500560b34a31837306ce16bc064846d052e0a64019800e80ab467c2a390fa80571a8c3a986c50e0e158c2b685710a924f84ab8804d0c2a17442ba95450e7a0e641a0802d0ce2133419c82b30e2e016406b847500d2114c070908d0d3a192c33e84f706ee00ac1d6810900aa017416a81f50262056c09584fa80ab030416b81bf00aa04c2034c7070ac615b4ab885d10aea0d0426b87530ce2133423a85ab08a63bf434e864b0cfa0ddc3858213078e025c8e282a3105e20d498592db264a137c49880f900d21e7a07cd143233a55bc8d14069808600dc87c405582b6015202ed19128e2460a026c6a3022e1912016c6a30c8a1d4c351802d022e1cf2016c6a30ea61b14016904f270100b6016850f0d460134274954505aa0e643a986c50ce255c419c871700d20f241b683c70f9a19ec30a87130ba2189c2d7846d29420f0c28780ff00ba46c2034d54507321a8c3a986c50ce2) (q (ReplayFast.packedGroup 6 0x4648a68039299611fc2d58133849a36ccabf81328273046409c921a823304648f24167a82e215a09cce4b18763fec0b38968826700fc126879a823b00e4870411989ae0f5c099811907a60f7208cc4d707ae04cc1a581390232002408e84d708da0f6c1f593a30aea0efc99341338232486c32b923c8113128c0449418823b16dc924411989ae0f5c08c921b2b7a0f7208cc4d707ae0eec09991ab0776047488684d702720f5c01b878d0f4252c4a61850f05ba040c080819b023248f49a8837704ce40ea08ec00f0776135c1eb8133235648f426b813907ae0eec1f5811d006e443208ec78d0f422214a5894c309ba143c16e857508ba116c250811d03e50eee26b83d7077656f420043bb82720f5c2029241221a0eec90d4405a46e19349e9413987c20f5c09c804306960f4ca4a87a12962206c41a850f054a0b749aa8404827304e48a6803d0f425264a58850f2436490470a94c2827304e40b7949922950f961f281b8880b2e748a744018b6e413c92643d787ae48aa1fdc24726310f5e1eb923a87cb4c949ac85171c810f5e1eb83e507c10fae2778013247d0f96a4a816f07b90f862db923687bf026c40343dda09e49021ebc47924350f563c6816e87a705bc41b8ebe82730ee40b7851705ce06e441b82a5264a04e426f43d1848e024a1e7c7a1010b203c40d80848717191c1c543c98a2e50321e3c037008600f487243c185ba31e21dfc2b32a5e492a1dec1650d250eee01b83b98f4206e21dac6430b4a0ed422e948f083a126427243b58a4e53221d8c26904250ebe17a82ac875b4bfca9941898312351c0dd83ad073e4ffa1d6c1891a8e02643ad8440875700ec02391008753528c204832f261a0c4a0a1c2ff028655e4a6e43a78a2e2f721d2d4a31b5e102413182f90612106a1d0c04728190e662bf9344872f0104194d345065250321cac32908f50e4e237867287230d341c7c0472a7632046d9438da5da3a4c9a242838d620c0c141438ba5b64b943bb81cd03960b741238b9d20161a521a2c345177d0e1e3dc936a870b011c44093fa8707145cadf887d08f50db67b6805286d71a9c32243178a6e0c5a1a2c57506890d6e1599018869315d4adb41a1834210921a2c50f03f10cfe07d93c902010ce608081e11e0d0cd62aa844b2b650ca623f9404864f0324adc43258a320b9498d431f8a320c7a0c6c57d06c60632191c10502010c8635982cb159e2c7408883c300e21cc43ae8ac706f90c7e083805c863b36f41bb43178d4a109c3d941a18342108a178c22f29e9035616586a7159e044406a830301de0e7c15742ef8b1e571a16cc43310210b5e22d948f2a3101a6023806905ab31f4a0642d389c2503a163c433224d0b0e172834d262d0af61a6892e857715d41a6932885731f040a9429996ba1a3a145c39906f1068629384948323064493440fd834203f2143c433268253aa142c64b0f850a0e81385eb1dd1082e023820a84ff10dc1c0427d8d5610d42cc84ea828f123c0a34279873e27920adc49102b509d622c845b091e044a139c17d02a1093e32185c1049e1b12032c295099e01944ec41a3ab4a068a129c6b3082109462679086849f0e943b4423fa7d20d220b1c6b302c6104211bc381202e10d2019c04b0066108a0b1c16306ae0d8c20b8418846709841bb40bf809602fc7ce83f11ee902467c0809105163f92115d3a30ba21f12114c67308960f2c1e7869284230d441084223a69e4d6c04242218b4e1b6210fc4df2672550a108c5831a7d080688c81e7214d07d62c18351048234fc43f876d25c6555c34a41138b32044a0f9c46b08d20e020f4d4bd03d20d441a691f483d34e948f941e5849a53aa0f1c1eb03da0dda0ddc2cd2b710676a0c871d094617447c08097033a16c20dcc2e7298506bea4c94b0835b145c5df4027804e15bc2224191a4e615fc935418d86ae40ec1bb41878ed60e941ad40d786e6303c72585ab01ae05420c2c50f1a2502169aa80851c59036eadb8325163a054406d93a882f712143ce417985ce0d34102416f8a2e52c20b5c5ab02a505a62ba854682cf0ea433694a882cb56bc58f4163865e0cd4ad140b9899e02e20a1c3f102850586236941882bf00fc1268270817702ec156415da91e116c235838082b712841c0414999024f3a0a3c49f0701050e14a94dc82630ceca25412b83be52eca5783f10625049ea988fec824322f49908b9a80b30b9402c4117821e0852089c58d0701044636386cb0ad23f3a084c52d020503feae0801281f319446f240ef865e1572074c22b096d039e31481b881cb192c98f40d587de1562068c6b1024103161b295a68183155480d40bb866a2b6a054c047040d029e1e18f9881430d5c9cd4095865e0352039c4a91df901c61cf865e80df174425e406b8c96504a034c0472689017621981e707f637da02cc2e924e10066972841525b61f4c07780190399014630086030d2901361a58db2806715842698380802f024425580168063128ca65402d807e426a015d5350f49005e24b838080271a8c00986c10d461d4caa2802b07421b1419c801305260ddc00b83d3078a1cf200bc02b2a8a0e8435187530d8a0ce4009829306ee1dfc39e836701ce1a5432387130c5e1854a89836b0c4e078c1d082d509d208fc7ea85ae80271d4c337954500560e8435186c50672) (ReplayFast.packedGroup 6 0xf47b681e4879f00fc1e744938a1e2b8a243c31724751086a6a842088fb3e74404447188663da222ac15b03e611621f5c57f05a900ae845802a8797190ca8742d585aa4d12188c84b0e4505361ae817d029906068e692b52a0e4572040c03b01020fac9a2401f800e48ac0039239079606041888455000e011c01981c5247611c4921834d2a7a46ac013801f2482143c173942688e3490ca79914c88ab001c22a89a1247d11561e580032482486c21bc1a107710c4600383108303060400391e487970f2c1da442d8f9a48fa1e8c57f06510f2e3288007079648fcabb839124850f2e00383ca8303060400392388303001c915800707a206043f880230a1e2f9443f92e30fd21604022906b24360d2ca5b813f00ae1086001910c87a3001c08d4181800e06020dcc54f03710606019831127560f44915818124864534907842124821934a4c94fc88430d3c99a8837086d06060228033256e4574946926b07764ad40c091cd085a417a0c0c04505ca06021e8c033247648ac07c83cb8c5a486a188c64903934f8491f411b806648ea00fc193100a344c08d801f06220f2c0474033806614dc3f881c8806714a401943a9808e00ec88b43578f2e498a127c5b7255508ae023803b223906a62aa82ff06ad04d62c28351265902fe1238c2a8067121c019404b8b6e49e2019c033252600cc05f804b2516072412780bf0066545c0059265000e471489290cb05da06a463c40bfa45600ce1278033026a08ac8e983a9009702fc02543a985ca0bc4966800b000e44f401d82e525ce4b6c63c90de84ff0b94a7a422b8066490209ac0330392093ca8b92708097072424e93d327461f14115804a8067093c13f82e7006604d417891ce80971664110804b0016133c23e4135a35600ce13f82e7049e00cc23880bf29ea08bc09a81a1a21a00ec91c403384fe093c91e92b907524aa40d080328753002c896803b026909fe0e4824f075246e40e4824f04fe02fca8b83d124d102fe0e4849d181a02fa1d4c65107510f460e4824f04fe545c907800b0fce44641a0803b025109fe0e4824f2a2e49b2127c24f08aa4a42127c27f2c3a1154210824f23a616dc8ed82e703921fc429380730952011c8d991e1000e0d34aaa83d0849f1084b0e845504fe07243f8850f0b6e1924254824f259e011c249424f8926011c968834d049d124e172950b0f3e091c3eb8f2f012d10e6023804323f5108622a849324dd09fe22a927e849f0b944b08e9f262902fe22c87c51faa11a42cc8113017e149caa341a188761a940e482210b4e1b5413f81a12722564a019c24f00650ed6003920e849f072424e87c5045611641da85990096133c089852709fa108421c856d017e3f541274457800e486a019c6a503921274ab985310066163427f84570bba5452249cbb1039109fe29085310a4e072413f81a089230d442c28546891b00348c94473848e3bfc9c343d187a220720e4c5b7039104c601a803f2201048e098812288b700d401f911687770d3caa841c98c921f0c0e4431d8aaa0c720e4c1c925550c5e2d38354859b16dc91c4189859a06220c0c181069e1614a6841c983924df43529160850300ec87341c9ac3a121c017864903920a041dd831723890eee948828188aa116c0e4854f106a203c324804123a24bd423f93450aea0a04a1284930bb64afc99a956f068204cc0a88924839314a422d84730392123494992750776558a246c45b08e60724020848d25263db41178e6f048e084a246c47308b6072432487c325310726246854f101e0b94324804109221a942cd82b303920034003852123023b948644491891a153c40780410b360acc172927f039309340e494be891b010409a43318c920daa0c4c189037615ac05e836506620c52243c6b326f911ce22a923e86af56541bb82c506ae2c72236c03b0082011c872431d9a3e0c7222dc64908b5119e005920e88b71dd422d84670ca219da235c47f0e49119e22d865108ce1f0c948446788b619443e1862d258219441c8927e88cb490c1c8921a88c7001c863445ba4de115632487c2889311fc7aa4443a4e60164a9d4119806a04621d5c04507550b4e2e782d28407193ca4f41ab83563a72026c0430099038e10180e3079622b2220c39f022110ee2c895c6804f193429d850b100a524401344378c9253f221ac045268d07560ea820880c7145c60440238c9212a403982690d22024c10984d10046018ca4d4427ab7e5522211c5a91f66106e06c841a81231314048441f8b0201141a58ed517ce5394a68441da12a4b9a06cc0d92805106ea0185db0b0d02460c9809088334f8493f43a38bae1412196c373181e064ca2283a3280d02c6a058c0f065a0c040584417808600dc8904415806e44a2205c5170a32474a1c3c387286d102602080352251101601f84019eda55ba1f5c17f2af90f5e343874285b750fc0a941878b52030c607940b06e620a4a66832d05b61d640c342cd9a8e02640dd82cd0bb106ce0d984e887a74d3c41b8132877f12141c643bb8a9e203a1d6c3ad010905c616e817083371604a4441398a9e0212099c2e729e24cd207fc6a301fd00c630380312475046604d843303ce006a056d367015a14ac29981f2806300c408c94ff247900c60998031023104ce09c8119299616ac23f819b21c600fc099419b8272))))) (q (q (q (ReplayFast.packedGroup 6 0x9bca5d8c6103fa04ac34e828f23ca1a44ab3847f17ce494a02bc0572229046e28b8b9a80cf064c6d8406180ce046c0308067096e47942da924724ba49448f38ba30c964e7c91082dd06a205140b9830324b6150c8d8851d095a383a0a2d25d24420d440229231054a20d441892ff25c62354072c4490e4902eeb0191ae80cf52d403084b700ce02ec0b9924323ca09bc3259239248248dc90d85170f3a084423f8c8481bf011420a40d3808a105a033c06701a600243288c37028a490a069c0611746490c069830b273e524c07282dd23ce479406f83f52439037e32791e503e2068406f847f17ce31ec28c91a881bf037c28c87cd236507c6922922f27f246ba069c0612486034c90c9227243a478c28b94cf1a91034e0309243096e479c325939f23ca0b7406981a103e20e4491941f19eba145c23f80de8343087c91640df8c9607d2069c4bf24890186030817300ce034c137864b273e31844b582ff052901865d180612462018425b925d244249441a6864b071d0186030951701bd051691c81a107d5037e030865101be051493a929509324a2a0a2c06101be1944091c4652471037e61b8061a4562e8c033800500ce018414b80090c9e15d4033829903e209bc9cf841105ba05fc0a280df05660a8441a8123243a1134887412389720ae206fc4b70b5a18bc2e7812301bd0ae68d391b721ea00e4a9c41f1832607c214bc067001209bc325829703261042030c06700120bcc327871d00c2493c90e83912489018638e806700120bcc18582b902fe193c0338061001209bc9cf82dd097611fc1ff851903425482179c64b00c209bc14b42998bf6039a14bc1df17120f34208425b867a0ccc0eb41f18c9e24ec101938b04b607f205dc263095e0eb42018643187a084c9b1836329ba0a441bb82f303e202ec0eb40679746019a075c10701d5019ea5a8067248e019c90e84b700ce493c922857f0c964e7c16e821f245a0dac925421f808e0d349e7883510624bfc97188d508d61142033c21f2442019c10fc297053247940b9821f07e9107e02287a087eb48a490c939f29260b7470091a6843f0a6414b84b702e6193c8f2830b23ce09bc9cf949305ba0fd410f9561072246a21fad23524ae46dc28c8c4a8533107c910841f00cf12dc14b91e923ce45f492e925104de4e7c1a882dd05320fd418182ff00ce13021fad1e924ba0d4491893cf000620d41fa911285330a649cf44c18a8e444a20fc41f096e0a5c8f192272452487c9cf851705ba352490c83032ac2469a20fc297096e10e48f3939f05ba107c1819603079246d210fd25722f646bc1a8821f217e151c0339110883f479421c84bf083e0f2491944bfa45e495c92a85171a910c9e28e88171c86548214bc29724750a66023917d05ba192c8608299060646c46f581730a3a4ee214cc39124610a5e14b921a843f146410f4297897e4e7c18182ff02e6192c13794bb18c20a5691f8327052a0a5c14c808e87ff0ffc8d744bf896e12fa095cc610c9609bca57812b052a372a25fc42d273e0b749208517248648aca139238897b145c6fb43278a820c9a25bc64b094609bc25b941889770c2ca1481df2972572225cc519271112de049806503b512d62258672894316c431484a11f4912ce0ab932d06b6017a128c04704a112be13188ac895716042a344a7aaee48fa252c033246d127601e815701364cb4a82805a829b05340a94499808e0faa23ec47d1f010fc61f783f0892f15a437b43fb886656240f394eb08fe0fec00d44958d4a48fa247c4c91755121e5ee8b0b26890ffe85a90f5007656221f8c3ff05ea03221d6c2610806098c18186430426566c1f982ac868b111c03b42fda952091410b83f106f5061699e82fd03090d0e3138124844700d41a140f787a6231205ec223075a217c1a240998ad6026407b80bc804b14e41868203004a0b621cec6a5019f13f47594061832625d4a018061073a0de400783c3019e03ea238c29d00ed106e20d84ea804b009408044318dce13b2030c19312ea500c1ce806106f20f14047417182e20502064c0c928ad108672585ab08610ce61868339040510461f381da879f145c92041a38c62068c04b406f899e01bc40442d98f460b620eac581008e0e243d08ea30fd6206c0ea42d98c9e1aac1868539094909d692b817924a9094e39c81de84a300e4888415b82b611720b4c34f02d107deaae87ae831707cc13a4077a46e48e4915920f00ee1bb4920851703ee48fc002856b217a062c16e82d883ef094437692410a2e48f48a6923f22f2058435394b1221a07dc3c680392435094691e923f22f21a9c0fb83cf243507de018924301c6104421e91e5068244340b4c5830a8d01de03b922a80fb02f404c856b000a4d2203cc25306aa0d040b44077a41e121c03b923b23ca07dc03e8079243507de8f286b300fa486c210808480fb0d542ba8253068248f421e910d0a8e00148bc40798062490c8a6835100061c74002910d0aea151c8bc4077890e07dc91d80310d6601dc03c921b23ca453438e84a30aea16342cc924306a248f491f8fd508aa4434af18547017a45e203cc089229901de03a938300ee486c8f28495217901de03a843f217a10cc0f38b6900f20a1c620824700ee123c1098f71128d01e60f3843300ea11fc03e807908b211c41288946892b) (ReplayFast.packedGroup 6 0x236c063844706a6079c08c958915c631e4219908b0bda143c16e801b003a06c4051810509160d5c43d82df038d0d4e1fe87cd2545031e01c87a1101e00043da878d11b60d4c17181e70232562457183fd29da31e4219850f05ba006c00e81b1020a042c1ab85ed01460b7c063891086af04048ea40c78f1a236c442834d05be24bc44b80c727f6148a1a9c7a1101e1e3446d929d25360d4c04592a5207a53ac63c857f125e0c447c4421fa4f2087c8f942df8f4220d41a693cf1b661c8416f42e380721e3446d8885001a462c8c4919308f60e6420781c685bf24bc17182df04920adc4134353a53a4a6c1c292a48123064c03984a901210d1608a83a286171b3c3d08835001a0d349e7953d05463e2416e82b30432070c18585392106040419d94a4857f0d1422c417182e21e7a0e3c03925ce1edc3d08835069a4f3c390892f1b663e2417182df0492071c10e82bf003a20e435c434588d211f219ec043125d06561bb819505b613dc7cb4333808e00e489441af808e06ba198c4592b521334349430b806600bc8ec4041808200ec87742f385ca4c5a0bdc26702f50b3604b848f011d05ee10b817b04250b0e94090c91f76470a154d2c521ba47747dd92d28543474c16192c2853309244384297a09e4afa141c2b302190a062db928a84f7111c204828084a7094c17990e684eb09d401f803921cd09d688e803522a509864078ea68417102c26f4189a2a6447408c90c881ef03dc0c441f18efe1c9c225867083df55848f241af807244ea0cdc1e708660f7a0b3c4330136059c244418f855a573415740d381a60eac8fd418988da082c8aa417b844a0da41bb40998132062206ac1ef01a904e601985b2807b00f419e406f8c6e01ba098c3a906ad046e5dd812681ef00fc0c7403d807a04c2072c0e5024d0086010812680af015c09340a585ce54ea016d14d02f648ec0d7802d246e48fc61c82cd247e16dc198801f008219243e6854f101e0fac92f923507fa4312016c17b247606bc91f802d01ee10b4052811b0d460e9c9198139244d046e1d392330656066c8f240a5890a046c052801309de0f3c99d40a5890a4904052824d244505e62ba858123ca0dd41eb8c3a8237010424293450b02479461d8247014a490207bc155248500b6206812700ee05e40188127247e03dc90f86a3085a4954173956f005a203c4068341264a230408d40f7881a01dc01887cd24aa0b9c35195bf105e21f499a834101ee046a0bcc40d024e10b4130807703e205e413a83db1faa15d423f933f248109d61a992410802486a0bcc17924450986206807724720f949204205893e11720f8c275243d06e6019834482f700cc91b81b90c0e06e40bd921b07c6479401e83bf247106e6017849502f606bc0f8921b24564904921923d037248e421e8205043e4792102d10d006a0eea0f8c29d024e00cc1998076835f049c907417b824e00bc019923702f648f20bcd24102f2490a0bdc17b035e48ac91f9241241e0b9c5d9820523ca07661a085a9291906be0bd922b248649040bc920e82f70a740198077241e02f624286b30179049e09382972475049e0f88173229a49040f881af024e05ec8f2956d247105ee325830b02f60dcc358828328160b7413d8121235505ee921817b2471049e0d7864b03e20e3c093830b248648e491b84992435049e26b838f035e192c0f891e503b2098492191ab247248dc90d8299024d098615091aa83b306bc8f2803d071e479c24d41af87c2145c0d794b125be486a0d7c3e10c9607c418582650552098410981d907e6515c28b81ae871f192c99981f086a700fc885433d878e451a199c6b30481048628d92e702421e7a154c265042e0aa49c2430b84ca22b2179c037229106be0d7920082db15d40b642b98bfe069a150c30326010a66123835283e307c49154149869a1e846d98835029107c60f8914c852f0a1491f42958a3a302c7be41f1851e490c04a81f124350a3e32581c884f700fc020927884a700f401a9102848312140208486843f08843224211a91a55c41a09552841700d48904155808212141cc405f82aa017a0fec51915c507d62c2932c83e30d3401f8db30f3e091c985864b04a5048e1a68047024615fc97f9325072a11420d0c5a7034105c63f5930b02e10256132957b26024d8404a821683431a942189592831f011c8754171a6420d3c2c1824102e20a920a2c0350136006a09fc5ab1c9653ec0a8407f813600fc111820700fe086cadd4123906a206c239820a81cb48ac010904f1746008425b864f024500860108e8900ad00869158ba3027e015c9cf828505ba00848f29511054a20d441892ff25c62354912864b248601142c280e4827f12dc91c412b8326052a030cf851f6616a40c984230a6614ac06c8b1680af015c253806080af2e8c02b40bb8e620b5a02bc64b00c24ccc02b92590c964f84030405780ae48aa033c581002613bc74284dd08be21fca8f957080af015c91b402184de3184033808f004204aa02bc4b7247a018490d939f05ba3184325826f00ae1aa41859493031e1ddc13d86950eb211fc9af873d0aea0d848f2843917ce02ea02bd39f05ba192c0a281a123ca10e41a582a5106a4bfc3f693e10006494c2c08c4b260a04fc28b8057101506861378c610c56019e325826f00cd05169cf82dd0c96)) (q (ReplayFast.packedGroup 6 0x48041658ac723fd00de04280f3006e06c20ecc4ef28c506c60058033001a449c8c392a1254a0b2c1c48b1d0fd60d0499681f50aea0d5494d4079851a25da01bc08501e6001c04286b3001a00dc8c782cb158e463201bc1d9006e01e41c492e70fa21fac97280cd0a1e2efc0d881f506822c74a4b82cb22c1076600586b3225e0b2c563912c80f3041403c8433219d06c657190d883030b1c8534085800e02148f98085006649dc042800b001a0602082c037071204146044181a23a02ac8c090c907122b8c082c7d10a1e0332042c033020a47e40828085217206c49004105820a06020e3c63b0d8d06060058033224e4334a6a880f18f20b7456792a0820b021400681050302463c0d8cacf05ba413c190843303ce071c0fc418180861e843cf880f0fa2060424980cc8303002c89783c1159d0416021811d21a903360ab90a303f213bc2ba80cd06b6151a042c08523e6021400581c5030200dc0829122830302143d0880f24fe2b3c16582dd163a07341e1837d03c20e6c4ed4085810a002c8818039023a4802082cacf05962c741e1837d07f20fdc1cd80c783f6276a042c00d0d660214063918f159e0b2c1838301163a11041be40c780860474021800b0f3e1f443d0881b225e4b04063815706a23fb4378952b05663684123821922c205fc1f381c2810b010c005800d0d661e8497887e9010a0474082918e823b1e844078acf05960b7458e81cd06820784086cf591f110416021912f21aa4b048e8916109660d440fa85750e3a4aaa063d12f25824c4c1a884ef0692151a055d11d006e47ca051d32d274e1e42048c7530542004a041c0070001014e1a5833c80570d14ab840018002432c00090c90056000402990a700721e8441a802f21ae3afc99a90d321aa076485c405380560004868800d215e429c02990cd18724352029c0390f1a014c867816f209e435a029c0392b8a4b6c3d088350f1a23144428ec70e2e413c86b82e7021a145c02993350db6073c15b82b504ee0d1c2bd80aa8057000485390c921b200e41a6802b0f4220d499a802f21ad00ae853800d21b242bc868802b219a4364a7990ab214e00e41a6953d216e43442db950701221fc486b91eb0a1e3dca015c039069a54f485b94f321561e343d08db302d2217c41a824721723bfc2b2401b86660072000c0a3000216dc00d40018036000493f808300561e84407950907fa4afa041c3330c9200cc95992ab05aa00cc95992ab0afe4b0200dc0a30036000404140bf80860472041c08324fe02fc06340e7808600e488140bfa99611fc89792a100725622041c0bf24fe09d497387bf225e458495592a1013609342428082817f49fc05f80c7a40256f414b40bf801a463c063833323a202fc172817f01d5031e0c980bf866602fc950401b8036028e000929080df128ca0c871d00de11f200ec22b24f1006e00d800124fd006e000801b007244ba00dc00100361e8441a92c1069a53cc6d9953d266a458412391d1257e00bc0ce401b803a006a039c7a110361e3446d834d0afe11ac1cc401d820a031a00dc00d003900060008c39003500ae021803904ea0cccac091028037000400d92750002006c94a9125050200e43c688852b8a4b6c019928d08f6143c3f881e522ad006e00d800d230200cc93d840d0b6e4024941911d200a49e4115857f07321e343d0940d0bda2214435880f27f6113c27884f308c2079c1fe802a803716dc00d401da26643c47778ef3069a092200dc33300361f340518649003a01ca051d4f3080a4b0a00ec0330fe2007428791eb281901ce8b283eb22b5007601984a900e61fc404880e72811006e3d0883500664adc1a694f32a7a4cd40c0400180360004947927d253e44b401c87a12b8a203c0f383fd07164aea00dc001251e000400d927d003a010c01c82750666440c2d3871c803b4af41a6953d0146473a00dc00124fa000494f912d00724ac43c6801b02de1f3495d401b80721e8495888d905c64aa401c92bd20a241541c2839905be13c427984830902188a000c01b24ea449401c9289001a460c00087a10f6a203c49b81e715c653b463c801d0a1e424c8e2401b8036004c277800d036244748938201008609d41999103202e181c2d594cb2256161c23f941121f508060d89127038a1e844078201039a014c57182dd1c2e44c20d8c01309de1a8c00681b124ee0b4c01d803704ea49e48f9821f202e54bc2d5927b0566161c19291c285a749dc006918100021e843da880f03ce2b8c2198c7929da143c00e82dd0646470a150c64726be1ddc2e782d3092e14120d8c0390f42203c82781b105ca31e20d8c7a1101e0ff48e992a303ce06c2138c6a30c8a1d4c00983452ae255640e086c70ad214142e786790c29006e00d911d001a071489990f11dde3bcc1a694f321ce092402183332206080417990fb09460afa124cdb3125e3e24124824b056a0adc329401b801a006c8c0927725060624138927b0d4a0a8401d8037043d0a8621981e7211610748e142718866079c18f8169238647cc0c980bf007649e415f847f08260a1c42b82470f6a50ac04740bf83ce562405f8270838f143c408401b8072006c082c7a1101e079c1fe8105014600bc96140a38f42203c1fe81e7014606c6219841c820b00bc15040a386164a8a00dc0390f42203c00087b50f1a) (q (ReplayFast.packedGroup 6 0x74945804181ee0244034801d01060bc417380b9045e0ec43e68040805708bc00980fd0055024607b810b001a0074892803b0f1a217c946806900ba08bc1d8915702aa06b494a92930d460242085c0690d4a007407b805d045e0ec4120915681fb08bcab482ef2bae55c207bc0f3225a0074041803b0f4220d440780690f9a04cc95d40f3803a4a3a034c00b225e4ae4034801d252202e401a822f042609a48b040bf817e432a077c33b0385035e303822f01a6062c06b862f181a53e43b393f10ce1035e1178213022e001c12c83f727c62f0a069c599040902fe08c9156817308bc05c82b3038607841218212817308bc823892e80d3002c02e405b82ae011c98292f300b615dc10d818280bb00740414037a09e4aea00ec00d006e007402e80b900d20dc43f340b9859654bc005827080d3002c0038068810f00fc05f4069a4fe034c00e80d700d23ba416e80e70f42203c63c90d480d3034c034808700ba1bb400e806f0d6206c42258dbd06ee1a7433880d10b6e191439880ef0e3a1a2405c829b03c2057c07940ef8e621172068c3770d3a12d2034d27f01a616dc01b805d0dda150c00e843f01ae003428480d100d2039c2db813481a31bb41f7836701a21c3c08f8ee90b3e164c2b981f30702051c34d822880d3007437681c500d21ac41578f2b1dd101a606985b7001a00dc00e80d700d201746de86ed0a861ac421f850901ee0b0415680ef021903de387811f06ee112c2b9869d0ce219cc3ab87310e5607cc0a3815b033e1832069c00724fe002c02e801d0d624df401b800d0dda06bc07b80d301fa042a07bc01d00ba1bb46de800d038a502c607813b03120b7417a81c1037e065407b869d0ce219cc3ab95d30536091c97441af803a1ac402e937d006e00340d782a901fb36f4358937d00de03f40d8c2c1075d03f61bb844b0d3a19c43398757022a574c23b8475024a18a429e80fd04be024a0d7c03700ba00746de800d038a502c607837303120b7417a81c1037e065434e86710ce61d5c690845f2ba6054414d8575048e073c40792ff260a4b2a085c78d110a246c085413b86e636f4a22818880bb007423c805d24f902ee05d86c680bb007409d92b901ae002c073805c832f0b2cadc413b803a11e409d405d80ba00720c4cdbd2816303c1b982db05820f3418a410d86820a9c086413ba4fa4ae400e8c2d08720176358813b03c2017209dd5b304324cdc7a740db8b020502037c36706023ba200ec01d00de1a9c165864501422b1c16586a7159e56e403f86eb2bd609e4363407f859656e456786a7022209e43b4862f0c1101be00e92b9045e002c003806f04260854123808900f2070c0f081cb101e521c12987a080f30b0403c90a080df007495c822f290e002c01b800d0fce0d048f59201225e151c8c7401d800e01bc00e807f0b6e49da03fc06f006e00740069181001649ec8648189063e04ec8e1406f801600742db807f0596036c00e8007159e56e41e186a70f9a04442b3839f06fa01bc079d16322b209d41ea406f80de1c74a0c84a30f3201c484684691f4101fe003801d0b6e01fc006918e80ff01fc96040e182de4afa03fc0db003a00dc37680f3027601fc01f803921d901fe079813b01c21e343d092f1101e206c9bd92bf22c205bc126815f1c5a52fca95913706360bac10e903d219a410403f413b80de1c74a0c819d0ba2153425040f381e604d63c687a1110a203c08585750e3a04d495191592ac6472209ac78d081652c2085c20b254103ce01c9137214e0c7c87d40db8016036c2db801c81b700dc006918b010e0074003803705961a9cadc856722564a74868915d068200e43e692b51e1e4734895871d00de15d42a391fc80d3010c01c9104803b01a4941800b24fe49e400e82cb006e49ec2bf95b906821e3444288db01b64fea034c06901e6042c00591288217001c56790cf05ba571496d8c7881e703cc034405d80ba4b9a079c2cb2b720d0456782dd008e4b9c7c492db0432219cad940db89de5434391408585321c8a034d2ab010a021c960857f0c9201a2042c00b010902f60cb808e810b021c955800d231e011c95092c1225e1e342bf8155281a4bc442f960322c2145c3f492b923a24afc09a8921061e0c1c90082c1010a25dc2b24087806e4aca02ed2db2a36073201bc6b3001600dc03680e300b901b61b985a901b5017601b831700ba00cc0369277006e03141658b1d06ca10ec35980f3001602f41f88086817b0b2c3598037163a0d941a080f3159e00cc08580ef2b66086405e929a821700dc1658b1d06ca2b3c16e800b05ee112cad981e1039a4b6c085411d807244d2085c0332b8a449a062c033254101b6359803701e6579495c8acf059601b4088405d80ba0c5c01b405d801a1acc01b80f300160174085927f087605f406282cb163a2b3c00381112bca021c1f882c2821701743e6927e817b011c7c4405d80ba002c199811c810f0ddc225869d2b6612d4144847508ee18a4043869280bb06c400581af001a1acc01b80f320ba41648c7912f25564afc05e9161000e43540f384331f76474420d8193288a15d42c8943d0e9642540d98341102a219428793ed04121144982805d102204ec10d821d0906120408582e083631acc9bb406dabca01b436340f3858a529a042c2352b8500de01b80850d66) (ReplayFast.packedGroup 6 0x3ecc211806101b2005a096c12729260082059cf8127ee372a047c0e9011e02ca050d5950142155411940e9823209949b09073023a085c9f480e90aaa0dea092c4330289048623f87830e09047608c82650c963c6c5c940b38232192c9b0826501664fa407482fb0f0101e60e195b300f1034ea6c80b104d21c7425180d30346024c83c811d03160bd42c4411d823a06341188267042d0476109857d04290276aca809c81673c6c05940998e6a1ccc393809880630004018409d89c60d7c04e40298d5e00a49ba84ea80531abc2758e8f273a00a208ccba3024d042e00080310216487a08bd3a10639043e184844a821b00cc00380568217033c07b410581ee00d400080ff804600b207bc0012435033e000802d04d230ec8f2804507720f72066c29d009102be321956a811f127c2d0845c806b000491b40058c9200140009237247a191c92080cd2476145c01a9239011e004c27780af2436109c00740af800200b4321949702f211e41a093292455023e00092390c9248dc32392410a2e190c921857f07060124915921b01c636ec8f24035800a0004016923b0c92192c223803101621c7403b92430576486a002c64b241e033c01a864724e2145c002800b223200e45718462806b19243259266800b19243259267019e191c325800524e24984058915102de1e3401a80ae800b033c002864b23de4984934864b011e02be2339118811f191c32592710a2e00ec5ee915104d230ec939879d0afe11fcb018f8123710016323864b019e49c493092690a2e16040228be510fa21fc97287e9035a37dc8a890c704d2525c1a0814102fe0014047917f015e4cb488c40cf8c9649aa058c269292e02c4251871d033a53ba066c64b016b48fc000926e8167084c3498293066102c6a0c84a30e3a09a41d887370d26024c3358f288133085c558845c811b532c1ba8c3b011a05aa042d119006a4542002c005218d01be13e84fd046d01260008049245501a600092408093003c324836b00b9010600080df0059003e0078019800200b2007c0b9001e00040e2806900820124000923b246e490428b9239008e0214921923d003202c403791e518e6117c91f83f1047a55c200cc001248648ec91b92412356006400190bc80330bb428b80011e2600648bc887d29c6137c0b691e4810b000491c85170afe0e82020c069001e0104000910d247648dc920851724720214059923d013200e400083731636479204cc099065a03fc91f40b38002443401c923b246e490491c92430afe0f22042c0012472443401c924123560bb426d92430d6202140904099837648fa042c00106e607ba041c12520ea14bc37e4069800210b202dc0470239003e05c805d005e003a027c4550b1a0572007c001038a48dc0078049888e11c2007c0012482071491c8099008e003c92180490006020c85e4049800245e40c391e52472011c7da8fb900ea44340348389020a52541c692f100221f4491e842f085621ac24187bd019a004c02d84e108be0842007c00122f248e4023800f0092000c85e8f0f2356005c8f28585292a013c1a888db268a12c46d980851f11005e00186a50876064c0d985330a560e040598016801f00048bc9239008e443424891e5001e1a94000843b01be46ac20d81930b3a033c1c080b5002d037e17687a104c20c9a05fc433020902e6000922a80d30004007405d800248fa020c001088e071403b401da47a000600580010b6e0714006801d00d2000405c805d045e024405f80f7000e010408680df29ea0b9c8cb810b2331037e048810f045e001c06f82bf032616549f8814d08a64fba086c93329e9010600680f700d2000405c805d038a0074048810f045e084c1238007021a01048c340f7800202e402e822f00d2001c0e2801d0122003408780bf01ee09fc109824729ea0b9c89892a321ae474c0798287023211fc15f9162817f00042db800d00d2000405c805d038a0074048810f017e460a087c22f042a084cab4952f051a0b3c4bb410d8d42024411780070426037c12b859529f2083c16787090d92070c282940f065e189c11f86fa817f071400e8069000202e402e8091045e084c123800721964a249469125063e0a1c05f91c508fe0afc06f4091845e001c10a86070342043c1fc80908217000400683e521e642cc08c914081fb0d3c2c1932103ed02e600085b701724a7a079d2b5240605a496140b981720004079805d01ee4aec1f292b08173000402e80690f86088407980f70172094c1dc92ba81ef1f3403440df8426045c12b80908173001c0444041a1e244fc0cd90ae8003000402080df01720b9c17840b9803a02e494540418172010403489a12559037e05c92a88003002c020801d003e0002063c7cd258502e600580c7007602e400e8041003e01a4000822f134208541098341048e44949889130818f002c05c801d0082007c0348001045e26841098247018e04b41dc90d6818f007409690ca8173002c05c803b225902e607980b90f42203c020806907fa268495d40b98082007400f90d281074b9c96d83fa8083002c020929b018e010400e91270076020c05c929e818f010400e928881230fdc06340418082024400e808301ee037c8fd840922b64aa4034822f05e253e413f82dd02f6472c4a782cf01dd03de0208091003a020c05c92a88123)))) (q (q (ReplayFast.packedGroup 6 0x49aa013c1192a7e047404780992709007e03184d700ae007ca9f808e803f135c02b80a1013a009c1d293e1010a023400f9160804f135c02b812d0c861a2c00f80272572135c02b86430d16007c013915f013a0b3c1318c3d04b602ea042c3f705f2162a031c0b724ce042c00390c724de10cc085800b09ae02c43e6808500c649c2085c4d7021302c40164105816e499a041c083023d00ae006802a81cf3f5415f40ab81ce02aa07ed5bd009103c6aa6804881d30fbc0c340e18002479206cc0d90205030e000926880eb01d401640b78b6e192405b40bd8266021a05bc03324d649a4907800b223200ec16a8109032102be02b9210815300248f7409f80664a2204dc033253d0186000923880831a8407e403d9fd64daa014c00b2231009e11781350029007e00f860701d1007e2db80e9003e002c03a82530f1a506c01380e12565009e00293e0803f002c003809d001a05dca0d807504a6565405b80a123f24334944929d224e4a8c8c3809b071254a40ab92f10fd6472495087bd05f20b3c24e891f053e247200bc06121fd003e000800f24310026004803d2b0200a4061801f217a00f400495810052005c020840d03ce48e4082804706da422c0348027235501060618029245500f600c80168053000400bc009081a00f40874009813e02f4303810d017a0f8c30380c300020064054810b006a005c0048251000246ac0178041248100267c28fb30abe16a400480af00524e749af8544817b027c05e803524cd02f604f80bd01e2559408694cb29fe11fc88c926100725624231410f813e030c93240f1817a027c90740bd800200140e440a9800205a204fcd3b013d029e0d3862502f9027e91f800d247e00040619291007a49bc05380a901e24584ab2927f007e027c05e85750b56056495540bda47e000493780a70152054204fd23f000249bc061809f014e02a40058d21017a1cfc3a0800b01b20fdc11c81f1031219fca6540bd9a4216ac05e943c81e3002c4ba81930b5604ac00682db1a4202f611c817881530d8406c40a7822a47440619291247e000401e926f013e002cab2927f021e0b74a0d92bf017a02a41a08541014e0a94116832f038620c423f821925c6532c70c92aa817b474495f851d247e000493785750b564aac97d91610c96001c630826f17124e344b380bc8153474491f800101864a4401e926f022a043ca0d92bf0a3a0b74ab2927f0272190c0a9817f079a1f640788313171211fc3ea817b048e532c971821901524aaa09cc00b0e821d5c3ac800d04e5045691f800101864a4401e840d24de506c7448542821f474491f800124de002c01e810f2556532ca0d847f001a4afc3ec817f0841043e8e8810f0229027e11a809e822b48fcab2927f008e000401e926f28364afc387851d05d2376428e86591811043e91f80011f0a49bc0f6800503b9027e0f5809e821b119c08640af80263e1427e80ae821b483cab28131021a49849378013291a0d047c482192ace55c426693d8821b483cab281310b5205042ba8be324d500f60c6803d021219240c64109a7c249ba01ec03d0066015c005810d0306130c08482390eb20d84338867f0b6e4d3439f41098066015ca84800b021a16dc0c184c30066015c3288115088a036409c403d8066015c006803300ae1944322800b007a05ec33a87591a421cbc396814f030e034201ec03d0066015c328957700165424084810d021e08ac95992bf231e435476c91d0821f392cabb92aa807b00cc02b8239021a1944087840703da00f20c6d2671a764a820c4c1790e7e19d4338818902a21df408a84cd06ee05d41c0418982f21dfc39f40af8ea61f0c30a860308de02ba0c3c3ed079a18ca05ec26b0179030e061882906e60b2402b8d1506560a749078049244905e633a8671099a4d32061c0c30d62001432240c38d620dcc06185a900521d02036c187001601b20b4c0492431057e151928882970114a8e412782a20ae40a54109845e05ec12a40d582e62b3c06a82ff066900f63198108802b45840bc9159050a049c00381890016005401e81e1215644fc8ae8169228a24ec8b1851715c654fc13a4015824e00f40f681890c96001c132826d03a2078c225815f001619148b086a52ab61d7433a86710d36005434186cd068a52942eb940f08ba04042ba916304ea457424d914482bf049c01e826d03c60b448b0403d8c960774093864b03120634005815f03b6091c132825d007a08e44ed9160807b192c09380d906ee15540bd8379043200f416d8d170c4a17fc139403d807a4bc4971820722a50636325826d03b50626006812682f3049c00585b702be00cc0bc915c8307508484e417b83da51240e14179a2ca456c2bf827b0651057e69d916082bb0ddcac180c8818305748a89161024e03040d48ace82bb00048a640c182be0574352812702da2b3c16580c105fe56e436388cd06fa1d7413c416d8d4a2b3c16594a7060a0bfc03f80d5066905ae1818ace82d310cc1c3415f9d12057600c915082b712dc093414d800a0daa0a0c4ef002649ba09dc343034904d61318212825b002c08c4103825a015c325860e81df083422c845d0cd60ef2043c0fb02063e4c19b80ee807b021c01e40d99a3e01ac1bb82f901b104ce9f383e6821f0be408740d98c9601ac0f181dc80c300e48f640178b52) (ReplayFast.packedGroup 6 0xfc00980610c9605249604061850a00ba02cc02f050a023a017c00f005e0164016800100164544000802708b6004c939926122320d34226881b106a082415182190566070c0f08007024a431a017c02f000201b4937402f801e0184907802f002648e492180a524810166028804f8e3a013c1ce8058801f003c1429290801f00cc013800f24c9025e013803300b6447a047c02724fd004e04780010d5e1914325802f012e499493780130ea60b2c0e34097811e000435786450c960144937801305de13f403681470159023e0048027051e4794907921b005e03f49204059896e02d202ac03f0579014614e805901ca002c017808f00b2014402a92e725ca1e844618285257e14741748d431319023e013801b00b2009c031c4b704e901460318033224e002c02c803302b60144925406380c60164047805500661294062941b2546025c00390cc812f0ba401c80330f3e4c2c7be834b23f23e141d9850f1bd6461a047c027011d018e0138063011f00cc93b406380b2023c031809580720522031c063011f00cc952406380b2193c01c8055069a04a401992a280b30164031801c80f31c74016406380b201e40008063011b058401640638002009c031802d0e3a169c0554063800200b438e8599031648fc01780630506490202cc02700b24982027c599009d016603c808f00aa00bc0468059279e20d4048c44d2231023e005802d00f20584909407980a202d202ac0792396009c8e1829d011e0394005800d0c0e47548b690fb069a00e402e82210db215d402a408fa37200048d5408d8c0e49ca03cd1d1088e0142036c001011a003403680650002009c142926524c247bc1a5800b000e009c0009261008e00cc93380950a1e01e4765809c80db003402886a500da002c04780d91d12001c1fb82d105b257a436486c7154a348413c89db02560784954809b225a434c0b3915e811f01b4000926c80fb3e24930406d88761a94028806d073a0e0434d807d04760e4a03ec285001a00040288027006604c4933807d0a1e025a03ec0c300020e7435284ed0aea01f400381b480fb00cc933802724c214d48a8406d8a661674276406580a201f407a8091000205ac934800102d6001c005917f2232431c036816b011e000400390c70596018c58e8acf06020fc4352802702221824219839f04f20df422580d12b66117c03293e70c72372c060406d811e01b405f91ee812301440818040811f009c0199277019a499a028c051013201b404880cd00fa023c023803301662b3c003816d05ba431c93391b922fe37ac28e80b68167026404880cd050a483a04cc2850132000493280510132023c0488001016646e205bc7cd24e102ce000926d0f9a00242214099811e02440198099246d0286024926481330394907802d008e46ac06f87cd24810246048828500c1024600080270131023e047923880a30144000802701220266142926081230a1421c80910132014204ec00124e600341a88585001601e204cc0010f9a46e400092710a3a025e003809580022b8c863409180a20004019828524cd023e000808d850a49a2044c00124cd02161a5805d8f3e4c2c7808db280a300b402880e500b9018601380f72415017602891e5004e00cc91b922b241e486c8d5834b0f9a490414a865d05e5014602880418082483a028c64b273e318413781428083009c066921a804f01040018001005a09a40138447005e490491e8fe9086d010600180012456000c0008033246e000c000923f0082000c000802d04d21acc071949708f20144030869300ba05940fc4061a92e0d8c13493630762000c0008293048a0ddc06486692b05017634986910c06191c9eb40518006009c000844723ca011423c86b3024101060018001005a525c1b1826926c61acc23c82271fd257940ae8036804f000c0008041005a009c001803100020ec4a4b826929b2128c044839b01de4bdc17e404180c2000a01dc0b9000500de02e800280570bfc158402985f20c241bb4003812a000a00fc00721a5000e00f9269005200dc015803b000500ae015926f020a021400f9269008211fc242915107b209a400280970d2a1f345ae40418056023c00f9269073249cc004926c806f00dc014802c806f00a40158091011e04142068085003e49a4906800507b2525c1349273006e0d042bf91a50a3251c469f931d242e48543b682dd0e021be402885630a7d00de0c9826907621e4c1668fe91d2a372a001c003221100a6005802922a2001c88c8105003e49a4242802b010a431c0408fad06ea0642014c00b005200ac0478105003e49a41ec8269076249cc11782250afe001c0599603011a43da014c01f24d200ec014402b806e007c937920f008249cc005802b23e100de0478105003e49a4020927324de483c005802b16de00da020c01f24d20104022814b00164792020c08f0122007c93481050afe49bc3cf940d0a2e49948f7804124e1024693780850299023e042926a811b007c934803b020a0f64939857f2c0646fa042c03324ce021400f9269241e10cc936822f076206dc8a84085876a431a013c0890006034a00fc027003e49b203cd1190a8e45fa00fc027003e483a031c6a509fa1b242b184e8803f009c031801f00f2024406b4079845e0854109816300f1007e00f802724d5018e00f80270c0e)) (q (ReplayFast.packedGroup 6 0x42bc25590b8803b0064007800303d24adc90281d52265004e007801d00260f0c1e2800503bd004e00c80030012004c00e83410016011c14583790472070c0138015005a00c404c9294803b004c00480070016008c159801d002a06fc63040238006004c00480070016011c0118239038607840138015005a00c486c91330102051423f848508523bf4017403182aa15fc1cb802e805b003c001928d00da4ada013c007004e064c0304027804e4e7a015c3d1005d009e0018007008e0b7442a81d307ce05fc012802f004e000c007804702920f449464027800e436424680eb23a90096001800f004a052494690cb03fa4712012c00f256e43640fe91d48047002c006802303c6318406c80248047003c1f682db000a03a2009c02300fe111c00580230aaa003422581c303c60d6401a8013024e34840ba86752bae19c2009c003001e111c00580230aaa112c0e1800703c60d6415593e7001205cc009829d008e0f9c0cc80270ce257843b085ad02a1009e597809308fe2ec40178fab086600ca011c555037e0b140118d1f06ed009616d80a7024d008e17f943500490076001800f004600bc96f885f011e055400e40238006011c011929521b244cc6ef82dd004d008e001800f008e0f4400ec0552519005e09180028003006c00b800b0006000400e8341004602840cb926e8047000c1a6834b015249ca00ec003001e0004006917f003a49a488c926b004602840158009028247bc2c080a28057003c001800124d2446401c926b24e6064401588d90e461d14440800127f60764937402b8122000a011c0030032000488c803900fa000488c801d001e000c93480391fbe49ac09781d5106a23648f78db3125e0a94004927303220c441c2401d801e000c000911900723f8c7ef926b0046499400e85b7005e1e843c68db31f1224bc41a8137043a086c152816f076e0c64a594023800249bc007814c803b000c1a0834d06960074939401b801e013c007923b003648e42db800f000648f4024801b247200c4921834d005a00bc03c80410aea44345938039235603740ce401b80ea006c0708fb9000601241a580470f3e03c4751843529062c8c02687eb0962170c2a585ed049606ac06d401b801e000c00280470092006c03992428037002491e401983fe000e00d8003000200640118037007648e4067804524860d3ca9e817123550066007801b000600040168019005648ec8f2922b01fe01441ec83b1292e09a4017923924860d041ae83690afe2c9c8d58dcb1f020a4423f818506ed00ee007801b000600040844037805600ec00d40198032008e007801b00ca000a00cc02b0036000c0008019006e48ac007801b00060b9c1e98005004609a442f88c5005e145c6434037803601a4001401980360064001402b801e053401b801b801e49ec015802f24360004930801b08ae432421981fd23864b9c60487b70a1e145c19c92808037486c005921b00024984031801a8057012c90d800b0456486c00092610ca20f44015403586060b14155401d803a47ba017c00f006a02bc0009267005e4a2403b92a0805f00bc94d808d01120a74944929f00de010c00492a100ce47e2021d2a1001e4a24037802f0016016c02b808b254a15fc02193fb1d1621fc23f92e311aa0014392404380ae4a24045806f005e002c02d8db3254a4a24037953b048e13bc95280572512022c03782dd0086386440c83cb03bd010e02b9289011601bc017800b00b61e7c952903d2616235c18880572512022c0af402f80ae49dc01792a1011201c4944402f800200bc01c803f00160164874402fa53e010c017800923f100be000802f24cd0236007929c80ff0bfc1b282aa80e30b2cadc86a7159e002c0b980d5022201c416b4043a5420224021928900ef035494f406f80ae49da021c05724ee0004021834b0132499a02cc4b724cd015e01a8002806700cc02c800f009f015c90740338066013a02cc059001e0196000923a80b3000402c923900d201940008035245601bc5b780e080df0dbca4b4065809203da02cc033088e013c03b4051801e02c2027c0070002431a019c00f00ae001c00780572196435406a90d2805710649414027880e07849c3824704464fcc0a2401d801204fa009c00f00ae2b3c16586a701aa30b418294a700fd003e00780010025003e00e800f24d90076142801c804304ec19f401d801e4ae200bc01d24d9004e91e800f80660a14007801300ca00ca009c05100260864013802b001e033401080170d660a747c481b906823d3a009c01308d219cc26384588027003c14e81b900b2009c009800f0d66008402780330596063c305806e80b300cc007839d022607e4ae383e8802f010c00b4051801e002c01580cd241d013e1f783f706fa4262020c00b011900ce007802b019a1acc322864b24dd00ae015802724c20a1493f402b80020714020800e804b0d940154021862e003e010800f0066022400784a48043003c019804f00420094028922c809f009c019800f24ee013c007809e809f013c007800b012e016404cc64b00b9018600681bd0179016600780330026009c045404f801e004c25b8015007e00cc017c06d2549003e009800f005e039402c8061002a013c14292c0809f0144027800b066601b2047d0d908661222036c64b02910186017800f00b2) (q (ReplayFast.packedGroup 5 0x4ac4002918d0006006c00080050012011c0058007003e0044009802f2572005495d864f04060c34350805d03da020c1a580fb020247fc0c9850f17ba457a00ac003008e1e3442f84bc8027001c0048017257a30e495c400b80360004002800b000f001c947400b8016006c00080050026473c001801b0002001400480471db24aea009c0030c9e002402391cf020e1e7c02e87d706820d2c8ff801303ba078401e8429002a5034aa180ed0aea0a7c0bf805f029d00562878519084a00ba009c0030012011c08382dd1bd203ac28c817f005e55f4194400b8036001400f4007800e434c0018013001605cc0048047002a00ac017401581964ae2009c00f2561002e0b592b880134aa400480712571002694792b90012002c00c8007002a00bc3288012803355dc003802f002b44b48698003001e00e457192b10a2e4aea009d12d0006025495e40098006193c9cb92bd069a002c896803900b9001600d800100260074001800f0012005401f8023005e004400c800d00520864002802725d600849738c090f6e143c28b802d28360092016c00325264afc0a493e1018d0086007800502f6004406a91d100d60364181803503be021c1ac80208053002c004811b0006008c008802f087e002400a803f00321e84013881b1f56081c03d824700522572004c00b0012000c25b83328013002c011802f25ce1edc97887e90f1a217c00680110032009c7d58c091e4611fc2878009005a193c0b9802586720092016c00f004600bc00c919108164ab489892bf01ce035407992928013506c0049191255a44c4901845d08b2055c2ba8469027a05fc7d240278046009a014c235047206f40ed81d70c9e00a4015c40b15c5009e219802e803b006c003801b0002007401390ca803b006c000800f003a436400293e121a90076007800300160074853402781aa4352011c02301aa093a011c0030ca216dc945800b0666008c0048149255d008e00185b700160ccc9458651010a47ea00cc00f254e0064001800f001a002c895928d00464adc00491fd00a60acca9792b28047000c007801d807200140a44019801e4a9c03892b28027006c000800f0026111c006800b0032506c00e82710046045c94840238006011c900858101f200bc1e492be803b003c00680190016111c13892b28033003c009801901aa4acc9609201001e000c22391eb008e107c40d8fed048e39740df95ef03be0c0c0158003008e580c8e84019800e004c006800b0032003c0f4844723d600748fe918b0a8e44aa00ec019000607a400e912503aa47d200ec00f003200741bf81e9088e16d48f58017005e10fc6fa81810866) (ReplayFast.packedGroup 0 0x6c006800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35477 : (runProg 6 (evenMask 217) (s35477,get4 s35477 0) p35477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116 h117 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s35477 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3464,Z6450,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1044,Z4954,(R (R (R Z7450 u34 34) u58 58) u98 98),Z1044⟩,⟨(R u96 Z1653 96),Z5331,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z5720,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3703,Z6600,(R Z322 u3 3)⟩,⟨(R u32 Z1218 32),Z5035,(R (R Z7650 u34 34) u98 98),(R u32 Z1218 32)⟩,⟨Z1978,Z5414,Z1978,Z1978⟩,⟨(R u119 Z2822 119),Z5849,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4737,Z6934,(R (R Z562 u67 67) u73 73)⟩,⟨Z1398,Z5127,Z1398,Z1398⟩,⟨Z2172,Z5508,Z2172,Z2172⟩,⟨Z3051,(R Z6092 u58 58),Z3051,Z3051⟩⟩,⟨⟨Z735,Z4832,(R (R Z7228 u34 34) u98 98),Z735⟩,⟨Z1518,Z5228,Z1518,Z1518⟩,⟨Z2313,Z5623,Z2313,Z2313⟩,⟨Z3260,Z6304,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3530,Z6490,(R u66 Z179 66)⟩,⟨(R Z1119 u54 54),Z4972,(R Z7505 u18 18),(R Z1119 u54 54)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5352,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2469 48),Z5751,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z365,Z3756,(R Z6704 u58 58),Z365⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5060,(R (R (R Z7738 u34 34) u58 58) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z5437,Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z5872,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z614,Z4757,Z6974,Z614⟩,⟨(R u32 Z1424 32),Z5145,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2211,Z5541,Z2211,Z2211⟩,⟨(R (R Z3127 u53 53) u57 57),Z6134,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z772,Z4875,Z7300,Z772⟩,⟨(R u96 Z1556 96),Z5256,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,Z5649,Z2336,Z2336⟩,⟨Z3325,Z6344,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3575,(R (R Z6535 u34 34) u98 98),(R u1 Z207 1)⟩,⟨Z1143,Z4992,(R (R (R Z7529 u18 18) u34 34) u98 98),Z1143⟩,⟨(R (R Z1868 u98 98) u116 116),Z5374,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2487 112),Z5779,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z459,Z3855,(R Z6799 u18 18),Z459⟩,⟨Z1335,Z5080,(R (R (R Z7767 u34 34) u58 58) u98 98),Z1335⟩,⟨(R u48 Z2050 48),Z5459,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,Z5982,Z2988,Z2988⟩⟩,⟨⟨(R Z644 u9 9),Z4785,Z7051,(R Z644 u9 9)⟩,⟨Z1466,Z5168,Z1466,Z1466⟩,⟨Z2238,Z5579,Z2238,Z2238⟩,⟨(R Z3156 u117 117),(R (R Z6195 u34 34) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u66 Z926 66),Z4909,Z7330,(R u66 Z926 66)⟩,⟨(R u32 Z1582 32),Z5275,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z5671,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3385,(R Z6368 u18 18),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3654,(R (R Z6561 u34 34) u98 98),(R u66 Z284 66)⟩,⟨Z1185,Z5014,(R (R Z7568 u34 34) u98 98),Z1185⟩,⟨Z1928,Z5394,Z1928,Z1928⟩,⟨(R u52 Z2646 52),Z5816,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z512,Z3875,Z6886,Z512⟩,⟨Z1369,Z5104,Z1369,Z1369⟩,⟨Z2110,Z5476,Z2110,Z2110⟩,⟨Z3029,Z6038,Z3029,Z3029⟩⟩,⟨⟨Z681,Z4805,(R (R (R Z7134 u34 34) u58 58) u98 98),Z681⟩,⟨Z1502,Z5189,Z1502,Z1502⟩,⟨(R u112 Z2273 112),Z5601,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3204,Z6258,Z3204,Z3204⟩⟩,⟨⟨Z989,Z4930,(R Z7396 u58 58),Z989⟩,⟨(R u32 Z1635 32),Z5305,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2390 112),Z5700,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3436,(R (R Z6410 u34 34) u98 98),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3500,(R (R Z6455 u34 34) u98 98),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4958,(R Z7487 u58 58),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5335,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z5733,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z335,Z3708,Z6624,Z335⟩,⟨(R u96 Z1232 96),Z5040,(R (R Z7688 u34 34) u98 98),(R u96 Z1232 96)⟩,⟨Z1999,Z5418,Z1999,Z1999⟩,⟨(R u119 Z2832 119),Z5856,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z579,Z4742,(R Z6946 u18 18),Z579⟩,⟨Z1403,Z5132,Z1403,Z1403⟩,⟨(R Z2186 u98 98),Z5514,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3082,Z6102,Z3082,Z3082⟩⟩,⟨⟨Z739,Z4843,(R (R Z7249 u34 34) u98 98),Z739⟩,⟨(R u32 Z1522 32),Z5236,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,Z5627,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6312 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3542,Z6498,(R u66 Z183 66)⟩,⟨Z1125,Z4978,(R Z7511 u18 18),Z1125⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z5764,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z377,Z3761,(R Z6734 u18 18),Z377⟩,⟨Z1293,Z5065,(R (R (R Z7743 u34 34) u54 54) u98 98),Z1293⟩,⟨(R u119 Z2022 119),Z5441,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2930 113),Z5951,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z620,Z4763,(R (R Z6993 u34 34) u98 98),Z620⟩,⟨(R u32 Z1431 32),Z5149,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,Z5547,Z2218,Z2218⟩,⟨Z3134,Z6144,Z3134,Z3134⟩⟩,⟨⟨Z777,Z4885,(R Z7309 u18 18),Z777⟩,⟨(R u96 Z1560 96),Z5262,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,Z5656,Z2340,Z2340⟩,⟨Z3331,(R Z6350 u18 18),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3614,(R (R Z6541 u34 34) u98 98),Z247⟩,⟨Z1149,Z4996,(R (R Z7534 u18 18) u54 54),Z1149⟩,⟨Z1873,Z5378,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2613 113) 119),Z5785,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z478,Z3860,(R (R Z6819 u34 34) u98 98),Z478⟩,⟨Z1341,Z5086,Z7796,Z1341⟩,⟨(R u112 Z2065 112),Z5464,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2996 u114 114),(R (R Z5990 u34 34) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z660,Z4791,(R (R Z7072 u34 34) u98 98),Z660⟩,⟨Z1482,Z5174,Z1482,Z1482⟩,⟨Z2242,Z5585,Z2242,Z2242⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6224 u58 58),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4914,(R (R Z7353 u34 34) u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1602 96),Z5287,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z5680,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R Z6374 u18 18),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z289,Z3668,(R (R Z6566 u34 34) u98 98),Z289⟩,⟨(R u119 Z1190 119),Z5019,(R (R Z7589 u34 34) u98 98),(R u119 Z1190 119)⟩,⟨Z1953,Z5398,Z1953,Z1953⟩,⟨Z2775,Z5826,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3879,Z6892,Z531⟩,⟨Z1376,Z5109,Z1376,Z1376⟩,⟨(R (R Z2133 u73 73) u97 97),Z5488,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3033,(R Z6048 u18 18),Z3033,Z3033⟩⟩,⟨⟨Z695,Z4809,Z7156,Z695⟩,⟨Z1506,Z5198,Z1506,Z1506⟩,⟨(R u112 Z2280 112),Z5607,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z6268,Z3208,Z3208⟩⟩,⟨⟨(R Z1010 u18 18),Z4936,(R Z7404 u18 18),(R Z1010 u18 18)⟩,⟨(R u32 Z1640 32),Z5312,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2404 48),Z5704,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3445,Z6416,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3506,Z6462,Z141⟩,⟨(R (R Z1090 u81 81) u117 117),Z4964,(R Z7492 u18 18),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5339,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z5741,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3716,Z6646,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1241 96),Z5045,(R (R (R Z7694 u34 34) u58 58) u98 98),(R u96 Z1241 96)⟩,⟨Z2007,Z5424,Z2007,Z2007⟩,⟨(R u119 (R Z2836 u117 117) 119),Z5862,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z588,Z4746,(R Z6951 u18 18),Z588⟩,⟨Z1408,Z5137,Z1408,Z1408⟩,⟨Z2192,Z5520,Z2192,Z2192⟩,⟨Z3101,(R Z6114 u18 18),Z3101,Z3101⟩⟩,⟨⟨Z749,Z4860,(R (R Z7255 u34 34) u98 98),Z749⟩,⟨(R u32 Z1532 32),Z5242,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,Z5633,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6319,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3557,Z6508,Z187⟩,⟨Z1130,Z4982,(R Z7515 u18 18),Z1130⟩,⟨Z1827,Z5362,Z1827,Z1827⟩,⟨(R u112 Z2478 112),Z5768,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z382,Z3823,Z6755,Z382⟩,⟨(R (R Z1306 u73 73) u81 81),Z5069,(R (R (R Z7749 u34 34) u54 54) u98 98),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z5447,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2937 113),Z5963,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z628,Z4772,(R (R Z6999 u34 34) u98 98),Z628⟩,⟨(R u96 Z1445 96),Z5153,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z5559,Z2226,Z2226⟩,⟨Z3141,Z6164,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4892,(R Z7313 u18 18),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1574 32),Z5266,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,Z5660,Z2344,Z2344⟩,⟨Z3339,(R Z6358 u18 18),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z261,Z3618,(R (R (R Z6549 u34 34) u54 54) u98 98),Z261⟩,⟨(R Z1172 u55 55),Z5003,(R Z7539 u18 18),(R Z1172 u55 55)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5382,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z5796,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,Z3866,(R (R Z6841 u34 34) u98 98),Z497⟩,⟨Z1351,Z5092,(R Z7816 u58 58),Z1351⟩,⟨(R u112 Z2073 112),Z5468,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,Z6002,Z3005,Z3005⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4796,(R (R Z7097 u34 34) u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨Z1486,Z5179,Z1486,Z1486⟩,⟨(R u48 Z2249 48),Z5590,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z6238 u18 18),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z967,Z4920,(R (R (R Z7359 u34 34) u58 58) u98 98),Z967⟩,⟨(R u96 Z1606 96),Z5296,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z5691,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3417,(R Z6396 u18 18),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z293,Z3677,Z6574,Z293⟩,⟨Z1195,Z5023,(R (R Z7595 u34 34) u98 98),Z1195⟩,⟨Z1970,Z5404,Z1970,Z1970⟩,⟨(R (R Z2782 u114 114) u117 117),Z5837,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3883,(R (R Z6907 u34 34) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨Z1385,Z5117,Z1385,Z1385⟩,⟨Z2140,Z5494,Z2140,Z2140⟩,⟨Z3041,(R (R Z6062 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨Z705,Z4813,Z7181,Z705⟩,⟨Z1510,Z5205,Z1510,Z1510⟩,⟨(R u112 Z2287 112),Z5611,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,Z6288,Z3234,Z3234⟩⟩,⟨⟨Z1023,Z4942,(R Z7418 u54 54),Z1023⟩,⟨(R u96 Z1645 96),Z5318,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z5710,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,Z6424,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3522,(R Z6476 u54 54),Z161⟩,⟨Z1095,Z4968,(R Z7501 u18 18),Z1095⟩,⟨Z1796,Z5345,Z1796,Z1796⟩,⟨(R u48 Z2463 48),Z5745,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z353,Z3733,(R Z6684 u54 54),Z353⟩,⟨(R u96 Z1247 96),Z5052,(R (R Z7724 u54 54) u58 58),(R u96 Z1247 96)⟩,⟨Z2014,Z5433,Z2014,Z2014⟩,⟨(R (R Z2864 u54 54) u55 55),Z5868,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z594,Z4752,(R (R Z6961 u34 34) u98 98),Z594⟩,⟨(R u32 Z1414 32),Z5141,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,Z5530,Z2204,Z2204⟩,⟨Z3108,Z6122,Z3108,Z3108⟩⟩,⟨⟨Z765,Z4865,Z7276,Z765⟩,⟨(R u96 Z1546 96),Z5251,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,Z5641,Z2332,Z2332⟩,⟨Z3320,(R Z6332 u54 54),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3564,Z6530,(R u1 Z200 1)⟩,⟨Z1139,Z4986,(R (R (R Z7523 u18 18) u34 34) u98 98),Z1139⟩,⟨Z1853,Z5369,Z1853,Z1853⟩,⟨(R u112 Z2482 112),Z5773,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z401,Z3831,(R (R Z6783 u34 34) u98 98),Z401⟩,⟨(R Z1328 u18 18),Z5075,(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),(R Z1328 u18 18)⟩,⟨(R u48 Z2041 48),Z5455,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z5973 u18 18),Z2978,Z2978⟩⟩,⟨⟨Z638,Z4777,Z7007,Z638⟩,⟨(R u96 Z1452 96),Z5160,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z5571,Z2231,Z2231⟩,⟨Z3150,Z6176,Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4905,(R (R Z7322 u34 34) u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5271,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,Z5667,Z2348,Z2348⟩,⟨Z3359,(R (R (R Z6363 u18 18) u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3644,(R (R (R Z6557 u34 34) u58 58) u98 98),(R Z268 u2 2)⟩,⟨(R u119 Z1178 119),Z5010,(R (R Z7549 u18 18) u58 58),(R u119 Z1178 119)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5389,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u52 (R u50 Z2642 50) 52),Z5805,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩⟩,⟨⟨(R u66 Z503 66),Z3871,(R (R Z6847 u34 34) u98 98),(R u66 Z503 66)⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨Z2084,Z5472,Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),Z6024,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z677,Z4800,(R (R Z7128 u34 34) u98 98),Z677⟩,⟨Z1498,Z5184,Z1498,Z1498⟩,⟨(R u48 Z2259 48),Z5597,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3193,Z6248,Z3193,Z3193⟩⟩,⟨⟨(R Z984 u81 81),Z4925,Z7368,(R Z984 u81 81)⟩,⟨(R u32 Z1628 32),Z5301,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z5695,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3430,Z6404,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z309,Z3686,(R Z6592 u58 58),Z309⟩,⟨(R u32 Z1209 32),Z5029,(R (R Z7644 u34 34) u98 98),(R u32 Z1209 32)⟩,⟨Z1974,Z5408,Z1974,Z1974⟩,⟨(R u119 Z2818 119),Z5842,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z557,Z4733,Z6920,Z557⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨(R Z2159 u58 58),Z5501,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3047,Z6070,Z3047,Z3047⟩⟩,⟨⟨Z720,Z4819,(R (R (R Z7205 u18 18) u34 34) u98 98),Z720⟩,⟨Z1514,Z5217,Z1514,Z1514⟩,⟨Z2305,Z5617,Z2305,Z2305⟩,⟨Z3249,(R Z6296 u18 18),Z3249,Z3249⟩⟩,⟨⟨(R Z1039 u116 116),Z4946,(R (R Z7444 u34 34) u98 98),(R Z1039 u116 116)⟩,⟨(R u96 Z1649 96),Z5326,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z5714,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3458,Z6442,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3465,Z6452,(R u66 (R u65 Z62 65) 66)⟩,⟨(R Z1063 u17 17),Z4955,(R (R Z7451 u34 34) u98 98),(R Z1063 u17 17)⟩,⟨(R u96 Z1654 96),Z5332,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z5725,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3704,Z6604,(R Z323 u3 3)⟩,⟨(R u32 Z1219 32),Z5036,(R (R Z7651 u34 34) u98 98),(R u32 Z1219 32)⟩,⟨Z1988,Z5415,Z1988,Z1988⟩,⟨(R u119 Z2823 119),Z5852,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4738,(R (R Z6936 u34 34) u98 98),(R (R Z564 u67 67) u73 73)⟩,⟨Z1400,Z5128,Z1400,Z1400⟩,⟨(R Z2183 u98 98),Z5511,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3052,Z6094,Z3052,Z3052⟩⟩,⟨⟨Z736,Z4833,(R (R Z7238 u34 34) u98 98),Z736⟩,⟨Z1519,Z5230,Z1519,Z1519⟩,⟨Z2314,Z5624,Z2314,Z2314⟩,⟨Z3264,Z6306,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3531,Z6492,(R u66 Z180 66)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4973,(R (R Z7507 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5353,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),Z5754,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z366,Z3758,(R Z6708 u58 58),Z366⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5061,(R (R Z7739 u34 34) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2019 119),Z5438,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2924 113),Z5883,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z616,Z4758,(R Z6979 u58 58),Z616⟩,⟨(R u32 Z1425 32),Z5146,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,Z5542,Z2212,Z2212⟩,⟨(R (R Z3130 u53 53) u57 57),Z6136,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z773,Z4876,Z7305,Z773⟩,⟨(R u96 Z1557 96),Z5259,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,Z5652,Z2337,Z2337⟩,⟨Z3326,Z6346,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3579,(R (R Z6536 u34 34) u98 98),(R u1 Z211 1)⟩,⟨Z1145,Z4993,(R (R (R Z7530 u18 18) u34 34) u98 98),Z1145⟩,⟨(R Z1869 u116 116),Z5375,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2512 113),Z5780,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z471,Z3856,(R Z6804 u18 18),Z471⟩,⟨Z1337,Z5081,(R (R Z7768 u34 34) u98 98),Z1337⟩,⟨(R u112 Z2058 112),Z5460,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,Z5986,Z2991,Z2991⟩⟩,⟨⟨Z647,Z4786,Z7053,Z647⟩,⟨Z1473,Z5170,Z1473,Z1473⟩,⟨Z2239,Z5581,Z2239,Z2239⟩,⟨(R Z3157 u117 117),Z6198,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4910,(R (R Z7333 u34 34) u98 98),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1599 96),Z5277,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z5673,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3388,(R Z6370 u18 18),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3656,(R (R Z6562 u34 34) u98 98),(R u66 Z285 66)⟩,⟨Z1186,Z5015,Z7570,Z1186⟩,⟨(R (R Z1945 u34 34) u54 54),Z5395,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u52 Z2647 52),Z5817,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z518,Z3876,(R Z6887 u18 18),Z518⟩,⟨Z1371,Z5106,Z1371,Z1371⟩,⟨Z2121,Z5480,Z2121,Z2121⟩,⟨Z3030,Z6042,Z3030,Z3030⟩⟩,⟨⟨Z692,Z4806,(R (R Z7135 u34 34) u98 98),Z692⟩,⟨Z1503,Z5191,Z1503,Z1503⟩,⟨(R u112 Z2274 112),Z5602,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3205,Z6260,Z3205,Z3205⟩⟩,⟨⟨Z995,Z4931,(R Z7399 u18 18),Z995⟩,⟨(R u32 Z1636 32),Z5306,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,Z5701,Z2401,Z2401⟩,⟨Z3437,(R (R Z6411 u34 34) u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3501,(R (R Z6456 u34 34) u98 98),(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4959,(R Z7489 u18 18),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u96 Z1658 96),Z5336,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z5736,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z336,Z3710,Z6628,Z336⟩,⟨(R u96 Z1235 96),Z5041,(R (R Z7689 u34 34) u98 98),(R u96 Z1235 96)⟩,⟨(R Z2001 u55 55),Z5421,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2833 119),Z5857,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z580,Z4743,(R Z6947 u18 18),Z580⟩,⟨Z1404,Z5133,Z1404,Z1404⟩,⟨(R Z2187 u98 98),Z5515,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3094,Z6106,Z3094,Z3094⟩⟩,⟨⟨Z740,Z4852,(R (R Z7250 u34 34) u98 98),Z740⟩,⟨(R u32 Z1523 32),Z5238,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2320,Z5630,Z2320,Z2320⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6314,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3543,Z6500,Z184⟩,⟨Z1126,Z4979,(R (R (R Z7512 u18 18) u34 34) u98 98),Z1126⟩,⟨(R u52 Z1824 52),Z5359,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u112 Z2475 112),Z5765,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z378,Z3762,(R (R Z6738 u34 34) u98 98),Z378⟩,⟨(R (R Z1301 u73 73) u81 81),Z5066,(R (R (R Z7745 u34 34) u58 58) u98 98),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u119 Z2023 119),Z5442,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2933 113),Z5954,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z621,Z4767,(R (R Z6994 u34 34) u98 98),Z621⟩,⟨(R u32 Z1432 32),Z5150,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,Z5548,Z2219,Z2219⟩,⟨Z3135,(R Z6152 u54 54),Z3135,Z3135⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4887,(R (R (R Z7310 u18 18) u34 34) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1561 96),Z5263,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,Z5657,Z2341,Z2341⟩,⟨Z3333,(R Z6352 u18 18),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z249,Z3615,(R (R Z6542 u34 34) u98 98),Z249⟩,⟨Z1159,Z4997,(R (R Z7536 u18 18) u58 58),Z1159⟩,⟨(R Z1893 u33 33),Z5379,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z5786,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3861,(R (R Z6829 u34 34) u98 98),(R (R Z480 u2 2) u9 9)⟩,⟨Z1342,Z5089,(R Z7800 u58 58),Z1342⟩,⟨(R u112 Z2067 112),Z5465,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2997 u114 114),(R (R Z5992 u34 34) u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4792,(R Z7083 u18 18),(R (R Z665 u69 69) u73 73)⟩,⟨Z1483,Z5176,Z1483,Z1483⟩,⟨(R u48 Z2243 48),Z5587,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3180 u54 54) u58 58),Z6230,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4915,(R (R Z7354 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1603 96),Z5290,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z5681,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,(R Z6376 u18 18),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3670,(R (R Z6568 u34 34) u98 98),(R u66 Z290 66)⟩,⟨Z1191,Z5020,(R (R Z7590 u34 34) u98 98),Z1191⟩,⟨Z1958,Z5401,Z1958,Z1958⟩,⟨Z2776,Z5832,Z2776,Z2776⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3880,Z6893,(R (R Z533 u3 3) u9 9)⟩,⟨Z1378,Z5113,Z1378,Z1378⟩,⟨(R (R Z2134 u73 73) u97 97),Z5489,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3034,Z6050,Z3034,Z3034⟩⟩,⟨⟨Z697,Z4810,Z7177,Z697⟩,⟨Z1507,Z5199,Z1507,Z1507⟩,⟨(R u112 Z2281 112),Z5608,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3210,(R Z6274 u54 54),Z3210,Z3210⟩⟩,⟨⟨Z1016,Z4938,(R Z7410 u18 18),Z1016⟩,⟨(R u32 Z1642 32),Z5313,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z5705,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3446,Z6418,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3510,Z6464,Z158⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z4965,(R (R Z7496 u18 18) u54 54),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5342,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z5742,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3719,Z6648,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z5046,(R (R Z7695 u34 34) u98 98),(R u96 Z1242 96)⟩,⟨(R u119 Z2009 119),Z5430,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z5863,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z590,Z4749,(R Z6952 u18 18),Z590⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2199,Z5521,Z2199,Z2199⟩,⟨(R Z3103 u116 116),(R Z6116 u18 18),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z761,Z4861,(R (R Z7256 u34 34) u98 98),Z761⟩,⟨(R u32 Z1533 32),Z5247,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,Z5636,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6320,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3559,(R Z6516 u54 54),(R Z192 u67 67)⟩,⟨Z1131,Z4983,(R Z7520 u18 18),Z1131⟩,⟨(R u52 Z1828 52),Z5363,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u112 Z2479 112),Z5769,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z383,Z3826,Z6762,Z383⟩,⟨Z1307,Z5070,(R (R (R Z7751 u34 34) u58 58) u98 98),Z1307⟩,⟨(R u48 Z2035 48),Z5449,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2939 113),Z5964,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z632,Z4773,(R (R Z7000 u34 34) u98 98),Z632⟩,⟨(R u96 Z1446 96),Z5155,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z5566,Z2228,Z2228⟩,⟨Z3143,Z6166,Z3143,Z3143⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4899,(R (R Z7317 u18 18) u58 58),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),Z5267,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,Z5661,Z2345,Z2345⟩,⟨Z3341,(R Z6360 u18 18),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z262,Z3619,(R (R (R Z6550 u34 34) u54 54) u98 98),Z262⟩,⟨(R Z1173 u55 55),Z5005,(R (R Z7543 u18 18) u58 58),(R Z1173 u55 55)⟩,⟨Z1899,Z5383,Z1899,Z1899⟩,⟨(R u52 (R u50 Z2639 50) 52),Z5797,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩⟩,⟨⟨(R u66 Z499 66),Z3868,(R (R (R Z6843 u34 34) u54 54) u98 98),(R u66 Z499 66)⟩,⟨Z1352,Z5093,(R Z7830 u58 58),Z1352⟩,⟨(R u112 Z2074 112),Z5469,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R Z6018 u58 58),Z3006,Z3006⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4797,(R (R Z7108 u34 34) u98 98),(R (R Z670 u69 69) u73 73)⟩,⟨Z1489,Z5181,Z1489,Z1489⟩,⟨(R u48 Z2253 48),Z5591,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3189,Z6242,Z3189,Z3189⟩⟩,⟨⟨Z971,Z4921,(R (R Z7360 u34 34) u98 98),Z971⟩,⟨(R u96 Z1607 96),Z5297,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),Z5692,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3424,(R Z6398 u18 18),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3679,Z6576,(R Z297 u69 69)⟩,⟨Z1201,Z5024,(R (R Z7596 u34 34) u98 98),Z1201⟩,⟨(R Z1971 u98 98),Z5405,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2783 u114 114) u117 117),Z5838,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z544,Z3884,Z6915,Z544⟩,⟨Z1388,Z5118,Z1388,Z1388⟩,⟨Z2143,Z5497,Z2143,Z2143⟩,⟨Z3044,(R (R Z6063 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨Z706,Z4816,Z7186,Z706⟩,⟨Z1511,Z5209,Z1511,Z1511⟩,⟨Z2292,Z5612,Z2292,Z2292⟩,⟨(R Z3235 u55 55),Z6290,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1036,Z4943,(R (R Z7424 u34 34) u98 98),Z1036⟩,⟨(R u96 Z1646 96),Z5319,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),Z5711,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3454,(R Z6432 u54 54),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3524,(R Z6484 u58 58),(R (R Z164 u2 2) u3 3)⟩,⟨Z1098,Z4969,(R (R (R Z7502 u18 18) u34 34) u98 98),Z1098⟩,⟨Z1797,Z5346,Z1797,Z1797⟩,⟨(R u48 Z2464 48),Z5746,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z354,Z3735,(R Z6686 u54 54),Z354⟩,⟨Z1250,Z5053,(R (R Z7733 u34 34) u98 98),Z1250⟩,⟨(R u119 Z2015 119),Z5434,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2869 119),Z5869,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z599,Z4754,Z6963,Z599⟩,⟨(R u32 Z1418 32),Z5142,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2205,Z5535,Z2205,Z2205⟩,⟨Z3109,Z6124,Z3109,Z3109⟩⟩,⟨⟨Z767,Z4866,Z7277,Z767⟩,⟨(R u96 Z1547 96),Z5252,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,Z5642,Z2333,Z2333⟩,⟨Z3321,(R Z6338 u58 58),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3566,Z6532,(R u1 Z201 1)⟩,⟨Z1140,Z4989,(R (R (R Z7524 u18 18) u34 34) u98 98),Z1140⟩,⟨(R (R Z1865 u98 98) u116 116),Z5370,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2483 112),Z5775,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z403,Z3832,(R Z6794 u18 18),Z403⟩,⟨(R (R Z1329 u18 18) u58 58),Z5077,(R (R (R Z7761 u34 34) u54 54) u98 98),(R (R Z1329 u18 18) u58 58)⟩,⟨(R u48 Z2045 48),Z5456,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2979,(R Z5974 u18 18),Z2979,Z2979⟩⟩,⟨⟨(R Z639 u9 9),Z4779,(R Z7013 u58 58),(R Z639 u9 9)⟩,⟨(R u96 Z1456 96),Z5163,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,Z5574,Z2235,Z2235⟩,⟨(R Z3152 u117 117),Z6182,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z920,Z4906,Z7323,Z920⟩,⟨(R u32 Z1579 32),Z5272,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z5668,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3372,(R (R (R Z6364 u18 18) u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3647,(R (R (R Z6558 u34 34) u58 58) u98 98),(R Z269 u2 2)⟩,⟨Z1180,Z5011,(R Z7550 u18 18),Z1180⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5390,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u52 (R u50 Z2643 50) 52),Z5809,(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩⟩,⟨⟨Z504,Z3872,(R Z6851 u54 54),Z504⟩,⟨Z1359,Z5100,Z1359,Z1359⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5473,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6026,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z678,Z4802,(R (R Z7129 u34 34) u98 98),Z678⟩,⟨Z1499,Z5185,Z1499,Z1499⟩,⟨(R u48 Z2260 48),Z5598,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3201,Z6250,Z3201,Z3201⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4926,(R Z7374 u58 58),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1629 32),Z5302,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z5696,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,Z6406,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z310,Z3688,Z6594,Z310⟩,⟨(R u32 Z1210 32),Z5030,(R (R Z7645 u34 34) u98 98),(R u32 Z1210 32)⟩,⟨(R Z1975 u98 98),Z5409,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u119 Z2819 119),Z5845,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4734,(R (R Z6922 u34 34) u98 98),(R (R Z559 u67 67) u73 73)⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨(R (R Z2162 u34 34) u58 58),Z5502,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3048,Z6074,Z3048,Z3048⟩⟩,⟨⟨Z721,Z4828,(R Z7207 u18 18),Z721⟩,⟨Z1515,Z5220,Z1515,Z1515⟩,⟨Z2306,Z5618,Z2306,Z2306⟩,⟨Z3250,Z6298,Z3250,Z3250⟩⟩,⟨⟨(R Z1040 u116 116),Z4951,(R (R Z7445 u34 34) u98 98),(R Z1040 u116 116)⟩,⟨(R u96 Z1650 96),Z5327,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z5715,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3460,Z6444,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3467,(R (R Z6453 u34 34) u98 98),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4956,(R (R Z7452 u34 34) u98 98),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1655 96),Z5333,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z5729,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3706,(R Z6612 u54 54),(R Z326 u3 3)⟩,⟨(R u32 Z1221 32),Z5037,Z7652,(R u32 Z1221 32)⟩,⟨Z1990,Z5416,Z1990,Z1990⟩,⟨(R u119 Z2830 119),Z5854,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z565,Z4740,Z6939,Z565⟩,⟨Z1401,Z5129,Z1401,Z1401⟩,⟨(R Z2184 u98 98),Z5512,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3075 u58 58),Z6098,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z737,Z4837,Z7241,Z737⟩,⟨(R u32 Z1520 32),Z5233,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z5625,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6308,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3533,(R (R Z6494 u34 34) u98 98),(R u66 Z181 66)⟩,⟨Z1122,Z4974,(R (R Z7509 u18 18) u58 58),Z1122⟩,⟨(R (R Z1815 u67 67) u97 97),Z5354,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),Z5760,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z372,Z3759,Z6712,Z372⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5062,(R (R Z7740 u34 34) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),Z5439,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2927 113),Z5887,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z617,Z4760,(R (R Z6982 u34 34) u98 98),Z617⟩,⟨(R u32 Z1426 32),Z5147,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,Z5543,Z2214,Z2214⟩,⟨(R (R Z3131 u53 53) u57 57),Z6138,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z774,Z4883,(R Z7307 u18 18),Z774⟩,⟨(R u96 Z1558 96),Z5260,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z5653,Z2338,Z2338⟩,⟨Z3327,Z6348,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3596,(R (R Z6538 u34 34) u98 98),(R u1 Z212 1)⟩,⟨Z1147,Z4994,(R Z7531 u18 18),Z1147⟩,⟨(R (R Z1870 u98 98) u116 116),Z5376,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z5781,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩⟩,⟨⟨Z472,Z3857,(R Z6805 u18 18),Z472⟩,⟨Z1338,Z5082,(R Z7779 u58 58),Z1338⟩,⟨(R u112 Z2061 112),Z5462,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2993 u114 114),Z5988,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z648,Z4788,(R (R Z7058 u34 34) u98 98),Z648⟩,⟨Z1476,Z5172,Z1476,Z1476⟩,⟨Z2240,Z5582,Z2240,Z2240⟩,⟨Z3158,Z6202,Z3158,Z3158⟩⟩,⟨⟨Z936,Z4911,(R (R Z7343 u34 34) u98 98),Z936⟩,⟨(R u96 Z1600 96),Z5280,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z5678,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3392,(R Z6372 u18 18),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3663,(R (R Z6564 u34 34) u98 98),(R u66 Z286 66)⟩,⟨(R u119 Z1187 119),Z5016,(R (R Z7578 u34 34) u98 98),(R u119 Z1187 119)⟩,⟨(R Z1948 u54 54),Z5396,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u52 Z2648 52),Z5819,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z519,Z3877,Z6889,Z519⟩,⟨Z1374,Z5107,Z1374,Z1374⟩,⟨(R Z2130 u97 97),Z5481,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3031,Z6044,Z3031,Z3031⟩⟩,⟨⟨Z693,Z4807,(R (R Z7136 u34 34) u98 98),Z693⟩,⟨Z1504,Z5192,Z1504,Z1504⟩,⟨(R u112 Z2275 112),Z5603,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3206,Z6262,Z3206,Z3206⟩⟩,⟨⟨Z997,Z4932,(R (R (R Z7401 u18 18) u34 34) u98 98),Z997⟩,⟨(R u32 Z1637 32),Z5309,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2402 48),Z5702,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,(R (R Z6412 u34 34) u98 98),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3503,Z6458,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1070,Z4960,(R Z7490 u18 18),Z1070⟩,⟨Z1765,Z5337,Z1765,Z1765⟩,⟨Z2453,Z5737,Z2453,Z2453⟩⟩,⟨⟨Z346,Z3713,(R Z6636 u54 54),Z346⟩,⟨(R u96 Z1236 96),Z5042,(R (R Z7690 u34 34) u98 98),(R u96 Z1236 96)⟩,⟨(R Z2002 u55 55),Z5422,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z5858,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z581,Z4744,(R (R (R Z6949 u18 18) u34 34) u98 98),Z581⟩,⟨Z1406,Z5135,Z1406,Z1406⟩,⟨(R Z2188 u98 98),Z5516,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3099 u116 116),Z6110,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z747,Z4854,(R (R (R Z7252 u34 34) u54 54) u98 98),Z747⟩,⟨(R u32 Z1530 32),Z5240,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2326,Z5631,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6316,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3553,Z6502,Z185⟩,⟨Z1127,Z4980,(R Z7513 u18 18),Z1127⟩,⟨Z1825,Z5360,Z1825,Z1825⟩,⟨(R u112 Z2476 112),Z5766,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z379,Z3763,(R Z6750 u18 18),Z379⟩,⟨(R (R Z1304 u73 73) u81 81),Z5067,(R (R Z7746 u34 34) u98 98),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2025,Z5444,Z2025,Z2025⟩,⟨(R u113 Z2934 113),Z5958,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z622,Z4768,(R (R (R Z6996 u34 34) u54 54) u98 98),Z622⟩,⟨(R u96 Z1440 96),Z5151,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2224,Z5550,Z2224,Z2224⟩,⟨Z3137,(R Z6158 u58 58),Z3137,Z3137⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4888,(R Z7311 u18 18),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1572,Z5264,Z1572,Z1572⟩,⟨Z2342,Z5658,Z2342,Z2342⟩,⟨Z3335,(R Z6356 u18 18),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z251,Z3616,(R (R Z6543 u34 34) u98 98),Z251⟩,⟨Z1160,Z5000,(R Z7537 u18 18),Z1160⟩,⟨(R (R Z1894 u33 33) u53 53),Z5380,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),Z5787,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3863,(R (R Z6839 u34 34) u98 98),(R (R Z484 u2 2) u9 9)⟩,⟨Z1343,Z5090,(R Z7810 u54 54),Z1343⟩,⟨(R u112 Z2070 112),Z5466,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2998 u114 114),Z5994,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4793,(R (R (R Z7085 u18 18) u34 34) u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨Z1484,Z5177,Z1484,Z1484⟩,⟨(R u48 Z2247 48),Z5588,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3181 u58 58),Z6234,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4916,(R (R Z7355 u34 34) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1604 96),Z5292,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z5685,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R (R Z6384 u18 18) u54 54),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3672,Z6570,(R u66 Z291 66)⟩,⟨(R u119 Z1192 119),Z5021,(R (R (R Z7592 u34 34) u54 54) u98 98),(R u119 Z1192 119)⟩,⟨Z1960,Z5402,Z1960,Z1960⟩,⟨Z2780,Z5833,Z2780,Z2780⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3881,(R Z6898 u58 58),(R (R Z534 u3 3) u9 9)⟩,⟨Z1380,Z5115,Z1380,Z1380⟩,⟨(R (R Z2135 u73 73) u97 97),Z5492,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3035,Z6054,Z3035,Z3035⟩⟩,⟨⟨Z702,Z4811,(R (R Z7178 u34 34) u98 98),Z702⟩,⟨Z1508,Z5201,Z1508,Z1508⟩,⟨(R u112 Z2285 112),Z5609,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R Z6276 u54 54),Z3211,Z3211⟩⟩,⟨⟨Z1017,Z4939,Z7411,Z1017⟩,⟨(R u96 Z1643 96),Z5314,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),Z5706,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3447,Z6420,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3519,Z6466,Z159⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z4966,(R (R Z7498 u18 18) u58 58),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5343,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2459 48),Z5743,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3721,Z6652,(R Z350 u69 69)⟩,⟨(R u96 Z1244 96),Z5049,(R (R Z7696 u34 34) u98 98),(R u96 Z1244 96)⟩,⟨Z2010,Z5431,Z2010,Z2010⟩,⟨(R u119 (R Z2839 u117 117) 119),Z5864,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z591,Z4750,(R Z6957 u18 18),Z591⟩,⟨Z1411,Z5139,Z1411,Z1411⟩,⟨Z2201,Z5526,Z2201,Z2201⟩,⟨(R Z3104 u116 116),Z6118,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z762,Z4862,Z7258,Z762⟩,⟨(R u32 Z1534 32),Z5248,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,Z5637,Z2330,Z2330⟩,⟨Z3317,Z6322,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3560,Z6526,(R u1 Z195 1)⟩,⟨Z1134,Z4984,(R Z7521 u18 18),Z1134⟩,⟨(R Z1840 u34 34),Z5365,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2480 112),Z5770,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z386,Z3829,(R Z6765 u18 18),Z386⟩,⟨Z1310,Z5071,(R (R Z7752 u34 34) u98 98),Z1310⟩,⟨(R u48 Z2038 48),Z5453,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2973,Z5966,Z2973,Z2973⟩⟩,⟨⟨Z633,Z4774,Z7001,Z633⟩,⟨(R u96 Z1450 96),Z5156,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z5567,Z2229,Z2229⟩,⟨Z3144,Z6168,Z3144,Z3144⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4900,(R Z7318 u18 18),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),Z5269,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,Z5665,Z2346,Z2346⟩,⟨Z3351,(R (R (R Z6361 u18 18) u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z263,Z3620,(R (R (R Z6551 u34 34) u54 54) u98 98),Z263⟩,⟨Z1175,Z5006,(R Z7544 u18 18),Z1175⟩,⟨(R (R Z1918 u97 97) u117 117),Z5384,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u52 (R u50 Z2640 50) 52),Z5800,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩⟩,⟨⟨(R u66 Z500 66),Z3869,(R (R (R Z6845 u34 34) u58 58) u98 98),(R u66 Z500 66)⟩,⟨Z1353,Z5095,Z1353,Z1353⟩,⟨(R u112 Z2076 112),Z5470,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R Z6020 u58 58),Z3009,Z3009⟩⟩,⟨⟨Z671,Z4798,Z7110,Z671⟩,⟨Z1490,Z5182,Z1490,Z1490⟩,⟨(R u48 Z2254 48),Z5592,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,Z6244,Z3191,Z3191⟩⟩,⟨⟨Z980,Z4923,(R (R Z7361 u34 34) u98 98),Z980⟩,⟨(R u96 Z1608 96),Z5298,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),Z5693,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3425,(R Z6400 u18 18),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z300,Z3680,(R Z6584 u54 54),Z300⟩,⟨(R u32 Z1203 32),Z5027,(R (R Z7633 u34 34) u98 98),(R u32 Z1203 32)⟩,⟨(R Z1972 u98 98),Z5406,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2785 u114 114) u117 117),Z5839,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z545,Z3885,(R Z6918 u18 18),Z545⟩,⟨Z1389,Z5119,Z1389,Z1389⟩,⟨(R (R Z2157 u34 34) u58 58),Z5498,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z3045,(R (R Z6064 u34 34) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z707,Z4817,(R (R Z7192 u34 34) u98 98),Z707⟩,⟨Z1512,Z5211,Z1512,Z1512⟩,⟨Z2295,Z5615,Z2295,Z2295⟩,⟨(R Z3236 u55 55),Z6292,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z1037 u116 116),Z4944,(R (R Z7434 u34 34) u98 98),(R Z1037 u116 116)⟩,⟨(R u96 Z1647 96),Z5320,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z5712,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3455,(R Z6438 u58 58),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3525,Z6486,(R (R Z165 u2 2) u3 3)⟩,⟨Z1103,Z4970,(R Z7503 u18 18),Z1103⟩,⟨Z1808,Z5347,Z1808,Z1808⟩,⟨(R u48 Z2465 48),Z5747,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z356,Z3739,(R Z6688 u54 54),Z356⟩,⟨Z1254,Z5056,(R (R Z7734 u34 34) u98 98),Z1254⟩,⟨Z2016,Z5435,Z2016,Z2016⟩,⟨(R u119 Z2870 119),Z5870,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z600,Z4755,(R (R Z6972 u34 34) u98 98),Z600⟩,⟨(R u32 Z1419 32),Z5143,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨Z3115,(R (R Z6130 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z768,Z4867,Z7295,Z768⟩,⟨(R u96 Z1548 96),Z5253,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z5645,Z2334,Z2334⟩,⟨Z3322,(R Z6340 u58 58),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3569,(R (R Z6533 u34 34) u98 98),(R u1 Z205 1)⟩,⟨Z1141,Z4990,(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),Z1141⟩,⟨(R Z1866 u98 98),Z5372,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2484 112),Z5776,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z404,Z3852,(R (R (R Z6796 u18 18) u34 34) u98 98),Z404⟩,⟨(R Z1330 u58 58),Z5078,(R (R (R Z7762 u34 34) u54 54) u98 98),(R Z1330 u58 58)⟩,⟨(R u48 Z2047 48),Z5457,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,Z5978,Z2984,Z2984⟩⟩,⟨⟨(R Z640 u9 9),Z4782,(R Z7029 u54 54),(R Z640 u9 9)⟩,⟨(R u96 Z1457 96),Z5164,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2236,Z5575,Z2236,Z2236⟩,⟨(R Z3153 u117 117),Z6190,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u66 Z921 66),Z4907,Z7325,(R u66 Z921 66)⟩,⟨(R u32 Z1580 32),Z5273,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z5669,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3375,(R Z6365 u18 18),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3649,(R (R (R Z6559 u34 34) u58 58) u98 98),(R Z270 u2 2)⟩,⟨(R u119 Z1181 119),Z5012,(R Z7551 u18 18),(R u119 Z1181 119)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5391,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u52 (R u50 Z2644 50) 52),Z5813,(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩⟩,⟨⟨(R u66 Z505 66),Z3873,(R Z6866 u58 58),(R u66 Z505 66)⟩,⟨Z1360,Z5101,Z1360,Z1360⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5474,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3026,Z6030,Z3026,Z3026⟩⟩,⟨⟨Z679,Z4803,(R (R Z7130 u34 34) u98 98),Z679⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨(R u48 Z2261 48),Z5599,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3202,Z6252,Z3202,Z3202⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4927,(R Z7380 u58 58),(R (R Z986 u67 67) u81 81)⟩,⟨(R u32 Z1630 32),Z5303,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2388 112),Z5697,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z6408,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z320,Z3699,Z6596,Z320⟩,⟨(R u32 Z1212 32),Z5032,(R (R (R Z7647 u34 34) u54 54) u98 98),(R u32 Z1212 32)⟩,⟨(R Z1976 u98 98),Z5412,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u119 Z2820 119),Z5846,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4735,Z6925,(R (R Z560 u67 67) u73 73)⟩,⟨Z1396,Z5125,Z1396,Z1396⟩,⟨Z2165,Z5503,Z2165,Z2165⟩,⟨Z3049,Z6076,Z3049,Z3049⟩⟩,⟨⟨Z723,Z4829,(R Z7208 u18 18),Z723⟩,⟨Z1516,Z5224,Z1516,Z1516⟩,⟨Z2311,Z5619,Z2311,Z2311⟩,⟨(R u119 Z3251 119),Z6300,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z1041 u116 116),Z4952,(R (R Z7446 u34 34) u98 98),(R Z1041 u116 116)⟩,⟨(R u96 Z1651 96),Z5328,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z5718,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3462,Z6446,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3498,(R (R Z6454 u34 34) u98 98),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4957,Z7472,(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1656 96),Z5334,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z5732,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z334,Z3707,(R Z6620 u58 58),Z334⟩,⟨(R u96 Z1229 96),Z5038,Z7672,(R u96 Z1229 96)⟩,⟨(R Z1998 u55 55),Z5417,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2831 119),Z5855,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z567,Z4741,(R Z6943 u58 58),Z567⟩,⟨Z1402,Z5131,Z1402,Z1402⟩,⟨Z2185,Z5513,Z2185,Z2185⟩,⟨Z3081,Z6100,Z3081,Z3081⟩⟩,⟨⟨Z738,Z4839,(R (R Z7248 u34 34) u98 98),Z738⟩,⟨(R u32 Z1521 32),Z5235,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,Z5626,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6310 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3536,(R (R Z6496 u34 34) u98 98),(R u66 Z182 66)⟩,⟨Z1124,Z4977,(R Z7510 u18 18),Z1124⟩,⟨(R (R Z1817 u67 67) u97 97),Z5356,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),Z5761,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z375,Z3760,(R (R Z6721 u34 34) u98 98),Z375⟩,⟨Z1281,Z5063,(R (R Z7741 u34 34) u98 98),Z1281⟩,⟨Z2021,Z5440,Z2021,Z2021⟩,⟨(R u113 Z2928 113),Z5946,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4761,(R (R Z6992 u34 34) u98 98),Z618⟩,⟨(R u32 Z1430 32),Z5148,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,Z5544,Z2217,Z2217⟩,⟨Z3132,Z6142,Z3132,Z3132⟩⟩,⟨⟨Z775,Z4884,(R Z7308 u18 18),Z775⟩,⟨(R u96 Z1559 96),Z5261,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z5654,Z2339,Z2339⟩,⟨Z3328,(R Z6349 u18 18),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3613,(R (R Z6540 u34 34) u98 98),(R u1 Z213 1)⟩,⟨Z1148,Z4995,(R Z7532 u18 18),Z1148⟩,⟨Z1871,Z5377,Z1871,Z1871⟩,⟨(R u119 (R u113 Z2612 113) 119),Z5784,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z475,Z3859,(R (R Z6808 u34 34) u98 98),Z475⟩,⟨Z1340,Z5083,Z7780,Z1340⟩,⟨(R u112 Z2064 112),Z5463,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2994 u114 114),(R (R Z5989 u34 34) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z654,Z4789,Z7070,Z654⟩,⟨Z1477,Z5173,Z1477,Z1477⟩,⟨Z2241,Z5583,Z2241,Z2241⟩,⟨Z3168,Z6206,Z3168,Z3168⟩⟩,⟨⟨Z941,Z4912,Z7352,Z941⟩,⟨(R u96 Z1601 96),Z5286,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z5679,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3393,(R Z6373 u18 18),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z288,Z3665,(R (R Z6565 u34 34) u98 98),Z288⟩,⟨Z1188,Z5017,(R (R Z7588 u34 34) u98 98),Z1188⟩,⟨(R (R Z1950 u34 34) u54 54),Z5397,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2774,Z5822,Z2774,Z2774⟩⟩,⟨⟨Z522,Z3878,(R (R Z6891 u34 34) u98 98),Z522⟩,⟨Z1375,Z5108,Z1375,Z1375⟩,⟨(R (R Z2131 u73 73) u97 97),Z5483,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3032,(R Z6046 u18 18),Z3032,Z3032⟩⟩,⟨⟨Z694,Z4808,Z7143,Z694⟩,⟨Z1505,Z5194,Z1505,Z1505⟩,⟨(R u112 Z2279 112),Z5606,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z6266,Z3207,Z3207⟩⟩,⟨⟨(R u52 Z999 52),Z4935,(R Z7403 u18 18),(R u52 Z999 52)⟩,⟨(R u32 Z1638 32),Z5311,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),Z5703,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3443,Z6414,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3505,Z6460,(R (R u66 Z87 66) u98 98)⟩,⟨(R (R Z1089 u69 69) u81 81),Z4961,(R (R (R Z7491 u18 18) u34 34) u98 98),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1770,Z5338,Z1770,Z1770⟩,⟨(R u48 Z2456 48),Z5738,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3715,(R Z6644 u58 58),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z5043,(R (R (R Z7692 u34 34) u54 54) u98 98),(R u96 Z1238 96)⟩,⟨(R u119 Z2006 119),Z5423,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z5859,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z587,Z4745,(R Z6950 u18 18),Z587⟩,⟨Z1407,Z5136,Z1407,Z1407⟩,⟨Z2189,Z5519,Z2189,Z2189⟩,⟨(R Z3100 u116 116),Z6112,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z748,Z4859,(R (R (R Z7254 u34 34) u58 58) u98 98),Z748⟩,⟨(R u32 Z1531 32),Z5241,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z5632,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6318,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3555,Z6504,Z186⟩,⟨Z1128,Z4981,(R Z7514 u18 18),Z1128⟩,⟨(R u52 Z1826 52),Z5361,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u112 Z2477 112),Z5767,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z380,Z3764,(R (R Z6754 u34 34) u98 98),Z380⟩,⟨(R (R Z1305 u73 73) u81 81),Z5068,(R (R Z7747 u34 34) u98 98),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2030,Z5445,Z2030,Z2030⟩,⟨(R u113 Z2936 113),Z5962,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z627,Z4769,(R (R (R Z6998 u34 34) u58 58) u98 98),Z627⟩,⟨(R u96 Z1444 96),Z5152,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2225,Z5552,Z2225,Z2225⟩,⟨Z3138,(R Z6160 u58 58),Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4889,(R Z7312 u18 18),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1573 32),Z5265,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,Z5659,Z2343,Z2343⟩,⟨Z3337,(R Z6357 u18 18),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z256,Z3617,(R (R Z6544 u34 34) u98 98),Z256⟩,⟨(R Z1170 u55 55),Z5001,(R Z7538 u18 18),(R Z1170 u55 55)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5381,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z5788,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u66 Z496 66),Z3864,(R (R Z6840 u34 34) u98 98),(R u66 Z496 66)⟩,⟨Z1348,Z5091,(R Z7815 u58 58),Z1348⟩,⟨(R u112 Z2071 112),Z5467,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,Z5998,Z2999,Z2999⟩⟩,⟨⟨(R Z668 u69 69),Z4794,(R Z7093 u18 18),(R Z668 u69 69)⟩,⟨Z1485,Z5178,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z5589,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3182 u54 54),Z6236,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4919,(R (R (R Z7357 u34 34) u54 54) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1605 96),Z5293,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),Z5687,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,(R (R Z6392 u18 18) u58 58),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3675,Z6572,(R u66 Z292 66)⟩,⟨(R u119 Z1193 119),Z5022,(R (R (R Z7594 u34 34) u58 58) u98 98),(R u119 Z1193 119)⟩,⟨Z1966,Z5403,Z1966,Z1966⟩,⟨(R (R Z2781 u114 114) u117 117),Z5834,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3882,Z6899,(R (R Z536 u3 3) u9 9)⟩,⟨Z1383,Z5116,Z1383,Z1383⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨Z3037,(R (R Z6061 u34 34) u98 98),Z3037,Z3037⟩⟩,⟨⟨Z703,Z4812,Z7179,Z703⟩,⟨Z1509,Z5203,Z1509,Z1509⟩,⟨(R u112 Z2286 112),Z5610,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3233 u55 55),Z6286,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1018,Z4940,(R (R Z7413 u34 34) u98 98),Z1018⟩,⟨(R u96 Z1644 96),Z5317,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z5707,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3451,Z6422,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3521,Z6468,Z160⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z4967,(R Z7499 u18 18),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5344,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z5744,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3724,(R (R Z6680 u54 54) u58 58),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1245 96),Z5050,Z7716,(R u96 Z1245 96)⟩,⟨(R u119 Z2013 119),Z5432,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2840,Z5865,Z2840,Z2840⟩⟩,⟨⟨Z593,Z4751,Z6959,Z593⟩,⟨Z1413,Z5140,Z1413,Z1413⟩,⟨Z2203,Z5529,Z2203,Z2203⟩,⟨Z3105,Z6120,Z3105,Z3105⟩⟩,⟨⟨Z764,Z4864,Z7263,Z764⟩,⟨(R u32 Z1535 32),Z5250,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2331,Z5638,Z2331,Z2331⟩,⟨Z3319,Z6324,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3561,Z6528,(R u1 Z199 1)⟩,⟨Z1137,Z4985,(R (R (R Z7522 u18 18) u34 34) u98 98),Z1137⟩,⟨Z1851,Z5368,Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z5772,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z400,Z3830,(R (R Z6769 u34 34) u98 98),Z400⟩,⟨Z1313,Z5072,(R (R Z7753 u34 34) u98 98),Z1313⟩,⟨(R u48 Z2039 48),Z5454,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2975,Z5970,Z2975,Z2975⟩⟩,⟨⟨Z634,Z4775,(R Z7006 u58 58),Z634⟩,⟨(R u96 Z1451 96),Z5158,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,Z5570,Z2230,Z2230⟩,⟨Z3147,Z6175,Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4904,(R Z7319 u18 18),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z5270,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,Z5666,Z2347,Z2347⟩,⟨Z3352,(R (R (R Z6362 u18 18) u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z267,Z3642,(R (R (R Z6552 u34 34) u54 54) u98 98),Z267⟩,⟨Z1177,Z5007,(R Z7545 u18 18),Z1177⟩,⟨(R (R Z1919 u69 69) u97 97),Z5385,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z5801,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩⟩,⟨⟨(R u66 Z502 66),Z3870,(R (R Z6846 u34 34) u98 98),(R u66 Z502 66)⟩,⟨Z1354,Z5096,Z1354,Z1354⟩,⟨Z2083,Z5471,Z2083,Z2083⟩,⟨Z3018,Z6022,Z3018,Z3018⟩⟩,⟨⟨Z676,Z4799,(R (R Z7118 u34 34) u98 98),Z676⟩,⟨Z1497,Z5183,Z1497,Z1497⟩,⟨(R u48 Z2255 48),Z5596,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3192,Z6246,Z3192,Z3192⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4924,(R Z7367 u58 58),(R (R Z983 u67 67) u81 81)⟩,⟨Z1624,Z5299,Z1624,Z1624⟩,⟨(R u112 Z2385 112),Z5694,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3427,Z6402,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z308,Z3684,(R Z6589 u58 58),Z308⟩,⟨(R u32 Z1206 32),Z5028,(R (R Z7643 u34 34) u98 98),(R u32 Z1206 32)⟩,⟨(R Z1973 u98 98),Z5407,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2786 u114 114),Z5841,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z548,Z3886,Z6919,Z548⟩,⟨Z1390,Z5120,Z1390,Z1390⟩,⟨(R Z2158 u34 34),Z5499,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3046,Z6066,Z3046,Z3046⟩⟩,⟨⟨Z718,Z4818,(R Z7202 u18 18),Z718⟩,⟨Z1513,Z5215,Z1513,Z1513⟩,⟨Z2304,Z5616,Z2304,Z2304⟩,⟨(R u119 Z3248 119),(R Z6294 u18 18),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z1038 u116 116),Z4945,Z7443,(R Z1038 u116 116)⟩,⟨(R u96 Z1648 96),Z5321,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z5713,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,(R Z6440 u58 58),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3528,Z6488,(R u66 Z178 66)⟩,⟨(R (R Z1117 u18 18) u54 54),Z4971,(R Z7504 u18 18),(R (R Z1117 u18 18) u54 54)⟩,⟨(R Z1812 u97 97),Z5351,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2466 48),Z5749,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z357,Z3741,(R Z6701 u58 58),Z357⟩,⟨Z1255,Z5058,(R (R (R Z7736 u34 34) u54 54) u98 98),Z1255⟩,⟨(R u119 Z2017 119),Z5436,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2892 u116 116),Z5871,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z612,Z4756,Z6973,Z612⟩,⟨(R u32 Z1420 32),Z5144,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2210,Z5540,Z2210,Z2210⟩,⟨Z3121,(R (R Z6132 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z771,Z4868,(R (R Z7297 u34 34) u98 98),Z771⟩,⟨(R u96 Z1549 96),Z5255,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,Z5646,Z2335,Z2335⟩,⟨Z3323,Z6342,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3572,(R (R Z6534 u34 34) u98 98),(R u1 Z206 1)⟩,⟨Z1142,Z4991,(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),Z1142⟩,⟨(R (R Z1867 u98 98) u116 116),Z5373,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2485 112),Z5777,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z405,Z3854,(R Z6798 u18 18),Z405⟩,⟨(R (R Z1333 u18 18) u58 58),Z5079,(R (R (R Z7766 u34 34) u58 58) u98 98),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u48 Z2048 48),Z5458,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,Z5980,Z2985,Z2985⟩⟩,⟨⟨(R Z643 u9 9),Z4784,(R (R Z7043 u34 34) u98 98),(R Z643 u9 9)⟩,⟨(R u96 Z1458 96),Z5166,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,Z5576,Z2237,Z2237⟩,⟨(R Z3155 u117 117),(R (R Z6194 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u66 Z923 66),Z4908,(R Z7327 u54 54),(R u66 Z923 66)⟩,⟨(R u32 Z1581 32),Z5274,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),Z5670,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3384,(R Z6366 u18 18),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3651,(R (R (R Z6560 u34 34) u58 58) u98 98),(R Z272 u2 2)⟩,⟨(R u119 Z1184 119),Z5013,(R Z7566 u18 18),(R u119 Z1184 119)⟩,⟨Z1924,Z5393,Z1924,Z1924⟩,⟨(R u52 Z2645 52),Z5815,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R Z508 u73 73),Z3874,(R Z6876 u54 54),(R Z508 u73 73)⟩,⟨Z1362,Z5102,Z1362,Z1362⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5475,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3028,Z6036,Z3028,Z3028⟩⟩,⟨⟨Z680,Z4804,(R (R (R Z7132 u34 34) u54 54) u98 98),Z680⟩,⟨Z1501,Z5188,Z1501,Z1501⟩,⟨(R u112 Z2269 112),Z5600,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3203,(R (R Z6254 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4929,Z7381,(R (R Z988 u67 67) u81 81)⟩,⟨(R u32 Z1632 32),Z5304,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),Z5699,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,(R (R Z6409 u34 34) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3701,Z6598,(R Z321 u3 3)⟩,⟨(R u32 Z1215 32),Z5034,(R (R (R Z7649 u34 34) u58 58) u98 98),(R u32 Z1215 32)⟩,⟨Z1977,Z5413,Z1977,Z1977⟩,⟨(R u119 Z2821 119),Z5848,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z561 u73 73),Z4736,Z6933,(R Z561 u73 73)⟩,⟨Z1397,Z5126,Z1397,Z1397⟩,⟨Z2168,Z5505,Z2168,Z2168⟩,⟨Z3050,(R Z6084 u54 54),Z3050,Z3050⟩⟩,⟨⟨Z724,Z4831,(R (R Z7217 u34 34) u98 98),Z724⟩,⟨Z1517,Z5225,Z1517,Z1517⟩,⟨Z2312,Z5620,Z2312,Z2312⟩,⟨(R u119 Z3252 119),Z6302,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1042,Z4953,(R (R (R Z7448 u34 34) u54 54) u98 98),Z1042⟩,⟨(R u96 Z1652 96),Z5330,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z5719,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3463,Z6448,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35477 ok35477)
