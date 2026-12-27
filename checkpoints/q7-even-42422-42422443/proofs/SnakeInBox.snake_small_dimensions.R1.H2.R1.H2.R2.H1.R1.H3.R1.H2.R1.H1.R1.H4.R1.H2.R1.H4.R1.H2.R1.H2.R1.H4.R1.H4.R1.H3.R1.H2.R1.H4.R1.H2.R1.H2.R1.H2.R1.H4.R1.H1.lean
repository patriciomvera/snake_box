import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s34952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 778255) (lf 1135026961187029008) (lf 778255) (lf 778255)) (node (lf 61028197556295) (lf 9396019212) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641205941) (lf 8560280143281303289912) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2885787659) (lf 10939662352) (lf 2885787659) (lf 2885787659)) (node (lf 1368207) (lf 1116976278525444120) (lf 1368207) (lf 1368207)) (node (lf 16711884953) (lf 129749620613188) (lf 16711884953) (lf 16711884953)) (lf 16846315739)) (node (node (lf 10182836931263069331474) (lf 13087146028) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1107986675685277846) (lf 100063074762796) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892547) (lf 111060070252556) (lf 1892547) (lf 1892547)) (lf 8658034801)) (node (node (lf 101715631349897) (lf 136350381572208) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980091037) (lf 9150548930943806783542) (lf 16980091037) (lf 16980091037)) (node (lf 68727060930667) (lf 127555295051826) (lf 68727060930667) (lf 68727060930667)) (lf 3506487))) (node (node (node (lf 1335431) (lf 3277175) (lf 1335431) (lf 1335431)) (node (lf 6509830173) (lf 9297861658262689251352) (lf 6509830173) (lf 6509830173)) (node (lf 14832836819) (lf 945837291984273428) (lf 14832836819) (lf 14832836819)) (node (lf 16577880247) (lf 9003074078436385194076) (lf 16577880247) (lf 16577880247))) (node (node (lf 24740152582155) (lf 963877532842246168) (lf 24740152582155) (lf 24740152582155)) (node (lf 133603213615283) (lf 6862999529118679597084) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675162) (lf 1062977062656868447) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658419804)) (node (node (lf 99516339626117) (lf 107214464221236) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107974297) (lf 1117012562409111596) (lf 101717107974297) (lf 101717107974297)) (node (lf 16443580645) (lf 93468420816916) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 14698127515) (lf 1116976278524854288) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 102262098362426) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 115461338054716) (lf 1958119) (lf 1958119)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137479) (lf 810731502253277208) (lf 56628540137479) (lf 56628540137479)) (node (lf 1761367) (lf 14966931530) (lf 1761367) (lf 1761367)) (lf 113643749955258445950943288)) (node (node (lf 1171595) (lf 810737553593761820) (lf 1171595) (lf 1171595)) (node (lf 64325255864341) (lf 9297996768450533867548) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766813) (lf 103363220307976) (lf 139103053766813) (lf 139103053766813)) (lf 139104664395965)) (node (node (lf 12282159251) (lf 102265521045562) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 7896044232040197341236) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781927) (lf 8707836061681529323540) (lf 16577781927) (lf 16577781927)) (lf 3490073)) (node (node (lf 85837127537679366701088780) (lf 117653515894800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14430036103) (lf 1135043453861691470) (lf 14430036103) (lf 14430036103)) (node (lf 7718199347) (lf 129755660517446) (lf 7718199347) (lf 7718199347)) (lf 3195219))) (node (node (node (lf 13355835527) (lf 100066497314832) (lf 13355835527) (lf 13355835527)) (node (lf 10994736873683535806474) (lf 963853888912998424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53332287348761) (lf 97862910771250) (lf 53332287348761) (lf 53332287348761)) (lf 141303956185273)) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925844) (lf 1134992876326748188) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12987084341976450695200) (lf 8707709954294892953608) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 909375)) (node (node (lf 84626873552489231146975240) (lf 117660831187030) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064438813) (lf 9298122882434240004148) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742795) (lf 11409063978) (lf 7315742795) (lf 7315742795)) (lf 3457321)) (node (node (lf 121506572181645) (lf 100062001020944) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175256455500754599946) (lf 136347495825504) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727329300533) (lf 134155988795496) (lf 68727329300533) (lf 68727329300533)) (lf 3178845)))) (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 1319055) (lf 136347495825424) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 945832893937762316) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 9003056044246666379320) (lf 16443547829) (lf 16443547829))) (node (node (lf 9597722763) (lf 138549404860432) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298275989428408090648) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1062958370959122502) (lf 51133398212635) (lf 51133398212635)) (lf 16846119099)) (node (node (lf 86321931657363) (lf 136352529055788) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655861) (lf 102262098051116) (lf 3825655861) (lf 3825655861)) (node (lf 1925283) (lf 127552744914956) (lf 1925283) (lf 1925283)) (lf 2105597)) (node (node (lf 7969822190145161576596) (lf 1135043456478969976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516151) (lf 1116992771199860790) (lf 516151) (lf 516151)) (node (lf 68726792429613) (lf 12348588088) (lf 68726792429613) (lf 68726792429613)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 10805813401) (lf 83568118562840) (lf 10805813401) (lf 10805813401)) (node (lf 14832787605) (lf 14966636582) (lf 14832787605) (lf 14832787605)) (lf 9150697582724241866934)) (node (node (lf 9887580933094851559428) (lf 89620399128600) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 810733701276532764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057755) (lf 6936606350433440595976) (lf 68725987057755) (lf 68725987057755)) (lf 139105067245805)) (node (node (lf 6641530511650192507012) (lf 1135006073083625524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 138546787385388) (lf 12416622745) (lf 12416622745)) (node (lf 7986815079) (lf 9932668948) (lf 7986815079) (lf 7986815079)) (lf 3408145)) (node (node (lf 14698111115) (lf 819740897712504848) (lf 14698111115) (lf 14698111115)) (node (lf 178127595151426) (lf 1135009369001164858) (lf 178127595151426) (lf 178127595151426)) (node (lf 13577380161132323242088) (lf 129754989428796) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293511))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 7896026202248525037592) (lf 15503515783) (lf 15503515783)) (node (lf 47834326425623) (lf 14967046232) (lf 47834326425623) (lf 47834326425623)) (lf 113643749955257345633878072)) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 1116978477548552220) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353181) (lf 120955406614536) (lf 16980353181) (lf 16980353181)) (lf 9445872513900345000124)) (node (node (lf 14429905047) (lf 117658683621454) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 9150422829054728552500) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584161895) (lf 103365233573926) (lf 7584161895) (lf 7584161895)) (lf 3473693)) (node (node (lf 85837127663781805736230924) (lf 136347495268368) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630345) (lf 117655261151318) (lf 1630345) (lf 1630345)) (node (lf 16443662515) (lf 134153975529546) (lf 16443662515) (lf 16443662515)) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 10939383824) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 1116976278525296664) (lf 15772115115) (lf 15772115115)) (node (lf 1549291054346977304) (lf 1004421476105519154) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 9445854497302812229816)) (node (node (lf 12013723795) (lf 102265520603180) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 98961281417260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 9003074032256896827400) (lf 942181) (lf 942181)) (lf 2105583)) (node (node (lf 84628054252200188107210760) (lf 119857707090010) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810925) (lf 9298140896832749518900) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181262891) (lf 118758665027626) (lf 7181262891) (lf 7181262891)) (lf 3244331)) (node (node (lf 8117288054694580748428) (lf 102261024309264) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14698504331) (lf 1826879) (lf 14698504331) (lf 14698504331)) (node (lf 13724936101522781798452) (lf 9002839863767970807850) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 6641530511643681980440) (lf 1826971) (lf 1826971)) (node (lf 12470512453668770955282) (lf 14966489108) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 8707854098070271393852) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 89620398571544) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 85767141818396) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 1062960569982378058) (lf 138003542139091) (lf 138003542139091)) (lf 68727732084829)) (node (node (lf 10537312403) (lf 837768497676632116) (lf 10537312403) (lf 10537312403)) (node (lf 8120639543) (lf 136347495546924) (lf 8120639543) (lf 8120639543)) (node (lf 8929278100447367282850) (lf 8707664920497642422284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)) (node (node (lf 1269787) (lf 810731499300257808) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 102261024473146) (lf 1515681) (lf 1515681)) (node (lf 16980484331) (lf 118759604551736) (lf 16980484331) (lf 16980484331)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 83570400264216) (lf 352291) (lf 352291)) (node (lf 16443449493) (lf 12348547128) (lf 16443449493) (lf 16443449493)) (lf 70926621122665)) (node (node (lf 9887652997286160605188) (lf 1116976278525206552) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538930286643) (lf 7896026204447548293148) (lf 33538930286643) (lf 33538930286643)) (node (lf 1567320846489067610) (lf 81372987424776) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 139105067180221)) (node (node (lf 3691192343) (lf 100066497790006) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628740248) (lf 6863008549512073887796) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6912794663) (lf 120956211920916) (lf 6912794663) (lf 6912794663)) (lf 3522833)) (node (node (lf 15944730714125) (lf 85768349646864) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 119853210615886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200706664) (lf 14496235588) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3260747))) (node (node (node (lf 4764852231) (lf 89620398407696) (lf 4764852231) (lf 4764852231)) (node (lf 7046897703) (lf 9150404799263056248856) (lf 7046897703) (lf 7046897703)) (node (lf 118211661586583) (lf 15571083368) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456473)) (node (node (lf 1224996691971768328) (lf 963877533110681628) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916265447573) (lf 9150548916650155622428) (lf 103916265447573) (lf 103916265447573)) (node (lf 778327) (lf 6789167505832317108232) (lf 778327) (lf 778327)) (lf 1056891)) (node (node (lf 48929945346069) (lf 10939531342) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126003273486450858) (lf 98962489589812) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8121098345) (lf 118758396592166) (lf 8121098345) (lf 8121098345)) (lf 3408159)) (node (node (lf 103914386186381) (lf 98961281417232) (lf 103914386186381) (lf 103914386186381)) (node (lf 1908953) (lf 1135024762163953750) (lf 1908953) (lf 1908953)) (node (lf 16846315699) (lf 120960775323736) (lf 16846315699) (lf 16846315699)) (lf 3211609))) (node (node (node (lf 1677860873) (lf 117653516083216) (lf 1677860873) (lf 1677860873)) (node (lf 59927477723179) (lf 963853890657894424) (lf 59927477723179) (lf 59927477723179)) (node (lf 16711885015) (lf 108858027065412) (lf 16711885015) (lf 16711885015)) (lf 2056315)) (node (node (lf 14161436819) (lf 117658683621420) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 98963563118636) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 7969660049559096819724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056415)) (node (node (lf 119307280507029) (lf 7516979235) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685107381) (lf 1116991671688364084) (lf 12685107381) (lf 12685107381)) (node (lf 15906726059) (lf 134151828045866) (lf 15906726059) (lf 15906726059)) (lf 3162419)) (node (node (lf 8117414157133615890572) (lf 6443089936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663117) (lf 14966390792) (lf 1663117) (lf 1663117)) (node (lf 136905641320629) (lf 7969840214434912895026) (lf 136905641320629) (lf 136905641320629)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 999887088542466190) (lf 8043483061248158040088) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 16309248211) (lf 828743701672427540) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 8560262143176444936274) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 837759151089598488) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 85769423519772) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410684874907) (lf 1044953867785797695) (lf 120410684874907) (lf 120410684874907)) (lf 68727329366109)) (node (node (lf 10537345173) (lf 981883680853491747) (lf 10537345173) (lf 10537345173)) (node (lf 66524279119897) (lf 1117010363385823276) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852630117) (lf 9002857861673805905932) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 6107389979) (lf 963853888912556048) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 9150548933142830039098) (lf 1597507) (lf 1597507)) (node (lf 7584211051) (lf 134152767569976) (lf 7584211051) (lf 7584211051)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 6862999526919656341528) (lf 1466531) (lf 1466531)) (node (lf 1098999269854691476) (lf 778308) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 66528305946681)) (node (node (lf 1171471) (lf 1134990677303123992) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 9297978754052024352796) (lf 64325524299827) (lf 64325524299827)) (node (lf 16980353243) (lf 91268592222216) (lf 16980353243) (lf 16980353243)) (lf 141304224653533)) (node (node (lf 10268893331) (lf 102265520767034) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 819754095744565300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 7969795161945964691476) (lf 15638257831) (lf 15638257831)) (lf 3375385)) (node (node (lf 51129237020685) (lf 98959536521232) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 136347495694414) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679219) (lf 16375513156) (lf 7852679219) (lf 7852679219)) (lf 3408207))) (node (node (node (lf 10134560903) (lf 10939105296) (lf 10134560903) (lf 10134560903)) (node (lf 162734700691494) (lf 837753100017549336) (lf 162734700691494) (lf 162734700691494)) (node (lf 9076798002144061472918) (lf 16375513183) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303956283577)) (node (node (lf 5570207763) (lf 89620667564060) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571348) (lf 85769423945756) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 70925010313305) (lf 7453313342881852227592) (lf 70925010313305) (lf 70925010313305)) (lf 1007735)) (node (node (lf 31337759285257) (lf 136350381572174) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 8043744285419708792884) (lf 1548349) (lf 1548349)) (node (lf 136355080093924) (lf 134151559610406) (lf 136355080093924) (lf 136355080093924)) (lf 3522847)) (node (node (lf 103914654638229) (lf 98963563118608) (lf 103914654638229) (lf 103914654638229)) (node (lf 127557845958792) (lf 1135026961187078234) (lf 127557845958792) (lf 127557845958792)) (node (lf 66528306159669) (lf 127558113624156) (lf 66528306159669) (lf 66528306159669)) (lf 3391835))) (node (node (node (lf 83572078723204) (lf 6442737680) (lf 83572078723204) (lf 83572078723204)) (node (lf 1351139265865949196) (lf 981868289167409176) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 136903762043033) (lf 118753631862852) (lf 136903762043033) (lf 136903762043033)) (lf 16980599027)) (node (node (lf 29138736029715) (lf 10939531308) (lf 29138736029715) (lf 29138736029715)) (node (lf 135801968418983) (lf 100060793061420) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 101164465455116) (lf 1876163) (lf 1876163)) (lf 1153058960071049438)) (node (node (lf 101715631349909) (lf 136350381572192) (lf 101715631349909) (lf 101715631349909)) (node (lf 139100906021045) (lf 9150422830154240180278) (lf 139100906021045) (lf 139100906021045)) (node (lf 16846250155) (lf 111062620389426) (lf 16846250155) (lf 16846250155)) (lf 3375413)) (node (node (lf 516129) (lf 1117010363385823248) (lf 516129) (lf 516129)) (node (lf 1810573) (lf 1004421473286946824) (lf 1810573) (lf 1810573)) (node (lf 139104933028069) (lf 8707709980683172020280) (lf 139104933028069) (lf 139104933028069)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 86441664369572614215221262) (lf 7516979216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 43435743043599) (lf 14966423564) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114357) (lf 8707854095871248138296) (lf 16712114357) (lf 16712114357))) (node (node (lf 5033271307) (lf 13087146000) (lf 5033271307) (lf 5033271307)) (node (lf 1958055) (lf 1134990677303361560) (lf 1958055) (lf 1958055)) (node (lf 1794139) (lf 909835982755938374) (lf 1794139) (lf 1794139)) (lf 16846315707)) (node (node (lf 10182836929063844724740) (lf 136347495268387) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675685179542) (lf 1116992771199516716) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892515) (lf 115458116829196) (lf 1892515) (lf 1892515)) (lf 8658034785)) (node (node (lf 119309428072601) (lf 136352529055856) (lf 119309428072601) (lf 119309428072601)) (node (lf 139100905971869) (lf 9298122883533751631926) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129722712109) (lf 129754318340146) (lf 62129722712109) (lf 62129722712109)) (lf 3326265))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 2214797329) (lf 810731499300421656) (lf 2214797329) (lf 2214797329)) (node (lf 16443449555) (lf 1004418175557320724) (lf 16443449555) (lf 16443449555)) (lf 16577781975)) (node (node (lf 15944059559941) (lf 981874339165716504) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 810733700068573212) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 5460866824533992112136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672658419772)) (node (node (lf 10537312389) (lf 1116991674574110772) (lf 10537312389) (lf 10537312389)) (node (lf 12416639129) (lf 1135026961187029036) (lf 12416639129) (lf 12416639129)) (node (lf 16443613413) (lf 97866467393556) (lf 16443613413) (lf 16443613413)) (lf 3244301)) (node (node (lf 12550627475) (lf 1134990677302771728) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1116994970223116346) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 118759872987196) (lf 62129856946281) (lf 62129856946281)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 810731503327019032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48934106587207) (lf 14093639762) (lf 48934106587207) (lf 48934106587207)) (lf 113643749955258445950812216)) (node (node (lf 1171591) (lf 878300893853155356) (lf 1171591) (lf 1171591)) (node (lf 64325524299797) (lf 963856087936253980) (lf 64325524299797) (lf 64325524299797)) (node (lf 2072797) (lf 9127362568) (lf 2072797) (lf 2072797)) (lf 139104127525053)) (node (node (lf 14429642899) (lf 107214866874426) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 8043618184630142189620) (lf 138001394393259) (lf 138001394393259)) (node (lf 15503777959) (lf 93469628776486) (lf 15503777959) (lf 15503777959)) (lf 3375389)) (node (node (lf 85837127663781805736280084) (lf 119852807585808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 981902372954128470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577896691) (lf 118760812511306) (lf 16577896691) (lf 16577896691)) (lf 3227987))) (node (node (node (lf 11208417415) (lf 107214597963792) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 981868287690915864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526426882073) (lf 122607492431922) (lf 66526426882073) (lf 66526426882073)) (lf 136904835801273)) (node (node (lf 10403094675) (lf 98966985670700) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9298275991627431346204) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450662432) (lf 1062924286098440200) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 115457138689183988937637950)) (node (node (lf 84628054144109948558278664) (lf 117658683834454) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860077) (lf 981883681256456244) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742763) (lf 108863060230186) (lf 7315742763) (lf 7315742763)) (lf 3506473)) (node (node (lf 121508719730837) (lf 100063074762768) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328513094792527882) (lf 138546787516512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936103172250681444) (lf 134156257230956) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3244381)))) (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 1826977) (lf 138546787516432) (lf 1826977) (lf 1826977)) (node (lf 12470512453668972421186) (lf 1004418175020449804) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9298276040563618513076) (lf 9003074058645175894072) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10403029131) (lf 138551552344080) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 810733698323677212) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033349713947) (lf 1099000917913403462) (lf 50033349713947) (lf 50033349713947)) (lf 9298289549712696230074)) (node (node (lf 99516071190675) (lf 138549404860460) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 1116994970222805036) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851)) (lf 2105593)) (node (node (lf 7969822186296669536392) (lf 1135043458626453624) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548473) (lf 1135007169977778230) (lf 1548473) (lf 1548473)) (node (lf 13429788193594314408036) (lf 108863999754296) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506491))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 1319069) (lf 963853888912719896) (lf 1319069) (lf 1319069)) (node (lf 16443400341) (lf 14966669354) (lf 16443400341) (lf 16443400341)) (lf 2039929)) (node (node (lf 9887652990688889487364) (lf 107212585173016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929061900174174208146) (lf 810733702350274588) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555816989) (lf 7453115184498247565320) (lf 53332555816989) (lf 53332555816989)) (lf 139105067245789)) (node (node (lf 1237015) (lf 1135006070465912884) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 136347495825452) (lf 16711622837) (lf 16711622837)) (node (lf 7047274567) (lf 108861583835156) (lf 7047274567) (lf 7047274567)) (lf 3440913)) (node (node (lf 14698373275) (lf 85767141687312) (lf 14698373275) (lf 14698373275)) (node (lf 178125514752004) (lf 9298276008120105762874) (lf 178125514752004) (lf 178125514752004)) (node (lf 1657386792662171752) (lf 134153036005436) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162443))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 8043600154838469885976) (lf 127005875298439) (lf 127005875298439)) (node (lf 103367511432038939215151126) (lf 14764728412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775554793)) (node (node (lf 1224988445433233416) (lf 878304192388087836) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103915996995733) (lf 1134992876326469660) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826911) (lf 127552476479496) (lf 1826911) (lf 1826911)) (lf 9445872513899808129212)) (node (node (lf 7896026202252887867526) (lf 117660831105102) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 9297996781644673400884) (lf 138001260109979) (lf 138001260109979)) (node (lf 8121032807) (lf 11140628518) (lf 8121032807) (lf 8121032807)) (lf 3490077)) (node (node (lf 86322065875085) (lf 138546786959376) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638143175) (lf 1117010363385905238) (lf 15638143175) (lf 15638143175)) (node (lf 16577880275) (lf 118761349382226) (lf 16577880275) (lf 16577880275)) (lf 3424599))) (node (node (node (lf 1122313) (lf 13086867472) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 1134990677303214104) (lf 15771984011) (lf 15771984011)) (node (lf 1549304248486510616) (lf 1099000916571226162) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 9187586568371679461560)) (node (node (lf 14161207443) (lf 107214866432044) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 963869282075574316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 81373255860236) (lf 942183) (lf 942183)) (lf 2105567)) (node (node (lf 84628054252200188107194376) (lf 119859854573658) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810909) (lf 98963563479092) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040960235) (lf 120957688315946) (lf 16040960235) (lf 16040960235)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 102262098051088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173196812426) (lf 666607518017028104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250566708) (lf 7453331375972059414570) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 6715317487938654404632) (lf 1237135) (lf 1237135)) (node (lf 14698602707) (lf 747678908379611156) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 909835981346619460) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 107212584615960) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 963856087935975452) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 1099000918181838922) (lf 121510733439131) (lf 121510733439131)) (lf 68727732084797)) (node (node (lf 12147925139) (lf 98966985883700) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136281) (lf 138546787237932) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 6936804511016068513804) (lf 7315726437) (lf 7315726437)) (lf 3260675)) (node (node (lf 3959660571) (lf 819738698689216528) (lf 3959660571) (lf 3959660571)) (node (lf 2105529) (lf 1116994970222968890) (lf 2105529) (lf 2105529)) (node (lf 16980484325) (lf 120958627840056) (lf 16980484325) (lf 16980484325)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 1116976278525018136) (lf 417827) (lf 417827)) (node (lf 16443482261) (lf 12348809272) (lf 16443482261) (lf 16443482261)) (lf 70926621122649)) (node (node (lf 10537246859) (lf 1116999920173121560) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579221) (lf 819740900531290140) (lf 31339638579221) (lf 31339638579221)) (node (lf 1567305453124927516) (lf 6936642379230459625480) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 141304224719085)) (node (node (lf 5838675991) (lf 107214598438966) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 819754093462863924) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 127553281785876) (lf 16040927463) (lf 16040927463)) (lf 3178773)) (node (node (lf 18143888187405) (lf 85769423388688) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1117012562409111630) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 14764703812) (lf 1990771) (lf 1990771)) (lf 3293515))) (node (node (node (lf 4764917767) (lf 107212584452112) (lf 4764917767) (lf 4764917767)) (node (lf 7046750217) (lf 9297978751853001097240) (lf 7046750217) (lf 7046750217)) (node (lf 9076798002144061571270) (lf 15838576703) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775456441)) (node (node (lf 1204243) (lf 981891931620196380) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 9298122869240100470812) (lf 134702859493557) (lf 134702859493557)) (node (lf 778319) (lf 6936777487219280986120) (lf 778319) (lf 778319)) (lf 1056887)) (node (node (lf 48929945346057) (lf 13087014990) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126003273486450842) (lf 98963563331636) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13282196226605860044900) (lf 120957419880486) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440927)) (node (node (lf 121506572230797) (lf 963869282075574288) (lf 121506572230797) (lf 121506572230797)) (node (lf 1777801) (lf 9298276023513268551766) (lf 1777801) (lf 1777801)) (node (lf 16309182643) (lf 127557845188696) (lf 16309182643) (lf 16309182643)) (lf 3277145))) (node (node (node (lf 9739988966106397196292) (lf 117660831105040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964941) (lf 9150548914451132366872) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564384921) (lf 111057050353732) (lf 14564384921) (lf 14564384921)) (lf 8389615707)) (node (node (lf 7748434236364146507923) (lf 117660831105068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1116991671687872556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (lf 2023663)) (node (node (lf 101715094462601) (lf 10939662432) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107357) (lf 1135006070466281524) (lf 12685107357) (lf 12685107357)) (node (lf 16040943819) (lf 101167015591986) (lf 16040943819) (lf 16040943819)) (lf 3227955)) (node (node (lf 270363) (lf 138546787237904) (lf 270363) (lf 270363)) (node (lf 14832722061) (lf 74773166587912) (lf 14832722061) (lf 14832722061)) (node (lf 16980549875) (lf 8707709977384637136946) (lf 16980549875) (lf 16980549875)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 702645111196188696) (lf 1318945) (lf 1318945)) (node (lf 14698569875) (lf 81370236354580) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 8560280160873489334360) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 89620398850072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 1116978477548273692) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855771) (lf 1062968266563772504) (lf 138003407855771) (lf 138003407855771)) (lf 68727329366077)) (node (node (lf 99516071190661) (lf 98966986031156) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 1135024762163740716) (lf 8120639513) (lf 8120639513)) (node (lf 7315693637) (lf 990868890010025996) (lf 7315693637) (lf 7315693637)) (lf 3326211)) (node (node (lf 10537361555) (lf 981868287690473488) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 9298122885732774887482) (lf 565315) (lf 565315)) (node (lf 7584211047) (lf 12617023548) (lf 7584211047) (lf 7584211047)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 810731501045317656) (lf 1368103) (lf 1368103)) (node (lf 134154915823764) (lf 1826884) (lf 134154915823764) (lf 134154915823764)) (lf 70926621024345)) (node (node (lf 1140973579) (lf 1135014318682636312) (lf 1140973579) (lf 1140973579)) (node (lf 64324987412501) (lf 837755299040804892) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832853149) (lf 93467615510536) (lf 14832853149) (lf 14832853149)) (lf 141304224653501)) (node (node (lf 10268893319) (lf 107214866595898) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 9150404814656219037748) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 8707691946493453205524) (lf 16040911047) (lf 16040911047)) (lf 3408153)) (node (node (lf 51131384569877) (lf 100059182366736) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 138546787385422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986896979) (lf 111063962566726) (lf 7986896979) (lf 7986896979)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 13086588944) (lf 11208302727) (lf 11208302727)) (node (lf 1333122668064718856) (lf 837753101091291160) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 9076798001593970114710) (lf 16376389748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238713)) (node (node (lf 5570224147) (lf 107212853608476) (lf 5570224147) (lf 5570224147)) (node (lf 1098981675520925874) (lf 1116978477548699676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12987084341976450695256) (lf 8560117987306438590472) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1007727)) (node (node (lf 48929945329673) (lf 138549404860494) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064504365) (lf 963869282746941492) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 97867943788586) (lf 1925227) (lf 1925227)) (lf 3162407)) (node (node (lf 121506840682645) (lf 1116991671687872528) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 1117012562409291866) (lf 1663051) (lf 1663051)) (node (lf 68727329415221) (lf 129757136912476) (lf 68727329415221) (lf 68727329415221)) (lf 3440987))) (node (node (node (lf 1138699) (lf 10939531280) (lf 1138699) (lf 1138699)) (node (lf 1400999) (lf 9150566928849641881624) (lf 1400999) (lf 1400999)) (node (lf 2040025) (lf 122610042732612) (lf 2040025) (lf 2040025)) (lf 16980599019)) (node (node (lf 15944596496389) (lf 13087014956) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418967) (lf 963870381587218476) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876131) (lf 103363488743436) (lf 1876131) (lf 1876131)) (lf 8658067577)) (node (node (lf 119307817394325) (lf 136352529055840) (lf 119307817394325) (lf 119307817394325)) (node (lf 139100906021021) (lf 963870381587415094) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772246187) (lf 115460666966066) (lf 15772246187) (lf 15772246187)) (lf 3359031)) (node (node (lf 221207) (lf 1135024762163740688) (lf 221207) (lf 221207)) (node (lf 1941645) (lf 1044909887320743944) (lf 1941645) (lf 1941645)) (node (lf 16980582645) (lf 9002857885863061717048) (lf 16980582645) (lf 16980582645)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 1319067) (lf 136347495694352) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339945998) (lf 76972189843468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549861) (lf 9003002001051137835064) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885804043) (lf 136350381572112) (lf 2885804043) (lf 2885804043)) (node (lf 1958031) (lf 1116976278525575192) (lf 1958031) (lf 1958031)) (node (lf 51133398278219) (lf 990900776048754758) (lf 51133398278219) (lf 51133398278219)) (lf 16846250203)) (node (node (lf 10182836931262867980292) (lf 136350381572140) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986125593821334) (lf 1135007169977434156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990891) (lf 118756651761676) (lf 1990891) (lf 1990891)) (lf 8657969249)) (node (node (lf 6789122479188201341064) (lf 138549404860528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1135011022429913244) (lf 981884780768084022) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 62129722662957) (lf 134152364916786) (lf 62129722662957) (lf 62129722662957)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 6509830169) (lf 819738698689380376) (lf 6509830169) (lf 6509830169)) (node (lf 14564352149) (lf 1004421474092253204) (lf 14564352149) (lf 14564352149)) (lf 16577781943)) (node (node (lf 24740957921293) (lf 89620398997528) (lf 24740957921293) (lf 24740957921293)) (node (lf 6863008549520194945170) (lf 7896017197248293535772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956382669815962) (lf 76974940848136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792889672658288700)) (node (node (lf 12147990677) (lf 1116999922052169780) (lf 12147990677) (lf 12147990677)) (node (lf 16711622839) (lf 7516979244) (lf 16711622839) (lf 16711622839)) (node (lf 134156258181349) (lf 101165002326036) (lf 134156258181349) (lf 134156258181349)) (lf 3326221)) (node (node (lf 14698111123) (lf 85764859985936) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 1135009369001033786) (lf 1663171) (lf 1663171)) (node (lf 70926084186217) (lf 120958896275516) (lf 70926084186217) (lf 70926084186217)) (lf 3227975))) (node (node (node (lf 81373256810629) (lf 3408255) (lf 81373256810629) (lf 81373256810629)) (node (lf 12282290311) (lf 9150395792063801491480) (lf 12282290311) (lf 12282290311)) (node (lf 65426915254343) (lf 14966997074) (lf 65426915254343) (lf 65426915254343)) (lf 113643491687329514818043960)) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950966136882) (lf 981870486714171420) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810589) (lf 111059801817096) (lf 1810589) (lf 1810589)) (lf 9445872513900345131228)) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 837768493180338228) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076870068535266164902) (lf 97867675353126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773)) (node (node (lf 85837127663781805736280076) (lf 6442811408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1777863) (lf 981902374027870294) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 120959835799626) (lf 16846332147) (lf 16846332147)) (lf 3277139))) (node (node (node (lf 13355901063) (lf 102265520603152) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 83569326800920) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526963769369) (lf 1004411580500721714) (lf 66526963769369) (lf 66526963769369)) (lf 9445854497302812360920)) (node (node (lf 12013707411) (lf 100066497314860) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 819754091852234796) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 8117513223126915891208) (lf 843877) (lf 843877)) (lf 2105595)) (node (node (lf 84628054252200188107210772) (lf 1117010366271782998) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 981883682330198068) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960523) (lf 111062083518506) (lf 7449960523) (lf 7449960523)) (lf 3522857)) (node (node (lf 121508719730829) (lf 1116992771199516688) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328519691862294538) (lf 1135043453861691488) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250681396) (lf 7453313361573549899818) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3277149)))) (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 1269911) (lf 1135043453861691408) (lf 1269911) (lf 1269911)) (node (lf 12470404365078690807826) (lf 1062926485121916940) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023543) (lf 7453376421863937851452) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 734172511369134104) (lf 11476770955) (lf 11476770955)) (node (lf 63225610018867) (lf 819740897712635932) (lf 63225610018867) (lf 63225610018867)) (node (lf 104576584825608357357961242) (lf 972888576562495562) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072701)) (node (node (lf 10268876947) (lf 138551552344108) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136309) (lf 117653516173356) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990819) (lf 134149814779916) (lf 1990819) (lf 1990819)) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 702645106632753168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548449) (lf 1116992771199991862) (lf 1548449) (lf 1548449)) (node (lf 13429734148749317144620) (lf 111063023042616) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522875))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1319065) (lf 981868287690637336) (lf 1319065) (lf 1319065)) (node (lf 16443482329) (lf 11946156082) (lf 16443482329) (lf 16443482329)) (lf 66528440393817)) (node (node (lf 9887652997286160605194) (lf 1116976278524944408) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8929061901273685835922) (lf 9150395794262824747036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 7748263089678137262088) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245757)) (node (node (lf 1677910035) (lf 100066497511478) (lf 1677910035) (lf 1677910035)) (node (lf 136901614280857) (lf 138546787516460) (lf 136901614280857) (lf 136901614280857)) (node (lf 7047274535) (lf 111060607123476) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 8043618171440365453450) (lf 963856087935844368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 117654187327566) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200723052) (lf 13288128580) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195211))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981061849222) (lf 819738701508034584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215052822) (lf 14967079004) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775554777)) (node (node (lf 1224996691971784716) (lf 89620667285532) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702859460787) (lf 963856088607408156) (lf 134702859460787) (lf 134702859460787)) (node (lf 794719) (lf 129751499767816) (lf 794719) (lf 794719)) (lf 9335178535360133824700)) (node (node (lf 1253401) (lf 119857706909774) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 963869282075787316) (lf 138001260044443) (lf 138001260044443)) (node (lf 7584161893) (lf 108862791794726) (lf 7584161893) (lf 7584161893)) (lf 3522845)) (node (node (lf 103914386186389) (lf 819754091852234768) (lf 103914386186389) (lf 103914386186389)) (node (lf 14564253833) (lf 1135024762163822678) (lf 14564253833) (lf 14564253833)) (node (lf 16577880243) (lf 120960372670546) (lf 16577880243) (lf 16577880243)) (lf 3490135))) (node (node (node (lf 1677795335) (lf 117653515821072) (lf 1677795335) (lf 1677795335)) (node (lf 1053944578863022218) (lf 8043744270026546003992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1549304248956297240) (lf 1004421476508172344) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 9445854497302006923448)) (node (node (lf 12013756563) (lf 10939383852) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 981883680853491756) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 6936642381429482881036) (lf 942187) (lf 942187)) (lf 2056439)) (node (node (lf 84122774184073) (lf 1117012567442522202) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570745373) (lf 1116991671688233012) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846266603) (lf 127554758180906) (lf 16846266603) (lf 16846266603)) (lf 3326251)) (node (node (lf 8117414157133615939724) (lf 1116994970222805008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1810635) (lf 1004384089891045384) (lf 1810635) (lf 1810635)) (node (lf 139104933028083) (lf 8117396152626348228658) (lf 139104933028083) (lf 139104933028083)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 1826967) (lf 702645109988229144) (lf 1826967) (lf 1826967)) (node (lf 16309215443) (lf 801722103908155412) (lf 16309215443) (lf 16309215443)) (node (lf 113038991888536552793096246) (lf 1062970465587003460) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11476885643) (lf 810737553325326360) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 981870486713892892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139035) (lf 1099000918718709842) (lf 138003542139035) (lf 138003542139035)) (lf 70926889558125)) (node (node (lf 86321931657349) (lf 98961281540148) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825639449) (lf 117654187327532) (lf 3825639449) (lf 3825639449)) (node (lf 7852597349) (lf 846753700323491852) (lf 7852597349) (lf 7852597349)) (lf 3285391)) (node (node (lf 6107144219) (lf 837753097467133968) (lf 6107144219) (lf 6107144219)) (node (lf 2105505) (lf 1135009369000886330) (lf 2105505) (lf 2105505)) (node (lf 138554371817700) (lf 127555697705016) (lf 138554371817700) (lf 138554371817700)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 1134990677302935576) (lf 1368227) (lf 1368227)) (node (lf 134155184308434) (lf 14966784056) (lf 134155184308434) (lf 134155184308434)) (lf 66528306077785)) (node (node (lf 10537246853) (lf 1134990677302861848) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864371) (lf 819740901605031964) (lf 64325255864371) (lf 64325255864371)) (node (lf 1567320846287716380) (lf 8117233999950018412552) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 141304224719069)) (node (node (lf 5838659603) (lf 1135007172595253302) (lf 5838659603) (lf 5838659603)) (node (lf 33539064487979) (lf 7896026217641687826484) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 129752305074196) (lf 16577798375) (lf 16577798375)) (lf 3277077)) (node (node (lf 51131384602653) (lf 1116978477548142608) (lf 51131384602653) (lf 51131384602653)) (node (lf 47834057990151) (lf 1135026961187029070) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986913395) (lf 15570108484) (lf 7986913395) (lf 7986913395)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 89620666875920) (lf 4765048839) (lf 4765048839)) (node (lf 7046897673) (lf 7896044216647034552344) (lf 7046897673) (lf 7046897673)) (node (lf 8191327264458147414166) (lf 15838576735) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956283625)) (node (node (lf 1812111379) (lf 89620667432988) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 981870488190664732) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827035) (lf 8707664918298619166728) (lf 1827035) (lf 1827035)) (lf 1056879)) (node (node (lf 18143619751945) (lf 10939662414) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126003273486385306) (lf 1116991671688085556) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16712016103) (lf 127554489745446) (lf 16712016103) (lf 16712016103)) (lf 3473695)) (node (node (lf 121508719730843) (lf 981883680853491728) (lf 121508719730843) (lf 121508719730843)) (node (lf 1908873) (lf 119854284406874) (lf 1908873) (lf 1908873)) (node (lf 2007157) (lf 129756868477016) (lf 2007157) (lf 2007157)) (lf 3293529))) (node (node (node (lf 10268778631) (lf 119857706909712) (lf 10268778631) (lf 10268778631)) (node (lf 59927477723149) (lf 9298122867041077215256) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711885015) (lf 115455096930372) (lf 16711885015) (lf 16711885015)) (lf 8389615675)) (node (node (lf 1220629) (lf 119857706909740) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1135006070465789996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 93467883945996) (lf 1925349) (lf 1925349)) (lf 2023647)) (node (node (lf 119309428007063) (lf 7516979267) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091067) (lf 9298276004821570879540) (lf 16980091067) (lf 16980091067)) (node (lf 16040943787) (lf 103366038880306) (lf 16040943787) (lf 16040943787)) (lf 3277107)) (node (node (lf 270359) (lf 117654187327504) (lf 270359) (lf 270359)) (node (lf 15906463885) (lf 122604673859592) (lf 15906463885) (lf 15906463885)) (node (lf 139104664576181) (lf 8117459203021131530290) (lf 139104664576181) (lf 139104664576181)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 702645112269930520) (lf 2214830105) (lf 2214830105)) (node (lf 133605361344659) (lf 122605479165972) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 8707854113463434182744) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 107212584894488) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 1134992876326191132) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675210) (lf 1099000919121363032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727329235005)) (node (node (lf 10268876933) (lf 107214464090164) (lf 10268876933) (lf 10268876933)) (node (lf 11511308765289750364184) (lf 119853210615852) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7852564549) (lf 8707908114877520871436) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 10537361547) (lf 83569326358544) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 981886980865081402) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 108864268189756) (lf 7584211023) (lf 7584211023)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 3691307015) (lf 7896017195049270280216) (lf 3691307015) (lf 3691307015)) (node (lf 134155184259220) (lf 13288333382) (lf 134155184259220) (lf 134155184259220)) (lf 66527500640313)) (node (node (lf 1140973575) (lf 89620667007004) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286613) (lf 837755300114546716) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353243) (lf 97865662087176) (lf 16980353243) (lf 16980353243)) (lf 139104664527069)) (node (node (lf 12282175639) (lf 102265520914490) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 9297978767246163886132) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911015) (lf 7969840197942238478356) (lf 16040911015) (lf 16040911015)) (lf 3424537)) (node (node (lf 51131384569869) (lf 102258474057744) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 136347495825486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986896947) (lf 118760544075846) (lf 7986896947) (lf 7986896947)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 98966985670672) (lf 13355786375) (lf 13355786375)) (node (lf 162734700691464) (lf 9150422813661565763608) (lf 162734700691464) (lf 162734700691464)) (node (lf 1777753) (lf 122606687125542) (lf 1777753) (lf 1777753)) (lf 136905641107641)) (node (node (lf 5570256915) (lf 1116982328255512604) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296319124) (lf 1134992876326617116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12986944728738600517664) (lf 8707691939896383438856) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 974959)) (node (node (lf 48932092846101) (lf 138551552344142) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064504349) (lf 963869283820683316) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 101166478721066) (lf 7449976939) (lf 7449976939)) (lf 3326247)) (node (node (lf 103914654638221) (lf 1135006070465789968) (lf 103914654638221) (lf 103914654638221)) (node (lf 58829979639883) (lf 1135026961187209306) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727597867109) (lf 134155183489116) (lf 68727597867109) (lf 68727597867109)) (lf 3490139))) (node (node (node (lf 1006739467) (lf 6442999824) (lf 1006739467) (lf 1006739467)) (node (lf 1400975) (lf 9298140881439586730008) (lf 1400975) (lf 1400975)) (node (lf 1777817) (lf 120952655151172) (lf 1777817) (lf 1777817)) (lf 16980599003)) (node (node (lf 29139004497941) (lf 7516553251) (lf 29139004497941) (lf 29139004497941)) (node (lf 828762948696850582) (lf 981884780365135916) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925351) (lf 9395798028) (lf 1925351) (lf 1925351)) (lf 8658067569)) (node (node (lf 101715094446217) (lf 138549404860512) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 100062001217590) (lf 12685058205) (lf 12685058205)) (node (lf 9224444023324234301610) (lf 118759201898546) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424567)) (node (node (lf 221199) (lf 119853210615824) (lf 221199) (lf 221199)) (node (lf 15906611341) (lf 1099000913752653832) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028021) (lf 1062950674377506872) (lf 139104933028021) (lf 139104933028021)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 1319063) (lf 138546787385360) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339913230) (lf 909804096918732812) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549813) (lf 8707908139066776682552) (lf 16980549813) (lf 16980549813))) (node (node (lf 5033517067) (lf 136352529055760) (lf 5033517067) (lf 5033517067)) (node (lf 130853293572238) (lf 1134990677303492632) (lf 130853293572238) (lf 130853293572238)) (node (lf 67626206978123) (lf 1044943972181205062) (lf 67626206978123) (lf 67626206978123)) (lf 16846250171)) (node (node (lf 10182836931263069331460) (lf 136347495456812) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 102261024309292) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 120955675049996) (lf 1925315) (lf 1925315)) (lf 17249050873)) (node (node (lf 7969714099905612644488) (lf 138551552344176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516155) (lf 100063075106870) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 103366441533496) (lf 68727060930605) (lf 68727060930605)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 6509830161) (lf 837753097467297816) (lf 6509830161) (lf 6509830161)) (node (lf 16443482323) (lf 1044916484390510612) (lf 16443482323) (lf 16443482323)) (lf 16577650871)) (node (node (lf 24740957888517) (lf 107212585041944) (lf 24740957888517) (lf 24740957888517)) (node (lf 8929061901273753084066) (lf 8043591149838238384156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 6789032397843495747592) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 12147925125) (lf 1135006070465789987) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297241) (lf 136347495694380) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892455) (lf 103364025614356) (lf 1892455) (lf 1892455)) (lf 3375377)) (node (node (lf 12550627467) (lf 810733698323546128) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 1116994970223247418) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242088) (lf 127555966140476) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260743))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 9297969744653746339864) (lf 15503646887) (lf 15503646887)) (node (lf 65426781003847) (lf 14496292952) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955258445145505848)) (node (node (lf 10035172900632860393480) (lf 878301993364799516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 85768350056476) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353181) (lf 118756383326216) (lf 16980353181) (lf 16980353181)) (lf 9445872513900345131196)) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 837768494254080052) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 101166210285606) (lf 1908841) (lf 1908841)) (lf 3440925)) (node (node (lf 85837127663780156267462668) (lf 7516553232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1908935) (lf 9150566962934502342742) (lf 1908935) (lf 1908935)) (node (lf 16443662547) (lf 127556905664586) (lf 16443662547) (lf 16443662547)) (lf 3359063))) (node (node (node (lf 13356032135) (lf 107214866432016) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 83570400542744) (lf 12550758539) (lf 12550758539)) (node (lf 1549304248956297302) (lf 1004418177570586674) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 9445854497302812360888)) (node (node (lf 14161191059) (lf 107214597963820) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 837768490630152236) (lf 65424633258007) (lf 65424633258007)) (node (lf 876645) (lf 8707836055084459556872) (lf 876645) (lf 876645)) (lf 2105591)) (node (node (lf 84628054252196339615170568) (lf 119859854442586) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661785629) (lf 9150566944242804670516) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449960491) (lf 115460130095146) (lf 7449960491) (lf 7449960491)) (lf 3162411)) (node (node (lf 6936696433977169445004) (lf 102259816349712) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15772377291) (lf 1135043453861691504) (lf 15772377291) (lf 15772377291)) (node (lf 13724918087124272316468) (lf 8707691958588081111082) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 1269903) (lf 702645107706527768) (lf 1269903) (lf 1269903)) (node (lf 12470512451469747699730) (lf 9932890132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 8117540273311982485564) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 878287699444989976) (lf 13624254603) (lf 13624254603)) (node (lf 63225878454323) (lf 837755296490553372) (lf 63225878454323) (lf 63225878454323)) (node (lf 104576584825608357357895706) (lf 1044946171204460618) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732084845)) (node (node (lf 99516339626131) (lf 819754099167117364) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 6443089964) (lf 3825655833) (lf 3825655833)) (node (lf 1597603) (lf 6936777489418304241676) (lf 1597603) (lf 1597603)) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 83565836697616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105533) (lf 9298276005921082507318) (lf 2105533) (lf 2105533)) (node (lf 13429788191944845590572) (lf 115461069619256) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309885))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 83569326522392) (lf 319523) (lf 319523)) (node (lf 14832836757) (lf 14966734898) (lf 14832836757) (lf 14832836757)) (lf 66528440295513)) (node (node (lf 9887652997285959254020) (lf 1116982327987077144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482805) (lf 9297969746852769595420) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 8117197971152999383048) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180253)) (node (node (lf 1677910023) (lf 100066497658934) (lf 1677910023) (lf 1677910023)) (node (lf 16711622809) (lf 1135043453861691436) (lf 16711622809) (lf 16711622809)) (node (lf 7449927751) (lf 118757188632596) (lf 7449927751) (lf 7449927751)) (lf 3490065)) (node (node (lf 1286173) (lf 981870486713761808) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 1117010363385823310) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200723048) (lf 13556596804) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3244363))) (node (node (node (lf 2617368583) (lf 13086588963) (lf 2617368583) (lf 2617368583)) (node (lf 3825524745) (lf 819738702581776408) (lf 3825524745) (lf 3825524745)) (node (lf 135804250415255) (lf 15570108511) (lf 135804250415255) (lf 135804250415255)) (lf 136905775554745)) (node (node (lf 1224996691971784712) (lf 107212853329948) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702322573461) (lf 963856089681149980) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 134149546344456) (lf 778331) (lf 778331)) (lf 9445872510601273245884)) (node (node (lf 13745439023113) (lf 119859854393422) (lf 13745439023113) (lf 13745439023113)) (node (lf 846779546229620890) (lf 981883680853704756) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8121032805) (lf 111061815083046) (lf 8121032805) (lf 8121032805)) (lf 3359007)) (node (node (lf 121506572230805) (lf 837768490630152208) (lf 121506572230805) (lf 121506572230805)) (node (lf 15637995657) (lf 1117010363386036310) (lf 15637995657) (lf 15637995657)) (node (lf 16846315731) (lf 129756465823826) (lf 16846315731) (lf 16846315731)) (lf 3178841))) (node (node (node (lf 1677795333) (lf 117658683621392) (lf 1677795333) (lf 1677795333)) (node (lf 33538124898317) (lf 963853889584152600) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777879) (lf 1099000916973879352) (lf 1777879) (lf 1777879)) (lf 9445854496202495295672)) (node (node (lf 14161240211) (lf 13086867500) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 98962489376812) (lf 101717107957911) (lf 101717107957911)) (node (lf 876579) (lf 666609715228344332) (lf 876579) (lf 876579)) (lf 2056431)) (node (node (lf 101715094462613) (lf 1135026965952036954) (lf 101715094462613) (lf 101715094462613)) (node (lf 11658900734476825231388) (lf 1135006070466150452) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 15906726091) (lf 129753781469226) (lf 15906726091) (lf 15906726091)) (lf 3391789)) (node (node (lf 8117414155484147122316) (lf 1135009369000722448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1941707) (lf 9127583752) (lf 1941707) (lf 1941707)) (node (lf 16712114419) (lf 8707691962986127622194) (lf 16712114419) (lf 16712114419)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 7895909108658213191704) (lf 1826959) (lf 1826959)) (node (lf 14430134419) (lf 1004400583371014164) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 8560262138778398425162) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 819744752580083736) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 85768349777948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 990910671653404760) (lf 138003407855819) (lf 138003407855819)) (lf 70926889558109)) (node (node (lf 99516339658901) (lf 107214463942708) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 117655261069356) (lf 8120639541) (lf 8120639541)) (node (lf 7047258181) (lf 8560136003903971360780) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 3959644179) (lf 83568118398992) (lf 3959644179) (lf 3959644179)) (node (lf 140750106329248) (lf 963872581281824826) (lf 140750106329248) (lf 140750106329248)) (node (lf 1957999) (lf 129754720993336) (lf 1957999) (lf 1957999)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 6715425574329711493144) (lf 1400995) (lf 1400995)) (node (lf 120960776290452) (lf 14966816828) (lf 120960776290452) (lf 120960776290452)) (lf 66528306077753)) (node (node (lf 85771370446980) (lf 1134996726496591896) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661834773) (lf 9150404801462079504412) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810651) (lf 8707529810309797806088) (lf 1810651) (lf 1810651)) (lf 141304224719037)) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 819754094670823476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863)) (lf 3326229)) (node (node (lf 33537050976269) (lf 1134992876326060048) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 7516979278) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 15838576708) (lf 7852679251) (lf 7852679251)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 107212852920336) (lf 9597689991) (lf 9597689991)) (node (lf 162731479318536) (lf 8043618169236979400728) (lf 162731479318536) (lf 162731479318536)) (node (lf 9076798002144061571222) (lf 15839518828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141303956283609)) (node (node (lf 3422724115) (lf 107212853477404) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460757) (lf 9150566931048665137180) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827031) (lf 828737102790721544) (lf 1827031) (lf 1827031)) (lf 1056863)) (node (node (lf 48930482233365) (lf 13087146062) (lf 48930482233365) (lf 48930482233365)) (node (lf 1126002723126591642) (lf 1135006070466002996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16712016101) (lf 129753513033766) (lf 16712016101) (lf 16712016101)) (lf 3490079)) (node (node (lf 88521223348365) (lf 98962489376784) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638143113) (lf 1117012562409160794) (lf 15638143113) (lf 15638143113)) (node (lf 68727597867123) (lf 134154915053656) (lf 68727597867123) (lf 68727597867123)) (lf 3359067))) (node (node (node (lf 10268778629) (lf 119859854393360) (lf 10268778629) (lf 10268778629)) (node (lf 1351139264859291660) (lf 981868288093667352) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14564384921) (lf 122609640030276) (lf 14564384921) (lf 14564384921)) (lf 8255135803)) (node (node (lf 15944596496403) (lf 119859854393388) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 837769590141796396) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 97865930522636) (lf 1990885) (lf 1990885)) (lf 1958111)) (node (node (lf 88520954912905) (lf 13087146080) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399665309) (lf 837769592691966006) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846250187) (lf 11945934898) (lf 16846250187) (lf 16846250187)) (lf 3326259)) (node (node (lf 270351) (lf 117655261069328) (lf 270351) (lf 270351)) (node (lf 1941725) (lf 909801897895477256) (lf 1941725) (lf 1941725)) (node (lf 16443662517) (lf 8117414170323392626744) (lf 16443662517) (lf 16443662517)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 9150287705672744402968) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 891794096455729172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 8707908158857985982556) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559947) (lf 963859940656201752) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816485367955) (lf 6715425576528734748700) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191345281055680184474) (lf 1044956066809110620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68726792364093)) (node (node (lf 12147957909) (lf 98966986162228) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 119854284357676) (lf 12416639157) (lf 12416639157)) (node (lf 15906709733) (lf 91269397528596) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 12550643867) (lf 83570400100368) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 9298140900131284402234) (lf 614467) (lf 614467)) (node (lf 1958123) (lf 111063291478076) (lf 1958123) (lf 1958123)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 6912663591) (lf 8043591147639215128600) (lf 6912663591) (lf 6912663591)) (node (lf 134155184308372) (lf 14966898758) (lf 134155184308372) (lf 134155184308372)) (lf 113643749955258445950943320)) (node (node (lf 5301739535) (lf 107212853051420) (lf 5301739535) (lf 5301739535)) (node (lf 64325524332597) (lf 9150422815860589019164) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832853149) (lf 101164197019656) (lf 14832853149) (lf 14832853149)) (lf 139104664527037)) (node (node (lf 14429659287) (lf 107214866743354) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393267) (lf 837768491972378676) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781959) (lf 990873288056537108) (lf 16577781959) (lf 16577781959)) (lf 3473689)) (node (node (lf 85835946946058649289785356) (lf 5234851856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15503909063) (lf 138546787516494) (lf 15503909063) (lf 15503909063)) (node (lf 8255332403) (lf 120959567364166) (lf 8255332403) (lf 8255332403)) (lf 3162451))) (node (node (node (lf 11208351879) (lf 107214463729680) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 9297996766251510611992) (lf 1400875) (lf 1400875)) (node (lf 66526963769431) (lf 1099000915765919782) (lf 66526963769431) (lf 66526963769431)) (lf 141303956185305)) (node (node (lf 5570453523) (lf 1116999920441557020) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675319574676) (lf 1116978477548830748) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 106390194929471084095537184) (lf 8117414143935113560072) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 909407)) (node (node (lf 48932092846089) (lf 117658683703382) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 9150548929844295155764) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255283307) (lf 103365502009386) (lf 8255283307) (lf 8255283307)) (lf 3424553)) (node (node (lf 103914386137229) (lf 963870381587218448) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 9298276025712291807322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727597867061) (lf 129757942218856) (lf 68727597867061) (lf 68727597867061)) (lf 3539291))) (node (node (node (lf 1812045835) (lf 13087014928) (lf 1812045835) (lf 1812045835)) (node (lf 1958059) (lf 83570400690200) (lf 1958059) (lf 1958059)) (node (lf 16711884953) (lf 127550328922180) (lf 16711884953) (lf 16711884953)) (lf 16980598971)) (node (node (lf 10182728842672787832836) (lf 10939662380) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986675685277862) (lf 100062001020972) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990887) (lf 108861046964236) (lf 1990887) (lf 1990887)) (lf 8658067553)) (node (node (lf 119309428007061) (lf 138551552344160) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 963870382258569270) (lf 16980091061) (lf 16980091061)) (node (lf 1941613) (lf 120958225186866) (lf 1941613) (lf 1941613)) (lf 3473719)) (node (node (lf 188431) (lf 1117012562409111568) (lf 188431) (lf 188431)) (node (lf 129757137682572) (lf 666609717040283660) (lf 129757137682572) (lf 129757137682572)) (node (lf 16712114405) (lf 8707773031077955321912) (lf 16712114405) (lf 16712114405)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p34952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133426f44db899a136a26ec4cd09b9396e26a8e5a9e231bbc7884f0f846a3c3a773c4d71dcd3c161948f049dc3089c76442498ad23b82061c0c3049119be2e9866e9cdb0e6c7364e6b847239aa74cc3871d311c7e1ce871e9d3f135474f449d89aa12721f5c3a507d538c611c8e30849b08d4126426d846e09b2152c23905490aa611c82a8883f0e9c20f445b89ae116a22cc4d708b1115e26b8456855b08e415642a784720a9a155c23905550f0e1d183c288a7135c229445589ae1152252c4d50949128626a84a0893f135424f44a389aa128a7a4c3a31e913d0e1938f429e7f11dc79f4efd846e3bf278fc50f1e3d399e26b8e6683e308e40f84e55846a39527b7c0411e2a04a27b6ce671ce6105c20a82aa9ed705947b4c7ed0e7b209c39e4f4d89ae31247a68b5e9c5f087c0528e2f03fa06fa7b3ce33049a14e41ec4f658232061a3a8c75104053d8e01e8e809ec304147afced71d013d7606c83ae9eb714842ac8f5989fe182a3afc8270ebd3c9e09f8f27030d1f363f987cc8efb209c3be4f57895e2db27aac5e71ea73a047a8c79d10393d3e06b83ae9e9b11845b64f4b80b6019c1ec4f4980ce150c1e14f47847219fc33c82ac9e8b030c060802e9e8718747a0c13d06013cfe09f8f289e7b064c0e14f3b84421fd40e1874d8f261d3279cc1c304ea070279bc67f06a13cd6134835089c713342714cdf827a0bf265ac7ed104b209c4124cb3996632d40dd81bd194532d665a81b7195d32ce6598ca90372337a799c05b1e63010403c4f2f943e29741b08a329e5b1dc43ca4f2b8dce1bb436243af873600f40818ed7075d3ca626b8623077e1162793c4d71c663c3c3118458916722cc03888869e4b010c72c4f238a721562790ca8100e2281278fc5010046093278ec205041a06123b6c7910ed93c6e1878ab69e33006c01180789e2f3c347874f15803e01e2789c2ad005e099c0d383549e231ba42b586ca9e1f016c1264f0d8a8214f437c429584660a52785c67f06a53c262b1823104e23a1a783c709072d3c161168f0386fe0e5a780c67f06a93bfe0cf81ec9dfb15ec04c826c9df71bec2ef86a49df316842cf85109def110c2354ef584620204131470f84e61c3a779c3c307b13bc650280a515b53bbe5908ad7014a27fa776ca1f134202945194eeb8dda1b943364ee98dfa1a92773c13f08ad3b9601d83b09dc7081410681869dc308c404382629dbf171c21b43b18a360ec2387c51b0ac60e6c118808100761c3a3cec7e70f393b76102820d03193b6e29186bf0c153b661cd81b91cda3a4476bc79f0e6f1e4439b4ed589fa13fc3454ed389ea13dc3454e338a8638ca768c6ef0dda091c1828ecf84260a1a124c6ef04920a1a766c7090d953b2e41a883710193b26266870509c13b1e28c869b0b1d3b1675487070df13b0e32986610df13b0604382608ee320bc3b84ebf9b12093c6a5418f9b6e14646dc418b8316081c0c7466f81e2107a174c38905d10eb601b83ad00e619bc3cb4ebd806e0eb275dc3a300c20f0a75cc4d71c7200bc0cd82189d6f133427081c11d6b1fac759c8370e893ac61168eaf827e0632756c705099a16742038eab8b5e392672487b69d5319ec33c85109c6708d47194ea78a4217ec2ac4ea58a42196c2ac4ea38cfa13043654ea1832a123a74fc681083212823f8c7f30fe13a7602180e1005d3a6e09e822d0646063274cc67703320cda74bc4d50d121be274ac47b0aaa1992749c5fb0d9107c62e980f1055107be0f7820503e13a1e2788e870b1d3a4615d80d702091c7e2988055077919be418871e8cd719bc373866a9d1f1f1c42187389d1b1a642c74e8b8f421e521d4c39b07513a262788e87900220bc3fb4e858d3217a2741c5610b193a061cd83b09cff158c139858c9cfb08a40c44e7b816e072c0eb82189cf30eb42c78e718f32200e40f88028ecf39c43b34e77845a062238ac715103617a2387c2630ece1c3c73ac795076139ce313814906011eae3d58e71905e1e52737c17702da0862736c51d007a0ec2735c5d10d120aaa734c0d90209399e313814908ad3996110820309be1d3c42187e89cc71a940678835106e1ca239ac8090e69398632586550df1397e099860f02d2191c72ec7410fe620aa72dc67d0941396604680b69caf194432f86f89cab14e417980630499394e728817902513946070821902de04a2727c5610b1d1d763438350800f001c002875c81c704a401280b681c3038c07082189c9b1dc441788188d9f09c46b546cd8d9a1b943674e2d84720b3c716475d8b720a5238ec71d0eb91ea63f387a89c971b8c2d788411c93210c4054e47905e1eaa3d0c70f0f4139162b185611ac9390e41787669c8304fc10c47838e3a1e0a3e2c7150f891ffe29583ba8e231c443ff47758e2a1dd23d1c7110f4538fe38c876a8f671bf42d747198e321eca3adc82f0eb51dce3b98769903e1da2004c009000a103a71ec0d11c771fbc396c8130e5938e60a18147005d38de0a28141005d38d609d8139005d38ce033824c9c630b1c07282a89c5f02940634e2d81ca17241544e2b840e08340f64e298412083c0f64e279c4e38a47158daa9c4f389c15f82b11b0938ae15a8d749c53361c713cd99057235ca712c6eb00be018c10c43ab87360eaa711ce231c4a00cc6754e259962388e01a80391949) (ReplayFast.packedGroup 6 0xa1a7f4cb7113b63fb45ba892512461c247f884a709563fa45b385910b260fbc26a867d0946127410781ab0352106413685111e1a16841434ff18e0a087c27087ef0e5a2bcc0528fef819a02fc5aa4fed895e2dc4579836d1f993fae25786ff09c13fa606384a709561b2c33e8b669fcf064c7f2c6750671390626b8e409fc70454084802e9fc33e842d64fdf89c63da40b44fdd816a048c0f44f858e0a3e147704fbd8cfa3ef27edc73d0e553f6671d84e29faf084c0c24fd59c6e0c0a7e9c5871eed3f462578fcc9f9f1a242524fcd844202947708faf0fde07f439680cc8b1b19d40c984af0dfe08843f487eb0f0a3acc4048339038a1a9c73d80810ac616344008e4304c13eae2ce8faa85471a0c0d182a306ad20fe353874d8e9a20fa7e5c1990cee0ce27e4c1c51f1a03327e3c2090426061a7e2c13d06053f0e7c284e09f8304cc0b44fbf8342128a7dec41309393eee2ce84049f7306542568673091d3ebe1108fae9f6f08a408c81e896bf1bf45af8ee09f6b07fc0b046d583561a2425145b18de611622d5c5b10daa16aa7d9c22109c12d7e3f587ef1012204435386db0b59031e0638381018e2ab45af8b6d0442133423e8b5513b60d6405f8af3014a0dd4116838b019a2d24394872d070e064c7598755037e04ac07a81889f63164c30286c49f5f3b847d6ceb503893eae05f840496bf031c5568b6d1f5612ac5b3867d094e276c522807104422dc45aa8705017e167406787270e5a1edc3f7840509c60f6c230849d08262d7a7d5caad16da29144ed807104422dc45aa8ee1017e3dfa7d4c72d019d3e9e7d085ae9f4b064c0e24fa381ea07a27d0cf9b09c53e7e2ce85ae9f3b13847cdc7f110293e663db87269f2f14e47874f95819e3e4e7ba85ae9f2307147c7c0d11f1b1cb43a44f8b8f8a1e6a7c4c67309193e1e76586a69f0b1a9c7c1c8090fd53e067708f7f9c76033a7bec7f109c13dee3ce87569eaf1fe43f44f4d8e361fa2651c071014a034259dc071014a328a063c38b1eae031c23e822b124a248c08c818b031201dc1068e35098a02cc0f440c787163d5c115837316ea29147a68f7b094e2db4266822509522d9c26a81a113b6031c0cb8079007e01040f4419780ae016410c40c780e211bc5af8133034213545a48387035e24944918cc3197e0c3c59d8f7d03d232c404e80b3016a00f471b83ab04321e7c05c8737018e041439381970e353df60d08e9f0246044421282ab0942127c37683e91c6e0c027bdc45d06e62d2433a8af306b2276c1118b6d0dfe137c3f588090d4e161c5b84f6d8e2e1d5a7a6ca4504560dcc5ba892512463d345b68f7b1eda129c2548b6703423a7c7be8d91061e2cec7bf81e9007e02cc03c8e3700ae08627bfcf330082044403c82ab00b20bf27becb7509522d9c0d084a708c22d7c20984a10dda0f242294f6d86e63d344918f7d061e2cec7b68b5f08c213146e84f7d898a364a7bdcf4d06e6248c4ed8071197e331c187846116763db45af4f798a3e15627abc3591ead38f671e8ee09ee7080c3fe4f5796ea2ab47ab8f729eef03342d68f758e62205a7b9cb7516da276c5b88af31dc202942c387eb1ee31dbc13c4f67807e02dc793c01d00f13c5e28e8f549e27147c7914ed988fa3d92760c0b3005d3af633988129d6f02fc0674ea1948a0cc45b6846116be3a560a486271cce105418280f105553a4e37f8e91895e137a746c78d0fe93a1607885d3055539ee35285190d4d39e611c8f129ceb147473a4e65808639ea72fc4cd1cc921361cd8e78909708d47b34849846a3c9a423c2351e2d21161108eb6875b0e6c1d6484388c6397a41bc2351e8920d628c8e849063146474643b187360ec2417c39b1d79209e01e8ed8903f15a47604813899e3a823ffc39d0ffd1fce01e8e908fcf186474a47dd8e0e3a4a131c23104c50996118826484c308c413044e1899a13821dbc39d076d0ef61ce83bc85d70e241754243845e090a1f1c39f07c50a5e11982968f2700f41d5440f8742103a1dcc39d07710eee1ce83ba88170e84205440d87421032247c4cf091d101626984048ea71e4c3a9478d8f261e323b2c7930ec91cc63c9873084071fcc101474b8fe61d2a3dec7f30f791e463f987dc8e5f1fcc39747418fe61d02008c79100211c963c887248e431e4439047778f221dda38bc7e70e2d1f563f387d49023204c40847bb90261eea3b0c8130ec11f2e41387ca901320dc41a47d9906e1f623c3c8370f0d1dbe41b876e8ff3210c3fc471b90861c6a3ebc8430fad1f1e42187c68f6f210c3db478590861e123bdc8430ef5185640486149037202440d47e590121f923e9c8090fa51f8e40f87e28f5f207c3d74723903e1c8a3e8c8310fa11fde41787f68e1b20bc38647bf905e1efa371c8490dc5210642686e29043211437147fd90961b8a3fdc8470dc51fe642086e28c2b208430a44f18ff213c23fbc7f709e11d663fe84f08eaf1fec27842038eae080a3aac75504051d4e3ac82028e9f1d4c101471b8e9e080a008c71b00211c5e38b80108e271c4c008470d8e1a00423a2c221099a13843f588370e8a064c0e188350cea1a943f488430f0a0aec19bc387066d0ce61c38338891b133c246444b89a2112a226c4d10899101e269840687c30e7c1f043e5873e0f921efc39f07bd10461d0841089bf)) (q (ReplayFast.packedGroup 6 0x39c20f512d8ae21652895c46316b544a61d3866ea24f1a240d58354800f147440c881d0ee21e740038e808b7f16fc33a8296a24b32d4321437986f23c2a84cca192132286a891d0f721e943b628a90eca223020c8885121997a0aec658511f85564476282826ca2370cec77e4e699cd210443df8732830719f424e4175830605d410c51198342129288bc33b05553bd62b182731de9445633f86c6a137189c84d4f6d86ca17a211ec22f047a08fc7b64b9f81be17042084ac1973e2e942558ac0900b206c4024759852e1ddc3ac404f845e021402780108e3b1c743cf511389a2103a418c5631061444624283e4a21f036408147a98f521d5a886c7a10f2a3a02885c7671d01442606f870ca20f039415651059cba0592881c63701854406282860a8157020405550ff8ac61fda87ec2af054d3fde7fb8780a1f703642db840ea1f31f143d350f788c611944fa50f593f226842308a04a1e7110c53950f18a560eda877c0870ad20f92876c6350bcd43ae0db8104a1d31e043a08164a1cf03c42e982aca1cb172415350e3810202ba870c5c101be103a86fc15d020543765208a3f0952291a86dc5b90bcd436623f8668a1af0cb408f8188a16b118c85a50d5870e19d43fc4ffb8ba23fea869c6750d4d43462f986051df140762a3901d07b1433e3e284f0a07304fc0c35035a06a1a82247c7f10f2213840f9848e9fd712a433986ff04423fac1b59038a09b089c05f904d09c543360998703219708940b2873d21931fb427150c783561a2425050c58e0e17ec334503b8dfe40ea861c193218319d419b50bf8c4a0c1285ec6ff0952138285dc22716d942e611384e2a16f184c09b82eaa16b04cc307844aa1671df43c450b18512175416f50af90221b8a856c3630952384255ccae306222ae241fc365107d42ae3f687ef104a204432386dd0b4d42a6232846117a5429e71b802f05360c02852c59d0b593a7604682371d393eb6110819509563eb426f508f8626423a84ec675044212bc84e50a3862604c430882eaa143109c2524cf1837606f4678509fa13e2c8c2558a9ca13f12a42578a949f3f15447cf509d8b0e3f0a84dc14908b53f7e1128fdea13312a451050978ce63f0a84ac22502d1424e3078642a12304c40998afaa11f04c4840508d8336079a845c0ef01d60862844c45f142d421e0c98338a10b104c22950839ed20582840c703044a11947ef4b9d8cea19cc5ce507f833e0ddc0f3507d833e086283dc19f06a93b660d083e709453b061148ec11db141e62628fdd209200ba83bc7050b0e19cc25486a6a0eb3d442f1502b826e40aa492c37b124941ce3c28338a0e3067c78549db8ff2276a837c0bf043e41b67f5906b9c7603323bac705044e1dd2834c1370c26080c3c082e8a0cf043408e802e948b29140665065844e133406787270e5a1c6c3f7815109c5418e01f80b6a0c3104c22b4f8f9f1e06fa7a6c4cd08c204cc7a684e28e9f1d3c82fc73d02c1413e82781a505494176291860aa0b7106c21b504f83e2413c15350598af209b282bc0fd043a070a82ac2211fd5414e33986a6a02f405c0e15051855639ac2e984a0a09f1744250504d880a1eee3dd87eea0970bf431082aaa093066c08881e8a08f0a2c74c504585160cda821cf831dd1410607282a4a07f052422c503d827e116281dc4df20733e0c3525037883e10f27e1c6ff1f8540d67c184e0a05340a420986ed094140ce1d383a5093d40c60d084c50222106c0f483f1093d40be0cf81ea9d831314106813b02723edc7ee8ec0a05b07fc067502b8c260ba2814c413093e115c1f48e38a04f1fa4270502587d206a42515023803e04a2810c6fd043e161c7bbc0a51eed407e09e8185203b01ac067501b9f32033a80cc74d0389405e3a5878a907f064c33a883f03892d7e2c38b5ea02b010c05b4745895e1d127bfc0711efd404e1c387850e360cdc095828906013fd620384050a563fd41f2501184260c0a807c4131ccd40362308a1ea0171c943cf47178e2e1daa804c041032e00ba803c17d008240160cb8078a0073e0c26f5001827a06227f7c67b04d93f9640885aa9e031f643f54b7584462dc603880ce96db02fc06647758b3a02fc7bb412f8f8e1fa4271412d825e04b414a87750e252d260c98b4896ab066c0ce802e96930d947f24af3834207b2556c21905ee0a1a522c72d0ea91ee63ec87b893b7202c2d64925833e3c02491c22902320622063c22902323b8c0f340c396da2dc43828b4915e62d545ba84a7155a276c0638925124608ac7838a45016a02cc1fd86cd1d9a19ec33f826d0c0a3aa4061802f16cf066c08881ea948b0c1c2538227018e249449181ef1dfe07b407a819b033a04640918a45066200bc038824516ce3a862718f6902d52d9e22e8ea096ab129c38289db044e2ab42c384a916ce06845aa47ab8f563a025aacaad13b6031c11581ed03d6027408c8b55148a2054038872f01a12d265798b7113b63b843f788110e5a1fa43eb8705044e2ab40638b550afe161c5ba870909923a8c3658b670ce219fc5a48199091e0f6c1ff809d1fdd2d562d6859d16a93ffe3db84049ffb187c37c4ffb8b9a1be27fcc22b1dfd3fde3f884e29feb1c643ab4ff38826128437684569fd33e64066458d86ca1632556cfe915593fc63768ecc9fd33fa45b64fed8de6) (q (ReplayFast.packedGroup 6 0x85426b820b09c21fb43f7877d0e5a0bac067899913be46d61918188a367135c26a91a38b8e107a4d6cc292362135c26a814d135a171c20f8017234526b64d690f5a1d631224d6d177135a110c62249ada36646c461d90eb22ee145c01e8e810f361f4c26b89ad08ce15445e449ad8a2e00f474087970e2201ac0ab87950f4245f41de805108ca154c38284e10fde1cb406780f5086e13140a684d721ea26b430180fd13a546ce87580f5094e10da8d8d0eb22ee0ecc2a383d8a35f172430551a183be3c92875d0eb18753b5e76b8104a1d743ac8d791a10a2e151c60180a900720364740879f0e6e46c407f8315020946c6216918ea1d730d41c590eaa31f300c0dc8c4ca1d730d42188c11007a145c740879f0e6e46bc8d08c29231e036401e8c03186e469487551658ac6020413048238ae245923e3c7c7104546868d091af8846311276dc5231db61afc2828594a35b00fc8d151ab8e063eb28d0d1a10862304401e85171d021e7c39b80d9185210b41c591ab231f0b248c751aba34a46a608291a7989a06ec61b51a5985e0adc61b518f8de208442e482ed231d468e02d8078a34330a461a825517e200fc02d847d00f1467e19d8384a04f1c6c813519d804a466e00b80b6a333000474050cfa19e103a8c7d18f054d465e1bd86c8a32b077c80a50df81b2437a8c9c41f0875464613d8354a31f09ec1c58354a31b094c5f8512ba31644ac520518b88be119451e518989ae135431e8443178d461e05483fb1805308e26a808f07d5305e6119129182d46163d0871e9c7b089c71e50ff8462144c87f518385520d5a5eecbdd15c120c606f85c10eb102a605483ef10614606137917f837a02ba418cc1118ae02a48aa8c5118560fb46268c3b1062316c01d856304e60204289884d1d021c3c3ca879f06661efc392916d015e30bc2568b9f085631122c0c5810aa545ae34c85e2a29b0e6c2b1823122233dec7724831873620c47388ee49edb16dc2f34c9d804a04a264ac3d3086d2f765ee84ab17c5324e072812898df0d747b64c5f9d02402c05740a9815230442148c5118de325462b8513193a31042b0911118b630ec62f884d0d36324c61b511181523f662198c109eab145c7404c9598de315c13a827318a2144c0548c11193a3252777c3890c221fe264acc51186e30ac649c1e30852311461d843309863a0462d838b0f36324c2db8c35103632542f34c9d807630ea64ac2af056a0e1419d8c2e992718d4645c42f189131be1fb80a898d715c41364c5f89ae30ec62d8c45188230ac1cd8517007616dc74082310ad21e543fb852d0a5645325d7d00b1d0102a60548c1087bb102421e40a9989a0f7461d80a91882314428b8baf00761eac88840a987ba02a45d74bfd8e7205a25d7c425188902a6620916b0152316a34bc0bf044e04d67ec80ce81530f741e98c4d07ba30ec276803b18a2145c74087950f7e12142058411026a020c3cd881b0f3e1c9422e8baf1eaa178c34b847d08f613545eb8a7b095e0c547ef807101512ebe6288637175e05fc61a4baf98a218dc315916f185e30d45f882c704a60cc41768c288e270e7c8b780df0e250f761ee8c3a890f12242438f728cdf3d241ec43dd8dea45ac3758665189a31441ee866f0c6a3122337d17d175d0f7662883dd0a5a14ac77743dd98a2327401d85171d021e547238c93192a1e841cd86f50dd6199426b84d5175e18f4637843517fa0e9c33783b318d608cc3fb83dd18be44cc1ec43dd8766135438f8fe708be118c1ee8a7702fa0f625fecc511dde322c1e4825317f945f6296852b22ef135c8a6cc291e9230fa777c4d718be3d246454baf8076145c1cd809d09ae084426a91771926327474087951c8e325421a83a70cde31ac11987f7175e2f1c5eb846114f63edc7774baf89ae0f745dc8baf095611845648119229945ee26b84d5225d325626b84d509da16cc888912f192945de01d85171d021e6c40d9177086945e607282aaa2ef145c26b84d501ce107c2d9850509ee45d62f1868d0d32165462b51738e0a11747f051719f3616b28b5d16b182145be2428b9ea2d73134628842b22d630ac6208c3b0ad2145c01d8e810f2a391c8888c44a2db172407282cf055545ae215809d18a2082c10884d5187631346228c410a2e00ec740848501061e543cf879b0f7e1c943f28b9f185e172407282cf05560cec0f68c37037a02bc25a8369154d45a62b891678a46459635f85949e2b005c78a516384e6438c80583b08ff718fc41287fa9fcf015429883ba8fbf11945d747138f8a1c4a3edc2250e06137c3c6ccb50c8d16fe13990e2809f16e439b851d07360aec3f980d70bd2179c10e81950b7e0a5c14a84ad091a0d9409887db0fbe1df43c687532146013c7f351618636210a8afc51b07511c5638a879aa2bb11f421b515b82061cd639a91598f360eaa418c27310610a3e14787f6a2af06f454e515589aa454e04c857b07d511262e482aa888f1124223840308023dca8a8c01d016d453e40d85e2a29b299422f8a68a2970e2c0f5514989ae135489451478c0e1b228a2c37d03d5426684c914514ee12bc53e5145895612b45415143945a12a451a5141a25210f289fc221227b44dc270513b9dae03fa3e8c7d10f2d44e63828ee1226f3e6c2d7513580960eb2899c05b226301040be8078a25f) (ReplayFast.packedGroup 6 0x117c8fb52a785324a9c1a94e878ac23a1a8c9c4b72325448e0a69122a583039c21a52bf9d0a45b421b52bd840e0c0a95dc1ed085e079a95cc28b202d400e25790028beb17d414e82daa56f112495ace8508753d5e1c38f56a44b489495b92b514fd4ade232846317914ad622f8a70a567172415452b1882e115a94ec4d125391b4e94486d2a54b172495252278442489a957c08b01120862956c26707094aae145902aa55311dc81e4e5f88be04dc72f52a7841a0c02952d28708754a8e25b849c9eaf13347ab88a0838719cc2568195038549be2ef870324dd397e25581951cbd44163078133220a191a77dc05902951d3622f8a488387070c3a68efa91e70e9c1d1909b11e548a637f80fd095e48a2950c4c30d894a7e20a8456a53b183c86a529b841a396a418c23310613da67b484dea533010c09452978ad6165294ac4c503dd4a4e11a823905fd48a610e84df0fda1fac39e8eb324520592937d26f09bd4a462998558a02f430c1b28193202d19262398648a51f0a841a9528da5121442945c11f01854a261d383a308a54a1e11c83a70ba61442942c47b0cd94a0e44888930a214a0648289090a2123ee47c88fb0a2149fe1618dd6a4fb19dc0cc848ca4f7174c21d527982b6347a93ac46f24e91b4e71c84588c93105477346458c921b4c322527788de10542295275882a399a939c4bd094549c609f847320c149be3f687eb104a202432186d91df549b633981950d4a49ae3a681c28ea31e1c3a85003a006434a934c6ff1fbd499e26486caa4cb068425f84a2a4c713047df52619fb6059a92fc70309c53dae7b584dca4bb0524182525b88420ffa92cc1370895495e038908ea4ab2c9c1898afe9e773cec2705253864a199a928cd331bc20aec6c0524f86ea0dfc1554e8f9d1e05a291dc2252475493609883131cba02c22d3c7010b4d492e0988fde86f30a641bc52498262386a923c2211f4b0d847d24ff78e063fda226c60f08993fde1128ff6a48b1c14271524382620592920c70509b53fde85184651fed48fe070814aa47b18441898646a4771c148f884e2a4732cb42578a988a4b18242924e5d9cba05a291bc69f0d36381291ac68f0ff148ce06c840ea4630524181522f86f61b2a064ce3b0191482e9059206867b03b419e522d898a3eda915c1952032414a0e4d2190945071e19d82dc82d7071c0f981c882cf05ac0fa8166a45307ec0e15227895e415475a81c88e8b1bfc3a2522597c22a142308bce86170c2c0618b390626290a185c30b06320c34527430b971a0c2c542522380c6093288bc2cd222d48160459204a4430dcc831521f897a1b1290ec1ab06ad486e232899ea243448466751258bbe44942715219835606841c2433d867a0aaa90ac22508ca184409887032429485e25b84130869485627187ed0e7a1df44128e1b02ca0aec321521388ca2c92908c61102623dca907c703044a1194271515180264542906ca2f08be28aa905c46508c62c52904cd1f05763512903ca33164e118458c520583a202da071c04301c53f062318fc0a40700d46615201868209b28ffc46f162d47f607282a8a3f703840944f578cee3d5a071c1df01c547e6845841ea3ef1e3427140b18c22191a056c0b1000602b28faccb509c5169e2d3864723e7209440751f18fde47be40885a6a3db03a415451eb8b723c5a8f4c5b901ae0a5a8f3c0d7219d479611090969ceb0e6c73a4831874220c2389c2330e2541a626890689d4308947504f4d844a3d32651c21f1945213628d884ca30302048c0516b8a3245aa8a6c51b2299425e25490968e8b0d7c3a251d18a664742450c2211141463e255918e825f117c09751e38a2e3d8a8f0c03b1d01393e28d8e4ea1af11fc86b4fdd898a3f727d8c4c31f613f461b68fd0a2cb09cc8b250c386ca430a76cc4bf1db13cd63438f349dcb0e6c772481f8462207a782c7091e09477e28b882ea3bb158c13051db8a3a3a0281fc627207d476629985350df1386625d8e189c37184417447bb89c21eec2034e198826476270bce171c36121470c51d9834212827b2c2291ec9475e1608ccea3ab083410381e8a3a715cc1f551d18ad6147c28851cf80c208628e6cd2f056e35f28b7cffb0555228625584de913f227c4508510a1d7117c87547e3890a45bc25a87e30f8525964b2846112f1472e26684d1179547262c386fd0b59471e05f859d080d4716046826ca3871ba437786c4a3831c1c33251bf84560e5a8dec47b2377180c33551b98b3a44e28dbc32d0311463e0ca918ea36708840e151b1844e42f28c7c221038943ae3819092a19f16e414a412f8e06089409790b4978b0aec6174051a1d631242a380510152300c5e2854700a230442159177230e30ec28b917d07e20e746178c4518ae310411984430b82037c2b090cea3131efc20750f5888643825e2c54700a202a46018051182230a471682ed186a45dc2a390eb00a230442158c291c5a0bb41f88c490dea1bac3368c451882462424289ad88663132028c05121e918ee16482a880a7036406b8c6680a326b48d8806b187643ac8bb8517007a3a043cd87d30f3e1cdc3ca87a100a2110c0298c45035e109c8d9802520c6463a029c0ff01a646cc622405181ea45dc8be84d709aa0ef42358469001a014c028863b0c5e18f407f8221236e12ac2a88bc4a36f)))) (q (q (ReplayFast.packedGroup 6 0x4eaa780c7090702499a764c22109563b24780848c9dbf3b7c305517f8bf61b12867c08322fd09063b8822f0b72035c3fb870d0482433a7fec4d71ff94e3e7fd82ac8837069420d849e9cd313a473441f780824e3a065c0cb03ee03423a9c38902621d4a9f9c20d06a5406e05f901b238d4fc605f8eaca7df161c9154e5f8e06397a9f6c24f04a6191a947c683251d4fae33f8ecca7d34d3c7bc53af86d22d7a751d2d71dc10b161af82c489831c2c9d743f58342498c2608ea307ea07b29f3c7610efd4f9618f9230a7c70c9430e866ca26f1c1489b90b8a7c3154412d429581be0a5291fd23f04314f7e13a8cf89b8f145c6e353dd89fa13d42ac53db8a0213e42ac53d98a0613ec2ac535b846e4d6a9ebce671c654f5630e8300a7a70a6c17e53d196aa079a997d32f1b6d4f3e01c81b7015d4f362b1858ea017402c1d553cb8462020438653c9814a0eb29e3d17b08694f1629c8ea49c37147c2ca477b8936125421b4779871635d2162c30d051619d42ef877b0ef20b123bdc77b0f0a386a9e1c4af044240ea9e0c6a30db616a23ecc61b08a51f263ec87c89e070cac78153bf8bfe17bc28853bd8b421be29ddc38b1b214ee61668e72a76f12f481253a983524ea29dac13f0452061a9d9c413093d406680c86a4a76310a477353af864a46fa9d6c1ab0d120d4a9d5c32f045a0e5a9c9c3a50a464e4a9d4c1a5005d4a8e1f392a29f9f06ac7e753a78d021a1428853a58a3a4782001c4d3099e000a9d1c56d0ade12729c9c56f0a211eae01d87ab27254e8626984cf099a2ec23f0d3970fc212c29ced39d1d0139d687887a11ce94e7e26784d1099a2f0a001c7a50f421ebc3ca83e100063a029cec7d108cd4e4e26984cf272530262148c08a73716dc26784d1081512c626784cd0d3212c29ccc7d30f4d4e5e26984cf0ac20f7a878c4d309a243c29cac7d308d14e4e04183e09f173e2c9c8c4cf09a2036420647e19c8e1f829c7c0e7005d4e3602683b8852b170414a538b8ac20f929c4c47926b94e1e30e86f8a70b161c6cb5161844601c48b0438387061b329c1c62308b141661a19058a7033fec1534843844601c442145cb8b9e172c37c537f8c3e1be42e7845aa6fb14e4126537b8b8a170c37c5379843e0db405281c49eef087c7bb53778222048c7a2537588fe4312636cc6d04314dce30c86170a214dc6385832b26d14dbe30784630c8d4db61938fc4a6d7186c2388664889b04cc231844ca6d30df48df53658aaa4d929b3c6ed08ea041a85cc70521714d962ab8ea8a6c71c1c36253618e0242e43f687ef104a204431f86dd0b5d4d7e2f691c0a6bb186c22c441d883a129229fc53f0df1045608a81091e8a08640ce8fe2a6b708d4143535983da06741f54fed9fda0c128d1c43f234610da0c2c13d03094d5e1fd86cca6ab083c9a9c11903d54d462e482aca69f13cc27e8594a69b154418b8d951bbe35b41c5934b84e2369a915c21f06da029491553498ada16529a3c37d065246fa9a2c4c70d994d0e3808e4aa683181c36641078bf64702028c05118a104060838005020144fe382913ea6730e8c99c533f97aa2f8c2568ad8a5bf15fc96f529f8c3e4a7a924c313249149de30f9276a67b00dc8ed52638cfa498a324c61f0c9148c631392309db31a1476c507186f641c2243c4cf090d111e26984468eb308cc3ac50cd88be4332814d033205104b6098812c9de74b44779533b8c0e0b8296ed2dd2489483608f843ea417374c1288d50a40f481c905920ca67314ec28853378e06137a99ac451086925961288d5292bf227c4b288ae913f227c452846312bd227e232845f113d4cce9968da8a663144494188fb08c223c2997ccfd04e63582996d32d04ea09c467a532da62a33ea995c095068e03b40d6532982e60862993c36115b54c963b0873ea64746143ca532199fa06dc694531f8a3a0ea298ec05504853d4e28e803d1ea617aa989d3131ba9490630885510b4d45c6382917124814c1e9838cc89f3b1c147ce85aca3e31c148f884e0a63716e401d8f169bcb15842b18de4a633047c0c553179b2e33341278d56a62b09cc13a8d5ea6234c4465253139ad209cc682531184e632ea980d30119993dae1128f6aa61f35841378cfca61b093c6ac530b994a09bc65d53099a12094c67953079bb2094c6a9530581b24c0e28e83ae9b8f14746f04d4f9b8e094c6a753019aae094c6ef4d4d809601346a652ff806e47aa65cd2fd199632e41288cbea5fb4bf412a824f1aa94bf66a382531b294bee28d85171bbd451e1bf9146a5f300dc78b52f78b6e3dea97ac5b90bd14bce3ca92f19c8e0f92977cdb51a96094c66152ed8b6e17a2975ccc11b4e094c6a452e9823e061a89ec70522794b9e6b682531a854b9669781591b214b8e71a818ca5c300f478b52df8a36063a950c60725414b763829136a367065425591b2a5b723642558968a5b3490496bcf9b0b554b5609282e09fc31c147f052d38bfa19a2968c3a307b149ae078843a8d4f19d40c9926b0d4d3a3682a8e8d16914b3e29191aea51b1924239928ca24b1c0c89251f58e06117c8fa90ea9c37386c0fd83369cbb04cc72e9092a59b04940f752cb824a4a52748c6fb08ca3a42964c31908ca48a2963c85310a238da0e1c36b03854b161b58ba48193032427052c388de399a8fbc7030c1e) (ReplayFast.packedGroup 6 0x130442f88c706e6220c42d859511160aac9c283011e820c54963450f87460e9c84d8873045621ac22f850f10be0df418f8f071116220c2ce91710b0e216a287c3a3074e426c439860f08be1c0c18b88830aa21e3426d448b891621ac014801b074a220c2ce850f10fe1f8c43183250ff611742408853044a3f8442d857f0b0e222c1ff88c7016d1fee1d183a70fc6218c84d88730a1e21ac441887f0e0a1c2c2ce93e30a8e1fec429822508c23e9a3fdc70b27c60f5474d47e390d6220c287887f08f61f8c429832f24ce0d6442d87fb0612217c9b8837f06e2215c445909d10cd1fee4418507074e10d42fd9167270a222a3f1c87f0e0a11ec2ce814d044a3c6496885470b5e20543f884e308c2230c439450fa7b6221c4418551110e220c380886b0b3a134c1d183a710fe143c21a92d10baa01ac3f18873213650e4431908f10a51f8e1d283a708be183c70b8c990ff622fc43b450f88fa11bc4298873044a0c6c8fb448b874e122c28787e30bf611ec21a47e3874e1f8c08c915c8fc7143c46383070702210c04e8f1927b60e8c1ec845d08de0fec36685d511ce1f8c11384e30fda1fbc412872d019642ec45990eb1295210e2878f1927b6231c183838107460e9c0f792cd0662426c465884311cf239c4bd87051305239e380870312ed232e22e92d0908703d478c93db108610c496848438d9a15fc3f1822709c61fbc4088843113a4294455484380e23a823f1c97b12ee229c4b085511085143e28787e3065e3c6423d850107460e9c21a8ea507b1230e23892888fc70c1c3f193db07260e2c27c85070b2a40cc115850b074e10f40f5860b033e4d1c18f8f191e3e230c45dd301260e1a7c97547e38fc6117427c85070b2a0e9407a811911760ffc04e807124c2032a3f1c50b09f20e9c21b943b0869143e819850f005a13e42838501119646fc37387e3251a11f408c91a28fc746fc38587e3013a4f6c8198f1925a2117445d88d300e20c6c4bd896d1316260c2548e3c91a701c465f48bb913a224c45d88a7115616742c382271fc1234613d8cb89197142c27c83a706fa232c305843d03be1f8a465c4f90a0e16541d283a708f610dc0ef83fe918f08ac1c08f069187261c4a3895d12de262c45d89370b3a1c041c3819909a602fc33b82232421122e014801b016e122a3a4c21f0e923acc39687eb20aa2db44a948bf8ce21272245c48b0fc750bc27c85070b29122ea17857f0a1613e428385012886253c245821f0fc6511c052891706ce33ea3f1cf051e32510c1d283a70fc625ac48088ab014a01c46578cad090a32aa3f1cf051e32087c3f188c3014a22fc65248c38a1613e42838501112623cc47d846128891f8e78c821f28861f8c05288ef11ee224c47384d3017e0654038838902620c3c65980f50e9d1f8e3f188bf80e222743ba88a68fc73c64652448ba85e253ca2187090afe0e9c45f88cf11b6234c26980bf0b3a234446383890fc63c1478c888f044604c403880cf0e4e1edc38d8fbb0916122467247e38e121a34285802d11860aa43f1867f11961b22468c3a3074e426c468944b072e235c10d822d1fc21184447544b87460e9c84d88d106460c9444788df23e71c042a891609197175433f88cf0e123c2c1a8944b040a084413f8f070df2183432788df0e02154485291f30c811f8e461850b005a0e941d388cb05560d6c6cf8da11aea1f8c6d2494fa88615fc285802d074a0e9c1ac86bf06fe493c1c5894f11a6230ca24944b1b1e12146c6544b862e0c5418488df111e3d0c46354499bba35fc15a8d92929f087ca2480a5129e341a48bc921122e1dd448e494f814a087ca2589530956253aa25c0bf019a3dc67b88728a893142c27c85070a02511e477890111ee1674a2384ab11f5511e480850b09f2141c2808f9d11f5511628584f90a0e14044778901288223eaa21c3a5074e060aa20c59d1fc1204e05f859d20411ee67dd87b9102550fe09f8454a513186c944543d8fde1cb485d543b824a182aa1cc3a3074e50de09f847708a950d61b290d2a867083410381eaa863082414346cf9b4a1b3c6ed542f874a0ffa819c1a1206550b6192861d06020bfc10a82830df1043e0cd810f03d545161159144a8570c9c80041c7838e0b82a14c22920f9509e571831b144146de09f8479236d075600b801503aa06b235cc6b91a6e0ae469146b9856e0b0c6c246af8d721abc37c53fb83264feaa12c22109563cea773c4731dcd3f0e25782211f85508e04b83eaa05312dc81454218ad615b437c541f88ca04c41899094a5930dac964541d8d521abc21f541b8c3a4312880c4f5220150660788e66a82f12f472d52b18c364ac2a0ac6f30dd219b297dd2fb1b6e144c6da45f98bda17e428854139ba618dc6eb54118e164f8a909d2131461503e11481150311503606080970431502e30d8627066144563849114a813077c94c54079a660adc6c0527587460efc93a8510a80b0e8c1df86490a21486e90d8a02a807365431a8d98a727171c9c94f61807a3d8276bc0d71dad50067428e729d1f118c0998e8f08994ffe0ca8ec8a7fb088425584e0a7f719dc76453f9844e497a9fbc13d24453d7e7af8100a4bb189c92e4185845a06129fac35f21670a2c82390b320554f5e9eb8f48a757034c220841ea6db18749b641c583260d940e252678e16)) (q (ReplayFast.packedGroup 6 0x1564419888490a31c2422e802b004208d4281801900f22144975846127b20f1c3298ea510de3c0c364941d08b238ac0944861872e2db4116886110a20c3c6c348558e0a21a42ce857f0b5a20543f883ef10b20dd41c0837f0d62219442a8ca927fa21d4939898b07162574430485d8a1a08e427d8509046a140c11b933311be0dd41bf886510ba2574430925d19be217c44f88849c2f216401382350a0608dc00c80b707f20fec1158e17110239ac4448f011d0f1b3446386f10dde3a9414392eb041e401c0f54e6b8b0e36a270bc2390702077c1be888910ba0e2c4408587270a339669a82b31b0532be2a385ae995b180c16d4cab902a1cbc407873d044601c47da8b749953230442e891b122602943ba4ca786fe0dd448f895d1281326696d897296db08e411a8237040e08247f6498b847208d411b820d041e3fb24c3cfe51051260e11c8237069e0d4410786ef26b525fe11a897ba61232924bbc4c5024a10fa4b7c59d22e525b607e896b80e2059a4b3c6fd0b0e1a8a08bc239022e0df416c495d851625724b0c22300e205824aec239061235ca419c5511b4d1fee11c832b06fe0b6a3c8c6fd0ff5159608f82dc847b04c410e86110df60e2433984ad032a133c352926d203220e441e883301f603dc3be88250f22080c3fc92492146190475e8f8900fa15942e0854f0479255e2cf828692a70c7c9b4478d8dda1b9c1b8878d06a5253e38180b08c871844098873d0efa20940b292490c8603d4858494b87023b32003c5b9000e179a4a3c01b08f617ec37693652381250e238935c8f8f4dbc3e3844c8caf290c2c38a468c9b193432b86f88b0308bc29685810fed24ce01e8932927f1bcc3748664927718642a24937807a0364499d13b1d01248619788c6923b1c1409ac0bf0269245e9888ccc921b1bbc364490989861f72480c61d060523ee1b991be91e708b419188f291ef08b4479c70906ea0e5a477c6ed0d9123ae07e91b291cf1efc870452b8a2e478c2958f7a90b70dcc42d48df87164cca46dc3f70879235e18a831b0185233e1c592ea91970ddc81748c3a146507c129923c917f0d9479e48b38fda483a455c0bf1e99229e1028354913b0d3c1a8820511271b941cb488f860e231a3b9c5c10ee5222e11481e7110f08340c447d18fa20eaa441c5511c9521fe15c8d0c90ef16748f84873823e0ca416c486b86520622433c61d0cd1218e10886f890bf187417f477381be0cd414b87730491216e0cf834e90af50f485c48539cd61272427c4c508690ed606f83ab0f2a391c3df870d07c60ed4870484385320bfc17e86ed27e520fe6e982531aa1204e21983fe8fc7146c41747b98dda1b9433447498e0e4b4a38ec48521dd16ee043856925e5153638e83aa8a171bb43634501844e0332245c22720d61382016c4c907fd006e245801b098a00b21d1c551018500b601684a70746233c46d80bf0b3a235c1138ee122721fbc2a8872d11be40742808481111d141e38084f88a03233c05f8b7489f302fc2ce85511f290e9e17a824c874b16741ccc2271f390de61b48023997e0e2c660401b8916006c0168023121a129c28584f90a0e140447d88ef017e087c1d190550fde1cb40678071112624048dc8551203a12044844029826611847ef4023805a029410f84a7074a0e9c0118957130e02fc06687291d664de40e2819512863f3c4b54023805a029410f84a7004600a44ae8947017e064c1b08fc88053029410f86fd0b0e20fc409893a80470e9c1d28fcf005a029410f84a700460db44ae80bf019a1cb43f78ee112fd008e01680a5094e008c7e6896b130e1d248c7402392ee25fc4b386fd27dd006e245802d094e0de40d78029003602dc10f850b09f2141c280802311de240447d91b90a9a154419789088047087c1d283a7014a008c4ab897721761ca43968eb30fde491c270894311ce3f3c195896b12420d9c8c74023814a0e2c011850107320cbc1918f0527b609349848e3d12f624742a883671b4d0e660528f19073201c444e88a7217638ec7704399814a32921bcc1af0052006c05b8709005a129c28584f90a0e14041cc8397040a08b478c837911f6229c052807119490de610f854d014a16ec1b3836106f23b8471e87ef0e5a42ec038889c86f322ac490894300e20de4653830f126516ee0528fcd195201c4455454d8a1613e4283850111de240494180bf1efe3b821ccc68d094e0d641ba87e3097a0e64480896b12ae029485d8f8d231d0e66266821f07321c147e68ee1109e23bc47b88eb0fd202fc2ce91b9032a19dc1c387f91f3a15342a487b91d9216ec74347e3843e142c27c85070a0223ec4a9893f014a02fc0c98fc8805b21fc441802d10ae088443584a70b3a1c1427087eb0fde202440887e3110e1c2c42d885310ce210c1ac836d06ce222c42f867f0bfa1b1c2bf85ac90870e9c1d28fcf10ee41dc42148538e0a129c1b087fb1087130c44547fb8b0e434a3f1c4a7005a215c435859d0aa244fa3c6c205072d00b643584d3094e0e941d3802d10c60e243c688870e061844441859d0fc61fa43fc8671223221dc33984c911151f8e381920f09b6214c22f943910e51e36253802d10c64dc442f83090992222c44184f90a0e216c2ca858706d24e14287c38b1b5100b6285802d09f200a4283801b0a1e221c9b883250c3a) (q (ReplayFast.packedGroup 6 0x216444684f910a2205c46384c90cc619749ab886e90e715442d7413581a208d49ec81350ff60f4c90593bb1b451fee11a88cf197104d69ec80d10042009c00c835913061fec03c8135070602dc42c886f846a08dc440485990b223fc448886511d904d6010801900f213ec284859510de1bfc4398859112223b41138071026921ce11a836310ea2502437c8b7130a256c4448865844601c448e438386b21c2426488c710ca0e0c1fd8e2903de4d6c16a890c90cb231c264822b0ff60d6440b8331131607b40f5843126ad1fee1ac87fb08fa205a3fdc23910e5034611c845d01a20d644c1881710de1fec446887306b2221444c886509864d0244cc36506da23a2446c239065632b23fdc86f08ba034440b84fb0a120fdc2ca8f05111a17f43fd488d8042006403c8027016e4f64442897f046a06f49834885911a119446e488192fe4c2c13792e690df1174068881706b221bc1fd83f7259921be22e80d1102e4dc49ec8383024a21ba43ac587260121be9b883590472008411a801905b20ca403c84c51176219645b846513110e0e11a82370992231c78083830dde0b54143820f2289205e1ac8983046a08dc27c8851045613243ee881712961bbc9aa8286902f0fec08c81ee8fbb1c248df84c90456205c1fd8e2903da4d6c4c586ef0fba0cc2428c85110ca23a41b388c890cb0d6c1ae88bc90a3238c48883611181205e3848239046a140c11b84c9237e252c7f886cd0dde3a941438213060a041c19844f989f2238c4888363125113e627c835f06d223a227cc90b06b625121bcc239046a497428684fb0a12140c66f885f12bd045e09f938881a32144113845d004213ec11a8503003203444aa811706f215644c08cb925fa1c0c22f807907923adc4b1822d0e5a04fc22a87ef0312104c270811919310de6068811712aa2144113845d047208d411b870b10be24c41bc822d24ce329c4c284f900d60f5475b94150e5a0a1c3f7821320aa062408c88d889f3117411c8237031a062c76e821326b61bcc377866906ae180c08c838486f3008400c8079115201c41878cbe822f03444aa88510472008400c838b1306250408b893106f20cac197891f00f222a4145807119a50de6113845d004213ec11a8503003215644c092eb08be01ac03c83c902e6258c75b832908aa1c9c48f84130f0a411c4b44117847208d492e8323064a4892068c0d110a21c14113845d099a045c4768379017e231c45e84f913063c1c4748b6d045a0e1c0c988e5112201c4187813120ca1d3a27cc8c7117a167405f8705044e133411a8375071a23a41c38193102e4bf427c890510c317ec33548178a1a08e427d8509046a140c2a383d527b216bc42f8815102e2394101875302560634941411781a221443828227022e0de60108235003223b405f859d07160de4975806b00f213e4933890486f3151c9ec85af065e2054448872f16e9045e38282270a1a13ec28482350a0623b44858117017e0de4385855925024bf427c4379930623a426691bf072e22f45b6822d20aa064c47288910ea61fd208bc227046a23b408b9055095e1fbc8dc872d0a8e4bf475b41178e0a089c22e84cd047208d411b88ed117a02fc2ce885b11d20e1c33a81171972151c1e391391d5a392c254860d088a23d484288f0822f167403583d509f23adc4828727071e19b430690d481a3214422e84fb0a1208d411b80d10b2a0de408b809d014a4ccc432858710c12196286823909f6142411a8503046e238442d837d128a24a44ae893524ba337c42f889f1311045e27d85090b2a008411a8019022e256c85d88690e5a151c2a887ef197226247708079094e219493341178472008411a823700323f442c393170eea01e44668cdf10b6045c43a486589f614242ca8021004e08d411b801912b602fc85d88690e4e151c2a887b7197226247dd838d00f250541ed828707fe084c05b81df03110de61c584fb0a1203442ca823711be0fe400c8027016e02741838851072621942a383d527b24dc493388691226256c44d807106f121a6382859d1f2642ea432c45d0a1a008427d823500324bac03c817d24ce4d1c305843e81a308d4281823710ca03441158f0109920e0474340d190ca1c244288227004e14242818237003202dc46f933306ea0dfc43780a51f9a21a425383db07d619f43628ea70472008411a801919724bf403c80d119be1c9c3db8fab10eb24e4489895d125921be286823909f6142411a8503119223044ae88c524ba337c42f889f11b921a67e684a707fd21964288705044e11742bf83fb07ee0fbc4348865119a3f3443784ab017225349ad867d093a1bcc209894908be11844ac889b065e4312432c705099a08e411a823710b60e044639263127238a40f78e2b060e25341c3935b1fda03d433b8597125a276c2d68611101632ac4ac878510c921be3828235046e3f347bb84ab0b2e2534143867d041e49ca434c3ef0afe02fc2ce90a51eee2054405872f0f7a1e145ba8eb7238e01ac1d983d927b221944469267065e3c1474d8375195223144ae88c890cb08e411b885b0702498c9b889210982228c44c8897208e2252428c88110b213ec2848235046e385c42888890b2a161c46f8861a62e21766cb83d510ab377c1288d5690a3216470b885d0e1213ec28183f710aa21841c8885124ce) (ReplayFast.packedGroup 6 0x3114624851b07521e543d087139e7a1536221871e848705fc21583c7048630a462b8c3f1876300c6228c491dca110c9914243803205fc215865b0dee1bc410b8ea527ba13fc293853722ce0a1c8aa83d516aa090c08e810d12520c8c489807b185230fc61d8c4118063114617805500761c4a121c211094e082c0f6817f05aa085437a833105c60c146498031187e30a461d80550a9a090a0bfc4a71e1205fc28f86f70de2085c375838b0d9244b41434f1f95da2bbc2548af4978b135426b8bc522523112784cf4d02fe316c6148c571822146440c822f1e3e3c246208f45073e1d5c3ce83a918753c2662d8c570d32206428c915518563cf41ce85311e123cea7a6c17f01ea316c6148c570a3208bc78f8c6d1e9a30fc1ce85310eae1e747368c3a9e9b129c1e5843e98db16dc2dc8c6d18893d162988f3d878e30fa78fc5610ac631048aa8c2a9d8f16e438a4ac18bd213b4763417f98523c641178c511d5245f462d8c3b07363c7c608881902fe077c61b869d07f6315c7848c2b22aa31042b087f70f2a0ea20bfcc5118523c6478f8c11045e3aa48be8f3b18b63cf425386f10dd60d64364817e903316cc2db917b188905fe0218c3b0736316c2538f45086a31140bf8819185e0b1c64948198b6e30dc378821109aa0a2415c835325da2b0440c83350fee30ac2ad91c49e8b30dc378821109aa45248bd8c2f06a6141456091c5066a30aa79ec69d1e770e2c61b4f1f9876316c25380f5087a478c8a4879f185e1cdc3f9838b234d3c662538c5b1876300c05480f5104e10f4636d149185d26be4db89af095226c25fccc6d17f205646124f038b3a1c147d58e490b593be605f859d1fa53196633844318c93ba63f7872d0a01220e307870111053b26620848518893b1609291449d8304cc8654ebd865e4dd25e2cc11178a316a75cd3c7087d3abe025804d22ed3ab670b8b6e9d53145462d4c778b6e16e463b914918c53a7626185fb1e553a4637286ed21b13a1e16993b88f1b184c92c4135863e1e3495383010dca04d273cc6ff1dd220f43f884da9cd716442c989489c73005400e809500f206049944601807e40122f8c6010be214423efc7df14d2117c53047df88c21f7a38ac51d0d321c541d8461f8c3e050c22a4e378a42196c8d74e3583e23f3a70bcaa9095a2d8a669c0a520d932b630d86689957356c1398d82995309cc6f14ca78e0a16ba64cc41308a92db6759937896ab085410b8068967723fc0c3406580ca473a579c5570aaa14424c5c4ad245526263828fb28fcf19f42fd8707119a1f9c21a8fb10b22106428849858e12451a4c1c91b03d126066d582bb1ae90fd6115870907020fd24bfc2451fd90c86190900092fb130c36647dd897606843ee49798826418425c929a92e7089c7c0461f88a640fc30f82a88f530004006810287771ea41dd45038a0614e429b8069005d25a633e86c68a7f11cc75743f3a18e0fcc7e7453b8a7614fa00dc01b281d17e600d85f883ef006c0fb496380364efa4afc01b274d257600d93a892b7006c9e8495980364dda4aac01b16a9253600d93649293006c9b94115803604524a2c01b1fa9250600d92e2927b006c99849398036474249ac01b21a124c600d90a6925f006c760492d80363f8a494c01b20cd248600d9078923f006c74e491d80363be248dc01b201120de00d88369227006c73c491180363b12487c01b1d71242e00d8ea8920b006c71b48ff803638d247ac01b1c7100be00d802e8a23006c28848f186be411a2e7d12b018512462e78491083d23b600d8e610af24efa474c13112c1239630d91b708f20b5c33448e388e219a21d6c51b0759225e67982731a851d6606b85b90eb1225644a8897062a243a44ac30f06122252470d2e71975237601d83aa91b311ec21c48d588de4ed244cc2211131224627b88908f230d8c3c848cf8e1650b2466c67d243d232623892b0918b19f4939418586460612460c14127a510760d2841c916f185c9af48a9803600647a2404f899e013a451c3892421227e8c9843e8d4f0d94353489b84423cea064c2270191226637f9002912313fc952488d895a49b2096c233025922261b59228910b167491d4881871241a243dc21d1d2121d618c921490b7146c2c5485988ca483c18986430fd920ce33e8ecc902f068425d8fb68fbb08a49a94021847208d401044f988ca3daa1c1c2ff05fa1b9c09ac207072d03461158af280430c9442f401989f61424068813512e623e41c1801912fa165473540198706008400c84f900f21f743fdc22d1e0d1f7606883d50042006403c838312e604d4197883312f113e61c180d111f221ec09a802b09f6009c28180190ff615641e89267111a1f74452891b016e235409480fd16750e0e068895110f602fc47c84d3047208d41c5838307020dfc1ba88d5123624f40528193043e0e1c4ae8a45125e04ac17e438381a20e2c4a8887b017e23e44b9859d0472008427d8509046a08dc00c897d0b2a161c810931711aa01e442d837d19be24f448d895d125d04d60688359130624f447c835b06c20d8c48d88d512fa22341c140d1826a034427c8021046a006440b885900f20f4c1ea832f10df482c6c848598ff60f446638235277621461278d50902f008400c926700f21fec1e88da289f304d4068802100320d644c1926700f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c645e2815b17ea107c06983af18ed2fd658c8bed8baa10ea5e2c4d709aa305a58cc009189a10a41638c66935b00246268c450852304243ac62b10ea196c0288c5b18da23ce97c8c3a90eb1bac37a866518ba056c0048c4d084e31440288c3b188a317428b8f5c8e27117c06146f18a3a2fd2207c00907f23132172c79d23b508465188875160103763898c5080a326b406e82e50f4e31241088051178a31146288c3b0a2e317401e8e810f2a1e842a68c1c85cb2fc41088c5117da0372108c0dd05ca2c641578009189a31a461740dd98b630dc64585b705ca2c641578009189a0b0c6178c1101ca30ec28e80dd18a202a460181e1253223cc0be863517e2461c99e8c570f361a6c8a740dd98760b0c6088b19185e0b9420787950f420844614853905da3c3c06e440f8a3a2c6461782e5055e0024626933d17e201040be8c9303c2478460142118586084464580dd079e153461f421191e6304206ecbf1191630ec1618c11163230bc17282af001231343788211085e312499e87950f421c4c61482ed2322410206dcbf1267a1e6c3e9879f0e421e543df87a1006e05343898be90b6e002426591771d92013477b840f077211a4039863301b6037405f8227204d322e6228bc580123134204842708522f12634c4c31c6d318e012826c85cb0b9461a4b1996320ae415b8c5b18bb00247ec8c4c983b0f2461f4bcf933a266422f89a0963326b461b49f98026408a4d6c2e5071630d2479c009191631323d3c009085a3132172c7a7001231342168c49001231343d3842708ba0b947648251049e31446228bf108860f3c61f42e58f4e175418a83070012313410a84d70416135447982e503120d643608a6f14da29d433986ff0d4a20f43f891b1133123ce4d687a7862e0c2418382af0012313437584d70dea13543d38c6318d203d470b8041085e19a47548c931dae0d6460e8bc717962e0456891b30e861e1474c8b9911e62c644fc8bcf1fa22f4a60ecc6318d2385c02082af060e0c5c0048c4d085e31247548c93085231147648c1d18b93b5e18386eb04160e5a764cc45088645da754c009189a1bac10581e3072d385e6318009189a10bc5f8824f22ee00246268c630852311418b8315060e085437584d704161bd46248669031a43ca63dc009085e3132634c7a7185d318e62d82c11821307610a820b029a06341e78c3f0a9a4e6477b49ad801226b20bfcf4b0499002661d817f007a00246288517183a0ea25fac2bb1e9d05fe0048c510a2e3a040bf805117ea3c620bfc17f186a002462ec25118a130760bf8c35001231440548c0304a22fd60bf8c350f36206c0048c5100a2316c31b8c6d22d60fec62b4bed84a601423a6ce17095e12a455347358e6a00f401b8bec8e6b307401a8bf480130f4400442e5986a304415e8c36842f31148878c1080130f1c61f8ed702fe129c10a84d704161bd426a800922920c0439a81892346007c10b8c69183a318c0ae82b30e9a0b949be8c5c98d300248a48c2f0e6a3b5c63482b3182131a610b84d7094e135439a91a301a63b5c6328c108e9b135c51b8a4d1d521d345284c6582ba309601e915a842f135c25384d50e6a468c00f80d3002e05fc1058215031200248a48ed718f631a461282b3007a0eac3cf8737020601e410b4735801210ac8bd84ff0dea05fc39a47a7856a316a004cc49094e10dc21a8ed702fe085437a8009060245b4622844307aa05fc10a84d7041613540c68bf102be29bc53684a909563b2453a8a1722aa2492004c4a7086e10d40048c291c5a3e5c6228c3b185e2fc487a80370f8a4562004c009189215346224009894e10d421b8c490f421e543d387c502fe1bd410a823b060638b41d98f0918ca318c63383a9075613a40044f098f4e1f1487a8c448e6b1bac33487350ab13b5e0bf8c349d73110c2a690f921c13aa60bf86eb0dea2fe63018668842f085c10a820b04222fe239ac5210e69325602081288e6b129c27b8eb882ff30ec2538735192a3ae427b8c4918b614741d4879b103614142d9817f18a218d48ba417f82fe129c39a8eb909ee316c28e83a90f36206c28285b31e4618ac2f1916b0d1a386c62b4c9582fe08ec9e280508e6b05fc11d873507a2014239ac38b0e6a129c21e8409178a0f446088ed718a1308e0dc8f6090330b1c17683308e6b10c41e88f1907f630ec0bf843107a209ec11d8c5122ee0e74754917d07521e5462d8819185643fc62b424385c60aa20bfc38b02fe308c32e824318a230a461d8c490a2e0ea43ca87a1231a1cd4608842b02fa0104622854d00f2017461f4735894e03d439a843722924692611c38b048630a462884a709ae13546118c11231a1cd48d2912919291cd639a8ed7a2923b5a611c38b1e12090c6288c2902fe129c37886eb01ea10c421580a9230e1b2c88084d709aa463461b8c491806315c0be922518461a7c2a88ec917bd3c261218c5102fe0abc16a82c918223b5e2538c3b185e469c28b8b55875200f476b4793807a3d7a121c3d104851cd62538c11187631148d380d90def00f439a8104848705fc25384d709aa090c8d180d3182230ec01e87930f3e1cdc37b82af05a646a237bc38b02fe196c25382430a423b7c21b914909ae13548d180250dee1bc410b86eb04221b2c1a98c6b050d090e12183fb02fe10ac6148c571876) (ReplayFast.packedGroup 6 0x36aa741c6371a3139f668486371a1939be4aa82189ccb03940174e6192161b1272bc019016e394e47f8e7c9ca31ac437c4e3992be127271bc8f508a9385e3e984669917258c06e4093812e024c3994c7b8dea0aa263bc57707d531be1a6826c98db3a742014c6992be128a633c561073e14642db8e891d05317636a841e98b7257c1054c579d0a1b548944c5192ba0fa404d4c4d865e1c2c3344c4999f2364c0dc8d24988b0fa424f4c419afa0acc6974c3f99fe37041398d62987735ac6838c3784e6376a61ac1a7034600ba617c6690c2e0aa2615c2091fad30a609e82188237042c08d88a893032604693413585320dc409a4c1d88264a8a60bc413096e431a608c33b1d09302e454828680c7018c02f82189807016402b844697eb0aec8f3491f8082247a5f8c67f06ea1b225f6c09504312fa630e925297a719d41b293c2979708644aa891e978f148c35f8e1b26924a5c20093dc9733186c23a866c972f0f241e9845897030dd45a24aad955a2c6658c815f02b6349258cccbf02ba32c2556d2e5198d019605f82270e5a204480e8ca6801300240324a7380124012300c0090c0114ee004853a94db002471c49838012260a326c0090c9929560049380923f00248fd491b80125032488c009284123ce00494288d5f0024357401b8012006a476c009247d239e0048e5682eb00240ba48a380124e3a43ac009277921ae004937e908f00248b74115801204523fac009255d172e00485ca8ea300249bd473580124e1a399c0091cdd1be600491d88deb00247fd46eb801241f2318c009123d13be004908a89af002448d44d58012401a265c0091559065e0048196888f0024732442180123c32208c009108d103e0048ec2880700244884401801239821f1c0091ca50ebe0048e5081c30024070429780121be210cc009043108560c986752031082e00485cb23f103764a4866881ab00240e591fa819300242ba88ec8153002411a86a90d661644786851080a700e4692405181aa06c408240358b92445a004c0090e663122004c0dd081e00d40298443001231340288c11015210a46054051987600d40298443019231440288c5b0c6a0eba064c009189a109c6224035983a00d2029c0c900a60a5c62040c988ba014437584d70dea2d3406486030c61032626b8051169a117410a820b0822111a029c009189a135c26584d50806100402980c907c6130c26284210ea21bfc3d384ef20aa1fa43fa878510d629cc53686730e6a085426b86f506020a2414c90c314a921ae110821509ae132c37a84d508ca2f1c0ca875317020c04144829921862e623d3cad108ca285a3a8cbd308ca29d2277c4d70996135437f90550fd21fd42778a7314da19cc18f87359dde2922277c22109ae132c26a8465178e065418f87531701108610a84d709961bd426a8bcb14de2f0c5e68acd0ce61bec0ca821d11462dfc210831f0601108610e84d709aa2f0c0ca800909960a2414c8b97070e405c86181510ea10f8e21080c9806a01ac0288009189a135c0618b5b0e06274c26280c9154a029457540538806014426b87a700a61cd45ad89d307c62d72029c45d006a01440048c4d0dd6135c26586f509de2d6c51e84c5098608945528b61032a41543fa8753166a0c9402944ef806a1bac37a84ee8f4f117401a80510dd6135c37a84d516b213be30184ee8e6b085410590d6888f135c2238bac8e670f4c01a4631865619a2277c3d50cc9111e26b87de87c700d4035800907c5108622e82150416104608f886a87c702fc4b942178a621fda06ec3d50069014e1ea866c806b00246268035182210cc06e8bf11892014c0288c5b18da18e4479403581ba2fc46248009189a03d401a842722922fd462d403597e2014c06e8c4902be30ec01a80f500a2311410b80d91eba093c39984e91d9246221d7cc6d25c103760048c4d01ba10bc60840dd97e2014c0288009189a05643d38c5b084230ec9828c4480a730ec5f88053081e300c1d78c7b18220e6c0198be900a200246268eaf0a2e03740aa842d08423a0462d8c450f2a1e7c3cd8c6d01b2391c3df873710364b8491984110bd204149e58631032a19cc61591551882020c38684ef045e0f8c2239176875f0f44628429780120fb462640dd80a200246268c3b0a2e3d7462284272292316c3788c2e80a731240298bf081b7170414b4053986a21d406d8b1901ba305c43a8b1917da135c0298a7302b63042029c875163201440048c4d0e6a316c6088c3b084e0b240ad805281bb30d406d88751632239c2318c1700a20024626873518b6304461d84270592014e0298c451d92085c1d787330a2e1e8406e48e790ea2c645f684d711ce29bc0ad8c171821239e2328875163201440048c4d182e1cd462d84270592311410b8c2f11ce1cca60bc2d518b52fb610a820b25d12c660288009189a085426b820b018644ac0c3843318b526b60ca942481b730d443a80511632030c31a8c5109ae44ac10a820b030e0024626842901ea26b406d8c3a963330d45f6811f186a2fb416382d101ea2c640288125135a30bc61d8c3701be00dc99e8f170a3a1e543cd86350c661dc43df881b052e43d48708c6f0f8e117c50d4bed97da17540048c4d085245241c582de97eb30bc6088c3b02b61bc25e2c4f70ab12c6602884d709aa13a42d985b90b6e)) (q (ReplayFast.packedGroup 6 0x4bce9798962a5db0c6c976535f8c0a1ab449a86b71fc94d6e29189110d5216529abc461162d4d564eb899108c2274a9a9cb6b148611845ae4c778d5619f463b83fea6971b54742534787ee10fa9a0d2b3266703b40748218a6631544855920ea6530c2452853118e0e199a92cc70924b115de2b98576a0b712dc82d4f699d4a1c2435486f882cf059c1128f68a6131cd480048b7916e24741a2530581ce3252935c0e524d54bce2bc85751f194bb61888a36a5d31c2c656510f8c3a2442435c659221d16c62d8886aa5cf1c1c70652e38e0e1b2296dce570da54b4e16e927ba4f6227a931c57920b2498c13651d980764762968c6ed0dca19928a3d147240d2f1627f8bc4a58f106471c52b18922103a1a2c70706894abe7a382daa54f13dc2ca4d19936634641b289eaa54b107c21a52a39daa1082943c551157d47c69098b2aa317462c06151639aee34a415b8d9a9c7f207c71f90eea21f193c48889629d832bbc575846114452b9e5458af506ca2b9a601c01d180502a62c980a891cb1184760432d865a23924adc01912b50456114811480a300e40284e93929a4d9a448c03b22c51a0e282889085431a0c1504c458e02443a60ec2211d252fc63428c1c8c77172431d48c9835231123bbc70917e11a062e891f08287050c464441d8d021072027c777009d16062898580a1571c048554f9f8e023e7a72fc3891cbd3c9e7398247250d395e00a8f26925b00640468e59125a395a94dd12722514a3616e9289a1ce10ea536c09114d94a0e04880950e6541a610e9068a0af064c82b5281857235fa93bc75f04b149ce1809293120943a6874823505f91296252842918d125169498944a4db17e433442a185420d428c1c025034e460a085c10b031147368e68da2a4c70d2416f503591ea115a4b4c969035913be21b84ef23451246248843e88f31bfc81a4117822e04fc23c83cf03193f967f2829691330d9444c434592920d143548296a4c312bc59752598cfa0a5a929c6ef0d9548fe8488164a47b11bc81f523b907e331a919ccc1049e3522915cd871b4e095466052299b0e35241288da6a43f30a419e8cdea43b3afc66b471395de1c4c5755215803207b40f7804112a948464ae849ea403341c1378d6aa3f7126c21e51f9a5d64c2c973826f261147c61a580ed0559479e0d481a70d1547866d18d0504de35a276bc1971dad21ae43593830a21476601e8ceaa28f050c8a351d1a4ee14447f1c6231fc5352e1288d4a81c30384277843aa39f0d440d64cbb997609c46604d4fa69635b2662cd4f198946be16691ae9adf4ccc685826f1add025e04b895d07d547060ad9098a36f23d4482916ea3530f0401747db88ca1f6a8d3cd5d04e2361a6a1cd4304e235228d2c8ff005e03840c44897a2f6245c1278897262d464e26381ac9ef714c47bd51918af20a5a853c347214d463612a91899bbe34241398d6ca30f05243139173a2e608628becdd304aa331a8bdcd9719f209cc6ae517788e640e28bad2eb260209d44bd5173869a218a248c491087545be29a8628a2d701a44aa515d8ea21bd416f515b844626c28acc7f5232943a67ea8300985704c487490a287af084c1048c2b07ae06228aac0952401395e72b803f0315453e16880e2a16342c45b54fd98ea23f628a4c09504d9451e20b84549ca339449f4513b8d0e1a0c57951198a3e4342728ce511ef1445e37c8ea48c8f1c04323510f8e061bec5f150ff949e2a1c54282c514b543e628e92df1bc5208e2b8912d1046252435d866898b7316c14b4bdd8b0e425a56acbdd095e12a456a50f38de61ba433450eba83239ca726c113005d20d67268834868b252433241d5868a12540ea50d98d7e434e29190d192221652858ca7f01fa2b62853c219213b03a463d46898d12487284dc6371ae1422e01f92050c0141f629191010b2941e63858b98a0db164c2c88fd4a0d7142427d85949f1300747c4506981fa070a833c46f087d40de1e28f492802399a819c70b0e6940be0528aaa97d31c2c5f44f6b9ed6030a813c013240a018a811c13f20721fd4494501d8dda0cfc1825019825e275a804cfd5052d401e376833f060140166cc8d7305763492801c7070e694006210824c9ffb0a5c2108fd504993fee17a82969fdb38cc7438f488c3f07c430f456d8ada1a0c2884fe59ffa188c2884fe3877e15127ecc5cb08793aee15183570d0e14426a0c47b0cd5339e29d8eba996f350465b815d19cd3f5e26183fe9fab1894310851086830064133834111fe08625e7d123179d3f4e4af8fb592ba128a7d9c46f0c513e9e00c85a10b3e258c49f45778aee0a5a7cac26907093e4e10c8ffd02953e363278659052d3e26012814a9f0334140ae8cea93c7278c4cf8ff714053dfe4c889d3219a275a7b5ca4316ba04bc5b54f5f852e0d5c37a86289e9b1bd47184f458d621aec14b4f2d8452079a706c9490ccd05ee0b8817b043134664d989eb140622645054d15811602da687c39d073e3832676cced1a2a346468791e71e5a476a1d3c541074d3a0e7418d169d933b242ca4d4182be05646a04f3d8dea0be448885109263189c0a487f512613cee38386c69e3309344aa890504313c36107820903d53c2637686e50ccd3bbe23790369daf052c10c4ec99292100a761c18102e61fd2757c1811d5305cc10c4e898582) (q (ReplayFast.packedGroup 6 0x270244ac70b0aee156c2ab90d10ed728bc4e2826180e2334466e8cd9010e098466b876b0f3a457a09bc70b0aaa155c06287b921e619a49e587350c1a185c30d8ec1127a156c65f88710a8e1d843bf8a25146a28ac09b8d990bb63dea09bc13727cd1dfe230807113811d8651780711389096e58a8aff145e151c11d90b70efe27143b0807104b521b69ab8b24818b0314a00483d9c660f620a9d18d122d031643685fb018a054c38585570aaa21b4325883d1202290c52088950a8e43445238657262e4df491185b700be4d547e88ea31422129c64593bd26e615dc1ff4901861e2cd459c85b70bf6434459e8587262d20f6062886d0aae00841bc9353107a17bc2fd8a470cae240451bc91d0801240652080210aaa155c338913b12be28e451f836309523e149aa483d90da17ec0a9815f018a21b41bc93530042192c2ab870b21a220f41bc80210aaa155c385840112be322c0648917013a4d5448084611c7a2d642548b6092032dbc2f6c58719990316436864b0aaa155c0a98309062a031444a85fb149e1c2c8688a5306d2161c98b8da91c6616dc140838d1b820a0c5248c5b0886373a062c153062a21b42ab802106f203142f6894d123a400a062c0210aae031441ec6ef04f3233c2e4891c818b192c2ab870b004217542aa8547080219c489d895f1916032451b80c5150e29e41b486ff09521a9441e87f12362267a062c5470aae1c2c8688a37004215546458577018a161c52f8a7d06b606644d18ce704f2240474ec21312ad339e2c393bd262a288484c8fae84f30e1411584c507fe0a040ef84ee818b151c51b84cd199a16ac765880b101a297c53e89a30ede0d6c0cc822704f203148094a3794fe3b2c541486d8e16054c3dc90f30cd21cd430b861b112a2bcc51b8b3510e24d4c5208547148e195c9aa8fd11d46284425384a9277a21b451f4b35861e2cdc2308b34946f1c2c39a88950c2e2bcc1848315149a293c4fb88c714260d9c4c98fcd094e16449b149f786121c2c39a8315149e151c52983690b0e264c1138fd11d46425c50984a714964ef4436c3e7039108fe2158e6682a708fc2fd870b10da054c4fb823f0aae195c385864b21a2365a4fbc23f0bf61c2c43689f708c21c2c11f81530aae192c2aa90d1146e0de42db8ce7197e01c44ec4ce7a62e161c65f807113b928de65f807113a527de11f81530bf62dac3858b6f0b0e21b438585570c96434466e807113ad0de62ab8379246239cc8758e671e4e11242cf913b080121f63c0877f0fe2204477085ab094e15fc9b148718b223a722dbce3324464d7211fc66b0aae151c87987b902a632fc00c870b0cd21cd4306861b12924d4c2ad823f148228dc51e813727ce503425389911d4615fc74e8656847f19a430d8cbf00e24d520a9c153047e1c2c2db886da82a3bac9f78cb88b6f1c2c2aa864b0aae00642f785fb1916247486880c90802365c8bd8d5d2276257c1388d8701c60e1469281af03ca02d405983c7086e3624369841f0a36034c499443994fe4e14541423f82a61ee4879866b0aae32fc6cc80190e161cd414b8949047e349415d8d7324d631ea11fcd9921e61ee438582970c36156c39a862b047e10a46c48d8f0a3a4cf42db879b10361f4c2f18ef70d1a0da46c58d8719ce38cc0f18f95050d08fe3dc90f30e161cd43358439281a389c6a3838d261227e40e6806282a727dc3dc90f30cd6151c2ab8cbf163236640a9807100321c2c39a82970c1a186c4a4855b10fa118443689df10e24f9c11f940d0852362497b8d8ea81b50346cc53e784b24f9c175487d8ab601c46cc887d13ea21e44f09419085236246c7851d267a16dc22187951b161fdc719823f1a8d50664f08d930872389c6b9828b13d21ddc1b98269140e26c4344940f895a27f297bc51d25ee4cf2a06c4391ae616e47bdc22f078e36246c5839b0a3a3dec99e49f793ee5006a0a8eeb19721c2c9f7cf4b261127de00c8cbf00e22c642ab864b0caa15544fb93ef27e717b448e8402a7df280c8689385140d27de23086550c96155c1e3842b27de1f644fb53ef8bf610ac86887d9270a27ea9f1cb19197210a422a53e187f24e1a9edc09d270d11567338e3308a611542a09222a7a7161c2d54ecb86d2161c4b38ecb0b554f4646b8a33062e288a9e5c70b0e6a4f0e9e193c7862a0c24512485190a2331a9e2ca4f0b0e294a076c0ed06a94f0e511830f15c94efe99982aaa77b1c2c8df532991ae0c5c994443998f607c40728438a6434c846cd53bb9a1606dc69a53b999e606dc68f4b9b94be2e942308b9aa76b44ec1a852a78a0a4a9a9d4d1c304154e9e2548a789e8f3d1c36453879baa4e1c68241db8dfe1a5a0e7c04103b6073c53940e181c2227a9ccc475207d4e3e9f085510ec220a43235389952e064c583538784ea368a9c1cdcb0b8235f2996c6650b962bca6b7d32d1add4e0627e8f0f12ad4dfe28f85551d9134fe6dc82b91aed346e40e879d0752366a4c0c6b9130133be69f8d1b037633ba69fc1bd036e34fa9bdcd5f19f645946d453798d661aa48045377a7ba147c72886bb0b293aee35686f88347068c75d537383ba074410c52ed8c0625da7acc4f31eb1116e97680c288af0c6c1878b02879b23d422b83cd08b54dbe1878b8e9fc73f8c4855367846a0bcc5e54e198dda38629b2c61d0cc9) (ReplayFast.packedGroup 6 0xfdc07a836d086a107c25286d5032206fc0538d891b323c5c2dc90c313d1157e8528e49238d0de62c386fd13150a3e0938e4c84c32724232898e8043008413093d11b2209841478a31004228cc2a88a23145e4f449038379197211542048413145a157c51a8a31118e283c9ff84ab0db644fa2afc5df095238242138e0086f300849ee8261240e0a3c51193d106f23c8c22a851f0a42104c516855f146a115420984c3087e1b3407183ff078e0fac81f801d1095157e5198a2f0bbe12a47f58e05098a283a1bcc261051e28c451780211466481c2a88705099a4f449188a250712184490e83790d1a142498b851b075228a43cc859d1006392c2af858e86f3288c51993d11eb628d42ef8d98851f008413093d1051e47c46c8428f804209849e88d91051e1194010826127a2234c4e4428f84c2008459389c504f301c41118507161d0986010826101860a3c5218551148209e422d83790bb2462c6e945d9a07e28ec1d993f113210de60618a430e0229041bc88511e46147c2908dd50cae1c2446388cd142228fc11084ab032a22843f58eb31e7203d421cc4c3087d0de622d83790b9d09e6010826101860a3c52185511b2a36440108261051e290406185cf08be264421c850904f232fa284d3771ef23ca41038f068873030c521855127d2195c52393171d4611542548413147d0a3e01082610186235c1478b6b08ca3642147c02111ae364401082610186119406189d700e2088c2838b5084c30084147826111ae0c5c5424261851e00846c8922508722a1453f850904c232e4a018455084e104c6c98a7907b212ac719827b143a249481b426180420a3c6c89225087229fc2848cbf1b224894220870904c209e2284ca85150e177c6cc8f5b197211542138413274e364a21cc28f1b2210e465f8071243510e61478021197e01c4504428f80420a3c18b88d7150210e44638317143e0d9c1848a5113423bb47e684ab14f6403c53488690a8e19bc65c443980420a3c46b83171502235c18b8a890b0e0da41848a51115e26841138fd116be425c50f84a714f608ac0d0900f1fba14247ad8439087d142665c83d900c6091c1e1443983424fa498b8da90a7209ec140806301c6314478c428f9b2214240108cbf051e15446ca84391b221c2446387a708be176413cc8c70e1209e43b586051e46351a3d3c8c70e12286c1b38d8726ee09e475d8ea68ed7231c38482791b123a9c01b83ab0a6e1e548c28d8a8bb34ddc1308d8706ce1e9a21cc28f0aa2365465f8d910a1200849f48f5b1b2e4e1421c8d990b0a160c45c88b50bb2362401b91db0f2a1fdc2cd8d95194e3dec93b880e851f3644284802115021dac44a88c7143e0d9c6c38375143e29741b388ad116226847768fcd19f2129c1f883fb086e36346c48d9714d23a142b0915f0b0a21a46b987950a920a3a44ac76b118e287c1b38d8701c63bb467c476b95120da42c3938520fa4fa49a78cb913420f647a582270786425c90b8a7a8a13008444a85511b2a4f7400c8cbf00e2142438488c70ed6119487b89b106ce09e49af8d86912b2c6428488f9197e01bc01088c71e42118444a85f3086610ac6cb8d891b1e0ec43ca87bf21c235cc8b680e5249e4faa47cc509118e142465f80210e123c8413c88958e1232fc038876b197232fc0389123136a4f8c22a8d93082612ac4ff476b84c2448a284c0210a123d6c83e8cbf1b2a4e140388551141914262848465197e366403885df140d142658c8019197e01c4284822b0042048c088876b27d232e426288371e960f6421a912308a22f2a284c509004232fc038876b27d2448c50689b527c612bc6c9476ba70a2832284c0211e4232fa201d1c7017e3fa21bcc3c7207d09e626186c50d9a10d421f80e7281204a48bd801520b109867288f79072e081c7944061a25a0f647798f4900c20a1a062c4c326c50086a0080210a8e155c2aa80c51b22214411a826126fa488c00e801f00be0a0c13d870b18f60de4325840108064d6c13c8dd52626195c2238c4086f300840628d9110a209849be82830e1609ec11a85570f7219a44a48379118e45442c8931286f3151c13c837914822644521865725ae42e21bcc30913ee293213cc315061e273459b8b39167a42e47cd93d284c300840628d9110a208d42aa85570c3a1c2c3348245050609ec140930908061d4489d935b1baa4c4c6638d6904e2368c1c680e3277e34bc9728d7d0566195a09bcd6904e2368a062c0c5278600846c840c9944601c44dc40c58aaa155c010861d252636443858669018a4fcc2ab85d50192288c51a898f044e240413c840081930c5457889b90e0a01c434b8ae8818b2bbc18a8a2e8043008465c883d2822008606280c92786032409b85d50aae031401083791d8217bc2fd8315145628ba064c0c50aaa098409b876b0a1216dc00c855512c603244ab8213078e250a284c64b0baa1c2c2aa85571d8217bc2fd893d21a214242bb80c9145611844368b1b138201c46688cdd19b238fc2548feb19ae224471e476b826e031447c864b0e1615542ab85fb12c60324868855b0aee1daa130c1370c96175438585550aae031401083791d8217bc2fd89630192156c2bb889504c228ae51a898f044e28dc480ca310aaa155c338913b12be289c516835f0952410c85e42618aae1c2c868846104c2)))) (q (q (ReplayFast.packedGroup 6 0x32e413d83fb1159220e0378cb9004217ae16580a79e960f6442585431ce63bca037c02100de029c2f584f51106225602181251cb1220e03780a70bd61dae8d38d968bd700842f581df000e01bc04e82d70a8e01841bf8715242e42641fc8d928e2b48945e786c390d21f7a2f5c02105960b5c03780a700c20abc8bd827b262e33e465f8d991ae6351c01985b90096487438a83ad1b2602947bd81e30b062872053c061000e13349f48f790a6a0fec67c8509179e1f7c91288c70e1221d4052859d18623bb43388883142d01be010806f014e180c16d80e521e61ee427a804326e21daa27ac8b91b2d029e05391a1014e077c021806f00420b5c16581130f721b0a053c06f00420b5c165862b055e45ec13d80a7262d01be037851f0afe151c0308007004213d49a49297080218ac1578cbf1b3236246c39371267a1e6c40d85e50d3a0db450e8ea3131913d600c889480df18ac01082af05ae13d2030cb190bd632e40308d9700de48ac45ac27104f63572037c021000e119415782d7059632fc0378d891b3247ac6b94061804217ac65c88b50a46181c03048b587f617ac65c88b5122709ec45648b58042001c23282af09eb0b2c27a48ada45633e4452c26f1ab917ae2f58b1891431c2c1c687350e974ccc15645eb8e9617ac290842b0ab232fc29a853700e2114c5e745eb800e1d2c2f584651b2e228465f8071141a161c50448a18bd622923a5c0210c061d2a053d2df014d1d2e2f58007004243cc3dc8127024a044c6cb874b05b622e43b5d0330e161bd48a889128e9711946cb8113024a049c3dc82cb0e961b0e46786c28e970b2c96f82af04f6029e90e83a90f36029c6cc46c3a1e61ee48bd85ed80320fc468a91510afa1c2c1c688a91f262bca2f5c8a11632147c2f59349252e100401082af000e44b42f682cb01ca4a5c9a492a720d6049c361903305591b0e8938355041a069c01786c307824d72361c41f07ee10d22f6c46509eb36643a58d890a3a1e6c053c81b21b635ca003c021000e029c27a876b0bda29fc54085510622293409a8a590d8624946ef46c386fe22d22f6c31b02be0c3c5f08b89026a2e8c36185ec8ed7029c003876b14fe2a042a88d948ed700843b5860711591dae27a876a915b229427ac0a7000e008427a8cb9115a2ab453f8a81062218e42a88a4d1bc204d452c893d15064d3c1b1922b1d0e0914779493d8d7e22d6463922b06c2286a456c8ad14fe2a0418886390aa2293409a8de114b20b5c9158361024a286a456ccb906360c3c5c4813517461b0c9a78be506c648ac1658e731e963bca361c37f118e4c9c91544f589ea29fc0038a810aa2029c6ca46a780e2088c28344f5955a13d429180a719721a9c030d34f252e10ac22a806089eb029c01084f50d860dfc17044f589ea029c361ccb9269e3d2c779874b1b2a366422085f58f3618d470b44f58042029c0938113003232e41ec8f4b0a8638cc14184f506fe17d42c9851089eb006465c84f50d860b6c3848f3c8d8715bc28284f50d863d1421a8fd30c4e107a3a4d3c90f25029e3a48007014e14847919317115a249445a831b17c2161c5f248b58e92001c05385211e464c5c45689250ab214dc29a88b4924b29fc2c38a82916b2ab42158cbf08a63c8403890f6915b029c353c6070041029e3a48007116a29fc54088ad1506161c05386391bc5029e3a488b514fe22b45418587262e001c5e28021014e1e543cd8e470fa611a422085d914fe2a0c2c380f5024e049450d836d1bf20dc452c827b0d4e45ec6f384ad21de37fc04780b692030dfc4be48f9a2f6234e77e83fe916b22b43a48007116a22b43a4876b8ed6365a45cd3df1b0d22d618d815f17c217b62f68be48ed732fc3b580710b0e281a458c45526fa10a400e915107d60ffa457cbe508c62f32456c749114b25f41bf80208e93008400393e90c0e15fc3a48a7f15021c044ce8a65017e16747bb897714351d2600393e927b22f1449c8f790a6a1abc29c93770e92228418d877717460d844638ada91434fa465f850900e22f3a3a4d2331b0d001e010800723751a9e37e85870d4e031610f899c800f00840628007150629fc9768a1b0dfa2674052821f1df22992062c0210e921bb42fe80c5000e229401088958e92185c2c88af2800f008430190f30f72001c3b5830f20662e1a3d3c61b0bb11dae4698a028bd71dac010400780421dac00345e58bd613a42f2476b8e92185c438801915e5001e010860325d2001a3a5cd89263e3662053ccdd1c164cf46fe40078042180c87987b9000e161c053830f20662e2a053c021000e161c30190f3014e10ec2ec870b0b95029e01092ed15ba03d45e68133140e01c405280cb1fb62582003d2ed0c0643cc3dc80a702be0c3c00390331565001e18786030c560abc3a58cb719c633a428e83a9000e1e6c66a881b059617ac1b68ce08e970c3c2a38e1b0b5620543978ca313c21c2c88740a7a5da180c053874b19ba01c44d8474b8a8e4a9c2ec80f5159a04cc2d5880f0e7a25844d840a78c0618ac15780a719ba382c6fe815b25f24cf428e8d3b0b721e6c6f7881b059617ac1b68df8814f15542ab86030f72151c315906b254e386c2b785d901ea029c5e681330b56203c39e8961140d176644f926b05b9029e2a382af022608742d5881510161d2c39787851946) (ReplayFast.packedGroup 6 0xb6c07288a2809b001c026931304f60182026c021000e36445e293dd198e36c46ea839b006e146c09b80a11ad20df41bf8231105e1e543d08e47078e0fe41f88dbd1ba2370c026871d010e43bc6e5870d0906034c84c841f155a110481f88b10e3e354209bc27b10a1029e8be8d90814304dc6ea4067800e01864288d9080970dfc030401182a645ea003c29d004202843038603072a004400c804b000e32e455680a724560b6414c84910cde40fc22a8067084e07bc11580b512611246797863d08be124422a900f084e42646ec4491942e0db453a40a7802232e401080a1059a029a030c37106fa01821cac0a100420b3c00880a71971028601080a105c2004465c804b00220bec14e802101420b6c14c922b0cd60494797815f04f632ec98583fb19990bee31c863d1bc10a760088cb91c6600441ec40a18022028465c4061871e0e34030829b803a06b403140a1804209ec1bf8371071e0e3405082dd251222e401082dd05360a7417c804b002208d40a98911113e011481f883700ce0a0c265802f23ce0a5a050c021002217aa030c24d1daa4002008c021000e012c00885d900c2028429085590a6a4a4479193dd262e1abc2f691c510860bec2c3889505b22ab41a482970e120e52050c5210ab214dc29a8f23178a4f742a382cd262e0bfc17d837f06e20df41c78587284e1be43459085179e029436140618022012c010806101424c5c24882e1112a17b66a1824f1975124603080a10bb22f14010837106fa12442f6923111824b4a2f6c2dd233a0ab2248c0a10bb24f74010806106e24714165849105fe0bf43798ece8923001c0258061014200841be85d9071a0dfc008931705f6161ca1387050226010c07a837d06fe0d644549151240a23b490b89ad17be119453e40a180c2004402580a10d5d0e569e2831115110bee17d8465061e2e3217dca8505230c4452740a18042012c00885d927ba01841b880a1071a0e3c5e2889705ba09f48aa9333043209fc15682fb2462124414b40a18596225c0508639261a333a030c021000e012c00885d900c214e413d828305220b8416d804301ca20dc1ca93690456072c71284cb04990e5601085d91e46001c025801100c24f6414882db05c2010c0728837050609ec04e85471142345417c813509960e5414b897d1da640a438a429180420a0c1be80211e460a4416e827b178a0dfc1b8838f071a228417c829b0502132c14b889f1da6126c22a429183be0084165809d0a8e2284739871480c3018413d8d6e80c30abc1ac827b265e245c0af80730c724cf454282910f3e1e6c16587370e42206c21f85e5094e161c5af8d350f5201822ecc0210c0600842f685d921e6229c3d393711e4a0b82453c0210bb243cc3dc870b26e21cd445045ed8bb2004401086030bd922868a8937c8bdb1ee487985ed05ba1c2c9b883710e6a208c45180892335217e87987b926e245443a4482391421c2c37a45ed8086077c72c82cb0f7243cc411885f03be044c02185ec90471c2c1c6902726111f463e8846a8f4f1c2ca1883968bb3012c00885d91ade09ec357d317246609d4652824f19e51766010860300961764010862b01420b2c01086558e1619a430b87a68bb3004402580210c064cbc48b815f0c560abc039933d0f360a4497c87d3059616cc2ec40a1855e09ec050824f1d7e351497f8d58852301cc99792f90b7232ac32a40739a1a32a46b8401187f6147c010801100e62f149f48f791e464a4430385350d5e0b8416d80e50eee3c1c95e82ac80e7008428f80110c96155400c90f31d921ee401082e105b603942b8870b072e443c45388a280c300dc0394011804200449bb864b268d00461e3802100964ddc28f88230c9643cc1fb801926fe1644282855b07de0b2c00380610aaa18ac2bf82af024e049408984350142195414888dd0f361f4c2358441083e120c7e9804700210a466d98dad2132013424180108143330c6528ccf263632f2008c6550066004446e87950f3e391c3908073014202941f28a151e062872008cd611b5e35dc1188081073e0f943da876d0f0600441328291063919566868cfd25fe33da030caad26ee192c230830f06fe0894165837d0f72233c38586690c362e0c4ef8ab116f602fc669404b8096018432a8cb9116a48aa456c5170a36381a32ac3fb00c2012c4898cb880df035c61240618caa22b4290804b00de018401082d909ea24f49ee8f230ab24c5c29a91a7011a09b41a4834710ea1c241ca83f909ea364c0f5909907e21b5249ec8ad0c06008232ac8ad0042192c30393e88c97148432586550bfa4342456c04b00de0b84010404b809600844568cb91fda0f62456c06f1172012c65c827b00de4d1c8bd48838a421562025c88300de018401082af00964c5c90e851b115a0b346928f4f1ae522b602588ad178a01bc01082dd06e210ec94680f12462227a025c06f115a3c8c29088b9009524962c38a8891730fe421f48ad80de008430182dd0f7243cc385837108761cd487347498e164c22025c88300de018401082af22f609ec98b8cf9197e34946a3804b243a146c3a4488387f6220a411c2371045220e9bb862b00de01840108e2300322f1c8798d9926fe14146c491db0f361f4c2ecc46b088217622dbd3990b6d01be0378cb9110648ac45688b5916a365a456c88300de)) (q (ReplayFast.packedGroup 6 0x4efa5bdc90506092ce63778fe2966b01c466048b58dce22d258cc5510b552be61129440955b068424f4a7d80e2288253dc551215529d671882a90272061a52fd30725d61a7452e492d925a369252ecccf1bc2094c6ac4a51999e0ae465e4a499a660b0c6f04a37926a4de23ffcdc707521e543cf87a10e4a1ffc67f803b146d1ffe3ff8fe71aa928de6df8cff2302358a512c45919321bb48e749df807606f4512493193ee458c1d5879f0e4a24c467d88a1146d24c64fb916307561e7c39289df056e24c40dd8d7e946f438c05780831bd528ae1d587950f3e391c3928a251a02340c683871d19e9289687180af01063592442ccef23b20eac3cf8725110a277e69689df19d527de8ec916292630adc8b18cf71262356a4efd0cf1a61262e56e835f157525861b5835d173524f621d81f1130124c680590e2925b4a046ee49139b46375c15c8d7c91832dbc5548365168922d637686f31fc922c61d587950f3e1e84392871f19fe36ec8678dbe914f368c6788dd09143369469381b919f5225668281bd1ba122160db81bb1a0d21b65558b7306ca2d1a432c93f18f626020edc07103b5217e65282551a11216e12a8dd890a30dc49334843812a31ba1a4c5790692318c4514837844e334a411c8ff00d102460488bec8f53044c061831115c91e9e05a80b311fd1dfe3fa90148ec3039442347499c564aec714916a8e4310b40f7471583d60fe40f346afa46e382c34e8e0284c30d24130466f9976333232aca2f1466283c8d58a2c8b1b16341d8464b8c221f6a318d191238917b6104895903d1002608881cb001200ba2f5c22704422632248ceed143e2a244d08491150117661b08baa8b6f0db41b18abe88b74ca422d458d9ce2216a284c4ad17ad12468378a6888af29d4541845f151111562f986050a210eb616d910705c10e5600f829a84c315e4345425ba6660aa209dc0a510d1026608f811904b624a2047c3c100d101866b38d0304e6373a025c3c700d1001e003822d1d36063409d804b014e4df4030404b800e08b40c6813b00961c2c04794151dd64c2465c408f800e08b40c6813b1d364df40258019031608b40c6870b0aaa155c09d8213191624a42cf805f84d60a1a025c007045a063409d8e9b011e001c0c58eb10096047c1168e9b0e26044c0c6813b26fa0064494805f02722f141548e2704c24c5c08c921d072a33e477287951c8645946ae826701323f5c1c24395800e062c758811f045a017c3898e9b031a04e45e282a91c4e0e3c130813b003224a49be8119042618c414386ef07f21b1412d4113862e0c24581404b8096001c1168e9b031a04ec047c84b1971012e0038113009608b41308eb11d362f140c6813b26fa062c00c813904260464494805f011e1c24466841f053b130c21a408fa62e023c44b92ad0d5d023e1fc808f0c6210d414385ed083e1bbc0e441138096001c1168261031a04ec74d937d178a017c0894261a7ba147c2ca93771e0d044e116818d04263ac40898709098623349d4843482274c5c00c822d031a04ec0c58929023a04641098e9b02260a1c37791a704b7460c1c24113925a099c1c284f480bf3d6c75387091d763c1a025d319000f001c02f40218aa228ca003c04b004246ec00391f10096098412d83d90766044c2a8831b145e4fc4514425b800e012c13091f107b20ecc6ca8551022728cc58880710446406a032c58d1839017e053804b80ca008402f804b0c9643cc3dc870b0e6a4dc4003801926fe15fc2a385911b220e541878b0115fe221457c4065809600847bc853526ee147c94893dd1e264fa43848f070df2081c104935b0cfe0c0c143826d004a4aba02fc0070096008400c80650c961c2c334861b21e64dfc3dc873526e2017c2bf85470b220a7407a8127022622a4143839510da115484885ab04b6203c112877f20bd0e565178a35141e12bc1d64065a7d21424903404b8042115c13d804b00320e52025c04b1b220f1c003806506362c9c59589c910ca2c42032ca2f1462263c5148227248a167403287ee88af012c030426184c2271214ec6030ca9012e025829d0aae15542a380070032008430192e90c0643cc3dc870b26e21cd422a8a0f145e31b41d684af146911561878aff08c22bea1d6ca2f146228a48dc898e853b012c2a383c7053a0064010827b072b180c87987b9078e15542db85570e164c24645801f0afa14141f683e725490a76315800700420abc98b921d0a360a7467c803b1d0232fc6a38d8b0f2a1e6c6a685310f42206c1de8fe70c0636643b085e508c21a6451891b907590a7690e931726e20fe41f88d8d197e364c2b080370ec2213414e84af08c2283a025c007240e012c1e3903f00cd012e0039207088200841e39147207e0a7413d85391e46115491185210826116437386ed00960e5c16d820506aa439a14ed317243a146c65f8d471b1600dc886871e80cf115c51983111449017e32590f3046e0e52026c6f90a21001e026802123760a740108067009a001c1fd827b23c2192c31582af00be0b2c6828cc71b6235f46eb803323d5017e87987b905ba1d2402f837110450e562b8937e853b019c13d800726260084033804d0c06217a09bcfd5060501360268007014d01369ec8bc50042013428f937727d23de449c8f230a6a1c2478386f9040e4d6c33f830305c2) (q (ReplayFast.packedGroup 6 0x1c0c27187ed14f61cf44d987731439059e753885b076a0874615816715fe12ac57e43b5931e28a45188e89145d059e10e8c2b076a2bfc038870302cd1a061fd83ef07a20f4c1fb8295049211742bf934f254e1a044b58307063e216454f8c45166a2cf4975823b13c62ebe0528cfa967b31141b681bd036a25ec11d89e3194a355403884e314f62a1a59ac8d1166309ec9834a9f8922087454f836d1b4a12bc569cf211de2329254fcbc117ce51045f2485990da31146a685eb09c629ec50e8859156925ae170922b197203d413d88d112d606f44efc85f19f125ae4368c451a9a17ac27187ed0fde1cf4408896b06361dcc53d89b292d7288450e855127a51dce18d896a8d03371c22e8ea70d021dcc18f885b113a12bc66a8a2f166a271244ecb29146a272c92b8b0490b72a5c4d28a0f24ae2a323b9d22b197209ec44e885f0636216c5074681855e4c1c13d82831c0e0c7c1c98391049a018c7d982970d020b7c212877291eb12b458e48d1a402369244ecd9319f2362401d8baf13bd216e0de885b199121b656d8d3d13691d26106821311e90ff61568c0b121a4a9a1dac98f137630ac4e4429584924b2c092846f052909261fd8248852b08ac1fe81eb087a066c7438cdd254d09261fb846f0e920a5419882e3060e11742bf801907a60f141e883ef10da109464e82490b2624343bb87090d921d8463582a79da2242a124c0f5060e09240618e351b760a9c052821f1aca0db467d424981ea0c1c1248ecb1b3e33ec9758083103209ec1da42499d4e09246d28da70aa248e4592424981ea0c1c124930712f606f452e85df15a5092640c827b049224b2436c43d1c46102462b8981018638d46878e7d1966087c0528ced06da0d846b2877700e228e23a4c22b252a131400c812314560a5419883d3078a09143a4429587f611741fb846f167a2344061857f00320f4c1e283d115f20a542c9890d11de1ddc38482971216151411d824708b62a7c59883611b0d0a560618d13081210f491589f9269e371c0618cb904f6093498782e307521e543b882951bd2227443685511b0137a607a8c93006238146f48d929a27343c73e821f014a35941b68e831a25234670d8e2701ca34fc9f488d09a7f24343bb8709108d234670d8f6f1c36389c649803101ea34fc6c988d11bd134fe18b88d709212cf623783f708ba07bc7148e2b1ff208ac46391bf022203d476492a70dce1ba41558c6b1c4e0c0414380c308b608ec6dd8e251b0e2cc41b18b6f167a495c5234a2b92aa07b2124cd3f14560d741244ed3814a2aa257acaf5151612bc5774ecb86ce0da45694c9d802a3272764c19d25753b0613f82969457294469f803714553aee0918111005d3ac68ce92988a13142425784ab17bd3a9e54d8b11164e27245958e89843e5102153caa915562a8c2f5944081db0aa407682a69d0f08ac6e64b398b2224343848b389cfb2a94554812f142137360f5819b0342107a66ec90d19ba1c246e64de99b8e48ac6c48cf91d0206f43cf8ad30e4a1a748c08de8971303948fe8b89054922964528d869c0b39f4743826f1c0a36aa743d09b1ad9394604a828e86930d2414b4e4d821a302a71fc5eb1fc138d65118aef26622bc22f5c2250bd5389657589b914462bc43078071271d2be65118af115de2be45744e1b9c3638947448d269c4b0afc15e8d369c37361c6cc82c31a49385e03b8e0b80ea00ba704c5511d45381e664885b1b25381631b8da69c034ccc1524dff9b4649fc6974cd399a64baa6fec3bf08a5220605f88809be3067404d4def81ce38da6f5d26b24f5379e0ec81cd032d37367ec841e9b8f371c6dc85151b693716077802e9b874c1421a4d1b9aea346c86d4dbf886a26a420f4dbd8da6107a004c1d70011169e30785a69b773dfc061464b8c9626326b5ce35054d359e15285d106a90d4e89d835296bb117c5ae49a9a58210fa411c823005d192e4da89b10c9626a26b2ca4716e635445ab4d5597c62a0c5dd8d5180e2141a6a6ca1b13622b643538ac69a7b089c69dcac928822b7a69cc6db1f39343e4e9901913212a7e54f8a111fee2aa24adc22b12b52f1e21a8e851225262e4c5835d258914262848be493c7278c53d8bc71a0308842714bc793e216745e34cf1844a2162598cb3114723fdc5a24cef9b02369c15c8de089b73ba426d4ce98446286a673cce705860aec6f84ce79a720ae469e4ce39d0a10f259ccb391fc9338638085ac99bb496425c88ee99b300dc01e8cb099af083c10481e6834f069c494486385de0bc45c18863043133560de869d1a19261e3808551130e1902669ca5d057229446a282531b010ed66878d5f1b3633ec6ba8d9f1b423674118803b0ad20ed243fcda30c6a36aa124cdc707521e543cf8e430e4a09244ef887e99a338b4663c1f1086d32ee71992751e9132de54484af143d2b4e5698a20995312bc50647739b4a37146b58d7f0ee63732637cc450dfe1c145f34c6d93fa12b44d84ad395c62b4c8668adc8e931d2409181ee921b1ba44864bcba666228a125c01903de38ac7148123217e092c5e54c63a2820b7a477c6e711dd316e0db8d32883b10741524c41a3b6147483a4bed9b0235141298cbc96f32adc5c7836516f12f1e4f09241140909266bc82491ab523d604d88f497371be47bc4b898ba241ea5c1c2190696) (ReplayFast.packedGroup 6 0x69c3548393003208f419882490b221152124c62510e908f60638607034d06d600c85910a21069e063839307161a0400c813b07ee164c48688ef0d92496433c890b1e7e36fa063c39307161a04183857f269e0fec95383ef07ee031c2ea852320ba44b49a490d1063e0ca416a82c9259a0d443068629086e104c0d391e111a242642848465130e35345c3897517aa2f8c0da823c834f092444288a0818f0fec1c5868102764d1c0be80c727d21a041c5813b07220c8c194934702fa0f649538e31269e05fc1fb83ef07f600643ff86d5135210d408e88a9083e0ebc1e081a68fff4c1c4bd92eb19a606f45508a8b06c62aba3f3cf6927d11a0600c838b03da11f41c986810a460cc483e8591146d1a0618f86070a464d3c95386808fbf2d842308b6e8fab0e6c1ce8e128c97192c0614773899a13442698bac8eb301d459d474f8bf2252443a47499436422450f464b93ae117c4e94643a50624a2295d127069e083c105411b8412084c08d818889b3252423d92850aaa322a15fcd931b4a0afc6ee40f392aa03ca1dac6fd1df1068e23d83b4805700ac0d144a58c4637f2248c3731ff1017e060805e89130dd488a4033806600dc67e448784723992027c03d009d119e11a8f1888a30c4c321423d862208f2120c2bb04810ff64af84a4877b087c7e443bb873a0eea06ac20501a90ed625e87e6874b118c72e42a785761d6214dc39d0a5507b623e813a82cf16642cd87f6827700641fb8167087e07b409389a9053609fc1fe8393086a172c4bb8e5904f615c412f831f055e102407a83070afe0fbc1d2868d0b2623bc4c2877724b214443388c6b083e0efc72b844116723ca42a3812b054e0ed41de8451027606d46d586330c5a119c5d7921b13d227c42d5838709a616748574467899a17ac23284ab08ce266c53183870326029405f8a44836b0d840da846713d22e445d08d5114b1119e23284ab14ad04ee2438dab0bca20743ea846709562f6c4ff813b1765121e1b081bd174e2e4c5d1886913d911462288d4d0bd61364232898d143a28545098a190b3a3c0c05f83890c22121a228ca1f157e2b2456d8ad7136a2b7c0388223070e134c78180bf09121d3a1dec3bd1b4a0d84228849116ee2e445d083890c22134c2ce9342892311944ca8ea314b511465d38ba31d4627b21dec64b077a287c5648adb15be088c43b43bd9a9a11947518a1c876b47c42d5880f10161d7c3c283b504920ef42289087160e26f457b9257144d114659393ff16410ef60de825d04b233f401b88b08493092454d43b59b4a33246838db31aa600cc45843a580320fdc0b3843f03da049c4d4829b04fe0ff41c984350b9625dc72c827b11520b1c15780f507220c1c2bf934f27d20a9c1d283b507b201ac72b84d518d606ac284909908ca353410e83bd095a2ec45ea850713f90ef66aa8a06876b216422883c11ca208621d2cdc7260e36cc6ee8e5709aa44c41e483a918d606ac02387950f36107c3d0881b08820e9431a8dd8874b179c86d84eb077a37d2153cda3112a0ed214dc3f702ce26a421f81ed024e22a44bb83fd063e0e4415388ef121a1ddc92c828705363ccc42542a787f60fbc1fe83f702ce10fc0f682c7024e25dc18f82af01ea26a41c883070afe4d3c9f4817f18161bcc2cb86ef06a20a9c1d291f900d6395c26a9131079206441068a25008e48945e7849119c21f7c40a8d4d0e5e02940654491a3f201ac8e5849104461d249878b790ffe0e2409880bf0e9d1d266e38d1b1b550e9621f812712ee006490392170e922e5c9838a5f113a1422153d1e11b463a9c3b98dd119aa22720f6c3f702ce26a421a843f07fa0e441c98331054e09fc2e583ef07f607b464e896b18ba31aa0f6cff903da067463542a787fa0cc41fb816713520e4c00c83a50b2634fc15386c8874b059c1fb83fd087e0fec4d48019072210d4198897f192a0e949f491f9260e4bac4bd8a5f22ad0e961fb8167087e26a400c83fd072210d419883fb12fe32544fc83930afe3c4c1d38819048e0f6448883c31976485c2c989e3074a2344284909908ca3ab46a68cef06ce21fa1d2c3a5125a142484c8465142f2ca458e84ad152d278e8f08913074925fe09189591c563fe45158e8512fd0ff60b3800713c60b84020807900ba016479982db1e2a395c1fb8019086a25dc1fe8c6b0eee4fa41f786d510de285c6c994030a11285e1708f3305f614244b2c9651bb10ff645482870de60c0c369929b07f9278e0b380071e2a395c1fb8019087e10d44368ebb0082231c8df8c0300ba4a9c37380d11b79278613f834892d709f413f918718d521b66e1843e8fbf1f7c232845f0eea029450b485b8daa19f48128c6a874b26e41d28af88a13142456d8ae309522b5a42cc3ef0786107c00e86d518d50e968f88af515d20e94577456d8ada41ea3b9ca971c7e2a62340cfb321a10eb62f584e2852b3ccc9144249952e26945078a99152217ac6a84167852a092422e857f00320fdc1e983c507a20fec34085930e121ddc48688ef0d92496433c890b0a8a08ec13d824705020eb4183839117960b7c07a816711a20ed43b9885910b6267453f8a59014a15441b08d1690b708746158b7d170e35444f048598bd61c0c25589e309c6029453d8ca500e229e23b9cad30bd612ac5d9944117b50ed64368d4d0bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x408c48d80c71fad236646c89a48f1b101c5078473027e26944a1878d0c360ecc54e906115222a5454c91c70f6e1fa446cd1b1152d1e3630d8573117a1c1c7498296864f0c9c54c432d8aa24d82193c3271536269411388d8864f101c50789a5044e49143f487850fde1cb41938a8d0fda1df42b9926706b20cb4782837515162a3c8238a9524b2186c549830925550cb64d28227248a1fa43c287ef0e5a0c9c54683890fda1f2c54e89470c1a186c549878d081224e45478675065924e63db89a5127219cc54a8fcf07b63eac54849398e0a133449c4947953a101c507870b065e269411392450fd21e143f7872d064e2a342b982970ce20cb474b8a95213e30ac2ea8e90865b101c507870b24ce08b41c48705099a0e141968a930c2624e63fc84dd8b3a2a42193c407141e26941138573027a0c9c7a1828909ba08b4933870b06b21cd43389007151e0e1419b82cb03fa407a26ec61d080e283c1939374880f24e454d89a500e22a4454b8a9909ba2a7437f8225017e167434b8eb712e611742308727213e2a4c3db84130c36101c1d9845292732a6454b822508ca236662f8a90907f04cc3e6c46500e20c6c93447bb8fde07fc7d444dd89ba2a6c18d8a970e061eec11284e30fda209454c85510c8e1b7496e44dd8f762a5c2b988bd0e0e17ec4a3847b0e6a2a3414b8131061e183430d8a930f9a1e04175823b09ba103c54c80070e0a01ac7ef44dd8ae61c1c3dd8735151a0c3c09885fb152e236425384dd0fda1cf441f909491b319ac1c592e289bb1eec54b822509b91f3609882250fe21f343a0878d02ca102407a88d9094e13723ddca970ae622f4232846115362a4c38389470c360a5a2b9ca970f762a444d280bf044e322c2b980cc8f772a6c54887bb141e269405f8a9715321c142cb88bd1952129c6288caf0a8e14cc2ab85af10d2205404e87bd080a0f6c963893907fd32be2408fa699531eec5078481152e26942cb91390a8e3e9a628c7bb141e2a5c3798c51213e031c9ba47bb952e32a454c8a9b0b2e22f423d89a50f762a4c2d0859f1f4e258c2a390f3242e44e40638c5099532a5c54c8465134a42e43f78a910e5a15cc85d4c5f8e0a3e847cf47bb88c2317a2d6c45f27f115ce113809d017e16b42328573141d16b61138c8b1d6e02fc2cb93f90fd21edc20383b30b5a01c450745ad80d64fe43f788110e0611f42cb83d9195e2a622b9c7030dde1ba42cb86f3117a117c5498ee72552192420983b3080e1eec3db909f10163ec42d685732671322e05f85970de61c9c39687b70fde101c9fc920f0766117c50792a9152516b62cb8fd70afe16b454c4c5f844a42e43f7872d00e2317675b8a9098a31bbc37484a722fe427a615c6730dfe499c4d28359044e1a947c190bc97cf04941984bdba0b23b025d9c94d1e75098e2b18262975f00ec62f4b938e0e39ac2c8926c971749545174b8798a2106c0174b858dd2494a5bcc123086d2dde71d80ca96c30a5c1788a5496bb172c7f2841e967b0aec8f44b3b89861dda59ccf4705bd2cd63818cf095fb094c93c4ad78e062b5a57cc42f07fd2b5e3828b2a95a71aec35885911fc92afe665815b1a652ace176825a953f0bbc04a8218918b23149a78c6884c31bd4130829694f7454c1a74a5f8dd21bbc3634a5786763802085c13902151b6636c864094a345241434a37a2424944129920914b9289665a86468107020c9c54a198ac627b20c7d0f9031d285e13a8cc09427006448592e292d312244b449fd85063fea04ac095068e44749df45cd8646337c7e286e70b9a487c1cb49f794a233023aec3471c010a863ae82a093db14642c78e711cd927a633f890893c717ec4be498796ba030a4bfc473027e06224bad03d287e10ac795496b896e0fa41ff495f8582440a498c49d0d624862468d4071b4d22de32d92b0916310b41ff489d8dda1b949ad489591fe24a40c4488597162acc2568b8490ff0e2c94a48198a2a2062289c5131bbe14646f045138a2a144c6f14685a18e3bf4136868509390a86150851090ef359c53a487584ea342242ccd6f04f645d240cc6350bc51ffe84f8a168fcf168c91a468199522812062c21d0189073e0e78f6e8cb309f41a045d99d2e0bc49d645b78b6e17645714625937627243088625131d193e27e8247217e09b476741a7834e26920b4c22300e2097499281688c4b27143ed89c88c3f4c04470827125d5105e54b8b2906ca2c1a124c025082e40d211ed03f0c3d06d62308ad081e7006401780f3016d031e0638019036a194c3309119129a198432d8248836b06d411e80c70cba193c32c85230032244445b423d818e06d4327865921a506d6063832f018e06d411e870725a209261fb838b0d9108f623d80c6836b0fdc1f7934f254e06d4063847b25a208f4385936a847b26a421f8dbf1f7e32544fc8ef2836b0cac06341a79376270c4e289c11cbe2722063c681060e0e2c1c88393018e069c29187e70d5208f41918329049205f41ec853b0369092635486bd0a4609240dac5f3036909260a685d50afe006479f853b10ea0fec1f783d90c1a334403a80771f6a13bc8d1827d01a6092449888d113ee458c1d5879f0e6e1c9431280ff1a4e34848c08cea8c4b0d9c450424983de030c1248713130e23445b58aab09562d92124c1ef23c2229c545423d818e) (ReplayFast.packedGroup 6 0x2240bd802508f6117404e80f501660fec09484db06b226941bf83710caa23d456a8d931bb205ac56c8be317c22f540628c450c6e22320b5c5eb18de0eb43f58eb302d62b8456f8b9d0c6e40ea47ac8f50bd6491463787eb0fde202439689ef244e161c83b9441158927be4ff859d217628344fd89ef136e28043078f5693ff2ed456591ab178123d647a8a0715062eec5d28bcd17b2088c05f8387033227fa47ac58711ea31b46ed48f591ea0ed410f8ce891eb2b1c1bc8bb08cab0c8432a88f5043a2ca45938b1d138a2c545878b25160e4e246228673017e04cc307859d070e3dca26dc04307e2254c0598025011602240bd812907f611bc2178019084a0074908808d08f60f4c218809d01ea25f426d831f072223b226dc3d108ba0b6c26d8b238ed62c8c3374ad595aa4cfa591c2551a9e377a26dc4db16362cbc51a89cb23e62cb247acc6f244e3eb459144db86421abc26d909f11e9136e5c58c6f195e07f40ca84db13852e2e1448b8b018a0a6480b8b06995f31bc422495388f6405408c81d7085e46545b3812512a61b9c8df801900860cc448288a9088d254e1e9901500323aec0e581d700c60f444a983931971254e23d9015232a46fc00c90151d76072c0eb8063023204948ca80430662254c5bd4ca9895e503a645c233221105160a282fc98cb31949b78a8898cb0c6c1888a5298bb010403c8c030082395c78a8f33086631942488c5d04d931968df86e91815317646393bd259a4402357c6af1bf637dc34c8df8989b035c617c1bb1ec1222e37486f322311e9e11487a70311079e8e2914903cd186611480191e5a423470b8ee28bdf0cbc1eb4411845200640f581ef1dc6022c0cd803f1c150f5e1eb8229090250ac00c8189031650543358eeb00ee23fc385866d0822186402f896287af0064114848107ae196c0c4818b00ee23fc2aa942b2446155c2f78a9487af120444583d70aaa155c114848128563e5c6178019090208a403a8077234a313430b8a94985f006403b807512aa08a475443d7865e0f5a445c32f03151e9e00c87a71115250600c87a689af006426b89408cbf38b461746518cbe194488c4c519a963622615c38b000d2ece28e85e8970f11bc1ec4b39a772352212dc6f504b50d16a0a8344953b10946c74a9b855e467c70d4a998892386a54bc24d09fe1d2a54ac511123a017a549c6c126212a467c4809085e31b9c1788c7a92a7049400c839312b2111c177909d04fe2e22087c381098e1c2411581250c0e254c0878b3890cf1c2c1928866951f3baca0a9308951b22d42294a8b8412084c0c44267804a00541338c0a94a306dc1904a0f8566035c632418181121cca079c05b046a00fc8d6913302e6060439180f31b8a08624ffc13314890426084919c8ed30f4400347239d86395a057c0810ed21c8c4018ef5015e0d949e649a5a29e077c4bac17902de1dfa4b2c06326f9251e33a83651f85092636982492351142e373850a923700645d9404d8d6a1aac3a8804c914f083c0cd850290db19fc91744fba38a45540f4448fa3b23a0215fcf090d8902660638098832f478424740998b26148c28f866b032e0fec27d857f07ee0fbc04c8007114e030c436807500ee08b448d8397057e1b947da85089237030c1ac83850daa1424683891b064226d449ccadf15c64ebc56d491b9236281450691e513fd246e10f80a516422c9c84b8b2e914f148c28f866b000e01ac27d920d02763c5472b835906e20e3421f80f51e66135c0c881ad242e21bc9038bcf114e1d240da8ada914f087c0528f8e89ef25946c94099800e229c291851f0cd613dc27d819707ee026409d8f151cae0e3421f80410252135c21a841311b30dc40d64099827e001c1e48075172e40fc37386ed045a06241cb86430131229e45383ef07ee0fec29184fb09ee001c03b8075087e26a43218dbf11522e1a453c51f0a460fdc00382fb1b22482c799843e910b504c6c8487d97ca408456d48638626221217dc2fb28051e360de8320832f031c29183fb07ee001c24884fb087e08ac08a801d00ae016c0cb8c6b039a0a1c37491be822b010408a80788ae7486c50441218242011226ec20f033e294208ac16d0229096e431825a891f07bc4538320880f07c4863904e864f0834115838b064e18040f34327841a08ac26a4321952e15cc2038a0f064e1e3454d83211516499c19789a5091e3af42fd941b06ea1bb430d866b151a2a3c549854706122a6443e92aa891f2a6426e848e86431c2c197822d10a2180c08f810b064222f64518564891f22f454e86ff134a089c24785af102a1cbc62e48bd880e283c3c68a9b064e0cbc003870b045a15cc45e85470cd6504477585ff082201dc03a84d900be22523c6c48f134a2a6454b82270a0e2a42247c48f1526101c50788d9152e1e341978a9a91b30c9c0358006864f11741938a968f1b117c193448f95321e3454d89a51522123c1d991c70f6e202c7cf448f8f1a2a6c46c8627151a246c2038a0f08e601ac81c853f15221674269813f0efe0e243068701193250fc54a8429018e2a5c4ba83ff153a427c1ed8673091e1ff248dc407045a283a46cc407141e11cc09f806b11b208b40c348d9880e283c239903d0766269409f8a91238e1edc3f483c120c22a5403588bd1252236454e822d08e640f41e0813f0a7e)) (q (ReplayFast.packedGroup 6 0x1ec2001c0031871002600587c2800b00640044003a7421b5c0008003183e0f240018001183e00141e38c26800b000c5f586df18420014006815f183100361d884cf09a2477c3ca87bf081a17d40698c150c760bb4006400589a2133400284688007000c0008c4f078e30f2002c4cf09a21f3c3e987bf0f3613a420540038002000c1e48c3c80072fbc28b84d1099a00dc74087950f361efc3e9846902be0ec426784d1188630cc20685f501a630b48b68bc30c7500060028c4300020ec42158c0e8003000c00084b1189d002e3d787aa80030004001c7ab0f5a1e8c3b94001851e0fc410080010f421e5400587a50f5e134c267800309ce0f7a005d15f1921000614783f109a6133c2688d1907720edc005800109ca3a043ca8e4707c20f545fb47c186fe3b323d5c28f07f60fc4640939718e517fe21183b0800b17fc3e087a3000a1dce87887e118fd17fe00293910bea306c1d8843317fe3182006c2531825001626984cf09a217fc206840b000a00322ffc4d309a21f043e287a30f360edc1dc84e5233113a62748e80801b0034274910d07710f0629186b30b2214ec288428f87820a3c60084d3099a2b1c05289f08783134c2668b0e851f0f0426784cd09a62ec40d0828f07da2fea1e0c4cf099a134c5d881a10ee612fc9d9428fa7420a3c1d88433085610c424e849f0dda08348308772851f1eac1f783b1085610c43b98e6709a6133c2668b7d176225448638bf117220f041478a8c87830ec429085fe851f133426987ab076210ac2188773099e2ec48638b9107d22fc44a88e6716fa0f041df828f12c6115460245ff8762134c26685250bfe1814602cb5117720b145dd4bc38762133c26884cd08662f0a5ffc3b122da38b426784d1099a2f0e2158431218e399c5e14bfb845607a23f0cd1907aa2fca3d5c433076117d62e080df222512c669f91e2876317d41d8820118b212c46028c8118fa1f841f88c72896317d4625820118aa316428e84b10fca1e6c1d446df806e00f45f545f58762080462c83f907da30346028c07272e1ec472387c50f2a39b45ff939b18110ec661c86df0bea316401d8201076239d464443b18a3a1eac01d83b10f2a1e6c3d087e521e2320c1f684b119091b7e2fa803b04021b7c1e883d3190e32845fd83b11d16346236fc4d3099e133468d8bb08beb316428e87ab007608041e383c523b617d43cd8ca1191e1f9425883ed193d17d662c851d0f5600ec10091db0bea1e6c64d8c8d0fca12c41f68c968daf104c3b942018afe1b7c26984cf04021b5c26683ef07ee2ec45db877313e22c3c7bb8d3d158d206634688188beb134426685f49a9722d48424d3f9d1643c22fac5f523b534f62098aac9a37485c3b94d1989a613449c646eb8dd64efa68bc19f06e607aa3acc013003a1d62689c11908211866796819d0c3134460ca83bc9a0f018c8004cf186ba415a676c5871f3915167f885450d9533a68048c7a99c333ac1398d20890b36346c784851b2533760c9833698b70d9c628c0fd1a4d22164428cf8970731446da48859a12094467947359a12316c6d34661a38a234a2ecc5d90cc208b409e936d1e860a045c146618e164db414187348bb304f411690d68693087492142f181ca0b1c17888850cc209fc13d8349081e1d842ec82ef2039176633082c7081e1d8433f82c701ca0bc47a687610bb20982442c2c70722221465dc27d153d22165e28e3087c709b48a48015004a03041f14821814a42ea40fc09123491f8e1148e6e803704f400d478788e2186c83047418e8248fa276c2c30d3613b23b3c0e500860b1c1f146d98a36442c40f42bd9a1a36ac13a8de285630ac415e8d228d471b64351469585f62212025c3d500951a3e10781a10415157635586b508410cd669a82711a41098e65d8db684831f8c3b382628363117c99b4085807a0e6c2dc80d7073a3b949818f610d2a1a3c3ca879b043a06c43b8881b17ea2cf486d8131169218443c4878b0f0e1df4101882105d601f42ae824080930124042870c84c709c419a808704c533566f981b71a2127b613a89ec9997454c1ff4ac198de13824f6c69b0a322b02276c39d09da27b255ec4630de117a69438abc873b14642f48f511dc9085e1ce8216997735841388d9a9967130c2cf4caf877e0f62653c82508ca1c0c7fb861127da423a645d1c90b0e1bf47c34a17994a285c666491186fa4b2a439c70110e51b6636886d88d97144448589110d952a5613d91888fab0b342244027804e2a521d0c3a11915173611685cc81ab083c06a42f18de60bc22cfc37527d5031611080c4873f0e7c3ea405f8b3e017a432c2af10c9092e966824a98ef1a3468c493d855e24f2004c043001131b63548c7690b712f442d4a2b803228aa1a9c01906a525b618a896c970717445c14bd980324ed23e4c48d0f9242d25dac11912fd1b8e1c486fb0c221b8a3ddc7bb21012e76038902d21012bee581845f15f52e2e035818c958b34246b6826f1b4d27fe2c9890b1fc923661be88d893df033c7ba8ca692a717fc2ab8d4091eb131478648e78a461652446c0c306222cda431c039279e06dc00780fe838f0b740e390e68ca319449f4465591ce103c003441d83e235ac7e7841c89b71424431909882f7083c10481e882d711bc02183f1085e00642128953003a48449cf83d10116) (q (ReplayFast.packedGroup 6 0x8a40e5810909ad0a869a7912d0541188666f862122f120661dc880a8fef15d42bc840e8def0ad467b456b88e232b22b4c6ed200e0c0416587608a1b33f401c8d28880318744a241c980a604dc27a405399f222948bd802b1b120e6c5098cf91aba364c1f78d8d0ad2014c6c7842b1b3214749d287951c8e43bc24181c9080215ac27f850d254e2e4c7bc456b88563574118912f0ad635cc2dc87f70a4e3de41c78cac8ad70b2c1e3823c880336446c68d5d274a1e5472390ef09061e6c40d851d0076365434a8401225e11049ce84a90bc617942dc82af10b635ca200c5b310324a9a0e4ccf91aba45ec1f78d8d1426364c0158d89153a014e38e8e470f2a2372015d17b1426014c44e852322ce1afc1f7856b0802459c2b5889d189236246928d7301ae1bdc1578edb0056193421b402b8d7e22740e4802a88030b348d784010c9a504466840539b1233e45098d931aba014c692917b1b32476c41387951ae6391c1f78d8d21de120c2429067225100ae8b385051db613f435f8523071e0e34868861b083e00ac824838494270fdc8bd485b90b608f243ac04f0de1214e70c92708e9f02d40224211964a2cac1088af08d93064c82246b3818e48a2333cd271b0e0acc6ba44e99b4e21d46ef441b8836214a11ac235072b1fec38480190a3e164426183950aaa25343a78a12872b13a409d42358b26007c00c85910ff61c2411a89351e0e082409b8286846b0064706813a803f08d43848283003e0f5402d85910b262a347fe86b1018e4b9c3fd813a803f0e542c8801e872b0a0c38485430a7215047a286a907b2031c33381ec803f0a0c13d82350e12164c546851112161bd47fe801d003e0e541c583910d923cdc3598062872b1c2414185cb151a231c26187770d920e341ca83ef03052a363a880a88d6712f48c946a98d521aca52cc65527b924a60498928948b04f48f64a01845a1eb4545934093e301d403b8c3493df09f40488c6b04fe45ca006c5fb0019276e1ea8e550ed126be1ea800683b307340ec821892c70abc1984951807a480a48ec13f08e63fca45aced50df1221e38388cc908f338469a433f852e0cfc4234003855e000c70d486d98de138a42dc3c9000d210605f84688a771be429d83d89073067c762481fa33a396460547fd9b4a1a646d445ed841e17b23fcc3c708a51f9e11389ee8d671acc14b47e3867640123f0c22b1a2d1f3e1db8f588f8b102c5fe473f8b720aec97046b5997e475c65846ab8d561ad414b473b8e761cfc759872d1c5d1f0e22f90b88d471bf43e188250d46190441d86dd23dd1f0e37e880f10724f023d8c0712495045e116832f022e41e20c0c205110d038e02080e3232a48140c0457184a2356209bc13704f60f4c1a2c3d1197104de13f8571046e02642ca83ef07ee216c38481370d7e1ec209bc57101321654384800704fe09ec11b83d51e0e1fec1a28205040e3c5472b8137027609b444e8f0b19d238b499d47b195a61e8a3d6c22d027a46d2298c53126391eae31587ab1ef24fa429a853309d23d1409d47ab8afe154400c87ab0f6202642d588150e5e0fec063800700d6395c78a83c901960fdc3d6822b118e260c8968595041e06849c08957247a3ccc27747ad8f5a141c113821f14351ec62a8831b00e215fc2d5880f0f5f1d7c12e47ad9452029450a47ab8aa21eac038831b018e0f4c66d47ab8afe11743d58a2f0e02299405f859d214a3ddc4058a1b07f6031c46383f7150612442378a59253a29ba3d5cb191f3642e2374c6e90de62fe23d2cb7727f11e8e21a85cb1b7d1dce1db8ede8ed705dc40f4009939226ec00489c48eab26bc6548a010956281a1fec3fd225d1d4e13f884704fa4cca38dc4f50ed61b8e04690628dc3089c381807108ca0c6c96e90811d421b840ff81fb20c91b7e0618aa908be2a9235bc2c9153e4d02203cd431aad08e611c82cd0d820dd495f42398d7e1b0436f83ff0b920b3419e86b70d5a08e487282a9080e0cec01291d307d6193427e846f1ebd08e636f86c107a60f441ff85c9059a0cf435b86ad084608e472d8375055600948e98b6119711b7e1ba86de84731adc356823908420be42bb84548dbf172416686bd233a0aaa35ec3810d791b5e17c8541049a007c45146bd898e17241158709072e167c1648b67055517fe71d90b887831aa435983c1052e170e00c893487831af435f83fb0032170c35483c103de41b42fd81190a46164445a843122de031c62e83d88beb006448e417182de05b40b8800689d31aa43598b9a89cf21b4318400180021b8a042c0010109139600087e689a700047b944d18002276a267c0011c95133600087528963000486a446980022912206c0010ea9080e00082028817000438d43e1800221021efc0010ff90ee600087f8876f1adc35682968763121c939428f8cfe465a100c0630499029e09e87e2801b3c24971400b97e222d2004c703131e11941128ca72191000e12d8980800308041e38001187a000c1db806b00120f140534009876200340058431183617fc63a8009272100360018c47189e0ec421883b70bfe310c0068f8b23bd002e63c80038016000c01e83b709a213340ad84690fa61e6c740851b051e0fec62a43b797de0f24100c0011879002e0008c7100160f245f9415f845a40e2005c7ab0006056c26884cd272a) (ReplayFast.packedGroup 6 0x41c5924117871633ea083c117020e28c40c184c70285060e08b84c30642070c0838a3108e6045c0c18b1f05323b9c20482c5087203d418685930d9a0d648d987430fae49f41ba8b08861b041c5188473027e0a6422c81170032501400c84fd0b221c2473042c5820e28c4239813f08b2192408b80190c0a0d4c16286a9061a19ec766430d822e18140838a3100325012162cf1126710a6608b80190dce1bb437986270c36188c27d8fb116022cac9508ff10d8a2bc44ff830d0b3e2c24145838b1bd9060e0838a3108e6006493884130c46060c21a83e708a9070e0838a3108e6045c00c84a702860c842558b1f24e22fc490b862308a9050e239813f023208a40c483231092139a08bcb2d02860c840838a310386045c59541c3820e28c423981c3207e0f2474d41c3820e28c4324822d165a271c1138b01053225fc29f80f5023e47f403a8af10c860b140e18b090d122c7a14cc10714622c04596832915e2177c1628b09182e3fac58f4143820e28c408c8143065e0ca41918b2b15e22c0416282119612077e26287e08287041c51882291769041e4e3810716562c94112920f0fde1cb418d8b9c820f041c1ea8107138e01c40a1847526e22bc4003865b07160f1c11e89f6820f11d430d81430e162e64332810712861f6410682070856109c8a541078c3611d438586651732041c596814300320f241df886b282238cc1c584c51175050e0ef8b2d0642053459286ff0286084459591f110f61fb439e877d104a0a6418f83488533077c5968b250642050c1088b2b10f61fa43c287ed104a1df439e814d23e21bfc14c834991862c0214cc2991ce5084630d86030e160cac4714143964a0c840ef8b2d095e0534578836b01fa4b24595861b08e2050c18a8211064a0e2c69389f9192a212c6d292eb08521fe2108cd25192a001a0efc1df15e2084438385fd065615aa108cb251656077c578832104222c0490787e90fae04d40fd8b09163e064c33b84ab091a102496142118c0e22cc18984650e7a1df41a4924901ea0a241bf82de83bf0c541578321029a077c1ac835d161219fc48484f90c4e084227cc315164a1c2419081df06b20d74584867f121211bc59580fd003225e458f84ab09f204ac794929f09863ec436541df938e2c9407e82af03be2c7c4d688eb15ae1d1c238861b218a1cf419288e91601077e0a681df08264b0c10849259dfe0014465429985120a648618b0880cb2bc403283711611216e5189213107e47fc6c846d388be11843698b2a8ffb0c5c184831516562c04369c5d914610bae12a825305d519568028b6d15a50ede542892514650eae4a4866c86a7006449a83b685e307f486042418716078611581a101a200140f541df88e2216a0c6c47d031a062403a892883af44ec32a41cb8e160cbc26c4037840a08343bf8f1c800b05ac0eb81cb0232180401b83d90166001201bc0b302d6006402182f10ca600dc1e386d2806f0904178865b006e05ac0ef81e10396049421a835312260fc462b43538cb6006406385570aaa246c1f88c691e3e3742120c1d70396077c00c80b31d76018c178865b03c205ac21a81250086194c01b83c70da6031c48d85550aae151c08c8601013a0c1c1f8824107fa31a462b896916f60d4c4968cc926aa01c451143539e3e0d4c5838b29162a2c749fa8afe86a70d4c230914286a72c5c4e0886916190bc605980190396075c02182f1120a0864088804311510bc608c8be6806f02cc02183fb07e2075c0e581190c0205ac0ef801903c200dc120827d0432241419882d512ed09063fb91c503be072c1788352806f00643378263006e0eac3cd881b078e2564315865b0ca60cac49d85570aaa063c3698c691b7e16cc3fe85e704811ff633780370ffa3104120cd851b56378c6b882411b911ff61b487fd1b5525665c4895904312e2608c890517cd24ee26082f1171108de49d8236972700946f74b9186fa1e9a5bec45f212632d40d8475980321d6215ac6f700e60ad46554b77a0963f12310c6210605294613a8a5094f70a04031846683bb0774084908b000d1b86a118a7a8d930d7436446d78aa21b82347c6e70dad051e102868e811f051c0474217845e085a193c20d064d14368ec850c910f17ec44349ff847246ba35ec3c10d791d76107875c812b083c04a40d5808603524b4d07b033e17441a74931855e2f1a432d36510c922de3848968914f198c45b44fb8b2227fa0f3c4fb03cd02be13880ae893f24c424f44e58b4a139242ad0a717951f8e42a8d96809b14840264327833a229a08ac019022905ce0b98326857f1c1c15f464f8b42193a2b6c0190ad913664a984d88ebb08143ae4095840a025211bc23725e5190e11b8642867f1f8c70d42f998f60be419f4b6d856a0b0469145719b3215c46f04b619a4a34cc1288d1e95a734dc6c282b320092a763a582de951b237c8bd4a1387161bde67c86f71a190d5e00c89f100ee19641ab4837906e41540fe8b6d0fd527be0528fab130b3e6485d48ef93e23b720fdc67d097226120e0c7ed0fd61cf4759816503f60702452c36d044212bc2c38ced0db63f0a42dc61b12f1209e38484891fde1b1a0acc91722f6056442344e789ce1c241c083c111de2434a198f0d13de0a1a273c70907023fc45c281ef1e1a139c14344d7858234d2084c0b31ca6)))) (q (q (ReplayFast.packedGroup 6 0x196c29c8331061a2d9c22490bf04960014a1942d385aa196c29083d50e9e0b4c1fc8559064e4512169c2d305aa4a5219ac3351a4d179e408854f8b3a153a2e2c59d1d563eea2d6c9511a51159e5a38b45139e1f0c5a04555844206ec2578b2f146a441458d454f8e0216ba2a5c31f15390c064ed830089630f6c78143a583260e1c18d80710df6087c307813308c63f048b08e8f074a1f1439c854b0a9e175c05e80bf0f0a12c41dd8567169114fe08c86188a5f167c1ba80c71e0d13ee33e87c089f31b4436d85ae89cf0b1c3b044df800a25d4758437786ee2492266c4cd0cee0f82246c25b11a111d61e0890c88e73b843f7872d044e3adc12a91b888a329041878b36889b0dac6284439818a17ac8ad44119dfa2be2206c13f1ec90f7608c88d487af0d7458543bf86f22f5a1d5c70b07550e5601f903d25b50d261c8825a862702fc2ce87e6861b08ac3f080051dfd0bc608c83d685d712bc41b42c588fa0464263838108210ae6009801d048a2512151c07106ce25b407e873a819f033c396840c85331674382904c851f15e4421426ba70e471405041f780ee01d400c88ff03ee06220e5c481000e01dc0e58481000e01d403b85d900323e5c13590f3051d09ae2aa8481000e176400c826b02364e042f8426b8386155c2aa8481000e17647cb801904d6009402f8027256617e42e2822d24ce0d5c1c2426b8386155424080070bb23e5c03a8077003200bc1358af30bf20a8c1c2926684d709ac4ab41cb8902001c2ec870b00ea072c00c9415051f302c143802504d7082444a41cb9f2e2a3a0e1c1190bdd06c602080791bce27e20d1cf630f3e1c940db93cf001e3d82083c2d3059a0b5c1578cf910be0f4c6848ceb19ee33f47c085171e9d01962dc82b90d362eca006c1a3165a2c940068703020e2c5c30780651462118411288fd0362129c26284b7266e0c8458f87ed0fd24b2433981950f921cf43e5877d104a1f5c578844d1f72070c580813516122f4c44c84b10a5e319a0e1c4610626507c8518253129d06c60d18b2d020e2c5c006860f164a019451881330386072c135831f160206c4190887b095e1fb43ed873d0efa0baca0f41b1839609ac18f8b0103462cb4592800d0e06041c58b8065146211841128ec506fa06842288b1f0fda12a40d8426b8386068c5968b25001a041c58b860f00ca28c42308225224a2bc20e5c00d00ca2c940e181a3165a216c4e341c3801a019418d8a30834700340328a310636130c006806514622c940838b170e0611841128133219647d409780f50baa0f72006cb2b03862cb40068b0903170dd44f4400d83862cb4595818b001a2bc20c5cb2b03160c840838b1700ca28c45928461044a04cc07e81a30e7a0c540b241a39656062c190835d00ca28c407e81a30da2070c5968b250e8e1e248d986c919ba2c7c58082890cfa233a0d1c1c3165a2cac0c58321020e2c5c0328a31164a118400c81cb15e2084425581a3163d084611284df1d6a33c20e5cb2b03862cb4006c37f0656130c4f183950019070e595818b0642041c58b806514622c9423082250dfe307425787e90fd61e147598809038633c41b2867521862f4c44c81c5169239ec2dc85e7100a39fa0e1c107162e01945188461183a1fb439e81331612070c57881351602271c18780712129070e0838b1700ca28c423083151111062e385818b1612060c47d418ba6e22bc40328a31164a062c18a80651462041c58b846108f636420c5c18b165a4dc45788107162e0c1c1928b0127ea0e2c26281e1163d062e0c5937115e21c2c0838b17111e13242fd88c707ea0a3c1928b1f161242cc580418ba6e22bc43858107162e01945188b2508c208941ac93bd09820c1c580818b165a13242fd828f121a2c2452a92ab0d721e0407a874083170d7c5848183898a050e3f0800509210196116818b15e20ca40328b2b08fe176438588510dd2180c08588bc80cb062c5788f05165a0ca411681830286271c5928227020e2c5c22f85ad0fd21fbc3c2872d00ca0e5c37381c3160204f40c28135060201ac584828905e2033a032caf106fa019419041c3964a041c58b845f03162bc4194847d062236420c5c143164a271c0838b1703162cac56b845f03860c8c580847d039608443c041cb964a041c58b845f138e072c41582118fe24fe20e5c30720560a24849838b19cd070e5928107162e062c595845f055e050c23e87ad0f5236420c5c22d0286006423f85d9065e2a2c0c58189039601dc9c0826b11fd060e1ac8143164a041c58b92671656117c0c18af1065211f43d68d9106222c020c1c359045a050c0c18f07165a0dac1af82110641060e592835924ce2b5c5958143138e089c0838b17060e11f40c18b2d06d6177c1908b7d094e10420c1c35908fa050c0c18321098e10420c1c35d03062c220a1c119023e0c84578822d02860d641b5835d165a2c2478381838986031c2cf4143845a047c57881190642043407a89c7164a089c0838b17003211f40a18b2d095e070c0c186d308be2c0459592b90e16499c32f81cb16121a1c1ab80068387271c1138107162e0c1c1978b2b08be49ba0a1c11f15e2271c1138107162e050c183832f1656117c0e185d523e9070e2618777071624c20a1c107162e00640a18b2b08be060e3fe8d908287072c4388ebc820f) (ReplayFast.packedGroup 6 0x10da2f1c39b2221139627287e91311153e9e8854e8af701c42bd45d19ece001a2c9c2b7197915ee3dd920e86f741c41bd86bd0d990fae24c83ea8ad7031c003415b82b6349a2acc041180601e408c816d02ee1dfa2abc6550c9a44022aaca990379153e9038d908a6f2c442328a288a6b22b47b1453386761d4a295c0410ed514761c98329064631ea281c2d509bd12b600c8fb51f7e4542252c1190361124e06c8e691ec10b4e0d087872052081c7ee42b193b240bc006426f93ba275c25489d4837b199c1588d25056e35ca073c0e71b0206f41ea8cbc837b039c6c0851f037a16549a4888b00d629620dec0e71b0201346c2868d0032039c6c080c71ae635dc28e859107f633dc9d2879b103606f431c83d11af906f628f80c70bc617942d98e2705a61442073cd7707f6145c06380e70b2616443468d7319ee06f435d86bf0d62361431b93a50f36206c2f185b304de0f0600c851084df10841288d44837b33dc06380e7098635fc2c985911ae635d40de849307820c8413784ac892700642a38d8505b6389c973910281cf35dc07383f71afd039e2498d850a8e031c6b984a507de129c2498d85018e35cc28a83fb19ee00ec74082511a8a1e7c39287951c8e41ac31b85471af2140c6bd80e70a42356c8779181090635d46a084250a123d2c0e68123005e17b404d4521818e04da281c49307f635e46c2851519ee00ec74087951c8e031c38e84ad826e356a252cd2305ba35044af44938a46031c6b983f707de0fec6bb8d7f1af233dc28b803b254e3a0489687950f36356c72387d321de1c742418d7b0856348c0dc8255197a0f4c6be863d02ba11ac9d5893288f30fe436a4457898a13ba20acd3908f10bbe1779340881f17ec15f43fd8be64a9a1a1c94720aa1fac75984af248e09cc74642618d1609841a182de87c7115c85488ae864f013433640df818e08d206dc0df01b50c363ef8a4686031c8c83142ff8716004a169c5350a663d149a7408181021c5c8b242c5a77a499c7b3408585760212142c30105fd075e08c8c5c81df33946cb40eb85c20b741b890e68027004c06ec47b135d004e329866301ba013438580190876004c3fb827f2659004e07780dd0cc6013421f843b064a0cac49e80c724ce00641c88965078e0b140098219050a229c78a84c5233a075a009c01908760b1421f80eb1df63e240a58013098a02dc0ebcd6f0192075a162c41512863a7457940ef809a03743318325065624f4063891b24ce10fc21d81f1058a03bc24982d3098a06b472b808b1ade03245738cc085a71fdc8a442c580322f6489d827f081d075e6608ccd199e330c65284ed1961068e9868d9881bb03740d1842f135d068e06e83f901ba01342178429109e0374026842f10ce499c1ea86530656031c1838429094e03d4385854713f24df4162800d0642031416981d705123d3482081a30b2e064489e87f9162a271457f8881161d0b4e06289b915ca288c577813100e2420c4c441d78032244c48d83c70fb20b4c4b081d717b10b4e6a48d9d1b423ae46ba42c586560f5406380191ade1fdc1f181d784fe075a06ed26701ba0cac02686631352092c06386530e160ffc2bb82c5045607849ac42c58e16037432992670656013433189a90496031c1ff8577086a006464e932d15e610648e9424b800a4a6206ec5570e160e5c102804d00320f442b587b921e619a406e84350f461be430b83e707f9068e07291fd18f6174413f835482f3330465882c3199d05a62bd8956828319f49db409793162302026c3d507a2001c025c1410652196c29092910cb63d6c025865b00324f74026404b8cb6068c7ad81410a42156479f853525224f747918019018e0f441ea816902de043408e8179041e012c281809701160ffa0bcc11d021a05e416288a9075d05a67e3822d02d1068e194814082d34964277414182820b5415782d30716031c1e8816927c2368c1fc8dd51b623414697851b034505a632d85210ab20c341c981410a6e14d49ee929105aa0b24169838b0496031c18383d10a8e05a49d690850cc202846d18dd10642105c637855482d30e441838547116a0c9c794812b1ba242640b48754864f10dc277827d0a550c36303814085a7050418f83d507a2196c441838b02824f7416982d50592092c06383070a8e4eb43708607055e0c341fc832721321d542848ad508ca1a9c5d88ac7095a2eea193c2af1b4a0c9c312830506da26344d8846513690c1618289a2864f33240388d311b6601bc6bf430d8a4e0ccc1ff8427094a2f3c9129207142e01c43a480a51a1633dc68185850b0620c2182ca0708ca2832169c65b27ba05041e882d305aa006432d80c7060e14842a385f70c0e14441828bcf00e20e4c37c88b5096e10dc24b83ff013a032c3d7872a860b006429085f70a2214dc29a860707a242141c988b485a70b4c27e8ea485a70e441c98141063e0f4416a80190496196c06385210a8e17dc3038511222e14dc45a877b096e416c6a58bcf086e48943a4821f092e0ffc04e82d3043202e4066872f102a1b0c532854f15010b4e8a8814a8283196c7ad838b0032092c32d80c707a2148426185f30e122e147f88ecd0b3e1b2c92c92bf0a6e14e41988305207e081c109814109de327494c8c6c8497092c169865b098e3d6a125c38b0cb614842ac822b05a6)) (q (ReplayFast.packedGroup 6 0x236a0d4c37d25a9065e01383d30a46041c94b934f004e11f48968431085a180c0cb80c7035206d41be822b237e4b3409088f50ada0b6437380b3050e119c15c874a836b041c04383448353009c216804d055102a62ff8500804f15ac0cb8107269e009c15780c70afe06d409281a9009a148c30182d708660b3c89682a107f60a749038247158a02a431e85b68353065c04381a8836b041c0438197269e009c78a821a804f031c08f8a8b045a001c3d682ab01c23c3c03b85f10a46009a0d4c3f71b7d065e08392a6824302d4090413b89563f32083c01f018e041a043c0c7010e007c083c37f0469021e00f84b7032e16549d18087071e434494b8371225a15bc333820f050e1a3c0d49349204a0e34063800703ee3ccc21f83d5270250441be9063020e04ec9128bcf240e1eac0528eed036a3bc209dc351027637421a8c00d0642374c6e881ed8aa214420d4c425084604da0cbc4b7010e0df41b880c70afe147c4a9809908ba0f4c23e83fb1c0e277c09d800d064214446228b190f5620544e287f1075904ee29083fb018e15fc029813b1dda3bc421c8d3b014a1a0209dc31b027628743d5898c8277031405286d1132e317c4ce4087818e12dc1f781a9000e01ac36a934f0afe0fec290809907aa034494b93490cce194c8128205041e07dc8de828702763ccc0cb9225179e481c04387ab0b6d06a60638651035235040f641a98846127209bc0c705ba007a06fcbe517c20efc502402b871e073200fc0df003e00ac35f81a8805700ac00f813701ca0f4c1e880df071e037c00f80c71972073614182f8826f0fbc1fb801f005610f42378c5681bf007c06f81a9254e00ac063813703da0f447848be901d906a6015847b259d02a6063813700a5007e01583f707a60f440d4801f015211ec0f6846f08fa031c0e68655087a030c2048f6b0f56343a0e6c28104f60fdc1f7802b084a127c1fd838d06a207346f880630c450d46154834595aa14243d587548553031c70340a9805611ec1fe80a920f906a601583d3018e0d1401540e98e0216a2015c02b012f031c4d7402b8ad6031c09b83ef07ee06a40208097036200ac9a785a1003e393204bc097018e19ac0748e270d2a030a015c0c707ee06a402083c901d200ac739817f03621aec60586f3207906a604b843e80570e341fd809907ee025c063866b01d20aa424f8667035208341079219034207dc2c8891f0a9e43a422d802a85530e3c1fd83f7012e031c33580e91b7e1e8c2d992a705061a34154835100a61c4c37b8d890ae200ec34a8c4086a322142b88b83007618e462042a9818e21ba04bc0c7009a025c8b39169071e3b6c44e90d90ade504430d856b2702072c10781b11e2a128c10dc3f72345025e063800700d6227402685230baa03a4063857f01be44b4473907d06a215bc933870b17324ef41cb821b040a128c1fb83fb053a0aa40de8087061a4d4c04b874d08290aa606380df20fa499c9de8f6e853b065c799886e81d30a7407482a9054a4acc59d92a684033c3c76e820081d3039407480c705563c5400342ab818e39da14ec2ab254e17242e9829c85571af406380071e2a0aac374837501bd1ba6374804d28224172374c6bd018e001c374923110ce04ec0d88dea8dd31af406380071e2a0f5414194110dd20aac37a92cf02760e3c17c46f5898602a43bb46e9a54e1c2437a46bd818e3a6c09e822d031201dc07288a90432173435e801f254e0aaa369c4a916bd07f642281fd09151b462bf8c7714151b2e80a8436864f1c2c193441ba696106a364c03f00f105ee1c5817b245a06740cd801882f713140bd46579ab6115e1398cf682f715fc1b9822b0702395c78a81b10faa19248ea817b009a486436488f904560e041838019071e1b2c32b88d708f62e6422b46cb860e0c5418b8309076e4f545258a4d0952294a364c37311a630ea2a2cb850a891b0e4fe90008b5b33642d642438b66090a00cc0191c2d0b4e00c82d28a5700642954249803209221cac01907290eae00c83aa8d7b006447746bb80322e4a0c6c0190319077600c81dc8d730064411410980320422150c01905411ace00c89288d6300644f8454580321512005c0190015029e00c80a68037006400d46a980321b2a343c019186919fe00c8b5c8cdb006444a46678032231226cc01909b1115600c8454879b00641e64665803238da2d8c0190b61198e00c91d08cbf00648d2465b803246da329c0191c71193600c8e528c9300644c1464380322572318c01912a9189e00c894c8c4b006449746238032248230cc0192051185e00c890e8bfb006448545f9803224122f8c01911fd00be00c802e8bdb12ec0f045c78b7220d45fa4575818e0e2c6b7424f9962093c68f4517a38a15d43184511a4c22c9a0d1ccb9009a068c66744a3a142128a24ec89d07de127214ac3db1ffd091e12386b31b51091e6d391331b0e18f4899829504f6072c94540879b4e330469385ed0be2361c6d4863d02ba09446a48d271b3600f428b8e810f3e1e0c3ca8e430a46361c2e3801904f6357c2fc82e3048e4e4c2888d9f0ab6021c13283330f5a0c7478a82af055606f22fcc2810506016c12693810a821aa447345ed8bda17c60638da88bdb349c6608da71b4217b431e815d1b36145c01e8e810f361f4c77b85ef879236722f6cdf907ee) (q (ReplayFast.packedGroup 6 0x14d451a400f80d6362401d8d2507a6009c6cb803d0a363a043cc87951c861e7c3928d911cae3c5402780510baa01346ca80391aba0abc04e87970e221cdc3ad8c31001e13d413d803502f6351c6b9822f0a5a035c07f807d0b060f242f18d8b051a14c203cc06b1b1200ec69283d3004e365c01e851b1d021e643ca8e430f3e1c946c88e571e2a013c02885d5009a365401c8d5d055e02743cb8711186201e400784f50b0e09ec0bd8d47143a14b403ec55308ca42c2007c03d0a363a043cf87250e6e01ac5d780ad001e01fc03e80ff02ae054406740798d1a01346ca809d1e2a3624692803d0a363a043cb87110f2a0e6c0d780fd036e312429a8d87084e00d413d8d8f1ae600346a385c10aa2160201cc8030a3600f42b1870f1cfe00e44488273015e02ac2c785a5036602ec1fe4051813a349401e8d970a363a043cd87d31b3201446ae917b0e1e224450c874501fa177c23640518caa0abc19f911e809f0f4c013803b1b2e01e46c48f1503ae3644692851b007a3a043ca87bf0f36206c6cc81b91b1e02646c38e430f3e30c4027841300a221d46b9808522ca357413d9231038d01466c88d250a3600f474087951c8e390c0418d8d03620b740288a3e836334946cc80991b0e459423a4085982206c495b40519a4a05440ab8d99007a146c740879f0e6e01443cd881b0f2a1dc47218c3107360b746b9891916ca275439f85b9167a1fcc04292f502ce0294319862d0cea02ec269404f9b1e36646188d25113e1a0c20c82dd1ae62d640278a3c83af36446928d990882227c2d9868325c22af46b941b99eba3db423190fa80f30f4c0138d891e2a00ec692803d1b2e146c74087950f7e364403c84271b1e03647b081b71b0e00d46b990f50792362a01ac2cd089200d40d8c3330e1e357203cc09d1a4a00f46cb851b1d021e7c3928d93189200e46118d5d001e035c5d78d73006a13d201dc3d31b223624013804103720f3c28d8f3300f201746a38d8b07521e543cd87990f42206c401854d03ae363c2158d99180600ec67c89ed1b0e06c416584291ae63b1c6c941d7808201e402e8e571e6636441578f6f039e06c40eb829d1c4e1abc21a81f1047a10041f143cf804e06e4799885c8373009c6cb8d890a360f4c01383a90f2a391c03a81b9079e05dc0b680410cda0634219842b00f63634242938a837305dc0b681190e3645640dc917a879f0f3c6c4851b07521e6440180751c9e1acc6c643cf9b12146c1d4879b103636641e98d910d36361c1e783d50cd60bec06190db059635ca1e7cd990d32364c6c4851b07521e6c3e9814d07a6364415785df0bb611b42b783cf1b163bdc2148d8e8adf366434d8d8700d6362428d83a90f2e1c443ca839b1b2a16046a3825701c609ec3b18cf91aba1fc482a88908adb2e341878a848ad7268418789e481a7034c7b045698aee508a11ac22b07020fd41f682350cf60fc49ac454f801a28cc5178551044e04b2034c0690c61152e2a58b72868b00941a2919c8a9727745b7885716ad14d629080a50a4514ae06b87950f3e1dc439b80db06c20412291ca210b0e2872290c9a30b0e267a28fca431422290451c93fb147d146676989d68a03154492644ed8c36092605a80b304910a5614a873889b70ca45c844d789121c241918a5488e30f4423844a38bfa15f41e042fd8bf20bf2083c0d7020d02ee05d91dc88cf119c980449f8ffe4c1a24ecd9b1b721a6c6db447989ae378a23ad11b1ab911c62168e0688cf1a6c52e444788621c8220fd15d0a950eb6361828684e336746b182711b810a6e168824a84630fc423c41099f1a440202cc3ad1df900ee01d8cf880af32fc01f81091cae0f4c02b81dd20c5015e65f810907f21b2402b80591e2a0f4c72b9063088e08ac8df86010dce06845cb91a2821332fc11883d3021108c61fc83f1197e0f242339063004e362465f807b004a023404580890e66349429a87951c8e365c6ca8d8b1b1a35746f2938b04620a6c2418485045a16cc720841e88cf0f5465f443f80b61acc79941b984fa14aa01cc1b9007216fa21cc2af07090ff633a8e62838b0ecc80d412da26e491436e8a24817b26148e34081895e3b843f588091d661fa43c286ff070e50d48618193038a19d4746809f0d4a16e4096840b017a020215fc5fb0e0e1b1431382be83fb029438281fc87ef04f45bb43bf818e237a15dc2bb0b8d0b4e23882d2849311bc12443ada75a1b82084c0b50211049e372812686f700143b3435182321e9a1a2c1190c990aae23a8b84855304644ba42a18de61a3a14ec0272689091e01389e2846b009c4a5421b804e3c02073c0e71b050856013837a8383053421c40858a3202120daca9b0ca906a610e81c0832f0d9410a417f88c64412093c6ef0ad1041e28d8c2e809308c4024409984ea13b2013c1a9004d025e110821f1389009e01381070132239c5f8821b07ee148c89680c7003e025c8dd934f032e001c1e4903f02fe4e0427b920b023606d426d4099803e041c1fb8521013226a421f920d252e049c6058f330ad5086e0cb8107018e0fec29080530ffe031c1fb8d92836b065c083909908ca14220d4c46f004d065e1fd8911003d009e013801e826f2a1c1b18a5a810f0f140034027804e065c06381a908f6021c217847d07a60f440da8e06810f065c04381372252) (ReplayFast.packedGroup 6 0x1e404280a50175021604280bb93a2009c1c7800100f2015c06d80c3119a088462f80bb0c95021633e800100ae01e41c78359004e3f3425386c5110e175406180850fde1cb485d80bb169a117c1964085800201e41ac80571f9a009c443867d071e129c36282212172117406187c30716001c0428b4d01770d4c302800a810b01ac28380c280af000403c8221035e0e3c1ac802713b20ac45a982eb21762dcc394872d06ea3acc3f78b4700ae3e9433e84a7010a0d4c36240858cfa00041108027110e3ec400580c3130e497a041c94126e501e61c7838b06b2000404189d913a2269c382859d118e0dcc4ee89cf23920e1c33a88151016203464583b90fe21e1440484a704de18344b381a1010a49140f982252182264403c82891e82184c4e640858baa183422e862d0cd2030a041c001044e020c0428aab1546167405d84a7097a33b455740bb800202ec5558227071e009c06780db155e0e142c384b10da9036e2fd88cc819f2aac1c6838b0002030c62f80c30002009c36f846514220ffc09f818c81772aac11380bf013a21a41da80bd0152151c55783b308ba050483183d8810b00041c7838d07160d6401388c706e6068404280bb16ae2d7c2538fdd1db2033c04e81dd08ba02a426c847d03fe030c3e68a3a819f06847ee8fb7147629cc1ff80711dfa245a05dc0850176027405f80010e0a06841c588c7071e009c25f8fb707fe0f6c14c8f030b8a151c2c38001148e0c342328b99018502ee042838b118e000411390bb10d20ed42a587270e5e151c22e87b7102a3eac1ed92651dd63e7c061408583420e2c4638001044e0e345a98b730dfe3f74042809d21761cb43f784e308ba0772042c38b06e612fc0d08e9f1db20e3c1c680271f6e07a48bc84d90cc225ac02986230616018c0a240838002089c1c58359010602144638099168e2d4c5b28b730cea066405f86ff217a12a484b87e9091609cc8394099800202645ab86d3169d02662ce80ad102a02648e48b68815b00043828227004e1fc439787bd09c242ec7d584a7015702741ed83fe813302fc2ce80010e0a089c3c58815239242942d7892712562d2c2c28583070e066433b8fcb1d320f7c13985bd0a52152c05e846909e218bc22282e70c290216000822701060e341c58027070a2aac5518aa715421c142ce81990cee0e1c042881507be16bc7cf860d0a8e030c549840e810b02fc5558705044e1fc4397820309c62dd475b812b08ba2e2c508408386b20dcc1ba8aab154e2f74557407fa7fa27544108b4e80f3264448e89d280af0ac4555918f16c900de12483fe80032bbc000830716d6275c01b8b6f00f201fc93393bd14822aa428c8ca306da015a03fc0c300f22bbc5b5803716de161c000830713ae223446b8b191482202c116813d0f0a0e5c3738fc51e820a0413d82890432064403e8b4511e6449c554837916c501f61b190c080f3000403c807d111a235c5208119030a0f4c3d6407d95de2dac01b8b6f13ae2aa428c821f076a2d4203cc35915de2dac01b8b6f13ae01fc5a283730a3201e403e407f95de2dac01b8b6f0b0e1bf4041807f0e5e20548528b50810700dc199838500020c1c04184510c3a0c9c433408380020c1c178407f93ae01e42408a4104463adc5a8407d80ae032a03cc001060e275c0358071000e120452040578b0e3dc201bcaef00020c1c4eb8027118e1c245548519043e015c1ac8b81032600dc23d85fb000e1ee4362806b094e3e4201bc05717022bbc1c6835913ae000418388c71552087c28c8b6b004e030c44688d70aa20c445208079019a032c05c806b0b9a30a474d827b006e0f448c440798aa21c040c9872b0e4e1ca439788250f0a3acc40a8fa5037e21cc58c84f901ea1b7466e87ad0576117431f405780020c1c3fd824711ae2902000cb6b13ae015c0138aef07260e2c03c8a41065e0c8c0618b370e0215441c4861116a2167405f8f9f0b8a133c407880d07b619c441288090c8217543638b6f0b0e4084349869120a62aa40008b6280f32bbc02b838b13ae01c45a889d704462dac2ce86a71d6e030c3978247102a47245b74057801e32fc4eb805700e2290202bc47d00ab003c0034051801e32fa000cb37083a01445a2867500aa030c000881123922bba02ac41d00a22d1433a86fd166e0e241698aef16b6161c30984d080a30dcc9d6404f9c5a24fc7a6403b81b2036c66a81048073084c1774035806a0f4c1e482af0caa08f46f5403587920f4c34a866b01860b7421d8deb207e03aa007c03b1a4a01ac6c4803d07a6009c6cb851b1d021e7c39b8725001e053402b804f19f20f546ca83c91b1600d42ea8a8b00ea01dc3ca8e430f320e6c01c8d5d04f6351c11687ad071e09fc11780550cbe0d043a8807b0e961c3406b8d72809f33e46c381c910c500d61ea803b1a4a3624007814d007a0f4c0138d970a363a043cd87d31b220bec235803b006a386c1578d2500d63624007814d1b321bc46b983d3004e365c6c883c900ae362c67c84431b1e03c404240359b32003c0a68d890076349401e83d3004e365c28d8e810f2e1c443cd87d3103630c46c8879307aa365417d90ed1ea611b427585b50d3213942a9400f80d6003c02b8cf8801f3c5472b8d89007634941e980271b2e364404e804f00a201e400781af01fa06dc6248d870d82))))) (q (q (q (ReplayFast.packedGroup 6 0x2045e78079000201fc4d185df133a267c33984a9131e0da473c408180f200044ce89a1098a01fc4d185df004e11bc040899b0952263c1b485211c3a3884708804d0716387c31e8e02810313140d0841316f2186203fc9a1133e15441c0829d009a131c10a899500f200046d3835b131d01e6087898f0a42268c1be822b004e267409284c51d8a232c0d08995215a266a02bd0a5132d002e00580f7113500de775804d0f71002e77087eb1d66089c04080fb117d000601b8079000226e402b800b1dc21fbc3968227019201fa03cc0371372000403c847f065e015c0058ee10fde1cb4113800700d601fe75b8ae880f3030c00080371372015c0058ee10fde20447cf8ae8801700dc253800b00f2020c78f838100fd020e0428079001600dc4dc805700021f7440b8853013a1c4c05480b90105021603c81c3001501e6005822b035e129c00080371372089c02b8a23010a01e478f81a105a62bac230813321721fb43f7873d0e5a03240658163013a3e8a042c037144600044dc80ad00ad002e01b800106422bd42558aed006e002c013870901b6030c46685d51372015c000808526c1002e01b80270e12233430280db08ba1c4c0058978810b154402b4079848e0e041904057801a00de01b800113b2089c02b8b5300f2021406187030132290c23b80ab0fde1cb475b90bb00d60f7415840ab800200dc4ec822700ae009c27084a71a262aac17593fd16e620cc5b24099844e235c2bd408593b202fc113824724ce2dcc52182eb16e22aac39693bd0fde42f42f68b6480f300dc4ec8057000201e4123926716e6290c9a981da80f3276406189870e064fe434b87ef00d601c43968a4321761894158403780ae000403c82470186021404c808500ae01e412380c3000200dc2e780ab0002015c03c8247015b1b5c0614037810a015c03c82470186000401b86d7018602ae51d822718bd00de01b806b00ae01e4013845d098625f42f986051fe2013465787090d5100de042805700f2091c0618001004e00dc22e912b08ca130c4be89911fe2089c4bc80ad19a202ac22c8453041a081c21584090e2a3c2c28f40ab81562642056c991207e02ae0e28a3a806f00dc02b8079048e030c00080850133264490787ef10223e7c4e8403780ae01e412380c3006e000401387a504ea4f6c1e98cc0810b026400080ab08ba015c03c82470186089c2a880848157026402b8079048e030c000802701564f6c3d2806b044e15440038307025902ae058809900ae01e412380c30002009c22f80ab014a02b455240ab8002015c03c82470186117c04c80ab169a154443440ab9e7e01e402b8027015502c602b807909920a742ea80010132091c0618d1308ba0cb204cc07900ae02644d384c900fd026602b8079048e000401380990c9602b679f80ab898625f430285fd1d99026612380c30e0a34043f688250ff60c8c18389cd0aa202c2042c12d060e1fea03cc08513ba01e426280570002009c5ab80ab013a02640f783ff0fba068409183db05320c3422e8618815702144ee80bf00f2131402b8001004e42ec054872708ba1edc6898fab148e0c341ed846507fe13b40614099810a277401b8079013a09d4248809880ff11f46894037806e0214000870500fe20548528b5680ff27740568b56806f02ac25380570002009c1238ff1018602f42d588150fe2483c05d845d00fe44ac4bc8a3f0956284411a8036817702f42d588150fe2203c412802700ae02ac25386cd0baa091c06180010e0a4d843228d01111e269a03fc0bd0b56205439787f100ae02ac25380270d9a01346d3824701863fc4000870508ba117c689807f13a61b7c05293fd06c234745ac82310acd01fe38292a912f202ec1d9807f0abe269a05ec057048e0e8a05dc70512f201fc55140ab800202ac1cc859d010a015c05d80c3048e2d5a05dc0011c1202ae04280570002009c4ee8247018602ac22e84650c96264409f84c312fa3fc47738b970856057a055c00122e216744e840858b0e0004452868d010a27444d380ab0b3a05341128ced1fc209bc9aa846505a6030a042c5870d1a015c000822700f2021411481190e2a08340cd819f0342067404c801906c63d944b78b3e81570004452868d00ae27444d389910b3a08a408c91c90e2a20340cf81a11012273c1378790810b161c03c8057000202ac9e98ea3102a02ec3f8920f0186004c04283631b4d02ae02b800101562d7c253855101864ef40a181e1013102ee2538001044e015c51d90dd076a027406840ab8002015c1b183a30b0e089c9de84c1060e02147708ced082a1fb436e859d0b36166428a873d0efa245451d8b3300e204c417482a702c102169de84a7095207840a18b4280f30004113802700f22abc2c38085094e2a8c1da80ab1e050216557822719da1674551407980023f444958927014a1c1402b802716ae152c2ce89ef017e1dd485d8869017a11741ed848b0b0a160c39387310a8e0ecc25384ab0f6e2da420d83ff07b21b5401f9063169612b403d838706c219c47fa8d750b7a0f8202bc00106b201e40d78057114a02144ee83851f9a129c2558b690daa2d5c1ed89ee810b015c03c838b06b2000404280bb0b3a033c4ea84ab227e151c2a880c301d711ec43040cf814a02fc43480a90a8e117443083a28177274409d8b4e810b) (ReplayFast.packedGroup 6 0xf4c03f83f904620f4400f847b08fa11bc0458e06803f012c00f823107f201e4237843d18c644a4042c981000101e6025801f00fe0f4411883f9004e0f4c22e809d0cba11f4237808b010a0c1c03c854f0021022e56a87552132142435386d723e62eb2042cb310d9d007e025837307a6007c1c5837100020dd423e80851a4a022c18a909908e1022e21183f2810b012c1b983d3003e009c1b8837508fa0f441c58001233a022c13d802b0d120fe470387ff21322b543aa80fd08f64d34042408b8baa068a00fc04b06e200041c5837306ea06d48ce838f0caa073400f818f0d6a022c98b8ebf25fa068c73683cb058235746a387951b16158c3ad8217048614c2045c24f1a49012e056819f0116418c003838b015a067c0459063000e0814106877f035602c41a6932b00960cac000827f1f1a2602025c0ad0356067c058932b00fe022c8318007040a08343bf8ee322a2083c05e82af13020cc41c9827f00963d648c38ef2817b0004056819f0116418c00381ab01624cac102820d0efe0b7c025834d22a2009c1c9827f04d214ec3a880c31de502c6056820f033e0814106877f22a2022c831800700fe02f4377834b01620a1c0648ee30356009c42581350002000c8e6804b07f2234406783350cde470436740cf8002003419087ff1b4a03361b58551165d0326192884a817b02b40d5808b040a02c4107819f22a2418c00383ad050608343bf802707f2033405dc04d117102c6056819f0116418c1c98006815b02ec00380ad016208ac1a88600816302b405d80070ba21b8c116889306a902b605d8007015a0dcc1b88f6724424674371822d011208643998e41017a280434480b0817b000432a8035178a291205dc38b017602f4180807f004e09f414091270192012c1fc80cd8c3e127a064c0bd01760824109877f117102f605d919d017a0324792829b06f60d3a064c0bd01760c048a880ad00fe009c45c804b07160e4410c80c9026a05247ac8ef28193012c1809151233a0cc431d814b251e3cd4061ccaf0a4a0f0205ec0bb06024674194822d06460aa400080bd0716260443b827f0a3902f619480ad00fe012c7ac82a901760c040af91511de502ee1fc8142815b02ec0c180bb0656137c000832f064a1c2c013809d233a0c0405e8391071609fc17f827b04fa091c42a8865275a23448e685d5018602b446892eb15fa164c65840ad80ae02b498040c386421ffc0618a2f145a3fac51a40c3801a11344e58b2915fa38f205ec32b00020c94385838b05fe0d3c31d886481771c2c47d80070ba21b8c0e540b187f2468a056c5230133426404c40ab9c360b84000409980220d9c7e68a8306f229da042c509127101fe0138cb280f30c1c190821d001a1ffc03c807f00020c7c04086fd010a2c9c57f80710a010216006808380e238f2040c00d165e1b5c594407f801a03f422681a91dc22ca203cc00900f201f609a800080f3270c4e590691391015e006807914f2015c50e84c5002229fc113807f150e1bfc33984a9217a1fa43f58785101201f404186a501020c1c9de8a850c7218dc70783d11b4d020e5438369026e20e40004081801a01e453c8057143a01fc5438a7f0dfe12a40088227217a1fa43c287eb101201f411584c5004e37dc0408fcb14b61f84248837709bd020612f86ce80fb19cc1ac837307160df43528a5b000217542ef819900fa23c45428289149e18741428be880ff003403c8a7900ae28741c0800d004e01e453c8057143a1314447801114fe089c14e82471fe2175454291f514e208d41248fd680af29fc0138011014a06542558a67017e41bc1de8057150d01e625b801114fe089c013800d00f201fc1ff896b14ce0f6c05f8081143a029417580cd150e1c9c394867d09f6015c2cf87850f6e3acc766800114b63bf4202838b0326014c36d8337056606fa040c4b70342090424883f504563b14311903100024144031814521fd01fe25b8a7f004e01fc0084079896e29fc013800d002201e403fc8870e162a1c1758a1d1db2090426c407987e202740088a7f150a01e49fc87ef0e5a42ec5334079896e1174912841311922ab4365405786ce0d840008a5b0c0e1222008c98f00ae2634008899b032a267c013899d018a1c1425593fd114a1fa43f589a30f0a3acc261859f132a19dc1b08fa5186e0ce2008c99d131e015c4c6899f002222944d1401183f6267c4ce8057131a031401380791346221c4d089970022117462f401180f2268c25c898f00ae2634013814100020d9c03f9417086a10dc34281a5009a4a640948041077e004203fc0791346015c4cf898d018a267401388871342265c2098bcf18bd01e64c78057131a2674452899e80af01fc02b822b034211ec25d8241000e180478a8e570c91015e03f805713460e0412340578d1a015c290898e80af26744cd84a900fe267c02b85d50e1602049b580790a8e4b62040c99b00ae175403f847b0ce62674433899307121c2c4cf87051332184c04084c50f4502062cb84d080f301fc03c80011336015c2f0899d095218ac013844108d61f4c3cd84c50752385202bc99d095219cc4cf87050d4220ec408805680ff01fc4d1899d1342267c38284c5010226645e7860f0106266c0d0898f132e14842ce9441239207d40fc880f10160ee43e586710896102425040839342)) (q (ReplayFast.packedGroup 6 0xb7c055818f238a0c7c131833501a60ab2034c37d07a6009c01280db0c3e0df41e980430456009413e84c503d650cc1e2806881b70f4c021874e81b30e3c1c9804a805b08d401380250456231c1c084c9005a086c15580050cf6137438a40d780ae3f3400840d588fa0042068c37f000102f60138060816b0d9c00040b3804a32e2056ca070b0e280a04cc02719fa09d46db408b85b6389c000408781be2b6a03fc125000101ee5de85871781018e00080618c0e240201ec4791b2d009603d838b004e00f40568061004a496c003402584f6009c01e83d3262600f413d802700fe211c012807b0716018c9978a0f07aa021c166803480c300f413d802700fe0184286803d04f6009c03f8847004a01ec1c58063055e0364045879f0e6e040c86f815907a64c4a045c03d04f6009c03f8847011601cc736932e811700f413d802700fe211c026918923c64cba043cd5b08ae039a031c063000201fc13d8027007a02b40128847058222c4039406380f60e341c5800100fe09ec013803d015a0094989884702ba0acc1608073010e01348c4863d0116172411c8a01067a015c0088063049a50445408a8907fe129c9d7408b8cae03ba043c4f309fa14e429e854107561f3a03fc027007a02b4409827b010e009c141807e810f01ec16582d705a2009c01e80ad15f2001c02d85651e6101ee13d8027007a35ba024cc5b0132015a01ec03d07f203441c7838d07f6007c13d838b009202b4141842300f6021c0e888c7016602d455692a314f5021e00f83850d5a10842be845480f700f400f827b01a201241be83d3010e0dfc166842307f20e2c04e80ad00f6022a043c049007a0f4c1c5808681171174026847b170e11f4238808b0906232432980d50c9e319405e856b0636004203dc60901a101be1e180b501b50126068804d1e9600f41fd80ad0086007c1c7838d071609ec0038a8f05060a0401f91ad001e1d4432f9205068a05343d6820100f6341c3ea93811c6613cc29385410d5a1a2c1cf83f90ee6120c157804925f6035c6d88d2f00de35f206bce4501c2457c06b879525e234b2070cd771ac236d46d782330c7a0f943da87190eda1e0c3ab826505260c7206bcf63141e1e549788d78809336dc69a80e7141e375201ec0d1009a03841c9839105060a043a880fb01e6012418f8e3307b2034402680e100920c7c719828107220e4c141875101f603cc157827b018e140c19a826325f60fe401e81af1ec2036406b8b871b9a35ea01ec0e1018e09ec13180d10a060cd41c8828107260a0c3a880fb009a03cc02482af063e38cc1fc86cf0cde4bec417879f0e6e03e43cd87e50f2a1efc195801f22a20eb41268b87055e00f421186071daa120c07f81bb0b6e124c2598b35025e2ac207fcd75173e368207cc101184a06ec06b8d748093038414080d107220e4c141875101f603cc281827b009a012471980ff066203e48a883a7049a3d642ae925922ee11f427740ff8cba0f6207cc1af018e0cd413192fb0726053449b83d907ba05d40a3893301ae35ea024c0d101c2140c1c8828107260a0c3a880fb009a0004468827b018e03cc3378325048a0c8c17989fd05ea1fd410c8263009a4bec41787950f361f9402480b50c6101260c886710002098c19a803d0736007c026919d035a120c24a925909361b3c21b845d01fe055462d814f01f212cc2f484b510da0e1c1af87e90f0a102c024833881ff000402b934d196e3c8207dc2c91565038613d80d101c201340138b2281ef0b640de800081c3007c02180d100b646b416287fb045a0f4c14081890f5a2a5c9fb82d91eb1036e0598616805f02d4059802e81ab32fc6c48d9523be36342dd8d5c81a309ec021801f05060a04061838b071e0e3406482a1052e4ccc0e688a305ee132c3fa80d123f62362068c1d52409032616e86550001030e0558393072202c205ec0bd01860bac5d68a65177247cc5db40c3942a0c6c56440bd817a030c2f5943d10d9030e50d831b15b502f606282eb076a25c45e4805717420e945f040ad87de02b205bc47d00ad02b61f880ac8163000c20f8000802f0c1c1be8016815b09ec0128307015a245c003825507a22a52056c3d304f60094058884707aa46241f692fb265e123c3cd87d30a1a30ec1408d6f071e0e34141805b060e4c4c547863d02ba1f4423684411e9230fc22180610b96082c070849707ce0fa4056842108aa07dc65b40b1887e0fbc13d83f10162054c01240b184f60fbc1f88025060e0f543b4407f808635bc1c5838f004a000403f80e5056902b61c7838b071a23ec1be811500024efc0bd80ee80ff00941838d6f00020be415a40259ade0d64546401788f601fc11580790096007c3ea8025002e0f440e888c71eb20f4c53d8cb880ff012c03c847b118e3d6423e80b5016607441158a7b05fa116a03cc04b03ca0004021801f19c61952025c22b0086007c00080ab0aaa10b45b3404382d6010c26f804b01aa3ac41158601000d012e08c822d02e21dfa021c043134a04940b5811f0ba1010e092816b004e012c16a890106560c7c1548043016e022468a83011cb245441c8877f11da110430c818f00f2151c9be881f0b2e01fc00680090ffe44e45178279164d01fe1318407078e0ea4991827080f30fe499a83d8809705ac2ac8006803f012c0b581df0096) (q (ReplayFast.packedGroup 6 0xc046b740c9804e1224016837f071603cc95a80c881e70dfc000838b071a1c240218041142614cc8208073192501a60168c2b01ae01a200ac3910e121b1c33c867b14be142c413827d051e03cc00a8061075d042650b85170cdd020e2328083174d035e06b838b004a0134052888501ae00b461581af004a00fc2e1881e81af01340d7810901ae3c14000812906021fea094c367004a4baa06bc1af021200b406b8f67000e140c62d811481af04240d78f6700ae042402683f107f217ec2ea802d014a087c00383d9060e0ecc2018a6514d247d4530860700020d9c06b84ab1f7a298a08fcf050001045630380008213029467d8607016904165f1836d014a06bc56a8d1117a9040e08c81de81ff27ec22f8a0c80e700040128cdf027a0fdc3108239233a01ca07ec00101fa0c6407f410186fa000207fcd9101523492005c365001503ee195800081f30bfc06e40f7844e0894008408b824a013409180dd01ee022c252800681ef04645e29179033e08ac539800681e7030c00184891d2e098400040e181c21a6434f8daa81c3369434d8ddc81bf2c1451a8b29166a2cba06dc56d06360a4206cc00d145e28cc62f8a2881a7461467f40bd80e2153a05bc46725d502ce3109040815311f4016847b27a211ec237802d004e05ac006845d01ea02a451789c5162a2c3c099822315f2167405f829502c902a60b5845d01ea2b5c05483db15f102a600680b311ca02a2059c00d13820a6458640a994520a640084085823e0002025c04b015501b659382271391014e51a80811395012e9a880f6809316748e38e490f65002e0c986fd095e1d14005402d88fa012c0168017004e11ec029806d010a10c421684230b3e431c0548049016e02f4000408580da014c016847b0096005c0138489010a03d42178425218e02a405980b711ae02f609a8c64816f0db42578da48167004402b909903f902a6054801100ae426450f85231c1102a646b813506363c6a042c06d060e014c055406d80a6012c00f802700da10b42118d6f003e431c0138cca80db012c036842f084a431c029801f00f101b6029806d05be021204ac6d715c101b6025801f08f6014c013806d08de0f4c1a38095000204d494784f5004e0e4c1c88a9104fa01144f082190cb6216204ac01f00da007c157802704fa09fc27a808d87260d22036c0271add014e025801f06e201b4046833b00a60e2c0008073804e01cc42382c122f5014e025808d06760dc40008375071611ec00f8017004e10bc21290c700a630ea046c06d00960dc40008375071611ec00f8017011a10bc21290c72892014e0138052811b01b4025837100020e2c32a40538a12426418c8ccb00a501b61c583d3009a02ca025c47b00da012c3848017004e2334046816b233a130c21e8eef2386172a046c04b017a01b4025808d071601a2046c47d009601b426180271e56470c469802500a60a1c808845a80db012c302842d0be601342ea802507a601b43848027004a0f142a24079804e332c6b7406d8716068a034c02712f9012e016846f002e11f423d804b00d2015c03682eb068627aa036cadf136620fc5674069809600b400b847d0bd611ec237845d0b0e51040348fd1142a2b0c8f98ac880d300b400b847d0bd6117402585872882279c44c89aa809700b423d8c6f002e11f42f5846f08ba01a40258a0d18be27ca025c02d08f6117400b846f08fa31bc034804b014a02a405f8bc10dae29aa034cae114162f4402b8ba9070e064c4558bbe8097005c22e89b715c6089c62f8aca805b012c016847b17c100b6016804b00f20f4c036806880f3087c0628481140901a6025806908f611f45404069809600b401383d300d202340388079003e285a046ca05048e281a03cc07119820d8423d8ba280d3012c016846f08ba01e4151800106e201a203cc47b140901a605282a300020dfc5e68ba5177604cc1c381931081012e034802d00960f4c05b806d86da161c01380250a1e4c5a034c04b016e012c237802708ba154423e8a6f1506183c0308001062e191c53285e71051012e016846f002e0f4c22e804b00d21c040e080270aa20c6c03689f5140e05fc07e806280db0c6c2a88701054601c48f9800100a2493418f8b7e80d3009c5f18a030546018a025c36d0096280c038831b0045012e37d836d0b0e154418d80230d4601c403685dd0bae21e44fa87c70b4e16742cc859b077500b600b802d08fa286a016c01713622b642378acd23e611ec56d4017805a005c115804b041e4aea025c017005a111c00b802d004e35bc13f8069024a11f4025406983be030a025c017005a009c6b7827f04fa08ac025839304b6005c01680271ade000411592bb088e067c20889808097005c01680271ade08ac01284f5277a116c1c18095257500b61be8373009609fc1c7822b0ea600041c5802d00d215e42ab838f00960094034805f17b6141427e837d06e609f4115875307160764227847b02460bf4314406986e60df4025838f04560e2c013806903c61982034c7530002195421681e680970f4c1c58017004e009444b4017804a0f4c034804b0716005c03c8cbf009a4bf2025c06901b2000400f8043045600b402580d304fa09fc046826d000615e408440d387a6009c01283d10c3d01a600f8043035e009c157937106fa01a402693dd178a) (ReplayFast.packedGroup 6 0x7b4496402987160e4c1c88025002e0abc011833105da0bd4179898111a20f640228f4b0a860a04141827b04321d4432180cf0ad21814251402387220c8c3ac884a804315441eb401780420f4c0118017035e0e2c014842f007610b42d692ef25d602dc52e836f05ca1e3a01dc021005210bc01d842d008100ee00080210716008c014842f072241fc66b8283085a030a014c02107a6008c00b81af071600a498092eb11760dbc3c7879d0076001497d92ef0b5a3a0201dc97b1dca4bba014c0210046005c000832b063e0ca41c5845d060e00ec00292fb00820b240308029001a16942a88a33160627243d88b2680770c7c1958329071607bc16a803a804700fc1fc8021007e0f4c1c5842f005a000418f832b06521174183812b001202f401140479962094c68f403f800200841c5804705920b5497d8061005a00fc303805880c301e46d4405980020c7c04e82d505921754016832b06520e2c014800d0642007c06f85a50aa203142888197161500fe00082d5007d011e0008021063e0cac194838b00771b3401683d308ba0c1c00480530a9e01c401d8ccc80830e4c1c8838b05020a0c00f80b0807f00841e9832b06520e2c190812b114100a60148db48077333c34c8cc8805334cc6d38d81189a3762010c00106520cac18f802100520b1c16a81252262017402385131e2a01044548559072213548998e5700d60e2c18388b7007610a425b8665007e13a49c382bd179e18d40198ad1201a021a01fc3210012014c24e83a90f2a0164903809f0146372c1d08d7c80770ffc21a816907d500a60008329004201ac195831f07260e441c58307005205cc0ef803b013a18040d0810f00b21b2402e86010342064478a803f1152074c04e81af00024bec035830712ee149427782c9088209242d88117025218342ad938104be01e40308db11a5e37440838d7c80c301842a8806c80f336dc0738d35189a376a036c5a50b46161c1db807b060a2eac5ef8b8f044602fc1c384cc80c304dc2b980cb0e561ca43af876f04ae09dc055858b06c61a7c0418ba080b30034004805301961cac396875f0fde09742a8806d164e42f4590403b80520e2c965800080530004030800100420ca472b90630a1a0cac97d838b060e0c7c035808f00520264740879f0e6e1e543b883931ade09fc13e938709d23c541c88525079202cc1648059096e109c01d86630ab609a403c8da901ce34d42958dce80f301e408b85e90b6e0d8c2a8858c80f302240568305114a15ca01dced7244a0f8c0d68587066634d401d8dce80b335bc1ff807907ce0162059c27f22ba030c931843b113e485c134867e80531434006832100121cd499080c5167215447408a33164e1e5456b80290f421c7c072408f9cae418c035823b004a095c00683210ec61cd4062872f0aa2272475b8b108043000418f838b00420b1c16a8043107a4c044bd92ef17da02dc52e85b907390086195831f06520e441c58021252a043c41e812124761c541fc820f0c6222ec04783e28043008400f9151109601842d692fb25de3a043cc880325d64c0491d83f107f2331445d85611c9e0c142c585b70066154455f8a2080432164095800d1b46369c05980208257216400683210e6a154451989c900e232c40db8ca4825336d46c08b551a65045e6cd8d2716aa35d2082d28905bd039680d8b1081c70e4c17682831e9902ce0ad8cc0813708fc903404fa822013a04cc0991b3500ae1c7817702da01d4071804101ca00ac05984870a66063445486b1013503ce13e875d1d5d037630285f309860f242a240d782fa01d41e98077055e0a0c1d38f0f10920a0427984ff1d5e000c30586430d5613ba069c0271e2a395c7998041192a073c2f680c987fe332c8e98c0a8177131468940b5a3760002055c801100e1e843ce871f1b5a3d8c69540a5891a0002050c0dd237901a600080a1270e09f454f80052399019618f8000806700cc0168043017600cc00f802d011230ac03480a5004a009c10f83f907b20ecc97588bb06c22e542018ba88067022401680a5004a009c003838b142e25ec0128027071633cc6b7827f04fa00b41c9839101f201341e38bc50066063c67e82bd1d021e543cd87a10eb6206c6858cfb19fe0d9c032871f0a62000467b844105c638c45e5829f113d0226052802501120f54055836d016902ae0558069177602fc064859d014a02241ea806b01961cbc40a80ab00d200940d780b5110a3e7c1b380fb10f9022606480ab00d601a4052821f035e007c01f90631a2a02240698ba517760e1c0c980bf08d204ac10c822d1ecd034e05280cb0e5e205401281af2392165c40f40c980d6029406587291d6602ac0348025043e06bc5f18bb706da02fc08280c9003e00fc8318ba11f4a129c40f86ef204903261ea80b5822e2212055c06b00d2029410f80cb05d61cb43f780b510da2b042538025004e06bc1e480ab07c63d9c22083d525f633f41d48cf301a61e52055c02d004a06bc03b822d015646740219063103e345445486ef1c82409427740ab804a0f54442838b065202aa05ac0a5004a06bc07c80b500ee0cbc0e58e59110902d607c80a5004a06bc7b3888507160cac055c0b519f501a606b80a5004e06bc384848900d2032452f86c70156010c6b7882704fa0a3c00e87331e6102ae05580c304fa)))) (q (q (ReplayFast.packedGroup 6 0xc4457d8dd28063001c007822d00b61eb40188321020604040254031801a144404e400b800e02d4029800b13920044232809a801703dc035800d001628cc2838a2880170034007806700fa1b5c48189071616002c190822b0062040437382b90d924854253809d88e62c4200bc083000e003404e8047016a2c9c2a88695001e01dc03a831115fe01f43d680a7082e005c6d3409d800e28bc007830f06362bfca088b26813700344e480f718be26fa041c09d01aa026c041809d08ba089c23e80d8813b026c0068083013a27242a8831b1b290276006870508ba01c436b86971621026e04d847d145d026e4e2807107a632fc18d8083164d02660138ad915ba2b6c2c3808f8c7a377a046c58706d236a2044c0e11bc636a434e8dda803b000c0078f330fc648a4044801d022a10cc1c184f70d3e3192044c7e307a6144c34a85710d36179440e879d07522e0a02cc2af00b100060828000810f0abc07e408381420002015c2af005501ce157807280d30abc0344081855e3a5203dc2af09ad01e659a800080df136c000406d855e1d4a030d33b0001017615785cc80b7042c000404f855e295a023c11b000101161578f6e80830abc53a403b855e4f4201cd3e5000100c69b48000805f149400040298bee0002011c3290001008615782a4803b0b3c000401785ae0002002c2af14be135c4c04003800a005c157838b0006007478a80210496034a010c38b003a3c542f6839107a60abc43f86c90c0201740e991a328160e5200ec3d30175000e0028017055e000c0be8f6e8007001400e8e5720c60014286801d1e2a0e4c1c8838b07a6005c1578021004609f413f8003011a02948e691631eaa1e543d0875b01ba00a41e482af046e0cc4018903f06d20f8a014c7791a9217bc75c871f0a62368422082e3084e082c76b849907fd008e28692fb1ade0c849908e810f2a1e64721880326f60dac9dd93cd1a42294467a4021800a143400e8e5707260e441c5806b002e0abc183823b004a016c1418029050209ec12b8321001a000c05283ad22c61d8c7aa87bd0f2a1e64721880326f60dac9dd8e4f18da2c4c7d589ca803b00141808017000a0f4c191838b127a01dc197839100d60abc00e80f30b924d0487292b301e233440768d6f0172030489384a70dda0c8400683cd0e6a15440d38973164d007600b800507a60c8c1c5893d0a1a0074197839311a2458c7aa87951c8603741579101004229b413e826d0d623aba010cd6f06420034066937a803b0e44002832f06460e4c1c580d7002d0016002801d005a005c15780a907220e2c010847d08f601041c58017055e02a41c88029066226042168b67048a00ba00ec017000a008415780a90716111c0114005802e0abc0108045003a00141c8838b009e00ec2e480390dd500ee00b8021003a0014023838b0075013e1fc8f0c808f0e441ec8f4b0a860a04037404580420074002838b002e0abc011c9810052011a00ec021071617b41c88023008a4a540888123086628ac00e80c8808b011409184331e9628aa022c0451e96256a011c0210716005c1578023008e013c427805988521244742404f8716334a011c021071614fc1c88017055e00a44c0812307b23d2c719828126cd00861c8838b004600b400b82af01520084020c041085a16b400b930100764bbc45d884d0ac6238413e86b680830e2c15780a9008d00c6190836b00a5008e1c9838b0082008400b80230062013c2198cd28063008c1c580410042005c157806106624bbc2198cd3192600c402c406180460104219802300420c8c1c9838b0552005c157930119a625ec7a6904104fe0ccc977870f11c1008e1c8838b0082008400b82af00460c9498092eb0076011c9a092fb0b5a4bbc74083f904fa1e644bd80af11c1008e1c58021002e0abc0118331007616b4977805987164bac9808391002e0abc65d861f11c20c842b1836b1099011e9758a4902f2297412982c31a3d01061c58021002e0104192804725d6010c02c4047855e331c01d40418042011c030838b25d64c0491d8017055e0cc4020804324ba25ec13a920680c3011c010838b25d60aa402cd30710b21e344bd40478716008400b8023007601061c588bb2476005c1578331072232ec30f920700a614bc74a40238042008c00b403b80764baa011c38b25d63f1c15785cd07220e2c0119341007723445f682b7008d008e1c8818702723b8c7e382af0b9a0e4c1c58a37000609fc43b4021802e008401182af005202a41c5842d1301008e010802307b210a49eb40238042005c01d838b055e00a44c083930722008c19882f505e63d2c140828304f60eb410c87510d56125488083f90d1601143434021802e0abc01080a9071600a44c0865d002e0abc01080a9071600a4468839108fa01041c882af06620bcc3fa8393004a0a044fe8219001a0c8400f919d0aa22c2c0d68a3313922c9c3a2867d01010106157833101520114179802505020914006832104321544450835d0d0e2c2a014c28105060232010c03b0052005c15784df04f60e2c0128017055e008c19882ed11a216b48b183f1007e0034190801f004100fe6d48d5f0db2367a014c02900770c9441e40298716009400b802901c620f474d827b001a0c8401d842b0136374c6ea8d051ad236c49c18549229900ee0068cef0d9a) (q (ReplayFast.packedGroup 6 0x41c58119020643f44c0400b801200cc00080070716009c001808d009a0bfc0058a89053a287a005c00700020024013800307160234026854707260c1c111807104ba1d8c3978eb70016142c244802e8017009c003800305fe2f02003c009005a001c02a83170001001e004802d00aa0024016800b004a00040068017000e01dc03a830913ca1eb466f805d0182121a006c00b00020c54008400b801200b4000800d001200cc005802d004a0004009822d000e003c03a80170612006446387090ff623dc55b807300da337a00ccae300362e3a00bc009005a001c03b822d000203e493382f10396218432c843880270024019800b005a0004003800f06120c540098a89118e287a009c00b001200b407c941110c2294a005c009005a0004005800d8026001a005c00b001200cc0168001002e001c007807506120034178801b1719003656f80f90019005e0058009005a000402b8007062a003a006cadf28222ad2005c68d001200b401380250002161c006800700ea02346ea8d570032005c2ef800a8033009c00081191246040c00d80ef0272008200bc009005a001c03b800f00d608b40198001087219640e58adb15920944189400d8012161c0168027004a000400687e3009a022c01e400d8012161c0168027004a0004003800f008a1f8c02684788017009c6f18d97009a023a004c001004e00244e2800b07260e2c00182ff009a272400680171396297c28586cd0912008c232845f002227049d88004802f0034004800b004e000c17f89c9009a00041c589c50052177c232845f1b5600444e0836b00621034190400d804e005c005c0090002002c003800d1392004e18b800e801b001c00080f9001e504418489ba80170024000845d0016272c4638321001a272404380d4801b002400589cb118e0c8422e800d138a1c1401380010316120415f89bd0022129c108400b88ba0024006800108f6272418b85510bbe0f4c322882d0eca096411d81a28013009c009838b000601344be80270012002c00983070716000c2a38001009a2f1400c802b044e0e440298b2f064600c48fb80411636260409f840d078e50dc64c84290ffe24b2015c0270026000c02680010716002c0048b2914be1224583802b000a0c8c03d811915fe0c84145835d0ef100ae593800d04f228ba011cdff09ce244a00cc027002e004e0058009004e00040098007001e00ec08980750f5a010c00c86b31fad006618b8b2e80270064005c009004e000407c800308f6001c4309411001e0c245824009804e0034000800b0012004c01183910006151c0268bc5093a063c1cd802b064600c402089f713020464190836b1b5236ac3bc882f0bb6177c34c82330f2a059c89c8b268063009c1ea80028057009c00580010012004c0118003009a00a42a3800d12c6481c81f83b3009214dc58740238002001c007803b022608b403a80770f5a04f41cb801b00861b9c190830307620dac13d80931b3633ec051803e8027009c00b80190013002c01380010026499c00180088017002c1c5838d0d1a000400c8007001e00ec08980750f5a04f400d802b024e0d5c21c401988ba11f4000803b017a0142005c38b071a1a34000800b0bb2120417880370872001c0e5835704fa013a005c38b01f20004004c47b2822001c9e3800e8003002c06383930716000c0268009005a03ec9ee854700ca008c0638019000200c401ac01f09120c149c34031805a09ac4be83048003031c07d802300ca00c40198001091200d400ecadd012a2882000c065005a0074063802300ca00cc016800100860f5450b806314f900c60188063141900c60198031091200d45714031805a00740198ae3143e142c038802f87aa042200cc02d0052006401880110ae611942c38da906da0d8c4d88035005d00c601480330062015c2328ad900fe077c000403180661a34622849d073600a4012818f0b0e314c6d48de31aae0d8c34e86930c5a175c1178ea3005e007c68588dd0f2a059c40c80e8805f007455d4019805a00a43468019140a15cc63780f70b0e4f4c6d48de3102a1a747be40198066006400f82bd005e00d456f402f8b0e36a4685869d1d46376c2628ef0803300cc00c8adf003b01fc00040198b0e36a46f183630d3a3a8c5d140098016031c001804d01f60e2c03280230032151c004806300a50026004801d005200bc018803580fe077a018d2070d1a003490b87ff0062119413c4031801a28bc8dc8a28805f00a4903800100fe0c8404b80f508821274346818f242e0ea404487ff08521e543df802f06ca405c8708da0805f2c1c513807915ed00a66ea8da30d36375a00ec00d00122c9c519807106262c4200cc00b018e005e1e880028017002c0168007002e0f54012822d005a016c003801900be011c08f814d001e009c05a808510de1f8c0c087ad006a2d840378e41003a00c42c4802f005217d45c1828704ce3d745078661055a109c6bd403181fe00cc55c401d815a00cc04c4017801600b400383d5005a001c0078025004e21bc3f180170062161c00e88c701a217449148275110900c6912923101b50076632803907c5005e01680b48017002c4d783d10017009c0418007001603ac068811f003a0182005c083000e005c005822d008e02d4007808503021eb4720804b00622722025c00d0aa2) (ReplayFast.packedGroup 3 0xc17f93dd009a00041c5802512c6003c244826b01024892009c009004e001c001804d00020e2c1b485df1b5500460048027000e00b4001804d0716000400883230722009449e82a902fa05bc2ba810d023a024413e83c70d7100460008009000e0e2c0138003011a01344be800f8012009c003800100060bfc4b18033001600b41c8838b004a0074034800f07c5002e0058009004e001c016800305fe00041c8838b004a00cc56f800d12c601a4912800f81024974733801f00b2077a005c0010012001c1c580270006023402682ff0066002c0068ae3000b001400a82a91add00360038323004e000c17f8bc5009a))) (q (ReplayFast.packedGroup 2 0x340a6800b031e00944db83671a92366c49e9135055205f450b400f801600240138007005a000c02682ff071600d400380010012009c00182ff12c6002c01693dd071600941358081179d002e005801300220024013800700060134000838b0066003c006800515c1003e0058013002200240138007005a) (q (ReplayFast.packedGroup 1 0x2c0038009004e000c17f8001071602340098a08800b0024013800700060134000838b001e00340028009004e001c0168003009a0e2c000800f0646) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34952 : (runProg 6 (evenMask 217) (s34952,get4 s34952 0) p34952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h96 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s34952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z739 15),(R Z4897 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1989,(R (R Z6035 u18 18) u82 82),Z1989,Z1989⟩,⟨Z3006,Z7682,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4038 u72 72) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R Z5052 u112 112),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R u100 Z2288 100),(R Z6563 u98 98),(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z482 u42 42),(R (R Z4304 u86 86) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1390 u95 95),(R (R Z5349 u86 86) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2532 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z608,(R Z4722 u120 120),Z608,Z608⟩,⟨(R u96 Z1542 96),Z5641,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2755,(R (R Z7224 u18 18) u82 82),Z2755,Z2755⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3855,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4920,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2163 106),Z6147,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3057 127),Z7851,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z250,Z4100,Z250,Z250⟩,⟨Z1268,Z5103,Z1268,Z1268⟩,⟨Z2344,Z6703,Z2344,Z2344⟩,Z3198⟩,⟨⟨Z502,(R Z4412 u120 120),Z502,Z502⟩,⟨Z1423,(R Z5410 u86 86),Z1423,Z1423⟩,⟨(R u113 Z2569 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3359⟩,⟨⟨(R u79 Z648 79),(R Z4749 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5702 u112 112) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z7242 u18 18) u82 82),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z937,(R Z4975 u112 112),Z937,Z937⟩,⟨Z2189,(R (R Z6204 u18 18) u82 82),Z2189,Z2189⟩,Z3093⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4134,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1304,Z5137,Z1304,Z1304⟩,⟨Z2384,(R (R Z6753 u18 18) u82 82),Z2384,Z2384⟩,Z3222⟩,⟨⟨(R u79 Z550 79),(R Z4502 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,Z5526,Z1481,Z1481⟩,⟨(R u113 Z2635 113),Z7165,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3437⟩,⟨⟨Z693,(R (R Z4793 u72 72) u86 86),Z693,Z693⟩,⟨(R u100 Z1800 100),(R Z5837 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2932 49),(R (R Z7263 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3998 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u23 23),(R Z5030 u103 103),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2249,(R Z6411 u98 98),Z2249,Z2249⟩,Z3115⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1340 u82 82),(R Z5191 u120 120),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2478 u40 40),Z6837,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3245 63)⟩,⟨⟨Z586,(R Z4680 u112 112),Z586,Z586⟩,⟨Z1508,Z5576,Z1508,Z1508⟩,⟨(R u49 Z2706 49),(R (R (R Z7192 u18 18) u82 82) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3512⟩,⟨⟨Z715,(R (R Z4834 u72 72) u112 112),Z715,Z715⟩,⟨(R Z1893 u38 38),(R (R Z5869 u112 112) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2983,(R (R Z7291 u18 18) u82 82),Z2983,Z2983⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R (R Z4901 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,Z6079,Z2083,Z2083⟩,⟨(R u106 Z3011 106),Z7686,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4046 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5056,Z1235,Z1235⟩,⟨Z2304,Z6595,Z2304,Z2304⟩,(R u127 Z3166 127)⟩,⟨⟨Z486,(R Z4308 u86 86),Z486,Z486⟩,⟨(R u20 Z1396 20),(R (R Z5360 u86 86) u120 120),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2536 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z614,Z4730,Z614,Z614⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5648 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2771,(R (R (R Z7228 u18 18) u82 82) u98 98),Z2771,Z2771⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z785 79),(R (R Z4944 u86 86) u103 103),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2169 106),(R (R Z6172 u18 18) u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3068⟩,⟨⟨(R Z269 u38 38),(R Z4110 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1285,(R Z5111 u112 112),Z1285,Z1285⟩,⟨Z2351,Z6720,Z2351,Z2351⟩,Z3208⟩,⟨⟨Z506,Z4418,Z506,Z506⟩,⟨(R u96 Z1432 96),(R (R Z5414 u86 86) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u49 Z2596 49),(R (R (R Z7043 u18 18) u82 82) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3393⟩,⟨⟨(R u79 Z659 79),(R Z4755 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5706 u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2881 u24 24),(R (R Z7246 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z962 87),Z4985,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2204,(R (R Z6216 u18 18) u82 82),Z2204,Z2204⟩,Z3097⟩,⟨⟨(R Z375 u40 40),Z4142,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1318,(R Z5170 u103 103),Z1318,Z1318⟩,⟨(R u102 Z2394 102),(R (R Z6760 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3226⟩,⟨⟨(R u79 Z557 79),(R Z4626 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z5530,Z1491,Z1491⟩,⟨(R u20 Z2654 20),(R (R Z7177 u18 18) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3455⟩,⟨⟨Z697,(R (R Z4797 u72 72) u86 86),Z697,Z697⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5857 u112 112) u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3718⟩⟩,⟨⟨⟨Z139,(R (R Z4018 u72 72) u103 103),Z139,Z139⟩,⟨(R u87 Z1064 87),(R Z5034 u103 103),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6432,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3120⟩,⟨⟨(R u65 Z446 65),(R Z4266 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5332 u86 86) u103 103),Z1364,Z1364⟩,⟨(R u49 Z2511 49),Z6883,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3250 127)⟩,⟨⟨Z590,(R Z4698 u120 120),Z590,Z590⟩,⟨Z1518,Z5580,Z1518,Z1518⟩,⟨(R u49 Z2719 49),(R (R Z7197 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3521⟩,⟨⟨Z719,(R (R Z4845 u72 72) u112 112),Z719,Z719⟩,⟨(R u102 Z1906 102),(R (R Z5886 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2990 u42 42),Z7433,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4907,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2108 u42 42),(R (R Z6104 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),Z7728,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4058 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,(R (R Z5080 u86 86) u103 103),Z1247,Z1247⟩,⟨Z2327,Z6623,Z2327,Z2327⟩,Z3183⟩,⟨⟨(R u106 Z492 106),Z4374,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u20 Z1403 20),(R (R Z5395 u86 86) u103 103),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2540 113),Z6969,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3320⟩,⟨⟨Z618,(R Z4737 u72 72),Z618,Z618⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5683 u103 103) u112 112),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u102 Z2787 102),(R (R Z7233 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4949 u86 86) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2178 106),(R (R Z6185 u18 18) u82 82),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3082⟩,⟨⟨(R Z273 u38 38),Z4115,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1289,Z5121,Z1289,Z1289⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6731 u18 18) u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3212⟩,⟨⟨(R u15 Z518 15),(R Z4458 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1444 u84 84),Z5509,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2610 49),(R (R Z7049 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3399⟩,⟨⟨Z676,(R (R Z4764 u72 72) u112 112),Z676,Z676⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5828 u103 103) u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7252 u18 18) u82 82) u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3974 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z979 20),Z4989,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2230,(R (R Z6224 u18 18) u82 82),Z2230,Z2230⟩,Z3105⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4168,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1326,Z5181,Z1326,Z1326⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6781,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3232 63)⟩,⟨⟨Z569,(R (R Z4634 u103 103) u112 112),Z569,Z569⟩,⟨(R Z1495 u95 95),(R (R Z5562 u103 103) u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u20 Z2665 20),(R (R Z7183 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3462⟩,⟨⟨Z705,(R (R Z4818 u72 72) u103 103),Z705,Z705⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5861 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2956 113),(R (R Z7283 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4027 u72 72),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1085,(R Z5044 u120 120),Z1085,Z1085⟩,⟨(R u106 Z2271 106),(R Z6535 u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3124⟩,⟨⟨(R u65 Z452 65),(R Z4290 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5337 u86 86) u120 120),Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z6896,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z595,(R (R Z4709 u112 112) u120 120),Z595,Z595⟩,⟨(R u96 Z1527 96),(R Z5584 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2733 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3553⟩,⟨⟨Z723,(R (R (R Z4879 u72 72) u103 103) u112 112),Z723,Z723⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5964 u18 18) u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2995,Z7583,Z2995,Z2995⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4916,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u106 Z2115 106),Z6123,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),Z7834,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4074,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1262,(R (R Z5085 u86 86) u120 120),Z1262,Z1262⟩,⟨Z2339,Z6677,Z2339,Z2339⟩,Z3194⟩,⟨⟨(R u106 Z498 106),Z4401,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1410,(R Z5406 u86 86),Z1410,Z1410⟩,⟨(R u49 Z2546 49),Z6991,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3326⟩,⟨⟨(R u15 Z634 15),(R Z4745 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R u63 Z2808 63),(R (R Z7237 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4967,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2185 106),(R (R (R Z6195 u18 18) u82 82) u98 98),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3087⟩,⟨⟨Z300,Z4119,Z300,Z300⟩,⟨Z1295,Z5126,Z1295,Z1295⟩,⟨(R u106 Z2380 106),(R (R Z6748 u18 18) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3217⟩,⟨⟨(R u79 Z539 79),(R Z4482 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,(R Z5518 u120 120),Z1471,Z1471⟩,⟨(R u113 Z2624 113),Z7102,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3432⟩,⟨⟨Z689,(R (R Z4785 u72 72) u86 86),Z689,Z689⟩,⟨(R Z1787 u36 36),(R (R Z5833 u103 103) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2921 49),(R (R (R Z7256 u18 18) u82 82) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3986 u72 72) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4998 u112 112),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2240,(R (R Z6231 u18 18) u82 82),Z2240,Z2240⟩,Z3110⟩,⟨⟨(R u1 Z415 1),(R Z4178 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1335 u82 82),(R (R Z5187 u112 112) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2466,Z6821,Z2466,Z2466⟩,(R u63 Z3237 63)⟩,⟨⟨Z579,(R Z4642 u103 103),Z579,Z579⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7187 u18 18) u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3467⟩,⟨⟨Z709,(R (R Z4823 u72 72) u120 120),Z709,Z709⟩,⟨(R u100 (R Z1868 u98 98) 100),(R Z5865 u112 112),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨Z2969,(R (R Z7287 u18 18) u82 82),Z2969,Z2969⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4033 u72 72) u112 112),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5048 u120 120),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2278,(R Z6551 u98 98),Z2278,Z2278⟩,(R u127 Z3151 127)⟩,⟨⟨Z462,(R (R Z4298 u86 86) u112 112),Z462,Z462⟩,⟨Z1382,(R (R Z5344 u86 86) u103 103),Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z603,(R Z4714 u112 112),Z603,Z603⟩,⟨Z1533,Z5596,Z1533,Z1533⟩,⟨(R u113 Z2744 113),(R (R Z7219 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3563⟩,⟨⟨(R u15 Z729 15),(R Z4892 u72 72),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6012,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3002,Z7641,Z3002,Z3002⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1990,(R (R Z6036 u18 18) u82 82),Z1990,Z1990⟩,⟨(R u106 Z3007 106),Z7683,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4040 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R Z5053 u112 112),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨Z2295,Z6571,Z2295,Z2295⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z483 u42 42),(R Z4305 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1392 u95 95),(R Z5350 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2533 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z610,(R Z4724 u120 120),Z610,Z610⟩,⟨Z1545,Z5642,Z1545,Z1545⟩,⟨Z2757,(R (R Z7225 u18 18) u82 82),Z2757,Z2757⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R Z4938 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2165 106),Z6148,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u127 Z3061 127)⟩,⟨⟨Z258,Z4102,Z258,Z258⟩,⟨Z1280,(R Z5107 u103 103),Z1280,Z1280⟩,⟨Z2345,Z6713,Z2345,Z2345⟩,Z3199⟩,⟨⟨(R u106 Z503 106),Z4414,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u96 Z1426 96),(R Z5411 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2572 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3375⟩,⟨⟨(R u79 Z656 79),(R Z4750 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5703 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2860,(R (R Z7243 u18 18) u82 82),Z2860,Z2860⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z943 u23 23),(R Z4976 u120 120),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2191,(R (R Z6211 u18 18) u82 82),Z2191,Z2191⟩,Z3094⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4136,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1307,(R Z5166 u103 103),Z1307,Z1307⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R (R Z6754 u18 18) u82 82) u98 98),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3223⟩,⟨⟨(R u79 Z551 79),(R Z4504 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,Z5527,Z1482,Z1482⟩,⟨(R u113 Z2636 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3451⟩,⟨⟨Z694,(R (R Z4794 u72 72) u86 86),Z694,Z694⟩,⟨(R Z1817 u103 103),(R Z5853 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2940 113),(R (R Z7267 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4000 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,(R Z5031 u103 103),Z1048,Z1048⟩,⟨Z2252,(R Z6412 u98 98),Z2252,Z2252⟩,Z3117⟩,⟨⟨(R u65 Z437 65),(R Z4258 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5192,Z1341,Z1341⟩,⟨(R Z2479 u40 40),(R Z6846 u98 98),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3247 63)⟩,⟨⟨Z587,(R Z4682 u120 120),Z587,Z587⟩,⟨Z1509,(R Z5577 u112 112),Z1509,Z1509⟩,⟨(R u49 Z2707 49),(R (R Z7193 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3514⟩,⟨⟨Z716,(R (R Z4835 u72 72) u120 120),Z716,Z716⟩,⟨(R Z1894 u38 38),(R (R Z5870 u112 112) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2986 u42 42),(R (R Z7292 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R Z4902 u72 72) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2104 u42 42),Z6080,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3013,Z7687,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z225 65),(R Z4048 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R Z5074 u86 86),Z1236,Z1236⟩,⟨Z2313,Z6600,Z2313,Z2313⟩,Z3175⟩,⟨⟨Z488,(R Z4310 u86 86),Z488,Z488⟩,⟨Z1397,(R Z5361 u86 86),Z1397,Z1397⟩,⟨(R u113 Z2537 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z615,Z4732,Z615,Z615⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5649 u112 112),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R Z2774 u38 38),(R (R Z7229 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4946 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u106 Z2172 106),(R (R Z6176 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3071⟩,⟨⟨(R Z270 u38 38),(R Z4112 u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1286,(R Z5112 u120 120),Z1286,Z1286⟩,⟨Z2352,Z6723,Z2352,Z2352⟩,Z3209⟩,⟨⟨Z512,Z4419,Z512,Z512⟩,⟨(R u96 Z1433 96),(R (R Z5415 u86 86) u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2597 49),(R (R Z7044 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3394⟩,⟨⟨(R u79 Z660 79),(R (R Z4760 u72 72) u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5707,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7247 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z963,Z4986,Z963,Z963⟩,⟨Z2212,(R (R Z6219 u18 18) u82 82),Z2212,Z2212⟩,Z3099⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4144,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1320,(R Z5171 u103 103),Z1320,Z1320⟩,⟨Z2401,(R (R Z6761 u18 18) u82 82),Z2401,Z2401⟩,Z3227⟩,⟨⟨Z562,(R Z4628 u103 103),Z562,Z562⟩,⟨Z1492,Z5531,Z1492,Z1492⟩,⟨(R u20 Z2656 20),(R (R (R Z7178 u18 18) u82 82) u98 98),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3456⟩,⟨⟨Z702,(R (R Z4798 u72 72) u86 86),Z702,Z702⟩,⟨(R u100 Z1852 100),(R Z5858 u112 112),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2952 113),(R (R Z7278 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R (R Z4020 u72 72) u103 103),Z141,Z141⟩,⟨(R u87 Z1065 87),(R Z5035 u103 103),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6448,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3121⟩,⟨⟨(R u65 Z447 65),(R Z4268 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z5334 u86 86),Z1366,Z1366⟩,⟨(R u49 Z2515 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3251 127)⟩,⟨⟨Z591,(R Z4700 u120 120),Z591,Z591⟩,⟨Z1519,(R (R Z5581 u112 112) u120 120),Z1519,Z1519⟩,⟨(R u113 Z2727 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩,⟨⟨Z720,(R (R Z4846 u72 72) u120 120),Z720,Z720⟩,⟨(R Z1923 u103 103),Z5959,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2991 u42 42),Z7436,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4908,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2110 106),Z6107,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3037 63),(R Z7733 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4060 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1248,(R Z5082 u86 86),Z1248,Z1248⟩,⟨Z2328,Z6628,Z2328,Z2328⟩,Z3184⟩,⟨⟨(R u106 Z495 106),(R Z4390 u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1404,(R (R Z5396 u86 86) u103 103),Z1404,Z1404⟩,⟨(R u49 Z2542 49),Z6971,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3323⟩,⟨⟨(R u15 Z621 15),(R Z4738 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5685 u103 103),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u102 Z2796 102),(R (R Z7234 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4950 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2181 106),(R (R Z6187 u18 18) u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3083⟩,⟨⟨(R u102 Z282 102),Z4116,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1291,(R Z5123 u112 112),Z1291,Z1291⟩,⟨(R (R Z2370 u38 38) u42 42),Z6737,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3214⟩,⟨⟨(R u15 Z519 15),(R Z4460 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z5513 u103 103),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3412⟩,⟨⟨Z682,(R (R Z4765 u72 72) u120 120),Z682,Z682⟩,⟨Z1765,(R Z5830 u103 103),Z1765,Z1765⟩,⟨Z2912,(R (R (R Z7253 u18 18) u82 82) u98 98),Z2912,Z2912⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3976 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z980 20),Z4990,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2236,(R (R Z6225 u18 18) u82 82),Z2236,Z2236⟩,Z3106⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨Z1327,Z5182,Z1327,Z1327⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6807,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3233 63)⟩,⟨⟨Z574,(R (R Z4636 u103 103) u112 112),Z574,Z574⟩,⟨(R Z1496 u95 95),(R (R Z5563 u103 103) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2668 u36 36),(R (R Z7184 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3463⟩,⟨⟨Z706,(R Z4820 u72 72),Z706,Z706⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5862,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2958 113),(R (R Z7284 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3729⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4028 u72 72),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1086,Z5045,Z1086,Z1086⟩,⟨(R u106 Z2272 106),(R Z6539 u98 98),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u63 Z3127 63)⟩,⟨⟨Z455,(R Z4292 u86 86),Z455,Z455⟩,⟨Z1375,(R Z5338 u86 86),Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z599,(R (R Z4710 u112 112) u120 120),Z599,Z599⟩,⟨(R u96 Z1529 96),(R Z5585 u120 120),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2738 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3557⟩,⟨⟨(R u15 Z726 15),(R (R Z4882 u72 72) u103 103),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1959 102),(R Z5991 u98 98),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u106 Z2997 106),Z7586,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z4917 u112 112),Z758,Z758⟩,⟨(R u106 Z2116 106),(R Z6131 u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),Z7843,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,(R Z4090 u103 103),Z244,Z244⟩,⟨Z1264,(R Z5086 u86 86),Z1264,Z1264⟩,⟨Z2340,Z6683,Z2340,Z2340⟩,Z3195⟩,⟨⟨Z499,(R Z4406 u112 112),Z499,Z499⟩,⟨(R u20 Z1414 20),(R Z5407 u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2547 49),(R Z6997 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3327⟩,⟨⟨(R u79 Z645 79),(R Z4746 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5697,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2811 63),(R (R (R Z7238 u18 18) u82 82) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z4971 u103 103),Z917,Z917⟩,⟨(R u106 (R Z2186 u98 98) 106),(R (R (R Z6196 u18 18) u82 82) u98 98),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,Z3088⟩,⟨⟨(R u15 Z302 15),Z4120,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1298,(R Z5134 u112 112),Z1298,Z1298⟩,⟨(R u106 Z2381 106),(R (R Z6749 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3218⟩,⟨⟨(R u79 Z543 79),(R Z4484 u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,Z5519,Z1478,Z1478⟩,⟨(R u113 Z2632 113),Z7116,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3433⟩,⟨⟨Z690,(R (R Z4786 u72 72) u86 86),Z690,Z690⟩,⟨(R Z1788 u36 36),(R (R Z5834 u103 103) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2926 49),(R (R Z7257 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3988 u72 72) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4999 u120 120),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2241,(R (R Z6232 u18 18) u82 82),Z2241,Z2241⟩,Z3112⟩,⟨⟨(R u1 Z421 1),(R Z4180 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1336 u82 82),(R Z5188 u112 112),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2475 u40 40),Z6826,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3238 63)⟩,⟨⟨Z580,(R Z4646 u103 103),Z580,Z580⟩,⟨Z1505,(R Z5573 u112 112),Z1505,Z1505⟩,⟨Z2700,(R (R Z7189 u18 18) u82 82),Z2700,Z2700⟩,Z3498⟩,⟨⟨Z710,(R Z4824 u72 72),Z710,Z710⟩,⟨Z1871,(R Z5866 u120 120),Z1871,Z1871⟩,⟨Z2972,(R (R Z7288 u18 18) u82 82),Z2972,Z2972⟩,Z3737⟩⟩,⟨⟨⟨Z194,(R (R Z4034 u72 72) u112 112),Z194,Z194⟩,⟨(R u88 (R u87 Z1156 87) 88),Z5049,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z6552 u98 98),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,(R u127 Z3152 127)⟩,⟨⟨Z470,(R (R Z4300 u86 86) u112 112),Z470,Z470⟩,⟨Z1383,(R Z5346 u86 86),Z1383,Z1383⟩,⟨(R u113 Z2529 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z604,(R Z4716 u112 112),Z604,Z604⟩,⟨Z1536,(R Z5626 u103 103),Z1536,Z1536⟩,⟨(R u113 Z2745 113),(R (R Z7221 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3572⟩,⟨⟨(R u15 Z731 15),(R Z4893 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6019,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u106 Z3003 106),Z7642,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R (R Z4899 u72 72) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2001 u40 40),(R Z6063 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3008 106),Z7684,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4042 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R Z5054 u120 120),(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨Z2300,Z6587,Z2300,Z2300⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z484 u42 42),(R Z4306 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1393 u95 95),(R Z5351 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z6912 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z612,(R Z4726 u120 120),Z612,Z612⟩,⟨(R Z1551 u86 86),(R Z5643 u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2766,(R (R Z7226 u18 18) u82 82),Z2766,Z2766⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z4939 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2166 106),Z6152,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3062 127)⟩,⟨⟨Z261,(R Z4106 u112 112),Z261,Z261⟩,⟨Z1282,Z5109,Z1282,Z1282⟩,⟨Z2347,(R (R Z6714 u18 18) u82 82),Z2347,Z2347⟩,Z3200⟩,⟨⟨(R u106 Z504 106),Z4416,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 Z1427 96),(R (R (R Z5412 u86 86) u112 112) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7041 u18 18) u82 82),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3380⟩,⟨⟨(R u79 Z657 79),(R (R Z4752 u72 72) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5704 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2870,(R (R Z7244 u18 18) u82 82),Z2870,Z2870⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3882,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u87 Z960 87),Z4977,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2197,(R (R Z6212 u18 18) u82 82),Z2197,Z2197⟩,Z3095⟩,⟨⟨Z354,Z4138,Z354,Z354⟩,⟨(R Z1310 u18 18),(R Z5167 u103 103),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6756 u18 18) u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3224⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,(R Z5528 u112 112),Z1483,Z1483⟩,⟨Z2645,(R (R Z7175 u18 18) u82 82),Z2645,Z2645⟩,Z3452⟩,⟨⟨Z695,(R (R (R Z4795 u72 72) u86 86) u112 112),Z695,Z695⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5854 u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2943 113),(R (R Z7268 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4002 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1049 u23 23),(R (R Z5032 u103 103) u112 112),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2261,Z6416,Z2261,Z2261⟩,Z3118⟩,⟨⟨(R u65 Z440 65),(R Z4262 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5327 u86 86),Z1343,Z1343⟩,⟨(R u49 Z2509 49),Z6870,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3248 127)⟩,⟨⟨Z588,Z4686,Z588,Z588⟩,⟨Z1510,(R Z5578 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2712 49),(R (R Z7194 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3515⟩,⟨⟨Z717,(R Z4836 u72 72),Z717,Z717⟩,⟨(R Z1896 u38 38),(R Z5871 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2988 u42 42),Z7426,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R Z4903 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2105 u42 42),Z6095,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3018,Z7697,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),Z4050,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1239,(R Z5075 u86 86),Z1239,Z1239⟩,⟨Z2318,Z6611,Z2318,Z2318⟩,Z3177⟩,⟨⟨(R u106 Z489 106),(R Z4312 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1398,(R (R Z5391 u86 86) u103 103),Z1398,Z1398⟩,⟨(R u113 Z2538 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3317⟩,⟨⟨Z616,(R Z4733 u72 72),Z616,Z616⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5650 u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R Z2776 u38 38),(R (R Z7230 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4947 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u106 Z2174 106),(R (R Z6183 u18 18) u82 82),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3074⟩,⟨⟨(R Z271 u38 38),Z4113,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1287,Z5113,Z1287,Z1287⟩,⟨Z2358,Z6725,Z2358,Z2358⟩,Z3210⟩,⟨⟨(R u15 Z513 15),(R Z4438 u103 103),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1436,(R (R Z5416 u86 86) u120 120),Z1436,Z1436⟩,⟨(R u49 Z2598 49),(R (R Z7045 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨Z669,(R Z4762 u72 72),Z669,Z669⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5824 u103 103) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7248 u18 18) u82 82) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R Z4987 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2214,(R (R Z6220 u18 18) u82 82),Z2214,Z2214⟩,Z3100⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4158 u103 103),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1321,(R Z5179 u112 112),Z1321,Z1321⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6762 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3228⟩,⟨⟨Z565,(R Z4630 u103 103),Z565,Z565⟩,⟨Z1493,(R Z5560 u103 103),Z1493,Z1493⟩,⟨(R u20 Z2660 20),(R (R Z7179 u18 18) u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3458⟩,⟨⟨Z703,(R Z4813 u72 72),Z703,Z703⟩,⟨(R u100 Z1853 100),(R Z5859 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2953 113),(R (R Z7279 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4025 u72 72),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R Z1074 u86 86),Z5042,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6476,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3122⟩,⟨⟨(R u65 Z449 65),(R (R Z4282 u86 86) u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z5335 u86 86),Z1369,Z1369⟩,⟨(R u49 Z2518 49),Z6890,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3253 127)⟩,⟨⟨Z593,Z4704,Z593,Z593⟩,⟨Z1520,(R Z5582 u112 112),Z1520,Z1520⟩,⟨(R u113 Z2731 113),(R (R Z7199 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3525⟩,⟨⟨Z721,(R Z4847 u72 72),Z721,Z721⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5960,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2992,Z7574,Z2992,Z2992⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4913 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2112 106),Z6119,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3042,(R Z7764 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z237 65),Z4066,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,(R Z5083 u86 86),Z1259,Z1259⟩,⟨Z2331,Z6672,Z2331,Z2331⟩,Z3188⟩,⟨⟨Z496,(R Z4391 u103 103),Z496,Z496⟩,⟨(R u20 Z1408 20),(R (R Z5404 u86 86) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2543 49),(R Z6982 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3324⟩,⟨⟨(R u15 Z622 15),(R Z4739 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5686 u103 103),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7235 u18 18) u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4951 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R (R Z6188 u18 18) u82 82),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,Z3085⟩,⟨⟨(R u102 Z291 102),Z4117,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1292,(R Z5124 u120 120),Z1292,Z1292⟩,⟨(R (R Z2373 u38 38) u42 42),Z6744,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3215⟩,⟨⟨(R u15 Z525 15),Z4466,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1452,Z5515,Z1452,Z1452⟩,⟨(R u113 Z2622 113),(R (R Z7051 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3417⟩,⟨⟨Z687,(R Z4766 u72 72),Z687,Z687⟩,⟨Z1783,(R Z5831 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2914 49),(R (R (R Z7254 u18 18) u82 82) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z990 20),Z4996,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2237,(R (R Z6227 u18 18) u82 82),Z2237,Z2237⟩,Z3108⟩,⟨⟨(R u1 Z411 1),(R Z4174 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1330,(R Z5184 u120 120),Z1330,Z1330⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6816,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨Z576,(R (R Z4638 u103 103) u120 120),Z576,Z576⟩,⟨(R Z1497 u95 95),(R Z5564 u103 103),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u100 Z2681 100),(R (R Z7185 u18 18) u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3464⟩,⟨⟨Z707,(R Z4821 u72 72),Z707,Z707⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5863 u112 112) u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2965,(R (R Z7285 u18 18) u82 82),Z2965,Z2965⟩,Z3730⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4030 u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1096,Z5046,Z1096,Z1096⟩,⟨(R u100 Z2276 100),(R Z6547 u98 98),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3128 63)⟩,⟨⟨Z459,(R Z4294 u86 86),Z459,Z459⟩,⟨Z1376,(R Z5339 u86 86),Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z601,(R (R Z4711 u112 112) u120 120),Z601,Z601⟩,⟨(R u96 Z1530 96),Z5586,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2739 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3559⟩,⟨⟨(R u15 Z727 15),(R (R Z4890 u72 72) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1960 102),(R Z5992 u98 98),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2998,Z7601,Z2998,Z2998⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4918 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2128,(R Z6132 u98 98),Z2128,Z2128⟩,⟨(R u127 Z3051 127),Z7844,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,(R Z4092 u103 103),Z247,Z247⟩,⟨Z1265,(R Z5087 u86 86),Z1265,Z1265⟩,⟨Z2342,Z6688,Z2342,Z2342⟩,Z3196⟩,⟨⟨(R u106 Z500 106),(R Z4408 u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1417 u32 32),(R (R Z5408 u86 86) u112 112),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u49 Z2549 49),Z7034,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3328⟩,⟨⟨(R u79 Z646 79),(R (R Z4747 u72 72) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5699 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z7239 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z925 20),Z4973,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z6199 u18 18) u82 82),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3091⟩,⟨⟨(R u15 Z305 15),(R Z4126 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1300,(R Z5135 u120 120),Z1300,Z1300⟩,⟨(R u102 Z2382 102),(R (R Z6751 u18 18) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3220⟩,⟨⟨(R u79 Z544 79),(R Z4498 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,Z5520,Z1479,Z1479⟩,⟨(R u113 Z2633 113),Z7123,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3434⟩,⟨⟨Z691,(R (R Z4787 u72 72) u86 86),Z691,Z691⟩,⟨(R Z1789 u36 36),(R (R Z5835 u103 103) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2927 49),(R (R Z7260 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3994 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5000,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z2242,(R Z6256 u98 98),Z2242,Z2242⟩,Z3113⟩,⟨⟨(R u1 Z424 1),Z4182,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1338 u82 82),(R Z5189 u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2476 u40 40),Z6827,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨Z581,(R Z4648 u103 103),Z581,Z581⟩,⟨Z1506,(R Z5574 u120 120),Z1506,Z1506⟩,⟨(R u49 Z2701 49),(R (R Z7190 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3506⟩,⟨⟨Z711,(R Z4825 u72 72),Z711,Z711⟩,⟨Z1885,(R Z5867 u120 120),Z1885,Z1885⟩,⟨Z2976,(R (R Z7289 u18 18) u82 82),Z2976,Z2976⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4035 u72 72) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u87 Z1158 87) 88),Z5050,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R u106 (R u100 Z2283 100) 106),(R Z6555 u98 98),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,(R u127 Z3153 127)⟩,⟨⟨Z471,(R (R Z4301 u86 86) u120 120),Z471,Z471⟩,⟨(R Z1388 u95 95),(R Z5347 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2530 113),(R (R (R Z6907 u18 18) u82 82) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z605,(R Z4718 u112 112),Z605,Z605⟩,⟨(R u96 Z1538 96),(R (R Z5628 u103 103) u112 112),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2750,(R (R Z7222 u18 18) u82 82),Z2750,Z2750⟩,Z3575⟩,⟨⟨(R u15 Z732 15),(R (R Z4894 u72 72) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1970 102),Z6028,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3004,(R Z7650 u98 98),Z3004,Z3004⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R (R Z4900 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2002 u40 40),Z6071,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3010 106),Z7685,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4044 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5055 u120 120),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2303,Z6591,Z2303,Z2303⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z485 u42 42),(R Z4307 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1394,(R (R Z5359 u86 86) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z613,(R Z4728 u120 120),Z613,Z613⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5647 u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,(R (R Z7227 u18 18) u82 82),Z2768,Z2768⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),(R Z4940 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2168 106),Z6159,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3063 127)⟩,⟨⟨Z264,(R Z4108 u112 112),Z264,Z264⟩,⟨Z1283,Z5110,Z1283,Z1283⟩,⟨Z2348,Z6719,Z2348,Z2348⟩,Z3201⟩,⟨⟨(R u106 Z505 106),Z4417,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1430,(R (R Z5413 u86 86) u112 112),Z1430,Z1430⟩,⟨Z2594,(R (R Z7042 u18 18) u82 82),Z2594,Z2594⟩,Z3392⟩,⟨⟨(R u79 Z658 79),(R Z4754 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5705 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2880 u40 40),(R (R Z7245 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R u87 Z961 87),Z4978,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2203,(R (R Z6215 u18 18) u82 82),Z2203,Z2203⟩,Z3096⟩,⟨⟨(R Z374 u24 24),Z4140,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1317,(R (R Z5168 u103 103) u112 112),Z1317,Z1317⟩,⟨(R u106 Z2393 106),(R (R Z6759 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3225⟩,⟨⟨(R u79 Z556 79),Z4512,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5529 u120 120),Z1490,Z1490⟩,⟨Z2647,(R (R Z7176 u18 18) u82 82),Z2647,Z2647⟩,Z3454⟩,⟨⟨Z696,(R (R (R Z4796 u72 72) u86 86) u120 120),Z696,Z696⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5855,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2946 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4004 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1063 87),(R (R Z5033 u103 103) u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6428,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3119⟩,⟨⟨(R u65 Z441 65),(R Z4264 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R Z5328 u86 86),Z1357,Z1357⟩,⟨(R u49 Z2510 49),Z6876,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3249 127)⟩,⟨⟨Z589,(R Z4696 u112 112),Z589,Z589⟩,⟨Z1517,Z5579,Z1517,Z1517⟩,⟨(R u49 Z2713 49),(R (R Z7196 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3517⟩,⟨⟨Z718,(R (R Z4841 u72 72) u103 103),Z718,Z718⟩,⟨(R u102 Z1905 102),(R Z5872 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2989 u42 42),Z7432,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4905 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2107 u42 42),(R (R Z6103 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),Z7723,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4052,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,(R Z5076 u86 86),Z1242,Z1242⟩,⟨Z2319,Z6619,Z2319,Z2319⟩,Z3182⟩,⟨⟨Z491,Z4370,Z491,Z491⟩,⟨(R u20 Z1402 20),(R (R (R Z5393 u86 86) u103 103) u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2539 113),Z6960,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3318⟩,⟨⟨Z617,(R (R Z4735 u72 72) u86 86),Z617,Z617⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5652,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R Z2778 u38 38),(R (R Z7232 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4948 u86 86) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2175 106),(R (R Z6184 u18 18) u82 82),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3079⟩,⟨⟨(R Z272 u38 38),Z4114,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1288,Z5114,Z1288,Z1288⟩,⟨Z2364,Z6727,Z2364,Z2364⟩,Z3211⟩,⟨⟨(R u15 Z517 15),(R Z4454 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1439 96),(R Z5417 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2606 49),(R (R Z7048 u18 18) u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3397⟩,⟨⟨Z671,(R Z4763 u72 72),Z671,Z671⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5826 u103 103),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7249 u18 18) u82 82) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3910 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z978 20),(R Z4988 u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2225,(R (R Z6223 u18 18) u82 82),Z2225,Z2225⟩,Z3101⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4160 u103 103),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1324,(R Z5180 u120 120),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6763 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3229⟩,⟨⟨Z567,(R Z4632 u103 103),Z567,Z567⟩,⟨(R Z1494 u95 95),(R Z5561 u103 103),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u20 Z2662 20),(R (R Z7180 u18 18) u82 82),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3460⟩,⟨⟨Z704,(R Z4814 u72 72),Z704,Z704⟩,⟨(R u100 Z1854 100),(R Z5860 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2955 113),(R (R Z7281 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4026 u72 72),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1084,(R Z5043 u112 112),Z1084,Z1084⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6492,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,Z3123⟩,⟨⟨(R u65 Z450 65),(R (R Z4284 u86 86) u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5336 u86 86) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2520 49),(R Z6891 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z594,Z4708,Z594,Z594⟩,⟨(R Z1526 u32 32),(R Z5583 u112 112),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2732 113),(R (R Z7200 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3528⟩,⟨⟨Z722,(R Z4848 u72 72),Z722,Z722⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5963 u18 18) u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u106 Z2994 106),Z7576,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4915,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2113 106),Z6120,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),Z7809,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4070,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R (R Z5084 u86 86) u112 112),Z1260,Z1260⟩,⟨Z2338,Z6675,Z2338,Z2338⟩,Z3189⟩,⟨⟨Z497,(R Z4392 u103 103),Z497,Z497⟩,⟨(R u20 Z1409 20),(R (R Z5405 u86 86) u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2544 49),Z6989,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3325⟩,⟨⟨(R u15 Z630 15),(R (R Z4743 u72 72) u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5694 u112 112),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2806,(R (R Z7236 u18 18) u82 82),Z2806,Z2806⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4966,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z6192 u18 18) u82 82),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z3086⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4118,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1294,Z5125,Z1294,Z1294⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6746,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3216⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z5517 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3420⟩,⟨⟨Z688,(R Z4767 u72 72),Z688,Z688⟩,⟨(R Z1786 u36 36),(R (R (R Z5832 u103 103) u112 112) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),(R (R (R Z7255 u18 18) u82 82) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z4997,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z2238,(R (R Z6228 u18 18) u82 82),Z2238,Z2238⟩,Z3109⟩,⟨⟨(R u1 Z414 1),(R Z4176 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1333,Z5185,Z1333,Z1333⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6819 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3235 63)⟩,⟨⟨Z578,(R (R Z4640 u103 103) u120 120),Z578,Z578⟩,⟨(R Z1499 u95 95),(R Z5565 u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u100 Z2687 100),(R (R Z7186 u18 18) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3465⟩,⟨⟨Z708,(R (R Z4822 u72 72) u112 112),Z708,Z708⟩,⟨(R u100 Z1864 100),(R Z5864 u112 112),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2966,(R (R Z7286 u18 18) u82 82),Z2966,Z2966⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4032 u72 72),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5047 u112 112),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u100 Z2277 100),(R Z6548 u98 98),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u63 Z3140 63)⟩,⟨⟨Z460,(R Z4296 u86 86),Z460,Z460⟩,⟨Z1381,(R Z5340 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z602,(R (R Z4712 u112 112) u120 120),Z602,Z602⟩,⟨Z1532,(R Z5594 u112 112),Z1532,Z1532⟩,⟨(R u113 Z2743 113),(R (R (R Z7217 u18 18) u82 82) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3561⟩,⟨⟨(R u15 Z728 15),(R (R Z4891 u72 72) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5999,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u106 Z3001 106),Z7639,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4919,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,Z6135,Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z7849,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z249,Z4098,Z249,Z249⟩,⟨Z1267,Z5102,Z1267,Z1267⟩,⟨Z2343,Z6691,Z2343,Z2343⟩,Z3197⟩,⟨⟨(R u106 Z501 106),(R Z4410 u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u96 Z1421 96),(R (R Z5409 u86 86) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2568 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3352⟩,⟨⟨(R u79 Z647 79),(R (R Z4748 u72 72) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5701,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7240 u18 18) u82 82),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z926 20),Z4974,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u106 (R Z2188 u98 98) 106),(R (R Z6200 u18 18) u82 82),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,Z3092⟩,⟨⟨(R u15 Z309 15),(R Z4128 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1301,Z5136,Z1301,Z1301⟩,⟨(R u102 Z2383 102),(R (R Z6752 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3221⟩,⟨⟨(R u79 Z545 79),(R Z4500 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1480,(R Z5524 u103 103),Z1480,Z1480⟩,⟨(R u113 Z2634 113),(R Z7133 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3436⟩,⟨⟨Z692,(R (R (R Z4791 u72 72) u86 86) u103 103),Z692,Z692⟩,⟨(R u100 Z1799 100),(R (R Z5836 u103 103) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2930 49),(R (R Z7261 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3996 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5001,Z1023,Z1023⟩,⟨Z2248,Z6292,Z2248,Z2248⟩,Z3114⟩,⟨⟨(R u1 Z426 1),Z4184,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1339 u82 82),(R Z5190 u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2477,Z6835,Z2477,Z2477⟩,(R u63 Z3244 63)⟩,⟨⟨Z585,(R Z4678 u112 112),Z585,Z585⟩,⟨Z1507,Z5575,Z1507,Z1507⟩,⟨(R u49 Z2705 49),(R (R Z7191 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3510⟩,⟨⟨Z714,(R Z4832 u72 72),Z714,Z714⟩,⟨(R Z1892 u38 38),Z5868,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2978,(R (R Z7290 u18 18) u82 82),Z2978,Z2978⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4036 u72 72) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R (R Z5051 u112 112) u120 120),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R u106 Z2284 106),(R Z6559 u98 98),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z481 u42 42),(R (R Z4302 u86 86) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1389 u95 95),(R (R Z5348 u86 86) u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z607,(R Z4720 u112 112),Z607,Z607⟩,⟨(R u96 Z1539 96),(R Z5639 u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2753,(R (R Z7223 u18 18) u82 82),Z2753,Z2753⟩,Z3577⟩,⟨⟨(R u15 Z735 15),(R Z4896 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6031,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u106 Z3005 106),Z7665,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34952 ok34952)
