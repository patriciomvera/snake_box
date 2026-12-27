import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s32494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 8707754992490189996044) (lf 57349)) (node (lf 12953329821) (lf 963877534855512118) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 7822257249148155150376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 6912794663) (lf 1004418175020449804) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740061028098481635332) (lf 3260741) (lf 1098981670956531748) (lf 9740061028098481635332)) (node (lf 892971) (lf 1080987068958376032) (lf 892971) (lf 892971)) (node (lf 63228026200147) (lf 131953073193006) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449960495) (lf 118760074313764) (lf 7449960495) (lf 7449960495))) (node (node (lf 936828446616682632) (lf 3195253) (lf 9002956967253887303740) (lf 936828446616682632)) (node (lf 133603213631667) (lf 6198808653873847435288) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 8855446067257749012544) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549861) (lf 1004421477313478724) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877001) (lf 981891931351760920) (lf 14563877001) (lf 14563877001)) (node (lf 8389140541) (lf 9298239960631389061144) (lf 8389140541) (lf 8389140541)) (node (lf 778331) (lf 122604673818632) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 1099008066416705644) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1204359) (lf 3391773) (lf 7305793440084505690132) (lf 1204359)) (node (lf 10773348921001831055364) (lf 963875879145463872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906513093) (lf 117659019165736) (lf 15906513093) (lf 15906513093)) (node (lf 13282196226605860044900) (lf 1004393986301149204) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3260753) (lf 1062968266563715108) (lf 5033271307)) (node (lf 7315365901) (lf 6420223621556246741008) (lf 7315365901) (lf 7315365901)) (node (lf 8043744303020015894674) (lf 9150593962542034059310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584194641) (lf 1004410480183771174) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013756563) (lf 3506557) (lf 9003074065242245660740) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8855193843688383250456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 136353669906516) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 1044943978019749958) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 963877533110681628) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 95667980976156) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1004384089891045384) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 7231970428395444469768) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 9002983966861419020308) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 14631067738) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 9298140890235679752232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621465768) (lf 1004421474092253204) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731940491) (lf 3391835) (lf 7305757423382114566186) (lf 9731940491)) (node (lf 385065) (lf 8264925050528321617936) (lf 385065) (lf 385065)) (node (lf 119311307530437) (lf 105565599039546) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679251) (lf 1004421475568648234) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 878297594512916496) (lf 9003074071839315427408) (lf 1237015)) (node (lf 1581209) (lf 8855256894083166552088) (lf 1581209) (lf 1581209)) (node (lf 1117015867454570648) (lf 7896161339924160348238) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238745) (lf 1099000918181838922) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 778273) (lf 963877533915988008) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 8043645193033766928412) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1004417075240370184) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 909804095509135372) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 1044928579017981988) (lf 4764852231)) (node (lf 128104447402121) (lf 1135020368882270286) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513262256791076880) (lf 8264979110216524578862) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1941613) (lf 103360468844580) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3342691) (lf 7748515314347014651954) (lf 11745222791)) (node (lf 4362412049) (lf 116557896908816) (lf 4362412049) (lf 4362412049)) (node (lf 14295802005) (lf 136352327729216) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 882808887433527356) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 1008913528579162128) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 8043708241229526974488) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101288605) (lf 8855419056655101018196) (lf 15101288605) (lf 15101288605)) (node (lf 16980599019) (lf 1062972121699680338) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 954858789453594670) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 7084333443002902364200) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 860278797688422412) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 6936777489418304241676) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 548869) (lf 3326221) (lf 9003074034455920082956) (lf 548869)) (node (lf 15100813465) (lf 1135014320695902262) (lf 15100813465) (lf 15100813465)) (node (lf 13893197963) (lf 9150422822457658785832) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 1044912086343999500) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454791) (lf 3211591) (lf 1062957271447273508) (lf 92918464454791)) (node (lf 4093992973) (lf 1117024662070427760) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020456222141603906) (lf 8265069182209072152622) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 127550328922148) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3375481) (lf 7969885260326791331908) (lf 1204243)) (node (lf 1466517) (lf 85772107743256) (lf 1466517) (lf 1466517)) (node (lf 9076798002144061472918) (lf 9298239982621621616704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1062957277017636932) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 1116999920173121560) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 7084306414808068325404) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827035) (lf 122606687084582) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 7969624018563054534664) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3359007) (lf 9002893894868871446548) (lf 1335435)) (node (lf 56628540153895) (lf 1008913531800387648) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906513037) (lf 138549740404776) (lf 15906513037) (lf 15906513037)) (node (lf 13282196226605860044840) (lf 1004406080929234964) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 80396297311661228071944203) (lf 3227987) (lf 1099008059235991588) (lf 80396297311661228071944203)) (node (lf 3154436111) (lf 92368640737296) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 102266795671606) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1004418176765280294) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 3408255) (lf 7969939304621831503942) (lf 1220629)) (node (lf 16577388711) (lf 6862972505321892069400) (lf 16577388711) (lf 16577388711)) (node (lf 12691900407449987498008) (lf 136353804124246) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 70926621122665) (lf 1098987168514752575) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10478020867438799962124) (lf 1080953531236483100) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564855) (lf 8855220867485170778140) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 1004393985495842824) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 9002956938666584981512) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 846767993437601828) (lf 9463472261)) (node (lf 22542605918217) (lf 16107462768) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 9150666016837537234984) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3318163) (lf 8560136020396645777450) (lf 702640716170477700)) (node (lf 4362461225) (lf 100065222246416) (lf 4362461225) (lf 4362461225)) (node (lf 16443416787) (lf 9298023806540972556346) (lf 16443416787) (lf 16443416787)) (node (lf 8255332403) (lf 1062972119015325738) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838921751) (lf 837748700024881168) (lf 5838921751) (lf 5838921751)) (node (lf 2039961) (lf 105563317338136) (lf 2039961) (lf 2039961)) (node (lf 50033349713947) (lf 9150539936938691559502) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018089) (lf 1044949475577888848) (lf 17249018089) (lf 17249018089))) (node (node (lf 778255) (lf 1080971124227833896) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 113260167282716) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1044957718224109576) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 1044912086343516172) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 882803388063301668) (lf 10134560903)) (node (lf 3959808043) (lf 1008922877850550356) (lf 3959808043) (lf 3959808043)) (node (lf 16174948559) (lf 7600923345159537033262) (lf 16174948559) (lf 16174948559)) (node (lf 13429788193594314408036) (lf 122608700391460) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140957193) (lf 3178857) (lf 7674728343549600366652) (lf 1140957193)) (node (lf 11216124835161132302352) (lf 131951059927056) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1761367) (lf 8265069192104676802624) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 1044957721713770556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84628054144109948558278664) (lf 878287699444989976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029098) (lf 8043735262827291246616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794205) (lf 9150666041026793046100) (lf 1794205) (lf 1794205)) (node (lf 16846250203) (lf 1044953867785855064) (lf 16846250203) (lf 16846250203))) (node (node (lf 1318945) (lf 1008901984982138926) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 8264925063722461151272) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 1004400582834143244) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 7453331359479384997900) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 1044916484390027284) (lf 286731)) (node (lf 8265006124671490523280) (lf 1008908582051905594) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906513099) (lf 7896071247040891846696) (lf 15906513099) (lf 15906513099)) (node (lf 16577781959) (lf 1062972117002059788) (lf 16577781959) (lf 16577781959))) (node (node (lf 6198790635083801870468) (lf 3195211) (lf 972888576092618788) (lf 6198790635083801870468)) (node (lf 303117) (lf 7084234350616960499728) (lf 303117) (lf 303117)) (node (lf 120410953392339) (lf 9150539919346505515054) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 129757338239012) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3506553) (lf 8707800059272789360708) (lf 5570453523)) (node (lf 1548437) (lf 6420223625954293252120) (lf 1548437) (lf 1548437)) (node (lf 66526426882133) (lf 123159127523406) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 1098986069003329604) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 878297595318222876) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 7895963154052764991516) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450662480) (lf 115461539487826) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 16980484285) (lf 801715503818375176) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 9002920916466635718676) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 1135012667535654947) (lf 100617059377319) (lf 100617059377319)) (node (lf 1941645) (lf 9150512894450206359592) (lf 1941645) (lf 1941645)) (node (lf 136905372803301) (lf 891794096455729172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3359063) (lf 8560226090190170095654) (lf 13624254603)) (node (lf 131403384971431) (lf 8855193839290336739344) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 8265006136212335362102) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464107210014928) (lf 1062972118746890278) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 83418980732527781374738436) (lf 107212852977692) (lf 9003074066341757288518) (lf 83418980732527781374738436)) (node (lf 1499305) (lf 7822203197156533583896) (lf 1499305) (lf 1499305)) (node (lf 136904298930391) (lf 136354072559706) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710259417176) (lf 1004418179181199434) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 103914654638221) (lf 783718705078321192) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559201) (lf 100066027552796) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 882780300131205128) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 8559955859918876213260) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 1062940778772611108) (lf 13221601413)) (node (lf 57727112241161) (lf 16913031292) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 7822239238048180518958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960235) (lf 105014500835364) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723147) (lf 3473761) (lf 8707755008982864412714) (lf 5301723147)) (node (lf 7583834159) (lf 105562780467216) (lf 7583834159) (lf 7583834159)) (node (lf 134704470319253) (lf 8855446063959214129210) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1004413779524010034) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429659287) (lf 10939924496) (lf 14429659287) (lf 14429659287)) (node (lf 1116998272919339160) (lf 116558433779736) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 12765696389844702937114) (lf 9150566958536455831630) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615723) (lf 1099000918584492112) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319055) (lf 819750800632234030) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 131951865233436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 1098983321566609416) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 8560036924712169029644) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 882808885621522468) (lf 13355835527)) (node (lf 837765199679471754) (lf 1008923977362178134) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178595473) (lf 8855301942174068244526) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177957) (lf 111063492804644) (lf 16175177957) (lf 16175177957))) (node (node (lf 79724190736521) (lf 3195245) (lf 7969885255928744820796) (lf 79724190736521)) (node (lf 11289920815357227327522) (lf 8265069165716397735952) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 65426781003847) (lf 8265096213702441074752) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 1004411581708681284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573015638421438472) (lf 878301993096364056) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1548349) (lf 8265105198911463276568) (lf 1548349) (lf 1548349)) (node (lf 1843357) (lf 9150593984532266614870) (lf 1843357) (lf 1843357)) (node (lf 2072701) (lf 1098997064119550015) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 1116988376039227438) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 100066832859176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1004410478438940684) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 8560136003903971360780) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 8707628896098669903892) (lf 1204357)) (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 1941707) (lf 9150449844055423057960) (lf 1941707) (lf 1941707)) (node (lf 1908841) (lf 105013292859412) (lf 1908841) (lf 1908841))) (node (node (lf 756688309946753158) (lf 3490127) (lf 1062963868517138468) (lf 756688309946753158)) (node (lf 892941) (lf 6198808649475800924176) (lf 892941) (lf 892941)) (node (lf 120410819158163) (lf 9150548926545760272430) (lf 120410819158163) (lf 120410819158163)) (node (lf 1974385) (lf 860280998456541222) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3375485) (lf 9002956971651933814852) (lf 12013707411)) (node (lf 134153036513428) (lf 92369177608216) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526426882073) (lf 117661971955796) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130743) (lf 1004417079401119814) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 878307490923020316) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730652) (lf 9297915703657241051164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106390194929471083827036192) (lf 134155384815679) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007727) (lf 1062924286098178056) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 9002947938064399990804) (lf 2483101701)) (node (lf 127005875364007) (lf 13825064995) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806795) (lf 9150539916047970631720) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117024664621465828) (lf 1004417076045676564) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3211609) (lf 8707836071577133973542) (lf 1155085)) (node (lf 1071961176664260774) (lf 6862972500923845558288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 131953610063926) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731804368) (lf 1004410480452206634) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182981046451145187332) (lf 756694357259911184) (lf 9003074068540780544074) (lf 10182981046451145187332)) (node (lf 12953510041) (lf 9150368770466037219352) (lf 12953510041) (lf 12953510041)) (node (lf 1117015867454570708) (lf 138553498501216) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130793) (lf 1044946171204460618) (lf 16712130793) (lf 16712130793))) (node (node (lf 12684861581) (lf 864783498371137576) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 909832137216704520) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 801717702841630732) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 891806189405683748) (lf 1006706695)) (node (lf 7046766601) (lf 1008919577168183374) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412305) (lf 9297978763947629002798) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 105015306240036) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3162467) (lf 9002956957358282653738) (lf 9731956871)) (node (lf 925737) (lf 8855301925681393827856) (lf 925737) (lf 925737)) (node (lf 134704738771141) (lf 117660629778496) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315731) (lf 1044957721042681906) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 954870333050617872) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 131951596797976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 9150666037728258162766) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 1044950575089516626) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269903) (lf 878307492130979886) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 8855446047466539712540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 1004384090159480844) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 7305676342096147333132) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541129293831) (lf 3547567) (lf 945859281344233508) (lf 22541129293831)) (node (lf 8633913991695749628042) (lf 1080983770423492698) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353681) (lf 116559910174766) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 122609505796132) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817677) (lf 3441009) (lf 8707773033276978577468) (lf 114909770817677)) (node (lf 16308953267) (lf 8855391997673941401616) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 9298122889031309770816) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980582645) (lf 945863686705791044) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876937) (lf 927848735823216664) (lf 10268876937) (lf 10268876937)) (node (lf 4094124061) (lf 8855446045267516456984) (lf 4094124061) (lf 4094124061)) (node (lf 2072733) (lf 9150666047623862812768) (lf 2072733) (lf 2072733)) (node (lf 14020102025499227619436) (lf 1062977062656868447) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6509830161) (lf 878304194132918326) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 9150404808059149271080) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986815079) (lf 1004413776973873164) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 7969876222341210996748) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 9002956940865608237068) (lf 90117)) (node (lf 15100813469) (lf 981891933365026870) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 8043618178033072422952) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108203214782563847118569510) (lf 972854491702034444) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9740061028098951421958) (lf 3293509) (lf 945863679390810148) (lf 9740061028098951421958)) (node (lf 4093992997) (lf 1117015865977405536) (lf 4093992997) (lf 4093992997)) (node (lf 63228026216531) (lf 136351119769646) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 118753631862820) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155233932) (lf 3277173) (lf 8707836083671761879100) (lf 936836693155233932)) (node (lf 133603213598867) (lf 6420169582758764707864) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 9150593972437638709312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549845) (lf 1044942878508122180) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969714099905612644488) (lf 1008895936929988632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 68723839311901) (lf 6420223628153316507676) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 105012756471820) (lf 778327) (lf 778327)) (node (lf 16980598973) (lf 5460866824533992112136) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335431) (lf 3440925) (lf 7674728321559367811092) (lf 1335431)) (node (lf 1368103) (lf 981890282822516800) (lf 1368103) (lf 1368103)) (node (lf 14027366541) (lf 123156577386536) (lf 14027366541) (lf 14027366541)) (node (lf 108807751488355205487820840) (lf 860280997248581652) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885804043) (lf 3293521) (lf 1098997064119549988) (lf 2885804043)) (node (lf 11068532865973654683660) (lf 6715371526736136437776) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8929188018558074372242) (lf 9298167915131978907694) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161873) (lf 1004411579695415334) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161240211) (lf 3539325) (lf 9002920943954426413126) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 9150341748868272947224) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900407449987498068) (lf 119861129461846) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577650871) (lf 1044957722384859206) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 981891931620196380) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 7822203199355556839452) (lf 516143) (lf 516143)) (node (lf 942181) (lf 105012487553032) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 8707709954294892953608) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 14631329882) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967751) (lf 8855446054063609479208) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621449384) (lf 1044940126843371540) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 86321394720901) (lf 3440987) (lf 7453331375972059414570) (lf 86321394720901)) (node (lf 532527) (lf 8855220860888101011472) (lf 532527) (lf 532527)) (node (lf 134704738771155) (lf 7600923351756606799930) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852679219) (lf 1044940128319766570) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 9002984000946279481426) (lf 3691192343)) (node (lf 2040001) (lf 9297978751853001097240) (lf 2040001) (lf 2040001)) (node (lf 1117015867454554264) (lf 8043735292514105196622) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16712114409) (lf 1004418179583852624) (lf 16712114409) (lf 16712114409))) (node (node (lf 221207) (lf 981891932425502760) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 8265006121918684200988) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1004418174752014344) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 936825693676011532) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 1062942977795899428) (lf 4764917767)) (node (lf 15637749897) (lf 963886881576763476) (lf 15637749897) (lf 15637749897)) (node (lf 1513271052884099088) (lf 9150422825756193669166) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584194667) (lf 122608163455012) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892706439) (lf 3424615) (lf 8707746006181656166450) (lf 13892706439)) (node (lf 7583834153) (lf 117657408552976) (lf 7583834153) (lf 7583834153)) (node (lf 16443416725) (lf 138551351017536) (lf 16443416725) (lf 16443416725)) (node (lf 68727597867123) (lf 1004410481660166204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18143619751945) (lf 1080953530431176720) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109995) (lf 8855364980474223640600) (lf 138001260109995) (lf 138001260109995)) (node (lf 1794261) (lf 9150566961834990714964) (lf 1794261) (lf 1794261)) (node (lf 16980598971) (lf 1098993765584617535) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564815) (lf 954870335063883822) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 95668786282536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564517) (lf 1004393985764278284) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 8707664920497642422284) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 90119) (lf 3424531) (lf 747678904554389524) (lf 90119)) (node (lf 12953329809) (lf 864793393975787578) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 9297996775047603634216) (lf 15772377291) (lf 15772377291)) (node (lf 15638257831) (lf 1044957718492545036) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432581) (lf 3227975) (lf 1098986069003108388) (lf 84122371432581)) (node (lf 7315365931) (lf 1135039060579942512) (lf 7315365931) (lf 7315365931)) (node (lf 102158438002440724053245970) (lf 8855364992568851546158) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 127558314950692) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 3408249) (lf 9002902928456405270596) (lf 1812111379)) (node (lf 2007219) (lf 7822122132363240767512) (lf 2007219) (lf 2007219)) (node (lf 9076798001593970114710) (lf 116562057658446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 1062957271447494724) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 1135014318682636312) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 92369446043676) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827031) (lf 107764958093380) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 8707493781512778776584) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597579) (lf 3408159) (lf 7748524305053594992660) (lf 1597579)) (node (lf 56628540203047) (lf 1080969474624847936) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941701) (lf 7822347321140702724136) (lf 1941701) (lf 1941701)) (node (lf 13282196226605860028456) (lf 882810540257738772) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9597722763) (lf 3277139) (lf 6936741474914936373286) (lf 9597722763)) (node (lf 61026049777679) (lf 7600815242275805528080) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369477) (lf 105565330604086) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 1004421475300212774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46730922074131) (lf 3441023) (lf 9002956972751445442630) (lf 46730922074131)) (node (lf 100617327796375) (lf 7084333434206809341976) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 138552827412566) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528306077785) (lf 1099000917913403462) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478020865789331144716) (lf 1080971123422527516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 9150368772665060474908) (lf 1564847) (lf 1564847)) (node (lf 843811) (lf 860280996443275272) (lf 843811) (lf 843811)) (node (lf 2105535) (lf 8707836055084459556872) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 882796790993436708) (lf 10000343173)) (node (lf 57727112241189) (lf 16107724912) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 9298239969427482083368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255266891) (lf 1062972117538930708) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3375457) (lf 8707709972986590625834) (lf 1171471)) (node (lf 3154452497) (lf 8855256889685120040976) (lf 3154452497) (lf 3154452497)) (node (lf 14295916693) (lf 123157785346106) (lf 14295916693) (lf 14295916693)) (node (lf 7718199347) (lf 1099000916034355242) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893331) (lf 878304191582781456) (lf 10268893331) (lf 10268893331)) (node (lf 12953395353) (lf 8265006119719660945432) (lf 12953395353) (lf 12953395353)) (node (lf 67626072694811) (lf 8265105228598277226574) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712016089) (lf 1044957723055947856) (lf 16712016089) (lf 16712016089))) (node (node (lf 86441664369572614215221262) (lf 1116999921246863400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221260487139394) (lf 117658213859356) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990819) (lf 1062954524547579912) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1062926485121433612) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 1044932977064558628) (lf 11208302727)) (node (lf 7181131819) (lf 1080980471888609364) (lf 7181131819) (lf 7181131819)) (node (lf 14027448465) (lf 7822284274044454305838) (lf 14027448465) (lf 14027448465)) (node (lf 139104396091627) (lf 108864469516324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361882121) (lf 3211625) (lf 8560172059089269456956) (lf 44531361882121)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 8855365002464456196160) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724918087124272316500) (lf 1062954528037240892) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330573015638421454868) (lf 878294296514854936) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9224227824150620029082) (lf 8265096191712208519192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843413) (lf 8265123247394833252438) (lf 1843413) (lf 1843413)) (node (lf 16846250171) (lf 1044957723592818776) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830105) (lf 1008901980485607470) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442498) (lf 8855220874082240544808) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 860290892316508172) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 7674692288364302270476) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 1062930883167944724) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1008913531397734458) (lf 303139) (lf 303139)) (node (lf 1663173) (lf 8043645199630836695080) (lf 1663173) (lf 1663173)) (node (lf 16577781927) (lf 1098983321835044876) (lf 16577781927) (lf 16577781927))) (node (node (lf 684626317392527492) (lf 3244363) (lf 1062960569982205988) (lf 684626317392527492)) (node (lf 892965) (lf 83572547584016) (lf 892965) (lf 892965)) (node (lf 133605092925651) (lf 9298113871936450363438) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911023) (lf 134153237332004) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 9002947964452679057476) (lf 82814444134824463330082835)) (node (lf 2007229) (lf 6715371531134182948888) (lf 2007229) (lf 2007229)) (node (lf 48934106603545) (lf 131955220676686) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130803) (lf 1099000917779185732) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 8264898035527627112476) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738332016672) (lf 118760074371160) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 9445872513900345131196) (lf 846751500763168776) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3178789) (lf 7748569341049868779540) (lf 1089541)) (node (lf 96218610196615) (lf 1135012670153392192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062963874826322060) (lf 9298086847040151207976) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132506789388457) (lf 1004411578487455764) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3408215) (lf 8707800042780114944038) (lf 11476787339)) (node (lf 131403384971407) (lf 9150341744470226436112) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 9298023804341949300790) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1099000915765919782) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981046451145187346) (lf 878285499884830736) (lf 9002947967751213940810) (lf 10182981046451145187346)) (node (lf 1499289) (lf 7895990173451506008088) (lf 1499289) (lf 1499289)) (node (lf 123709622509721) (lf 138553095848026) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872528070710125199448) (lf 972888576562495562) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 103914386137229) (lf 878301994170105896) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 7084387479601361141788) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 1004410478170505224) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 1098969576328445988) (lf 13221666949)) (node (lf 2751766537) (lf 954876383787122766) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092016033906830) (lf 8264961095818015064110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846266603) (lf 122606686879780) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723143) (lf 3490145) (lf 7969903260431649685546) (lf 5301723143)) (node (lf 7583686673) (lf 7822284257551779889168) (lf 7583686673) (lf 7583686673)) (node (lf 14564368581) (lf 9150666026733141884986) (lf 14564368581) (lf 14564368581)) (node (lf 16443662515) (lf 1004417078058942514) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 13087408144) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 117657945423896) (lf 1531963) (lf 1531963)) (node (lf 14698569931) (lf 9298140911126400680014) (lf 14698569931) (lf 14698569931)) (node (lf 8389615707) (lf 972892981051457618) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 878301994572759086) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 138548935098396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 1099000913752653832) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 8707610877302113878028) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 891816085010481188) (lf 11208417415)) (node (lf 1053944579064422562) (lf 1080981571400237142) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079633) (lf 9150449847353957941294) (lf 16175079633) (lf 16175079633)) (node (lf 16980517101) (lf 111057050353700) (lf 16980517101) (lf 16980517101))) (node (node (lf 114908697059465) (lf 3244397) (lf 8707755018878469062716) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 8855364976076177129488) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 47834326425623) (lf 9298113881832055013440) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 909834883244310596) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122774184073) (lf 878304192119652376) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575931) (lf 9150548914451132366872) (lf 4362575931) (lf 4362575931)) (node (lf 2072789) (lf 9298167937122211463254) (lf 2072789) (lf 2072789)) (node (lf 68727732084845) (lf 1098997069152944216) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214797329) (lf 1116999921649516590) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 7822239234749645635624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008067021611204) (lf 891789698409218060) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3285391) (lf 8707709956493916209164) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 9002776801278559600660) (lf 1335429)) (node (lf 1368227) (lf 13087801408) (lf 1368227) (lf 1368227)) (node (lf 1663117) (lf 9298023796645367906344) (lf 1663117) (lf 1663117)) (node (lf 66527500754985) (lf 81370236092436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 756688309946753156) (lf 3178833) (lf 1062964968028782628) (lf 756688309946753156)) (node (lf 4093943821) (lf 6420169578360718196752) (lf 4093943821) (lf 4093943821)) (node (lf 133605361377491) (lf 9150566940944269787182) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584211049) (lf 1004396186532397094) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161191059) (lf 3391869) (lf 8707836088069808390212) (lf 14161191059)) (node (lf 1499191) (lf 7600815246673852039192) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 119860995244116) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880279) (lf 945864779774967878) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 13087506460) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 6715398554930970476572) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 630578720997998600) (lf 15101272273) (lf 15101272273)) (node (lf 1007711) (lf 8707610875103090622472) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 7969939277134040809492) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 13826023502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806791) (lf 9298113868637915480104) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150666052579048063144) (lf 945860935041040404) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1946296333) (lf 3227993) (lf 8707908129171172032550) (lf 1946296333)) (node (lf 1071961176664260750) (lf 7084333429808762830864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 136351656640566) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011597586640) (lf 1004411579963850794) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10537345173) (lf 756683906732064784) (lf 9002956978249003581520) (lf 10537345173)) (node (lf 16711688375) (lf 9297942723055982067736) (lf 16711688375) (lf 16711688375)) (node (lf 1008925627905638552) (lf 136355548954736) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141303956283625) (lf 1044957722653294666) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6936696433977169445004) (lf 11274616867) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 105563585773596) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 909801897895477256) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 846753699786424332) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 909820588183601188) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 1008919579315667022) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 62127843434513) (lf 7084387489496965791790) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 122607492284452) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3195235) (lf 8707836073776157229098) (lf 11745239183)) (node (lf 532497) (lf 9150449830861283524624) (lf 532497) (lf 532497)) (node (lf 119311307415701) (lf 119859653066816) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 1062972119552196658) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 136349643374616) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 8265105231896812109908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 1044950569250971730) (lf 8255266875) (lf 8255266875))) (node (node (lf 1826971) (lf 11678277678) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 9150666010240467468316) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 105012755988492) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 7969759128750899150860) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 972880879511109668) (lf 22541666230281)) (node (lf 352293) (lf 1117012567442522202) (lf 352293) (lf 352293)) (node (lf 1080987069898670224) (lf 117659421818926) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211023) (lf 115461539381284) (lf 7584211023) (lf 7584211023))) (node (node (lf 114909770817673) (lf 3457393) (lf 7969930291925018607676) (lf 114909770817673)) (node (lf 12550824083) (lf 8855419019271705673744) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 8265123235300205346880) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 945863680263340100) (lf 16712114405) (lf 16712114405))) (node (node (lf 119307280490633) (lf 954870333587488792) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107771) (lf 9150593950447406153752) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266031145116) (lf 9298240000213807661152) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 14020102025499227619388) (lf 1062977070374420584) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6510092321) (lf 13087719478) (lf 6510092321) (lf 6510092321)) (node (lf 58829174300683) (lf 9297978760649094119464) (lf 58829174300683) (lf 58829174300683)) (node (lf 7047274567) (lf 1004417075508805644) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 8560172032700990390284) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3440907) (lf 8707836057283482812428) (lf 155653)) (node (lf 10805780625) (lf 1008913531129298998) (lf 10805780625) (lf 10805780625)) (node (lf 14698537163) (lf 8264979106917989695528) (lf 14698537163) (lf 14698537163)) (node (lf 16040927463) (lf 1004421473555382284) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740061028098951421956) (lf 3342661) (lf 972885277557686308) (lf 9740061028098951421956)) (node (lf 2885984269) (lf 1135030262339436640) (lf 2885984269) (lf 2885984269)) (node (lf 50033618214931) (lf 138550143057966) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 122610042732580) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233928) (lf 3309941) (lf 8707908141265799938108) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 6715317487938654404632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 9298167925027583557696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 1044942872669577284) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 6715371533333206204444) (lf 8389107741) (lf 8389107741)) (node (lf 778319) (lf 122605479125012) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 630578717038575624) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597575) (lf 3490077) (lf 7748515297854340235284) (lf 1597575)) (node (lf 30239724216359) (lf 981891934036115520) (lf 30239724216359) (lf 30239724216359)) (node (lf 1941713) (lf 131952670539816) (lf 1941713) (lf 1941713)) (node (lf 13282160193960349040680) (lf 801722103908155412) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033287691) (lf 3342673) (lf 1062977062656868388) (lf 5033287691)) (node (lf 1433647) (lf 6862945479326081286160) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 9298276001523035996206) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991999184976) (lf 1004413778718703654) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161436819) (lf 3359103) (lf 8707800060372300988486) (lf 14161436819)) (node (lf 12282388647) (lf 9297915701458217795608) (lf 12282388647) (lf 12282388647)) (node (lf 12691792317210438565912) (lf 123159664394326) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2039929) (lf 1062958370959122502) (lf 2039929) (lf 2039929))) (node (node (lf 10477894764999764770828) (lf 1008895937198424092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581247) (lf 8043564128240474112028) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 74773166325768) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 7969876220142187741192) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 765703198936973348) (lf 4630683653)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 9150593959243499175976) (lf 131405532717255) (lf 131405532717255)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3490139) (lf 7674692304856976687146) (lf 9731940485)) (node (lf 385041) (lf 9150368766067990708240) (lf 385041) (lf 385041)) (node (lf 119311307530389) (lf 7822284280641524072506) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896979) (lf 1044957720505810986) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838675991) (lf 837748699420712976) (lf 9003074072938827055186) (lf 5838675991)) (node (lf 1384601) (lf 7822257240352062128152) (lf 1384601) (lf 1384601)) (node (lf 1794139) (lf 8265096221399022469198) (lf 1794139) (lf 1794139)) (node (lf 16712114393) (lf 972891875097378896) (lf 16712114393) (lf 16712114393))) (node (node (lf 778267) (lf 1008913530189774888) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 8855301932278463594524) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1004421473286946824) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 945832893064970252) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 1098971775351734308) (lf 4765048839)) (node (lf 127554691580040) (lf 981901277938794580) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513271053890756624) (lf 9297996778346138517550) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389501035) (lf 107764957872164) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892968591) (lf 3506535) (lf 9002947954557074407474) (lf 13892968591)) (node (lf 7583637521) (lf 119856431841296) (lf 7583637521) (lf 7583637521)) (node (lf 134704470204565) (lf 7822347334334842257472) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867109) (lf 1004411581171810364) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48929945329673) (lf 1080971122617221136) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001260044443) (lf 9298086838244058185752) (lf 138001260044443) (lf 138001260044443)) (node (lf 14698586269) (lf 8855446078252865290324) (lf 14698586269) (lf 14698586269)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826959) (lf 963877534318641198) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 7600842277067709333544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 860280996711710732) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 7231970430594467725324) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155655) (lf 3490067) (lf 765693303332306964) (lf 155655)) (node (lf 15100813457) (lf 13087752250) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 105564391079976) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 1062926485121654796) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454789) (lf 3293511) (lf 972886377069330468) (lf 92918464454789)) (node (lf 7315218445) (lf 6198790635077291409424) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020455122562727954) (lf 8043735274921919152174) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 129755190755364) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3424633) (lf 9002920942854914785348) (lf 3422724115)) (node (lf 12685041813) (lf 8264843990133075312664) (lf 12685041813) (lf 12685041813)) (node (lf 1777753) (lf 117661569302606) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 1062972120760156228) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644171) (lf 756694358065217564) (lf 3959644171) (lf 3959644171)) (node (lf 12685107357) (lf 7600815248872875294748) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 122608834625599) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 666607514057605128) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3440927) (lf 9002902902068126203924) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613965) (lf 8265069178910537269288) (lf 1613965) (lf 1613965)) (node (lf 136905372803303) (lf 882786897200971796) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403029131) (lf 3293523) (lf 8707709970787567370278) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 7822176171160722800656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610195) (lf 7822284278442500816950) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419347153) (lf 1044957720237375526) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15944596496389) (lf 3506559) (lf 9002983994349209714758) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 95667712540696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 123159932829786) (lf 136903762043093) (lf 136903762043093)) (node (lf 113643749955258445950943320) (lf 1004417079669555274) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478020867438799912972) (lf 1116999920441557020) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1581121) (lf 9297942725255005323292) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1004400582565707784) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 8707908112678497615880) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 936839987327189028) (lf 13221568645)) (node (lf 2751782921) (lf 16644595832) (lf 2751782921) (lf 2751782921)) (node (lf 8191291231262545068174) (lf 9298275998224501112872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 1098983322371915796) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3408225) (lf 9002893906963499352106) (lf 3154255887)) (node (lf 7583686697) (lf 7084387473004291375120) (lf 7583686697) (lf 7583686697)) (node (lf 134704470319301) (lf 131953878499386) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1004410480989077554) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 864780748316999696) (lf 10268893319) (lf 10268893319)) (node (lf 16711688361) (lf 8855301930079440338968) (lf 16711688361) (lf 16711688361)) (node (lf 12765570287405265141786) (lf 9150548944137946316878) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9445854497302812360920) (lf 1062972121565462608) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319067) (lf 1134999476013858856) (lf 1319067) (lf 1319067)) (node (lf 1459212463387459588) (lf 119857237147676) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1597603) (lf 1062924286098661384) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 1098955282677268492) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1062947375842476068) (lf 13355786375)) (node (lf 102816082649227) (lf 981902379597906006) (lf 102816082649227) (lf 102816082649227)) (node (lf 132506252353743) (lf 8043645202929371578414) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177963) (lf 108858027065380) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 3309929) (lf 8707746011679214305340) (lf 5435957261)) (node (lf 32439284424723) (lf 138548129792016) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426915254355) (lf 9298086860234290741312) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936101522781798484) (lf 1062952873400983612) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573011789929414664) (lf 783715955561054232) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150619963546) (lf 8855392002071987912728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386005) (lf 9150566962934502342742) (lf 16980386005) (lf 16980386005)) (node (lf 16846119099) (lf 1062968266563772504) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 1008913530592428078) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 9150368779262130241576) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443613413) (lf 882810539720867852) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 7748479264659274694668) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 1098959680723779604) (lf 1106053)) (node (lf 319523) (lf 1080971125435793466) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 8265006128515753967656) (lf 15906463941) (lf 15906463941)) (node (lf 15503777959) (lf 1098955282677751820) (lf 15503777959) (lf 15503777959))) (node (node (lf 756683911430455428) (lf 3260747) (lf 972891874627551268) (lf 756683911430455428)) (node (lf 499725) (lf 8855121781696298680336) (lf 499725) (lf 499725)) (node (lf 118211795902611) (lf 8043744282121173909550) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040714415) (lf 134148203995172) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3187075) (lf 7969939303522319876164) (lf 10134659219)) (node (lf 2007189) (lf 6862945483724127797272) (lf 2007189) (lf 2007189)) (node (lf 66526963769431) (lf 136353267253326) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 878304192388087836) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 8855193845887406506012) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450662432) (lf 127558314950719) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056863) (lf 945830694041714696) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3195173) (lf 8560226080294565445652) (lf 872488965)) (node (lf 127005338443943) (lf 1135012667535679552) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 8043735271623384268840) (lf 1695823) (lf 1695823)) (node (lf 136904835899561) (lf 909808494965243924) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3424599) (lf 9002947947960004640806) (lf 11476885643)) (node (lf 131403384938639) (lf 9297915697060171284496) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 117659958689846) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 1004400584847409194) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981044251920580612) (lf 734172510832263184) (lf 9002956974950468698186) (lf 10182981044251920580612)) (node (lf 2039991) (lf 8264925054926368129048) (lf 2039991) (lf 2039991)) (node (lf 136903762043033) (lf 131956428636256) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554793) (lf 1004421477716131914) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312397) (lf 837761900606865448) (lf 10537312397) (lf 10537312397)) (node (lf 1153027620231151776) (lf 102265050841116) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 891817738707189768) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 747674506507878412) (lf 2023647) (lf 2023647)))) (node (node (node (lf 882786900221427845) (lf 3309875) (lf 846770192460890148) (lf 882786900221427845)) (node (lf 7046766629) (lf 963883583041880142) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 8855256906177794457646) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 105014769303588) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3514795) (lf 7969930282029413957674) (lf 5301985295)) (node (lf 532521) (lf 8043645186436697161744) (lf 532521) (lf 532521)) (node (lf 16443449557) (lf 113262583201856) (lf 16443449557) (lf 16443449557)) (node (lf 16577880275) (lf 1004418177570586674) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 927831143100301328) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 119856968712216) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846119123) (lf 9150593980134220103758) (lf 16846119123) (lf 16846119123)) (node (lf 8389615675) (lf 972892974609006674) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 878304193596047406) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 8043708243428550230044) (lf 14295801989) (lf 14295801989)) (node (lf 7852597349) (lf 860268902083624972) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 6936741460621285212172) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 909830483788398628) (lf 13356032135)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101206673) (lf 9298023799943902789678) (lf 15101206673) (lf 15101206673)) (node (lf 16980484325) (lf 122609103093796) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520417976457) (lf 3285391) (lf 9002902924058358759484) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 9150512881256066826256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038939215151126) (lf 8265105220901695832128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662549) (lf 1004413780731969604) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893321) (lf 10200834072) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 8265123213309972791320) (lf 35738222026781) (lf 35738222026781)) (node (lf 1745053) (lf 9150666042126304673878) (lf 1745053) (lf 1745053)) (node (lf 70926889558125) (lf 1099000919121363032) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362346521) (lf 1135002774548742190) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 8264961092519480180776) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1004411577950584844) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 9002857861673805905932) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 8707709960891962720276) (lf 1597573)) (node (lf 1400995) (lf 954868685058244672) (lf 1400995) (lf 1400995)) (node (lf 15906463885) (lf 113260972589096) (lf 15906463885) (lf 15906463885)) (node (lf 66528037642341) (lf 122605478903828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3211601) (lf 1098993765584617508) (lf 1138699)) (node (lf 7315365925) (lf 7084252365015470014480) (lf 7315365925) (lf 7315365925)) (node (lf 133605092909203) (lf 9298140893534214635566) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695761) (lf 1004400584578973734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 3416479) (lf 9002983993249698086980) (lf 12013723795)) (node (lf 65424633258023) (lf 7822176175558769311768) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 123159530176596) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880247) (lf 1004418178912763974) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 927848736091652124) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 6862972507520915324956) (lf 532543) (lf 532543)) (node (lf 15101206689) (lf 1004379691844468744) (lf 15101206689) (lf 15101206689)) (node (lf 974943) (lf 6936741458422261956616) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 9002956945263654748180) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 14228676692) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 8265105207707556298792) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080992019110461608) (lf 945837291984273428) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887580933094851559428) (lf 3277145) (lf 9003056034351061729318) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 95667175669776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 138550679928886) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 909820589593149482) (lf 1990771) (lf 1990771))) (node (node (lf 14295441557) (lf 878294295977984016) (lf 8707836094666878156880) (lf 14295441557)) (node (lf 16711606425) (lf 7822239225953552613400) (lf 16711606425) (lf 16711606425)) (node (lf 9150593986187843240088) (lf 138554572243056) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 141303956283609) (lf 1062960569982378058) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270363) (lf 13087604776) (lf 270363) (lf 270363)) (node (lf 614467) (lf 7600923335263932383260) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1004413776705437704) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 882782497342259212) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 936842186350477348) (lf 4764803079)) (node (lf 11342766217) (lf 1080977171206242382) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192721) (lf 102266258800686) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250155) (lf 103358321360932) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3260771) (lf 8707908131370195288106) (lf 13892722831)) (node (lf 925761) (lf 9298023783451228373008) (lf 925761) (lf 925761)) (node (lf 134704738771093) (lf 123158187999296) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026202252887867526) (lf 981891930814890000) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 138548666662936) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101288661) (lf 9150548947436481200212) (lf 15101288661) (lf 15101288661)) (node (lf 8255135803) (lf 1044957723190165586) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 13087653934) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 6715398561528040243240) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 76972189581324) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 8560054939110678544396) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 1044938474622779428) (lf 9739988966106397196292)) (node (lf 499755) (lf 1135026965952036954) (lf 499755) (lf 499755)) (node (lf 1728595) (lf 119858445107246) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 115455096930340) (lf 7584210991) (lf 7584210991))) (node (node (lf 720655664502898824) (lf 3482023) (lf 8707800054874742849596) (lf 720655664502898824)) (node (lf 16308986035) (lf 9150593946049359642640) (lf 16308986035) (lf 16308986035)) (node (lf 135804250415255) (lf 8855419045659984740416) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114389) (lf 1004418178778546244) (lf 16712114389) (lf 16712114389))) (node (node (lf 14563877013) (lf 963859940656201752) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860061) (lf 9298167903037351002136) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227553852) (lf 1099005865245966440) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10805813401) (lf 927848737836482614) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519692063694914) (lf 7084387486198430908456) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7047274535) (lf 945860934504169484) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8707745985290935238668) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 8707908114877520871436) (lf 286725)) (node (lf 12953329817) (lf 1080971125167358006) (lf 12953329817) (lf 12953329817)) (node (lf 15772278987) (lf 8855274917277769089064) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 1044940126306500620) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432583) (lf 3162439) (lf 1044942872669356068) (lf 84122371432583)) (node (lf 7315218469) (lf 1135030264486920288) (lf 7315218469) (lf 7315218469)) (node (lf 63228026183699) (lf 7822347324439237607470) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194343) (lf 127556167467044) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155217544) (lf 3252619) (lf 9003074060844199149628) (lf 936836693155217544)) (node (lf 1548467) (lf 7084252369413516525592) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 9150666030031676768320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040563618513108) (lf 1044957722250641476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946378259) (lf 1080971123154092056) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 6862945485923151052828) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 14965792804) (lf 1843423) (lf 1843423)) (node (lf 17249050861) (lf 6936606350433440595976) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1204363) (lf 3522845) (lf 7969876226739257507860) (lf 1204363)) (node (lf 30239321546759) (lf 1008911880586788928) (lf 30239321546759) (lf 30239321546759)) (node (lf 1712269) (lf 136350717116456) (lf 1712269) (lf 1712269)) (node (lf 13282196222757368004648) (lf 1004400583371014164) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5033517067) (lf 3162451) (lf 1099005860212703268) (lf 5033517067)) (node (lf 3154468903) (lf 7084306408210998558736) (lf 3154468903) (lf 3154468903)) (node (lf 8929206034056095482002) (lf 7084387493895012302902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 1004417077253636134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 9002947965552190685254) (lf 7748434236364146507923)) (node (lf 12282290327) (lf 6715398552731947221016) (lf 12282290327) (lf 12282290327)) (node (lf 12691900403601495457816) (lf 131955757547606) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 66528440393833) (lf 1062972120894373958) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478020867438799962132) (lf 1008913529384468508) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564859) (lf 8264925057125391384604) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 122604673597448) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 8707745983091911983112) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3506473) (lf 801731996492808228) (lf 4630814725)) (node (lf 2751782949) (lf 15033983072) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 9298167911833444024360) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742795) (lf 1044957719029415956) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3539291) (lf 7969840210036866383914) (lf 10537279629)) (node (lf 925743) (lf 6863008529720864587792) (lf 925743) (lf 925743)) (node (lf 14295916741) (lf 8265006138411358617658) (lf 14295916741) (lf 14295916741)) (node (lf 8255332435) (lf 1062954526829281322) (lf 8255332435) (lf 8255332435))) (node (node (lf 3691175955) (lf 837759150552727568) (lf 9003074076237361938520) (lf 3691175955)) (node (lf 2039977) (lf 8855274908481676066840) (lf 2039977) (lf 2039977)) (node (lf 67626072694859) (lf 8855392031758801862734) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185305) (lf 1004421478118785104) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 778263) (lf 1080956280485314600) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 9298023790048298139676) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1044909887320743944) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 972854491231846412) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 846774590507466788) (lf 9597689991)) (node (lf 1400875) (lf 981901280086278228) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 105564793733166) (lf 15101206735) (lf 15101206735)) (node (lf 8389533805) (lf 107758515421220) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 3539303) (lf 7305793462074738245692) (lf 1187857)) (node (lf 7583834129) (lf 123154966773776) (lf 7583834129) (lf 7583834129)) (node (lf 9002984002601856041108) (lf 8043708263219759530048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867093) (lf 945859282216828988) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330320810210796666888) (lf 1135014318145765392) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 7896161310237346398232) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2072795) (lf 9150593983432754987092) (lf 2072795) (lf 2072795)) (node (lf 16846315707) (lf 1099000918718709842) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627507527822) (lf 981891932828155950) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 7822203205952626606120) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1004396184787566604) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 7305757406889440149516) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 882786895388770324) (lf 155659)) (node (lf 15101075617) (lf 927848738104918074) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 7600923341861002149928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 1062926485121916940) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 3162443) (lf 1062958370958917668) (lf 92919001391241)) (node (lf 499749) (lf 6420151563962208682000) (lf 499749) (lf 499749)) (node (lf 102158438020456222074355730) (lf 8265096203806836424750) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 129749620613156) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3449251) (lf 8560226106682844512324) (lf 5570207763)) (node (lf 16443138197) (lf 8855139800492854706200) (lf 16443138197) (lf 16443138197)) (node (lf 53332287348821) (lf 119860592590926) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 1098986074036666436) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 878294296783290396) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 7822176177757792567324) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 122609640030271) (lf 1843297) (lf 1843297)) (node (lf 16980549821) (lf 765686706262540296) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597587) (lf 3490079) (lf 7748542319452104507412) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1116999922857476160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 8855364989270316662824) (lf 15906414733) (lf 15906414733)) (node (lf 132506789404841) (lf 1004410478975811604) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3342675) (lf 8560172046994641551398) (lf 11476770955)) (node (lf 96218744414351) (lf 8264898028930557345808) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 8043645207327418089526) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419314385) (lf 1062954526560845862) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46731190542357) (lf 3539327) (lf 8707908146763358076998) (lf 46731190542357)) (node (lf 1581239) (lf 7600842268271616311320) (lf 1581239) (lf 1581239)) (node (lf 119311441764505) (lf 131956025983066) (lf 119311441764505) (lf 119311441764505)) (node (lf 13872528070710259515480) (lf 945866978798223434) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 103914386186381) (lf 1135014318951071772) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601568) (lf 7084369465202851627036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 1004406080123928584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 666609713080860684) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 972868784883023908) (lf 10000375941)) (node (lf 7046766631) (lf 16912769148) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297806) (lf 100067235512366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 109412288176133265261412394) (lf 1099000914557960212) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5301739535) (lf 3440993) (lf 7969885246033140170794) (lf 5301739535)) (node (lf 4362461201) (lf 7600896307069098344464) (lf 4362461201) (lf 4362461201)) (node (lf 117112149942421) (lf 8265105217603160948794) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 1004411580500721714) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175639) (lf 878307490117713936) (lf 12282175639) (lf 12282175639)) (node (lf 16711688345) (lf 113259898847256) (lf 16711688345) (lf 16711688345)) (node (lf 12765696389844703002650) (lf 8265123242996786741326) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056315) (lf 1098992666072973375) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 1135014319756378152) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 123155772080156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8929278100447367282850) (lf 1062972116733624328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 6936723446222775697420) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 1098976173398310948) (lf 11208351879)) (node (lf 129205167055019) (lf 1008923975214694486) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085573265) (lf 8265006131814288850990) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091621) (lf 122608834625572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435957257) (lf 3441003) (lf 9002893916859104002108) (lf 5435957257)) (node (lf 63225878470707) (lf 7896134284241535614992) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106488855) (lf 8043735284817523802176) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250566740) (lf 891820484734795844) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330573015638421454856) (lf 878297595049787416) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9224227823600260169882) (lf 9150539907251877609496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072801) (lf 8855446079352376918102) (lf 2072801) (lf 2072801)) (node (lf 9298289549712696230074) (lf 1062972122102333528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346525) (lf 1080971124630487086) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 9297942731852075089960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676933) (lf 882782499154460684) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 7969840193544191967244) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 8560036929110215540756) (lf 1138821)) (node (lf 352291) (lf 1135014320964337722) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 8855301938875533361192) (lf 13624713357) (lf 13624713357)) (node (lf 9076870068535266164902) (lf 1099000914021089292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756688309476966532) (lf 3359055) (lf 1044949469739221028) (lf 756688309476966532)) (node (lf 892989) (lf 9297843639466133225488) (lf 892989) (lf 892989)) (node (lf 133605361361107) (lf 8265105211006091182126) (lf 133605361361107) (lf 133605361361107)) (node (lf 8855513644349823500462) (lf 134155384815652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 3219847) (lf 8707809066472044118084) (lf 10403094675)) (node (lf 16443220117) (lf 7084306412609045069848) (lf 16443220117) (lf 16443220117)) (node (lf 53332287348761) (lf 138552290541646) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 864780749122306076) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 9150341751067296202780) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450596896) (lf 127556167467103) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007735) (lf 972852292208590856) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 8707800032884510294036) (lf 1409359877)) (node (lf 100617059360903) (lf 1135014321366990912) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 8855392010868080934952) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803241) (lf 1004413777510744084) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 3490135) (lf 8560262118987189125158) (lf 13624500363)) (node (lf 855780147877691534) (lf 6715398548333900709904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 123157516910646) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837136) (lf 882810541734133802) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046450943836164) (lf 756683904920084496) (lf 9002983996548232970314) (lf 10182981046450943836164)) (node (lf 12953510057) (lf 8855220865286147522584) (lf 12953510057) (lf 12953510057)) (node (lf 136904298930329) (lf 136354475212896) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456473) (lf 1044946177043005514) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12684861589) (lf 878304193193394216) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 7822257242551085383708) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1004411577682149384) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 765688905285795852) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3326259) (lf 882798990016725028) (lf 1105927)) (node (lf 57727112224777) (lf 981897981551394894) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 9150404811357684154414) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 122606955348004) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 3539297) (lf 8707800044979138199594) (lf 9731956875)) (node (lf 335889) (lf 8265006115321614434320) (lf 335889) (lf 335889)) (node (lf 14564368533) (lf 116561118134336) (lf 14564368533) (lf 14564368533)) (node (lf 16577880243) (lf 1004421476105519154) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 123155503644696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119115) (lf 9298167932724164952142) (lf 16846119115) (lf 16846119115)) (node (lf 8255332443) (lf 1004421478253002834) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269911) (lf 864786796906020910) (lf 1269911) (lf 1269911)) (node (lf 125908377182341) (lf 8265105201110486532124) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 666609717040283660) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 7231889365801174908940) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3522881) (lf 936852081955274788) (lf 1122313)) (node (lf 1053944578863022218) (lf 1008926176385433690) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174948497) (lf 113261375242286) (lf 16174948497) (lf 16174948497)) (node (lf 1135039063399416036) (lf 114362027737124) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697043081) (lf 3375473) (lf 7969903270327254335548) (lf 114908697043081)) (node (lf 12550856883) (lf 8265096187314162008080) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215052822) (lf 8855401031261475225664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 1004417079266902084) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88520954912905) (lf 13087473688) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311931) (lf 9150566928849641881624) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980287645) (lf 9150593986731289870426) (lf 16980287645) (lf 16980287645)) (node (lf 68727329366077) (lf 1062977068226936936) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830169) (lf 1135014320159031342) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 8855256902879259574312) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944167) (lf 909804096918732812) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 7674728317161321299980) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 9002857866071852417044) (lf 1138823)) (node (lf 1466531) (lf 954870336271843392) (lf 1466531) (lf 1466531)) (node (lf 1712325) (lf 116559507521576) (lf 1712325) (lf 1712325)) (node (lf 66528037642281) (lf 747678908379611156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 3244369) (lf 1044953867785797668) (lf 2885787659)) (node (lf 7315169293) (lf 85771570872336) (lf 7315169293) (lf 7315169293)) (node (lf 8929206034056162730178) (lf 8855446057362144362542) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584194665) (lf 1004406082137194534) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161207443) (lf 3441021) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 8264898033328603856920) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865689) (lf 131955623329876) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 1004421477447696454) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 954870333855924252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 7084333436405832597532) (lf 516155) (lf 516155)) (node (lf 9445746397715736690848) (lf 860268901815189512) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 909407) (lf 8707628889501600137224) (lf 909407) (lf 909407)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 8707836061681529323540) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 14362894422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 8855401018067335692328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020816129425576) (lf 1004418175557320724) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720907) (lf 3359067) (lf 7231970447087142141994) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 7822203192758487072784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564368595) (lf 8855446061760190873654) (lf 14564368595) (lf 14564368595)) (node (lf 7986913395) (lf 1004418177033715754) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822122132367603810436) (lf 783715955024183312) (lf 9002983999846767853648) (lf 7822122132367603810436)) (node (lf 1581225) (lf 8043600154838469885976) (lf 1581225) (lf 1581225)) (node (lf 1117012018962530456) (lf 138555109113976) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 17249018101) (lf 1098989367538040895) (lf 17249018101) (lf 17249018101))) (node (node (lf 270359) (lf 927848736896958504) (lf 270359) (lf 270359)) (node (lf 680003) (lf 7822284264148849655836) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 936853734980976648) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 891789696731217932) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 972870983906312228) (lf 2617368583)) (node (lf 15637749927) (lf 1080977173353726030) (lf 15637749927) (lf 15637749927)) (node (lf 1513271053890756686) (lf 7822257252446690033710) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15772246187) (lf 105015977410596) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3309923) (lf 8707709977384637136946) (lf 11745222795)) (node (lf 925713) (lf 113259361976336) (lf 925713) (lf 925713)) (node (lf 16443416773) (lf 131954281152576) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056519836713138) (lf 882810542942093372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 1008895936393117712) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 7822347312344609701912) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843419) (lf 8265123246295321624660) (lf 1843419) (lf 1843419)) (node (lf 16980599027) (lf 1062964968028889170) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 927848737299611694) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 6862972514117985091624) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 122604942032908) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 8707628891700623392780) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740061023700435124228) (lf 3227973) (lf 1062952873400696868) (lf 9740061023700435124228)) (node (lf 352269) (lf 1080987066810892384) (lf 352269) (lf 352269)) (node (lf 50033618231379) (lf 123156980039726) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960527) (lf 122609640030244) (lf 7449960527) (lf 7449960527))) (node (node (lf 7674566190327676371080) (lf 3178869) (lf 8707809062073997606972) (lf 7674566190327676371080)) (node (lf 102816619585683) (lf 9150666003643397701648) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 9298140903429819285568) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 972885278027612228) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10805780617) (lf 963877532842246168) (lf 10805780617) (lf 10805780617)) (node (lf 4362575901) (lf 9150666008041444212760) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 9298276037806919712880) (lf 794719) (lf 794719)) (node (lf 14020102025498824900668) (lf 1099005867393450088) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10805813393) (lf 954870335600754742) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 102265856147496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798631) (lf 945832893937762316) (lf 7986798631) (lf 7986798631)) (node (lf 3227913) (lf 7969885229540465754124) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p32494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ee0fd903aa4230e9c90843d987820f628fcc21b23f1476e2c591daa407087490151f1874e47c28ffc3c723fd46de30a91b6a403082c8e851bf8dba46fa8bec3b922f920460368810a3330eec8cc51678756459a15cc3ab05710afe1d582be88a716342294271843a09c213ac21d04e909ce10e8272881f0f14207444d8b1a1132225c58d089511462c68450865b0ea4196449f878e127a1b7c3a706dd0da61d3836886cf0e9c1b3424184360902121c21b048509de10e8276894f0f1c25344a1878e128211dc21b04750fc61e183f08a17162c28545098b161422283c58b0a0d0c1610f830484f3087413c43ef87860fba1f5c3c307d50fb61e183ec894b0f1c25245038b16140a282c58b0a09455634491548ab716242ad43f387860fca8fbc3c723ed47a610e91e88b9b1734900439584020e528bbc58b22ed1ad610d86b4a47701bc11f523982d648de4678819921e206215dc23b0482183c15d482b9056072a91ac04507a148ce09b91d907a148c642f88b791aa22da42ec90f10b948be34586b2a45b0814082522b8dd648a61e8922791062412912c10d2201488e10083b4a443081c1da521f8f7e0ad40f343f380ea18541f9511581c2037c01843d187720f4281dc57f0fa61652813c2d705b22b62812d027095a12ec25b9024a04f40ec25a84b1204d40ee81d84bd2229128e1e384a2a43b0eac06d9166a4371f342c1921308fe22fc4608927123a232c45991d3037e13d290cc5e70c7d485e3e6851b240e07c446b81a7104f21e4413521585b60b745585213831e1d7423f854ea4231d8c1b445998afe16621ecc04d07b1483e2c585870a714836305863e96e3147c28d851116e1482e34386850b9d4826467890d921e2432903c57f03e21652902c60b0c754476035804b012140a6814911d095e4462880c3b9008a04d48ec83d089471b7425150ef9c9e3d9c2598f12a03f407c88084b321dd128e09284a2a4070f1432f85cea40316fc012824086d70e9c1b54d6d96e635b423f8d70a3ff046c25251fda3ea47e28fdc58b0b0e14f28fcc06b048147de2c4858b093d47d6309860f0f7d0bce10c82f2a3e70f1c08d84a2a3e31d8c1b551a38fae468a8f7c3c7094547b64768801919220028f5c3c30c120fba885d10b221a10dc889423d8436182c11e436d874e0db28f4c65f016e09da15ec3ab0579479e2eb8626a3cb0ae48f1c6930d1e173a1e6c3b90799478628c85171a6d477e2eb83d0a3bb1f143bd51db82a2141a1e9c5dd07a5220e46488829027232440951d9910a20564368814a3af16ec2de876ea2af18548ab51d58bce182c3af51d38a361652107c7e7041e0ed28e8c0db02050e561ca91cf8fb60ed23e4c7c9075d473610583b4a3970ee42ee83cea393041c40751c78ebe1f543df51c5878616342c583f2a35b08348d6459f8fce167a429c7390e921efa083c91510a5040608381d10201167e2c3820f0b3d470e8e185e30bbe44828e1d0890bb6422a8e0c5db0bba444a8dfc125094d0c861d08320a37b00ec1e7807d23771ff443e51b980760f3a8dbc32522ad46d62c58153032300c40c881e69097249c42551b3919a208648e8820a36314848b1475f8ec21d7c2e751af841646b606d8104847f086c11f51578436455a8d5c18b0aa1113e2c680e5089d46a643a88d391aa234a8d3c04f022a00c28d2c3a70ed6468e34287bea34316241d3876d0f7d467e06d820b01f9467625e810d026d466e2ec8220a333180403283e6a32f065c018519580fe464e41a87fd922e1ff28c8c68b0d6d463e02e918d82be02028c5c213106608828c4c69f0cd1461e1098257044146163f6887aa3071e441cc48118b6e16c41f747f391021fcc408813691e7241c47951818eee1bb28bfc69f0c49223e447891510f505de0bb817303cd45f62f08045097a0f4a8bdc6a90d4e1efa8bcc4b5021e04da8bbc72302b6141a8bac1f1039616544148927119545ce09b9171907245be47a8810a2db072c460891d10551cd639a873b0f7d45ae0a2870d02de1cc48b4c81b11aa24428b3c68b0579458e1d081430e1e0c8c3988859124e24227c5d16305260a447c551639f0a0a647cc409b815e032204cc09b002a026239bc5870b3d1aee39b87470f7d1ad6305825f064e01cc12041178d6a1e9c35d4115822e04540f3483fa2c620fa227c695089d456e1d582ba80130024001915a908b163422747f98ff22112446c8c91119221e48a888e8fdb1fb44435165800e00042fe822ca2c72454474516191122242455c7f31155457e004800122bb17ec1f248eb8c4e1fbe3f788ea8dd3189c2d386e891131fbc444515b8c8e1002454c893120e22a2420c91710810ade1d582b682b3245441f415787820f620a9c15502b200c20a6c15702a600c20a5c14d029600c21dac3a50769456635b85e70d71455e03a8240a2ab16242348405089d454e431892712314546044808d0061453e149829104f63f7a8a6d0a105323f1a7c6d0a905323f325b9c51d0a36143c5b94a2d843616f4180824292cb2594516894f05a627624b2cf8d13de0b3c4b2514b8d421a8c8824f8d85a20b9c4a04d778f561ea4037807303cd35b66b6851b0a2235aa6b6cd770a1e35b27c1c3b909720f3201fd14b007e00d401c8fae807f452c7c6803f1f05452e01b803d00863e128a4c1fb075d) (ReplayFast.packedGroup 6 0xc6437087991a572f2c694852116a52f2e28a851716b51e662c8914d119e2064486879926262d6c0fb92588f33349c5e58d2b1842199c1c28798a6271c34397531182864c02987c04b002e356419791f9261b16ec13b41238246047c0f3530b809a025a984c51d1a414c1e28d8b50a60b082c06d919f0d260ed41c38341065e4c1415e806b23f216ec13b8017012d4c1606d82b10d1e4c0e00b801f012d4c063e681f70a4249f2349d15b056e1a4c19f832f23f14bee06d87e52552459c1c382770b7616cc32b92faa5ff0e4c8e752fda3f246ba97dd22f25f3097c31f52b58c66045a6acc193071a06ea3b5c7a30ece1dac8ac85ce9a2b09d434692b495ff115c68a4afd95fa35e457f84591ab12bf657e845d08b6355257ecafd08ae2bd297bc69501ca114296ac14925a94bd605792f38cae09d2965c275016602bc0814643a59606a2320c6410b62190a11bc0e1046e0af2978c04901914bbe2488506a3a715fc28b814523a61662405c80b1032059a96bc69525ad4bb632e8276a5d71d4c3be52e982de206c42f5265a4ca06b2973d2cb034d4b860fb92e0a5cb056c28452e382a21422970c51d25bf16548fe877aa5bb0c8443087a0a5b70f5402a525d8f8e497296cd11505794b5e07282bca5ab1c4419052d3889e47a492152d19196165a967c19903cd4b3693081a8a5972094434526383121d5493181a8a593175c1e752c7a4c21dea962c04f01914b0e0c5854ea583185403a83f0a487039492152bf8fde21f2951c3a725454af68de8030a57746f404852b9a3fa165295bc1d902094ad632f8844a567070c0d452b1823a00c2957c8b5119d4ab646088cc916322c44658598a557162c0a8820503cd4aa63f291cca36b06740f340bf817e030c8da528b83124a2a953c19703cd4a2e1be928aa39f082c8e752a58e361efa951c76706d61b5e36b87bea543080494fc7e507694a76313929b8fde20d294cc7a705794a5e43a929591a61662949c06d01254a463e38596a51f1ebc1b6528d83124a2e3aa8358a513195c13952878be2055a942c7e50d714a0e4738870a50309a41ac48999132238293fc8df116a13da93ec599246e05ba93dc07724f3088c132468f856e0af43478276a4ef179493ac04724e70f2c938c22124df20f4442526d88e64642925c3af249605ba935c76d0ab549a60479267840a03f2181c767032e0c0c1b75265904620640b552638efa49864138922a4bf01ac11f525da426165a92dc60b047d49660a2816e887f19ec21f52578ea6154292ac405089d494e09781a6903b20744634799919a234447388ef0efa1e6412a86a4a4a3036c8ad51b3a36606a2927c0db2489489e0c481a88ddf489c377524d904a06a2925c81b10e949268de8094a48f062c3a9847f0a9d4916345915aa4871a548ad52418c1647e291fc5eb0c1218fa91ec8ab1101487e3a9854ea437239c47152138efa47f647388cca3cb11542cb51df910620a28eac8dd1195474e40288caa37b019c03481e68feb1fd441451b98bce18ea8d5c1cb11c1468e3448450a33b032400f8090a337178491545af91ca16ba8bac6890d6123ee3a988faa2d71f1c2ca515d808a48aa8a4c68b057140a605c8100a04f0eac90f4f838afe45d2374c5d50dd10aee10d82ba9adb1c3490d492f96e235b2496c3ab23c924ae10d91fc92530ee48de49278a3245aa492d025205124763e691d29237178c8c0491785aa409a48ac5812425243e01d91de8ec31d848d14907843647523e4c39d0f910f4e1dc83d292070ee48dc48fd8fca1ada47dc581235523d61dd915c91ab084c8cd48c9808a46722cbc57f0b2d0f861dd83e087cf0eec1f3432387420c8a117c215045d08b610a822c88030ef4200431f87420c7a156c3a305590886109822085eb086417a42f184320bc2462c39d22910ebe1ce83ae879f0ee41e74879808a3e0a1e5c3b90795122e1df848a87c70eec1f143e587760f92244c3bf0911123e1df848e8a9b16042a645518b02154221fc585087d203643c880c90ef21e443b486b90f221aa430c87910c1207643c881c839723540e5411391aa044a412c8d51049226646a889890db2354462481b91aa206a009c86d002521464368850907b21b441e480990da2022401c86d1005215e43688568feb23243fa48a39192228a456c8c9115923be47e88fa91b7243c46d47f7921e1fda45ac90f1169239e48e891a918324744604865923a2192424c91d1091237649388dc900b249c40248bf924e22fa458c9271161225e493889690c7249c4314859924e2162472c8f5120522f647a88bc913f241c44f4893920e224a427c907109d201e48388069173245c45c489d922e2272417c915105d1fae48a87ea914f245445347a1925e1e82471c9290f41238649687a091bf24ac3d048dd924a1e82327c8ef0c9d180e473860291b7238c30148d991ca180a2d7c8dd0b5d20c646d85ae905f23642d7482d91c216ba414c8df0b5d072e41781ca901b20c40e5480b905a072a402c8290395044e40681128fef202c08940a9900a02a2009c7f700251fd63fa80128fe31fc400947eb8fd6004a1abc39f06ad0d661cf83588a9f16042a744f58b0613d227bc58309ed11062c2844087ff0ef41ff4403877a100a1fec3bd07f912361df848c8b2b15fc2ca45918afe16422c9c57f0b25)) (q (ReplayFast.packedGroup 6 0x2c4c587834325f60cfc15180c318850a8e10580db063e02bc69f833f041e0e1c1978b4681874bfc18f820b06864bec5878b1301b602bc69f8223067e099c05c83a51af235ec5bc832f197e46d442d884916fe0e1c1da8ca9235e190421482a3070a030c5ec42a3854609548824b7f815e099c05c827719a22ec41bd825505452d7683f82531f452c4e1a0820b01b60c7c0578d3f067e0cbc589820f070e2d1e13b85bb23f211d48d74b13961e0d0c69b820b01b60c7c0578d3f067e2c4c5bf832f161e088c05c83a5168e0ed45ae8bf5236a217c42d882510ca334c6bb80c5197535de0c28193172607ac1c281a899a7099c13b8c050b761d541bd824106b206146bb4ca98b9a02bc10e804900d647e465d80310b76065c13b4b5d84162d1c1da833f01b60c7c0578d3f065e17341a192fb043a0e9430f8bb104ee2d74024806b232e32ea5aec31f06860cfc97d8641235e10a45ae4bb18b7616cc32b8d7e968f082c06d831f015e34fc19f8b7f065e455c587834325f60ac4133837107220e1c32091e904ee114c2dd865723f2332c5ae8755073e1f145c98bf5185a4a343878b46970321944714b7f961e0c7c05792ff065e2dfc13b8387041e34e25bfcb0f0416036c18f80af1a7e0cfc97f85bb23f22c6c8d74b5d8c3e3eb258dc4751a712c4e587820b01b60c7c0578d3f067e4bfc5898b7d041e0e1c1978b1b04ed030e061819319752c4e16c8b12963716ec8fc91af08ea2d5a589c7c5161e082c06d831f015e34fc158833f04ce0d0c5918b1f041e0dc41c88387065e2c048f48b1522ae2c4c229839f0eaa4a343878b1b168f21942c28ca8961f082c1a192fb01b60c7c0578d3f067e02e497f8bb106820cbc58781f1168e2c9459087c70cce2f6c92c8b14968f0d041a18bb125fe2d1c5bf866716b92dfe1a0820b06864bec5d892ff17022c3c19780db063e02bc69f833f04ce0e140628b7f04ee334c2dd845525f92dfe587834104160d0c97d8bb125fe2e041c28b7f0f9a07c419780db063e02bc69f833f01720e1c8f24b47961e07c4197834104160d0c5d892fb01b60c7c0578d3f067e02e497f82d916fe2e043e68bdb168e49661c393189aff47e49028fac961f0d041a18bb125f60c7c6bf80c705b22c3a7d6cfad04a642926bfc34106862ec418f833f018e2c02669c1f12522199c4659259168d32f62f283d0995319ec471464383120df43214bdb86fa498a5d8d2fb176232f40fb831f067e099c05c8d7f26362f6c1c28ca905b2334a98dcd7f25f62ec465e81f70416036c18f80af1a7e0cfc1c3832f26362f6e5ed82d9172d4c6e3e380af01724c661c280c523cb173410583b5043a036c1d28cbb030a065c0d48031104201ac46691e5235d190e321928c99a72f6c6699317a51a06243214ca98f8e30245cb8c490cce498a5d8cd7f0a4232f43e381f70416036c18f80af1a7e088c19f8267065e4c5c98c930f04ee0dc42dd91f9235e11542cc88cb10c62ec49468ca8a6330e1c98752fb863e02bc97d53178a4207dc0a191b510be234c40d859902de115403b91aea61f0c7c062820b076a0cfc06d831f015e34fc19785cd043a0e9465d930f032e00c4035930ca61f082c06d831f015e0cfc69f832f04ee16ec8fc930d884e46ba6bfc0c7063d32ee2e687a90f4635dc0f3824119764c3265eccbd063e02bc97f87d10f9a0d0c97d8d7e997b082c06d831f015e34fc111832f197934fe15e87a7076a0e1c3474cbd867e0c7c057821d01b6082c69f83b50f461e9c15e85cd197a46bc024806b23f200c42dd8277032e0bec1b54cbd841634fc1da87e125fe115465e4d3f867e0c7c05792ff01b60e1c34782770b7647e48d78455068632f60fb8d3f0a421664467885d236a32f28d3c0af043a469a57fcaff1a754c1e22b8bd0a60b143429085150a062d4a958c1f1031646ce8d98594863f0cfc18f525990c64a328dac1430e1e0c8a6acc29905263f2259fd0a50522401a18fc31f233e4c143f087e501b61e9c15e87e70f461e943e0820b0d264bfc1d98b3e9977087413692b106d52d0e28c851f1ab52cfe19791f90b7616c48ab83410c8201ac1118097002e012c13b86771ab22cfc5a18b571a6e308c69a8cb70c3e458a5a1c50d0a12075c1b5830b24b232ec3958d39179e2d0c69a4cbb988a0b646bc4b43870a199c8824b3f8a824014582cb570f334784692431fa402467c98287e10fca036c3d382bd00d6088c3f387a90f461e943e0820b0d2601dc22a92ff074a1e6409183b306820cbc04b91f922ae005c98785b10b7616f413b8677063e129c0ae91b4863f0c7c80284bf0a850c7e28685090282075c1b582eb063e2c14584d30716b52c169809308863f11f42488b0503ee4c042cb8cbb119e217418f4b05960a165c0f88b08960b233c465885d117e0c7c59f8b0516864b0e3a992c28f3348048cf930501b6082c97f83410f3145365e58c20a00b45341498291200949f6333877ea4bb056c28547998d261e9c15e806b012e4c3c0258019002e1f843f282230fce01dc22a83a507660cbc8fc91570b7610943cc4b4183ee49f23ccc7a90f4a1f0413b87990a1a15042a185910a16158c26a88cf02820c6440c885d05d60c7c98a8b0516822d0c59f81f10cce0e143a9925ca62b07dc0b752599f1a0a4c14791068f33140c0ae81e706c2) (ReplayFast.packedGroup 6 0x246e9188e7b09621b046e889050dda1ddc42dc3071cbd15466e88904873708f41cd85e11cc90e6e11e830586163a4a11ec23d0bca178c6df423d8612154460f823d060a0c2c70943058aa20c2448d8c1f047a37549188dfd1b06011c6f0839a847b08f49188305096612f41858f64860b378493a423d808e48c41d383a91c760c2c72684b10d82364c1828019004237b411e824524e508f6023823d07520e941a8815f1c0e06046cf805b0492216a703c1df03a602540c14ded8e4a48aa6c9c5c31b6a09ec7114c1f8aa20c2448d8de1008e381c60f8d93044220ec6e8c88322f9364e18580e7246208f47b28dd1096637b260fce07008e48c41858c1f1b2e3d641cd8f7c983f011c1318e2b09ce307c7b98d931ea60e6e1cd8220983f12e460f4e07a462390c71d830b1c9a12c47038d9f04c638ac2738c1e9c57098c1d483a503021d2c1a84e07a46238ec1858e4d0962039c11e8ded80b64d026f0c247047915466f08dec87371b0425a810f077e08f410a839b106620ec41c88a710262394245848d22f204d437586ed0a321c340a28753031607ac3e18731124e244402d886d03961fac05285509bcb12d436091809bc3468c6f04db5874e0eac994491b9b6a246a40ec81d02dd36d6023823d049636d248dcded047a092c48d88d5008638ac8d1830d267d246e6f6883911ca379448d8f089bcb372c6f0c27b1d6d372e1d383ab0cae4ca248dc91b1b7f0c2c787491ba4623be4360830706123b7c71584b5123536e62fd805d0c4a01fc22d83e49b5717ec63bc69d0c4923d62fd8da2847b08f41e48c7711e908f647a8de1047a4bec6d5827b1bc936ae14888f49b471a8c312423d9b4637847038dab1626091447a823d0bb236d699383ce9b57368c7038de125f623d411e85d9261a0f3c43d88871ce236d46d582871b9610742148db91b7e029c3268437080139c6442883d1b4623d411e8e6b84ae2352703cde1268a23d26d1c8f5008e31de1498ec6847b08f46f0930d1e421eec0f183ab074a381c6d18f77083a10a42298f371e9210dc63b82c319a9368e47a823d1bc20a1c6d14e07847a381c47a823d1bc20a146d1d2fb1d85322e050840091eb23d49a88da2801310dc004916122bd23d67388c8b000208f46f0930d1d0e39ac9a38e6511ea4bec72a4e71a65637826d1cc8b047a37849868e871cd63a342fd8da326aa107421493470bae39c473b8b13086e09148af86a30fda23a43124da399163a346f0930d1cd608f474387bb03c61eac0e98ddb00824d0c7324c8b9b464d3464593559cca10bc7464c8b8f761eac11e86610d664d346d18de1261a078c1d583a51d0e39ac732869f0846105c2288e771ce210dc64582c319d54d4e16282db18e14d466f0828105324bec6f2534f8bf618929a6d34d1bb63a349a7828d1ca94d3e97d8de095e710dc579534d9b4608f46f0930d0f76078c3d581d31d0e39ac7328ddb2687108420a84511cee39c421b8f038d72040c35180ed15e523d62118417085e39dc7388e8d0c8e10dc05388f522c210026d1cde12656368a167cc0d059e2f8a6d1c3c9047a37849868f031d0e39ac6d185fb00ba0964481888510fa200c3f7807f0c4a4d0c077869f1cee10a4746423d9bc20ea41d5825f04793b1e6f092fb052209ec9a28de5085e3b1a9a5c10f02694d2693883cea68f011c01d8da2a68b09ec97d8eb6a68703a46ed534180760f448dd807ea5f70e9c1d483ab04e64bec1384f039e0617642eb8e649e073c0c2f28e86a67f3adc1418edea67b0e9c1d4811906094cee0a29313267345a40b55337836a04fa99ac5ed0f161c1a999c4bd24494cb6023932d04414cc602e8080a65f12a41e8532d906a1fbc8c9532b84ba2c4a994c0af04f14c9e442883d11a94c9601c88d4a64719244175321902604da98fc64d08014a5694a885ea63b14846b5530f8baa4c3a94ec5d9253a235298dc5e304414c662c280d503954c5e37e874ca2e304348b8530f8d863a625adc1650e562d6a986c3a907564bf630a807504854bee2dd801f04854b7e2fd83e0a4c713e41f8c06d07e1496644183d09d331cac25d86ea9ca3220c1e74de19ca23a6472891a323e63782918c3a70752049436e83049d3309ec74c51a3874e0eac8d151f3874e0eac94451e588ee040a8d1c0af04e145c609a917111a9465e09a91710441464e2fd91e69f5b13e48f94eaf8d9604442454de19d5e0a7c6f044e589ca014e02981569aff17c41ec4d77a46213da69fc5eb07b12c4e1d483ab00d608ea236c46d1625334e23891a2854714641514cd1873e1d5446e4cbb90b221ba654cca91976344422d8ae69977117422b8ade99532ba468984591a692dfe2de83ef16fd2ec610e821b05712dfe24e850a8db71f7431b86b28daf1b6c36b4b478eaa1df258dc20d08f22c4e3f18736961f075c2ad485b8102464c11048498f8e4b7a06cc0d701b200c2043c08b010e00c21abc1890eaa0d5a349c71102920c8a18fc38504d24a32061c0db063e030c349930c8547051438684f48187082c06d92ff063e0cfc1a192fb161e0a8c06180c5018e21240578d3f261e0e1c13b85bb065e47e48d78667163521260578d3f04460d0c05c83a51af235ec5ec838506822de40f58849070e0ed41978cbf197646d40c2924d10bd21260f5838504ce4c5c66840c38682))) (q (q (ReplayFast.packedGroup 6 0x161c2c484e323451fd67bd8f7f0fea2d8c7638f5d0d82028c2c3858908563c1c02085e109620f4444088e50dda1dc48d14b638fea04f405147ff8b1a162c7bb84eb1e460fcc756821516da3cec1de8b628feb3dfc2c585891c8e00f494191f10fea0f1c8df84c71db23c1c08687fe8feb3dfc7239283007a3d7408787f4a3e3391c01e92dd1eba4bec8b7888123e14bee0879283007a161c2c481311bda068477487910af54b76941858b0b12128408487f588561fd2941c4bd1b7d497625f934b1eb947c68be8dbf88563c1a267c4cf1d8d2df61488e8a96ef391c5bac4cb1d8d2db65b6841b1c152db620c8f7b053e3a2a5b5c5890b1a02dc32f840e96cb1e3c2bd492fa2de22041e647f58ffe3c1a051c0a31ed61fd425484d709a612fc26a8e471e0e3d747bf810f008a1ffe6df917c8feb028c7b584ed8b0e162c29d40a38fea24bc3ff80a31eee1fd45b28753125e1b842c385890ee215ec6ca87b903ca162c0ea81db0afa163427584ed1e460fcc23f8b6b16be1f1c5ba8b6d03760dc43bd891911ba1a0c15e8b3096db1ee43d4842708623d2c3588b6c96eb0c544974b658b0e16245ba850f16d124be3fa850d0f521ed45be874d1c8e24bc4c4cec71eb91fd62868f770b1616344c483c109c2137c263842d0856104c7238f7f16ca3d747058f7b1e7649741df848509d600f405086470bb63c8c1f983eb07da3ab42fa8057042a1fd24c4c4a90a1a3ddc3d487b51e0e2ddc7bf8b650e9a17848f8851513120f2c44088e50dd649762c5858909061b0c7ae91bf1db147c67838b771efe178428685750952028c2c3858b0b12261458692291c8e139c88091bf23e148a618883851dd12dde78384a924512d8e3f5805707d9028e0518f7b0f721ea42c68b7708aa1ac492e86a116c549762c38b5708ae2d625b6c5870b1a2dac5af845716d92dde0518f7b1e96109c14c8e0a9617107c78340d381a2034c3f54a97921a1cc2497cf770b0e162c2c4853d1ed624bc5bb40a3961610ac2188a971e0e382c2b9878b00823b1c7bf8f5d0bc21b0425880a296172c2c7234b7d9efe3ddc3d485870f6a3dac3a684bb16ef2dbc28a8b6a96cb161c2c48b751eee1ea43da8f6b0e9a2dda585c42b08623c1c7058a970ae615e43c888071dd2068c5854a97884a3d2c21881e50b0e07542c68b6516fa11640818a96a4b3162c2c48f0ea467162c2c68f6b09d60fac7914b778a2a2dda918c5411ed548a627184c91c8e3d740229209821e21e46dfcdbf110947c60868ed8a393161c2c4829f05363dec774878b1df1468e09d857aa2bf457c4038e46a2bf05f4763915f1ed5458633986b29eef3ddc3dc87a922c2460621286b2917322e443e5161a2c23dda8bfc4770d7145863dc87a90d71457e2558f5c900f12f42598f7f0fff3c247ae407d80fa02f440387fe9eef3ddc2c58d270682162c1a2915f05c630828afc58b19b13df602d89289eef162c5a94f73a5061dea7b2c13d03051e6639285870b1614843cc4f5980d6025a7a9c4a909563b1c7004f378236129a763c58b0b123cda75bceb71d8e382a7a4c4a9097a12cc70b8e011e131b448fb4ec79e123b1a79bc11b09413c867008de91e1f0f1c8df4f0984aa377a77cc1b70af53b7e18d82f29d8f175c1e78885107a3b1a3fcc6250ff201fa763c2211bbd3b0e6fa83f31bc53ade0238dde9d2701b41f64e878f8e1dfa740c6c90eaa0bd273dc57f0dce2474904872e9cef0e3c8f84bc9a60e2f22738c10d0d8604d48e482f49ccb175c23d86990796396695f86249cab09648bf4e4d8baa3a62721c35304ed38ee032822c9c5718f431f868910a5388e3058dca9c3308b411786810e1e4b72456c8ad10a9384e2458e07801a0f9a6fec72b0a4537b60d191789bcb0e3c13b4de18a8637843ee87be832b06542ad4de18a861c5c29d4dd1814237426eac5fb00ba0f926e8c6470801372e19282409b7f205409a47018e021e4a6dac72324b9210642088349b3f154c8ff4d9386fa1bb26c1c5e30d8608841798c1f820e20ca113c215044e08a43fa4bb983521cc44868822976f0444365848c92374c64470485b9106168a3fcc2d30459168e2f28047079d154643b8912847b08f47328ddb0aa239642d18e190ff2468c72a47f9862a3a4c42d86c30bc2397c1aa87f9000a044473d80a3074e0e940da84cb176e0e0c66247f986aa1b0c17a810711fe1fe242dc04f095212c425b8e7b1d02046c0be93368ff31bb43b881b50ff1168e72f8e5902520c6442d81a1008a043448d8e81097204dc407916f020e22048d18e5506aa0bd42d183d092371d1426a91a31caa0a2c746878b1235215e17a88571059246e022810d1b9617b472a870706aa1af436882f51cf62154259932090b7397c8d18e5506aa0a2c3fc878b1d191fe61d383a50ff22ee41c08bb28ff30e9c1d2837f070a33222a8c23d1cca39642a883a7074a0c441898e191d26043402286c310b62414409813703421fe41cc485b8bc201141d383a50dda1dc41cc81a124651fe674986c30bc201143b880a3a4521bb202fc2150146017c009455186220c4c70c84bd1d250c16361830487371fe4442430585e6496442a423d847a0c1411e8e650736376c48d933d1c3248c473d855108623a346f2885a9237246c2188e8c9237170c6da8e5512363864186828b1cbd) (ReplayFast.packedGroup 6 0x8bc116840307fe01fc31386250e1e035433e864b01d61ca444c84409c17162c2c685fd0bf638841f98e329b93191c7254ae5817207940ea85891c72372471991f115ca36826e4c5890b1a10dc6874dbf8b1616246cac4c1260d359600c815695cb03fc0758ae49ac3136c57b4d5f8b1616342fe85fb1d4a0fcc78b4d5d8b5a16947094d4d8b1616342fe85fb1a933a841f98ef091ab092c46a4d4180ba17ec2eb85870b1a39940739340976f162c2c68eab07e63c7a5bec04b02f22dde12e8f5896db162c2c68eb307e63caa5b1c58b0b123cda5a1c5870b162c2e0be854095ef05f4276492f8bde055a3f9c17b0a75121632b8676800f001c5be8e0a80231fcc1e64007802212146df8011125e21ec453830b002212142718e4709923d7408784a91db2001c57b492f925e3c1c008848509c6391c02284a90799001e242801109923d7476c86cb0432138c0ed81e1024e001c72381651b9201244978f07008a0ee425484eb08623c8c7bd83c300da17748e283d10b8217d443d8031105e02bc3248ec4925f121426f8010900f201c2c3858b1aba145c6b348078b0e162c3c7c52116851216008878f1e0e17c45b180110f1e3c1c2f88007090a3dac0b283d91b911e3e00885870b1224bc4038e4716163ba43c78ef896173a2c585829d1ef52c2e7458011125e201c72384312392382a57cc0650c020f9257bc6cb091524be003815f0b0e162c29d8d191a3a145c7b54485800e057c2764011890a00442168f06890b00447838485125e2bdc7b587b50f521d3457c84131e752be68f88f23000e2be47ae84eb161610dc20f8f4a9617162c2c687991a992be6003858b0b1a131c20f8f4b086e352428c8d4095ef001c0af85870b16134c29d492f925e0044585492f925e372470580111e0e121400381e503aa3d2c07f80eb15ee134c2708f6b02ca391a57bc7b90f52161c57b845708561ac457c49898b16162426384a123ee00842de91c4925f0044783841f1b92382c0f281d50b1a3d2c07f80eb15bd12167bf800702be161c2c584a9125e391c25d8484925f12a47bf800702be161c2c584cf1eba12b4242c53b1ed500467bf801109522622008c011008e3a2a008cf7f0bc20f4444088e500221b043758f7f002212142c3858b000e057c39286c10bc20f4443d88a7021e122c28c9230890b3dfc00886c10bc20f4444088e5000e057c2c3858b1c8e121439286ed01463dac28c8521168615d49148bd6918701843f544859efe0044360919a802300447bf85e107a22204472887b020e22140038d950b1615f42c48f5d078e46fc76c8b7700bf1b0c40a85e10772232408686ed0dd607ac0c58e8105ea0bcc2a7837d0286230c463885d10d620348da805f251900467bf85e107a200442428f5c8fff131476347f58b0e162c2c487fe890b3dfc2c58589078e46fc76c86c31102239444288150bc2001c2c384850ee21fd425f8f6b0dd61ffe28c931c8feb162c2c483c7237e3b642c38ec70af6391c0d088c8890b3dfc2c58589078e46fc76c86c30dd9028e26b91fa80233dfc2f083d110f6229c360848d021e391c5db83091db1003e3928540800f24bc0038f5d09961ffc723400796da3cec00380111aca21ec49787f51abe3c1c2ee8647077a3ddc0078e4709ae138c7bf86c1105e17d4919400f800e003c0018d65110a205449784a90269001e49780a303c207540038e470ffe3d746b084d51ed612140c14d619aca221440a8d5f1e0e001c7238045125e12a43ff925d09cd1ffe6af8f07008a35944428815125e12a42c58589078e46fc6b08ed8890b4c847bb400796da3cec3fa86471abe3c1c6b2887b110e100c49785dd077a3ddc26584d71eba3dac242848309d61ffc7918007007620bc6e485f522bf01b48e24d65925e12a43fa8d5f1e0e17741e5492f8fea357c78385dd0cc2162c2c48d651e96457c4979209264e3d7476384a11c8e4ca60849100a64f1fd46af8f070bba3ddc2428483264e3724994887b07954ca63fa8d5f1e0e17745b68f3b0c8e0ef42c5858d110e100421b8f2307e601b475691c5042a17d441753278fea357c78385dd16da3cec32383bd0b16163401d890310f6221c20084371e460fcc7568215261b016c3f55209a2be2db479d858d07f2342a8afcd5f1e0e457c0514d65884e382c14c87f4931312f425889891c8d357e216841f0f721fd433087a90d623d2c9868f5d1eee357c23f932716da3cec0f2858703aa16349048d451aca10dc22d8f2326522bda904c7b90fea19843d486b11e964c347ae8f771abe11fc9938b6d1e7607940ea9209086e115c22c8f2315f24ca68f880fea41316346854d5fa64e4c347ae92091efe1fd433080a31abe12d42568e4702fa3daa6afc41f125f16342c48d430b0e357c3dc87a91e961ac4497532789a613849868f5d01463ddc0f081d51ed6060c990c4eb23e23c8a986c4c70b161624983c4a123ee4bee00c85b502ad48269048f5d25bb13347845209a4123dac26cc4d925071d1490752098be2028c7bb81e103aa14342758f2323e213940c151f18b1616347494dbf89aa3daa6b0c10d026924be22b8d608feb1fd470584311ef51fd67bd892f0fe92d8e0298e46925f36fc5b18e47007a1e2c49784a9099213547ae92091ed524be01e85870b1215ec40381a1125e04e25b1c78b0146)) (q (ReplayFast.packedGroup 6 0x169c2fa81e103b60c5418583130806382c0938043021e3b2409a880f22de041c41c822104ae20b48f88ea31d9e3b6676f8e809d930f043dc81e502ca20b48f8804d1d463b9410d825d00d6497c14d80311d1602bc8ad4d7d9d8617ec2fe85a10b4e161c2c5858d1a9a3b242718e0b021e011488083d110f622144538815091604dc28b851906261bf43818d7d070a3b941f98e9e9d93353476185a10c32161c2c48e27021e011488083d1100e221440a813703423b1637c857a9d8717ec2fe84a91d8a2db47848ec31abe12ac6a64ec58bf617f430c84ad0976357c5ba8d689d8712a42fd85fd0c323c246af84af017a10b47454eb7808e48aa723cecf07e63a726afc58b0b1a3aa41f98f1c9063161c2c585410dfa14ea416c58b0b1a36dc1f98da88b57162c2c683ea836710740d98e471c4e001c3dc81e50b1616345b685d50b56195c0578275085210bc41683f3057920b67378f191de2011c1e792bf1b9116ae0038b6d0baa35a42c5858d1abe0fcc2d58e6f1e2e3b3c75d8213077a1b0c3268831105a1fbc41e85a91b6e03dc6e48f189abf001c5b685d51ca63a947518e9d1d36084c1de86c30c9a20b441e85a923e236a22d5c5d50b1616341f98e6f1e2e3b3c75d8213077a1b0c326882d107a16a46db817904ba44722d4c257264906ce7238d69017a001c2fa85ab0b5216842fe85fb08063a2c20e8d5f1d6e3a8c74e91c500ae007c0368e4b1b5200e4992883310762004441807f01ce06cc74d80a70fd6044475484cf1d8e4cbc6a641b3809e1ec40ed865704ee026c0d9836a9d6f001c3d8858b03b616341f98eb70cae02bc13b831106d53ade2fd8ebb06220a0c7724e8b8b1616347614e8184ba47e2732c1590ff5392e12582571b51391e1848d688807162c2c684029c5302bc13a4afb817a2bea26ec74509b9381e3f68e069c4f0c546b444dd82fa13748fd4e139c26001c2ec8e19808e4d22268c4d11d8d384e12a80069ad302f40038dd91c1638742ec8d691c9610bc7178047079e21f43f784291c7237262ec82551b4536162c4858d0162103a6b4c2931c39358e71f8f0f1c4d31de0f281d502092d9621b8d1295fb05ec0514afb9d6e10ac6f84af9842e174c9914ae582221b2c42b40bd817a2dac148827f1cad20262648f0889072dac1468e5689030a7c1428ec8817b0a4405e804110120a6474840bd817a2dd400387b90f521ed414c84830dc212043598f610d8226247b7874d0e5612b45728f0d09c2107c6b486a31e992b9639585d52455262626b8af68903120c37080bd0172001c3dc87a90b0e1ed42c48481052a398c0db87910af6135c3a6882903ca161c0ea858d084a040c57e8e7891e7044417a4899886e2be2414c4250d71120e05e82951d2e120c7314809885639a23abd1f11cdd1c2e0d087710af5192e2fe805b04a208b2243cf2707e63ac2241c1b70b0e16242718b6489031c943958b431d09110632b8276880717f42fd822f9ca60fcc73740bd9c6e02f41178e39086e38e405c80070f7207943d481d50b1a3c0a117c4250532392a0a3c5870b1606042a040bd9c6e001c7198147017a38bc117842b1c9508be2c6858b07e638848f88da100b6094401a89891c7e085405083bd1c16174c323822f11d231dc20f8e38845f1fac243882e817b38dc0a3858d0b1638cc1f98e21042a02841de80071c1602e42c381d503b616242eb804108060f3c44180bd1c96191c22088290ee21af42bd91f7037638fc2408482817b01042eb83cf110a20242c385890c9615ec0d08425017a08bc71c464b8bae01041e7887d0fde382c2c6858b07e6388412786270e4a1e2c727872b1c8210948f891fb1c7236840af80eb1ef9100e2b98402888321fc47985d70c8e4622201c041000e175c25483d11c6616342c583f31c42100c71484410542392a220c87d0fde382c2128e39049e368a201ce370082001c2eb84a907a221ec44388831c66051c2c6858b07e6388410a80a1077a382c201882908021104241ce37000e16342c58e3307e6388410a8e0b0082175c1e88883077a20a443f88f310fa1fbc34f86690c421b8c1898e4e88831d5c1b8887d0fde221440480410bae02847058d850b0e162c2be8e4b084a38e421c84410c4e18943e5870b08b6238446e80bd10da24640c5854f0efa120c22b8d728883092c70e44038082001c2eb84a907a2051c71986450c8e0fdc72584251c7221f444e858b0b1a08bc23186990cee16c41f5422f81d608ba0a3c8990aea38cc5728e2f000e051c117d1f11b41051e02085d70b1a162c71983f31c42085405083bd1c1636142be825100b611041e78e4f10f621f47848159110e1fac3f78e3f045e100c0a381110c4e189432587cb1c31226671988991c5e2b968f88da10172001c3dc81e50f5207542c4841f085638e407f8e4b0d6203ac34e8afa9133001c44c80a10bae01041e7887b110e229c20185ad0c8e392c57284a91ac6393c2648e3f091a04441858e269ac7001c72087a90f6a1624370872b0e9a34c2572ce41000e1ea42c387b50b1215ec3c58e4f0e9a1cac25b8d62913316342c58e3307e638840508e0b1b0a161c2be858923e2368401a88991c5e11042eb83cf1c9e21ec26a88870af6100c3c58dc89133107c57244418baa016c128803501420f3c43d888510fa056444388030fde) (ReplayFast.packedGroup 6 0x10c2ec812b095204a40d985870b16162425e84b921de3acc7ba83c7237e12848fb8edd021200842de86bd07e60bcc18d8241048a4cb4392853887f7176410983bb00ba461c41987ed0fd620bc1fd8dd487e7394442a43bd82560ef473484bd1d2d0ef61de84a91e1239fa1dec12b096639a2095c4a9025616d42f891f7077a3a5c25a8e7e877b04ac25485b523ee17c42f7842d077a12d41f9412b89520f6409543f39c2e0a7c7c043bd9c020a7c7b0412b895206cc2c58589085a0ef4254812b1b8612d42578dd325063712095c129007e12a4209812b1cfe12d42578e9725063a12095c05d0776176412b812b26621ff441a91868257095c2ec82130952100c0af81650256088441988350fd61fbc313872523f63cd40508e04877b35942504317837615ea0d9c1b3045d003e0af800f245508be2c5858d045d06ce18b882d0c32176412b83f31abe0ef45b684d10526121c30d80bd03663a2a30dc6c10072201c25a8221232e20e40af816511ca2edc37584db8e4a47ea268c317105a00e42ec918709520fcc6af83bd16da1b041df8317105a00e412b85d916de100c2be8619106620ec41c8835114e204c44188e50fde243c312862715ee1a6c3958727176e136c3948d68890f162c2c68486877b186471384d109520ef49418bb689a3201c1f98d5f062e20b401c82570bb21344286830b0c3645c411081611066041c453885e89a30c5c4168257100e00e42ec8bb702ca465a1f9c317105a00e412b858b0b1218641e391bf0c360fcc5b68f0909a212a42618d6922e205945db43f38b1616241e391bf0c360fcc6a684a9097a12848fb92fb15ed353618b882d04ae4c9441c88e5261e2edc01c86c30bb2161c2c586eb22e235263928c3982be15021f9c317105a095c2c58589078e46fc30d93251072239436185d90c3235a41f987ff0dd61cac5db4b778c8a191c6c28ea495ef162c2c68d4887e7186405e8e8b1ad2162c2c684a91d8e357c57b83f316ee353461c8ef09a9b186405e8e8b1ad212a47638d5f0b1a162c57b83f316ee013c9434b7796da12c42168ef095ef18646b484a91d8e357c5bb8b6d095a2bdc5db4b778c3235a42548ec71abe02f4745804f16ee3a8461cc4ab09ba2eda5bbc4a9250d0fb61f6801502ad2d8e2618f0890bf1b2c179848b0d261c446bb4807821e04344038d5f0dba186a1dec4a9097612bc42f4317a3e239bc18b8f19077a03dc1488e8a877b47c418b8f190b0e163423d91f1062e3c643dc87a90c32460218bd1f11cde47c461c91f1077a39bc2018619062e35a40218904900f162c2c48109021e129c6af43bd96ee16fc5b6880723e20ef2403c58b0b121b043618d5f237e186a1dece6f04263a8c0358b6d0baa2ddc2e085bf0b7a16ec2018619100e353405e8d691d16012c5b18d851abe3c5c1df882f0c9a3aec0578031021204641de861a9a9b39bc5b680431d46175412a82211072239474c8bb70bf2051c7788725097a1baa403cea30baa21ec47f880700863a645db85f91de212f41e84b7796ee372c30d43bd96d63c5c1de80af020e086441782f50c8a390a61cc28f1dc92dde8af8ea31d0239bc403810d06363a8c12e806b0b1616242ec804304aa08846c1883310762db4083881318721af43658d5f1e12129c2548019026a057c04b49058bb209546e4929b0441201e751861916fa35a230dc58b0b1a391a201c5fb0bfa17d430c8807176e186c6a685ab1d4617e441684031ac235a22fcc181009a2dda201c5fb0bfa24145b68807176e186c6a68b6f0bf217dc2d085a70b1615f42c480370806461c419883b1072229c40988e50e5236546af4729821e12d42458135091a1bac37681450e521d4c93f49058c3635342fd85fd100e13645db461b8bf617f4482861b095212f4259885f96da3c246af461b920a17ec2fe8807176e17e42d085a70b16163430d8b6d0e8a35f41f991f1105a217c1858e9c9afb241402285a10bf617f44038bb70c362db43a283d110f6041c2fc85a70bea3a8c61c8e81105a217c1858ece90bf01141e8887b114e041c5db85870b16043488082f302be0584191853d10be130c45b8d5f09ee122a61cc31b064a3b3c08682f28c372414022861b08052dbe2c5858d1b1a0fcc6c4461b8b42169c30d49058bf617f44038bb70b42169c30c8d6908061ffc26e80471abe2db4258861ba4560f4430d9270900f17ec2fe8ec31afa2db44038d4d1d6e100a403c8070bf617f46be8b6d0e5614343da86190f521d3476189051ad2100c5b78345027a05e461c825710592dbe2708b6e920b201c2fd85fd1afa2db4395850d0f6a18643d4874d1d8617d409489051c16131c5b74e0b83c207540c18345066647c48fc8ea2920b201c2fd85fd1afa2db43958ec30b42169c37589051026357c201810f1d91201e2fd85fd0bea201c0b28e0b105a372e8f88ea304ba01ac6e548078bfa17ec3da850d0c321ea46be874d1d86201c5b68d6908063adc2708d4c9d6f1cac2d085a71d6d382e2fd85fd1afa2db43958ec30b42169c37588ff020e17d40b2882d23e23a8c7678e81021a3b7a6becec30bf617f42d085a70bea162c2c48d7d1abe0f1c8df84d11e1213343688e0b1a9a129c022810900420f4488091c510f605947518db71d9e041c76c4ec9808604d26becd7d08fa3b0c2fd85fd0b42)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac20f812b1e623d843588f4306ab10dc34e8d468347034c2f884e50c3206cc06984eb0b1635a409584df1a31058621680d38c32034c713413189d63aba069c30b01a6058409585d722020424098810f021a3b52098c58b0b121b4425340d3801e034c03581610256028c0d985d7008a0f4443e87ef0b16162409886d1094e00640d1815f0f32025c12291928347175c02283d110fa1fbc1de86a30d3e3d1c0d18f6e8263058409580a30bae01141e88885107a04c41aa8e84877b100c31282551d09068e742842905223812098c161025606cc2eb804507a221f43f781310a3213ac1de9192826304ac2c3858b1a4a04c42c585210dfa34a2098c5870b16346428b8d1c81a720240698129014607540f081830366058409585d7008a0f4443e87ef110a200c43d88a70fda161c2c581a302ca370c275810f026234920d1c7ed008a04ac2eb80a30366371412c8d411b723d1a098c1f707b6100c2be87b5260a059428b86211b8636041f0848b0cf6115c3e886c50d8e237496840d38252028c0ea81e1030606cc0b0812b0bae01141e888851006205443d85870b1616242c68b5316a22d545a78b5712ea068c069810f1eae1bf45e540d387be0eec09880d30fd607c40c583f907e6371412c933087e715f427784eb1b1e45b42a641a38b12162c3689329094d058605181b303c2162c0ea8f0107e604a40b08db3030605945a984eb10123bf20b0c3f30b1616240d18efd0da2129c7348109003204ac2ec804302c2003c035815f04ba025a0d1c3f3021e39a402185d90366028c78084eb0256162c68c86fd1a521e640b0c255232d028e30c8e2709b2028c0d18f0d1cd217645b18efd02c204ac08783f71be20a6c771878d090e010c8b98220890f161c2c481a109aa15ea1fbc0a309b239a402181a31e1a100c21489051ded068e05184d9052639a20b1c2871bcd058605184d904aa39a2051c31307ee186426e8d69021e04ac0b080a3008a175c1e88885102a09546ef81631cc505860b080470bae186426e8d69025649ca0b0c0a302c2377a0b1c1a3026d05860d984030bae186405e803d02560f4443e87ef0c4e18943e58725110a200c43d88a70fda0fdc087850d0dc215f46c381471b4e01746ea933107ce4d0433d816102c613c498980cf1212244c40688dd0a961b1c24643f781462d8c70082911cfd0ef612a8e7e814706cc05183bd008a04ac5b1874507ee051c6e143f78bae0f4443e87ef110a200c43d87ed0806395412c8f611b7210a47a143bd8c320ef21f9c6191c4d0d5612a82208147186426e8d69021e028a187c7cd2561028e30c84dd1ad201142eb812b07a2221440a87450b0e162c09a815f09aa14f2007c619061e3aac00780bd1ad2378c3ff8ea90146137475984b1085a3a82051c30f1d5618640078d69017a378c72987ff1d5217641f98eb306aa1b040af842d1d42121c915872501450fce1878eab0c32003c1dec4dd1ad10d561878eab0c32003c6b480bd1bc6394c2ec821303660eec20187ff1d523acc36087b10b16076c2c4858d02fa135c5b391fb16d22d7c392831106120cd43758e9f1d3a0dac59e88ff168a1a4c417875d06aa21741fb8b770cfe193a007c00f1d660fcc09583bd1d42121c2eb83d1110a2054268830f1d56161c2c49101026e057c0d08ec523f5003e1f9812b077a3a8424385d707a22204472800f1d5213441878eab0d824404375815f09b50fce2618eb1025606cc1de8ea1090e175c1e8887b001e3aa41878eab09aa3acc36083f31d4a221440a8887020e1ee40f28431084a378c7538ded014210dc74f84010c8a193474d84cd057a09ca266c4d106a60d6c17a8e9c8987003c754812b03660ef475084870bae0f4443d830f1d56135475986c107e63a941dd84030c8e20bc1098e5287e706cc1dd840316d6106474d8af91d610ef61878eab09a60c3c75585870b1613b41a48538801f04ac1878eab1b7e3a842eb84871b7e3a842c58589078e46fc74e84d10b0e0ef42618eb30d86003c88043bd9b7e3a842c585870a723c248fb87251d661af4915430f836607843d485870b1607543da86190a1a0c3c75083f3025204ac1de8da9030605945ab8b5116a613ac5e58ea9099a1d321f9c58b0b1a02f46b48de3099e105c7548ea509d6343421b84231d4d0c3e0d984030c32175c24383f31ad2394c109830f16ea3aa2187c3bb09d612ac1e8887b0fda229c6ae882f0d821b2c759830f1d390fce24385d7079206cc286858b025204ac1e8887b1102229c47284d107e63aa4275848b1a321b2c74e830b09cd0fce2c58589078e46fc40483f289a3162c2c4810f021a3aa47878e9c890f011c72943f39d3a4c3c75943bd809a04ac0d9850d0f52162c3da861907e61d341de8d211a52131c2758ea887e717c426f8156877b3acc3958eaa825712a41f98f09077a010c2ec812b0366161c2c584870c363bf46d984af04ae461c2688f008c3712a478480430bb2161c2c584b909663d5c6e18257230e13463a2883b0a7a20048c7448789520fcc7848487097212cc1fd8f56890f12a41f98f0902563bf42578f0107f7161c2c58745030214f21f9c3bd008604ac25481b30806162c2c4858d07e63a8478984b51dfa0f1c8df84a123ee3b3408480270b7a1af42e1840f1dea0fec6d98e81063609546c143f3877a) (ReplayFast.packedGroup 6 0x39648444f7d967e1a7c7bdd06304fe3f2a7bbc2df15513dae34f8f5d850241827a5cad1067e2aa2705c0df1c1520fe2fe864b107e189279dcf991e6f0a047c74f2385320a047db4cbb8f9e07d465d4f09875e15443984f0780b61afa781c2df05ba2b4277cc70f0c89390e0ec8e43056d2b0e77c8ab105822b0a77cc2c505ae2faa774cae9058a320276fcc2505ae2ba276ccae905b6337a765c5211a752c264ba8b089d871f4c9584ad9a6a62b641618ac298e30b541608c709b5736ac48b8ab0979700dc5e54ebb8d3e44426b3cec31d75136e26d8d669d8f14841874ec588de372a761c6a30d42410a75dd0370d3e40d275bc1ff018e2a5a756c70f028646aa74fd09f049e413a74dc6b503cd3a660808e8b882e113273dc1af019137562d985b11ba939962af856b0949398e66889089cbb1eec3dc8b7f1cc6025c0ba81e7016a3972731c7bb0f72007c8de8e5d9cba2dfa72ace630d423952731d0a50d464262730c1fb1aed110e221807507dd39761ae868e9cb333ac8474e558d3e425a6bec0171af932ee8da8cbb075d394623a91ac9c8f11d46e5c20d0b6616c48d68dca91f31f2c47c488d908622348cc4e4386ba02d43474e2784820ada6f1c1f51bc5382e05782b69bdb48e42cc4de38a4235da54bca9703ba03f26ead1af1b9704146d4c0dd0d2d363e81d91a9116135de3e99297116134268f6807e99d7017435f4b7b8eba47525b4c1eb24c91c0609184a68bff1c045bd85ff0bd20a5c83e4a978b6616c43dd8d7701fa13bc06d86968bff0a5c2ff47738e1e1cc2332c70f152d17fe3d787a70f2616cc2e8907d210217ac8388281176e41540578275056241242ff824504c60cfc7c9805b0cca337c16d86bf8076363a332c2dd0cce338a2ffc28120aa16cc0578275056241243d38da90bfe0ed4911820b25e23e4c1268ab101de109c83b45ff8f4e36a42ff8c4b05aa34222ffc7a71b520a0482a85b3015e09d41589049042a1a5414c85eb20e20ee47308e5d0ba219e433287750ee6106c83a8ceb05aa2da45ca81ef075e21d4437882511ba06b435f85ff23be45f2675cc1719d609342138f9320ee10dc8398db980da47aa6d5c2db05ae305a6d4c2dd05be199c16c8ab5239a306a6cac3430c81363e03f91bb120535660c9836a96f71c045bd85e921492dee83f87af0f4e1e4c5bd833f1ab20b741c08d3c9ab3337c83f8bb705be338c1c28ad1018e2eea47cc70f0d4a1cc448688f89a9b07fc082842701f92dfe06d82b696f71ebc3d3879320fe16dc2d9827d176e418c05784af16e209d48288b7b1ab20d8417d8b7f1a9a0b546c74b7f84fa418c5db80af2446030c9788f99049a2dfa6c7c7bb0f72305c48b824d1f32012407a92bc96f72edc3d382d916d22dea6c6c8d111de1a926c4cc4905ba30626c2c0db03fe04126bec01f012535de0e681d901f9359601d8bcb80b6192c732807e8e0316cc2e88bcb0d461c041228d65176e0a5c1409055015e09d415282b1209235746b6c42d20e1359612286a30b66174483f827d176e418c0578275054a0ac48288d5d1ac310b48444d5f80da0fba6aec5fd1abd1c065e58701052e1a8c2d985d1176e0a0482a8b71015e412413a85fd049e0a946ae90711abf189447488ed02b2220c8b283ce9abb10b45db47018d461ebc3d3907f04fa2edc8318b7120a2093c5b48b95070a1c046254d598f5e1e9c1b581cd03260ed46a682d51a120e145e24d4d98960e0460b4d47820e1b0c08682f497972f2c5b74d418d2a152a67ec04119cf39641e74cd388d61a5a5e5c427176f2edc14b82951f952ede7dd829920fd2046221881096e316cc2d88b7096ff312c1c28b9496f70b7416f8b77076a082c55a838515312dde60d838517112dce0ff80fc8ff3016c43d888510fa056440187ef0ff12dc6158823f003e09d25b7d099052e41da5b6c24f20992da606392152446305c5b3c2df154d2b961df8ae496c7146499d476b8f5e1daa5afc1f723a52d1602083ce8c8b1f0c3224b3f9ab22cfa59ec7c524f92c4e3e392e095f314546b6492b962624aa3c6c2c50f19133e5b884ce81a714540694af78bae48d24bfc5d31b5525f61d1931892eb1484984491d8afe2472487c7cd23610fce25483f286af0df41ab44c5898a3eb2462c1f1252122c63e988c490bf0374669400f801e3ab2419c33f0731201e147827b21911ffe0e681d902051ff6147827b21891f5616182c113711e3616089388e53006c00e920a8d8f175c481467f8bc20f4232cc68f04e1193e39192e48c9b181430387be8c8b146c73d43218e1e0c82055c0af0156456a30dc7b30f5e1b7c9054593804205545bf454d8cb2103a2a5c60d07dd13c62fe822c89df163406e81e689cb086c1e186150ebd13764be897f0b9d136e3928b0489b315fc2c18d7089a3339c22b8cfc899f2dcc5bd8b730a2635c2266c68d0b9d130e3d78844895f02bc13b44878faa1d321fcc589259d0fde106847902050fce25784bb09723c4c7848efc87bf1ee43d484770d6d0d560c58354877b143c48a92ad0b250d560f881a883473d045b58eca82c31b0c17940d38f9a07dc45882a2814706cc30c80a301a605840d18e05017a04ac3dc87a90b1a186426f84130856107c79a8f6f0d620d547a341a382c2034c96e81b30f721ea42c686190346380405e84df0826)) (q (ReplayFast.packedGroup 6 0xd1c2dc80f3029a363419f81f70fa20b7447790d70b32305c4678819206a099403b931522e3050c1988caaa06b09ec149828f04ba0ac4268914f206a432a6c6c5b901e60a4c0a68619067e07dc16e867911de363486bc52119c139768688e5d04413b162d985b10d2e3b1463748ef85ba115c477869519a936363e88d8d0b31048609081e69f631eec3dc80f7234e359a7cdc5430922150272ec05d232921060b88841044138ee800917102b223a49a74da9908205c2683c047044131c60a68bc5867e39ea5b8cf9f05623e6a268c2650562435c35190dc82e3180471d414d82e2053474c820b102211ac2d985b101861a5a1fcc1ef07061f220dec20d08ea040a0a6c14d02e21e9c10583b50b6616c4061869701ba11ac6ea834106860c4c3208e5d0be50536079827b05260a3c0b88be1029a3ec412381bd21962dc485642bb83164b34975414d97c203cc13d8293051e05c415d8da91cb23ec412a824705aa094c6808bc522e6030407a80f70092036c34a80b9029a31c485d414d8b6e1eec3d787b90f4e2dc4495806b21ae053419a83330062341c5a683f90a420c3c26851739f3e2dc47cd4fb19cb230926d4cbe10d2a09ec149828f21962dc48568247184a36a421390fc9b530b746d4431d869e190215dc0c702e106f618984751b9610b463885f2835706ac0de81ac82e303cc15d831d048e0a4c8a7829116e23f4a0b6c171037e05b2706cfb10d3e3eca6d5c1c3034d0e261c89222863b45cc8c08ac30d2a245c33c8343065e0e1c1c98307063a30bc5ca8c4b18922fdc603827b0b0a1f0c94583a10e1e2e0218ec67907120a4c13d914f05220b7c6d58e0f1c1a2dc47f18ab5154a2a8c3e58fd3063a4a2c5c0c7551701461e0c487551d5946068b98391122d45ce14782931c4f0a447f942bb9586245c2d887af0f4e0cbc15d8015002e0904713831306160ed40e681d106d61a3a713c917065e2b0c15d8051068619042f9438985b20b7c54c42bb8b6616c415d83910712032400f80df1c4d0aee3dd87a7076a488c0e8809b01920adc00f82ba9a83420403a8d40a2cb338416e8d3a911b1804032888d045944762a18541097e142a7bdc2dd05be2b4a7a5c2dd05be2b6a791c19722a13a2e3e785fe9b572acc16f8c4895b32b6416e82df058e2aea6d4cc0f08ae30526cac073048136266c482d505b2341a468cf231ef503ce6d488d101e6098c6ca4da991a203cc1318e9898e3098c638864081e736ac19f80f2902316cc2d892011b52040a079c8d11b5609748b28e8b167e3d2c04482450ba203cc8b945ff83ea492a079cc170bfe23448b28b3f1b5609747459181102244740328245058e13c40ac88e905ba3d2c07980fb0bfa023c03b85d10f761ee472181e7028211545a48627260211d466e518191a236ac12e91651d162cfc7a58089048a174472a91738bfa337c60b862505861a54474854b02b244748b8c06509e145968b285fea2db2d646938ed90a2e34d28b2c313085a17ca76cc37119be2d640fa816f103221cc3e488b11a7a15bc69a4e7b9e063b62056c0ad1cf50e2625783890135457e8af90889eff01340494dab9efe36aa8afc2991f7944767df8299211d36ae4688dab122d3a2e82882991f6936ae1a0809895872b0c16f82c705b22a8248bcdab122e2d9e16e8b669cbb012404b806d1d1531c606d87af0f721e9c07a80491cba24ac035833d012d23462d985b11e96234434b80dd08d631c2888c33f182d31c6082820b182f4444477c2dd058e319a468c5ff1e9631c460b8f7f04be18d419f84551c86036c1b887bb11a2337c47790c588ea34d2477cd3b1cc23b2c28a8b592556349a468ce430c320dc416e8ce108ea0b7406d87bb19ba2344290851516924aac66c48d18f960b7422a86791d6e33745dd81f10b32234447786a50532199c1878ce30ace336a60bcf7f04be2dfc06d86950c6a0dc42d98dcb020246bc08284af040a0e3c60b8f6b9a762d6469a85211ed5305e16e8cdd19aa338c22b866721312f8660b82dd058e0b645f04f7f9efe413681b8c250582320281bc2c705b22f8a7bfc0c31d313cee8d78e99a09a396616e8cd385b23032638cf4b0bfe31c466982650b6616c474c84431efe396434b80dd1d8a40dc7148f3b200940de7d68c811a6a0b0c66f834b069a3b2c5ac4e599efe16c41328e990886334c12280e70ba2036c1588fad1cb23cee3d98a9724d2073c1068b590a12431469a4e599e76108c72c828120ae33ac82c4f7f8a1a3a6422a8cd306e211d469a8e611efd3a6666983710b6616c474c90370d2e0374082820b222332041618cdea06f372c13287b30d2a036c1199037020a152c69a81cf040a14245ac90c58a2e349a74cc5b304ca334c1b885b10a1a40dc34b80dd062617cc74c80750662090a81bcdcb235e3dae69a8d8f19bd334e72a85b30b62334c2d88e5504ca110c12280e70ba23daa7aec19d06dd39662118e5898e340dc7a585ff0b6641341d88a971eba38a46388c249ebb3d2c81b80c3209931c679d82591eba429260bcc71182e0b0c5f5508180ea08fa826cc2505aa337a821d1bb010940de2ff83130be6107c72a503588460c4c2f94fcb9a76148469a4fada1420a0482f4f4b9e963df457482db1eff0cfc66f4f7d9dbe3d2e16e82df05b23d2a7b5c2b11e763df42118f6b1cb3) (ReplayFast.packedGroup 6 0x42c2176cc6f05aa2fa2068c0d104d7401c05f8e0b017e089e345909682cf0e043e440d1a00e02fc42b8b71017e4aa480386890cf22fc406882c11c1604b61d18c2d188a16143e18cd3065e0e1c5c98bf51f3e3012068d2a90d121a2c2e88679194232244f587c30b0a334c197833f070e2e9c6298be918c207ac0c483a102861c3c3aa8cd111be23843d0881710ba072c43591b506420344945824d05de0bb41358167025a089a5f8d00717e2313a62ed2b9168d2fc61608b71017e382c954868917e12ffe3878e630ee52fc61d187c7183a309c669832f070e03542908b8b17e23c0c5ff4c4f96e202fc95490070d1619e433881170c6607dc3e3857f17c6320c290832f070e313c62e83a11fa543167c6828120cb38a483250b3a1660b541608b2aa1672c441618b16a1630b0c60a4c1998320b541608c7298332fb41618c18a12f425c16a82c118cd425e5f182c3181940d613d829321b540063188aa69c1718cc70548578c62382a3a8c7510456215a5b6cb6d2001401e5b88477017d400684b824721613f4e3878fcb8eaa3ec65a088de9f3f03540f591869eef06247564b6d84aa2db2781c18902863e0a76cc27b1f3d37563198aa691a3453c4684b71817e1a2c6ea8b7115a20b0c55e479783ee1914373879716253b1656b82c315812a4654782c315212dc66ea80bf0d160b6c1628c668eff2dc43bf4eb7a6721cba743c35b04e539763878cd09bab0cfc6ea4e3b8a421f342cc4e0b8ce2045a553c67108e6045a167c2cf154e0b541608aba954f0b3c55082c3154d0b3e16b82ce9bab02fc3458dd51bd92ab66698a99041e15ac1888313070e2ab41398c71825e1b9c6384ded957a0b045544dd5817e1a2c1628d7b85ae2f8a6bcc671017d334e1c892a097b32fbc1628ab481e707ac3e1852125723a1a05fc0f3068202fa079cbd901e602fc66980c3067e35d659b82c11641334e54a82d7067e2c825ecc0bf068203cc05f8cd3067e2f62669c0c3067e32fe16c82c716212f6616c82df15192f2e0a484f48d1f382c3474b4182862064486816f04b21dca57fc07b262120465e58dec81e702fc19f80f310223b7a420c27f1f79204642080f30d2f0b647bb40f381e602fc0af8841041616cc2d880c30d2e11ac06e8dd51022012420e809700da113240dc1430f964c4498a86a3103624443b94841867e02fa15ac2df15d502fe74c82b519a602fc73d808f16b102fe1a38e3b05b60b0c66980f3017e32047e58e5d15d115de28f8d1e817f38ec66980bf05b62ba205fc0f31d6e036c7238eb70d2a38ec66982b500ee1ecc05f8577108235e457f8d750fa605145a048418f660ad46698e3b1d6e1a5405f857701b6057c03b87cf04ba2dfc6938841028a17fc14782951f8d15de2d88d5f011a16e42db85090282054c69d80770f9e17fc147829504ba382c7e340bf81b602240af80770a8615041988d3b0f7615dc65c814326223a2c22a837f017e2f422bbccbf02863a2c1c0837f1af615dc5ec4eb79c760b0c6698c809c77334c66f4e0d8706363a669c2dd1c1a334a05fc1ff017e040a706ce7b1c1a03cc2d985b11c761a5c72ec0db1c8d05560aa84a49c8f10c40de4e3b841a037423784310205383673d82dd1c1a23bc66e4e0d85ba337415a8347011e0b745a487d105ba01dc86b91711681378e0a18b409b970bdc73b4da982860c8247bc1f106f2489a15ac2b51d3115b63e68a96856b0d1c73d8c1701e615b46d48e470bce099415a823104463adc47b8b591a7632e469a8bd1236a0dfc42c886f116136a666f856d8ada3c0a5b8c8e712152a5e0fb88f88adb0d1c16e8c1701e6179c13282b504621a545b8856d152d31c680d827b20292a5e07985e7182e09941188695056a0b745b88c71152e0b746704a978bce09941118475152d36362d786ec952f11542148a9703d22d243e588f919b931c660b80f30bce099411882dd19552dc61118dcb245a04140f48ce119ba33546558b490f96115c47c40bf8b7216dc05f48f9a36a148494a48f7a45a15b6214926889a32d640a6c2dd169103ce2dc814d067e16e40a680f309a20d145ac44d185ba0d145a440f38b72053419f80f28887011c1e840f38b7231c426880db0d2a0a94221815f01e60a4413d8293051e053412285d10b6215b4131825d1abe2dfc4208fd31c76401a420c08d00ee16e42db85b30f761ebc3dc87a701ee03d405784af22a2065c0f3814102a604741b58ed922da143439b456d8d2a039c12285d10ada0994111823305622dc42a590dd00724344352c05d0c6b34249a7456d8c6a15b422a8cdf1a76378c862456d8c6a057c6e58f6a89a316e4888814c888716e40a683470b72053419f8d8d05ba0b1c2dc80f305220a4c147814d048a31c42db85d10b6215b422182650112305c34a80db16fe357c35280f51f62134402186a3044242ec6d4912e8d4b3f4c7f99001062205c470681590086462a268c5b70ba203dc07a8fb121664494021884088870b7416385b901e609ec1498c7101ce053412285d10b62088c12e8ec509a20ac45b88443007239722b6c61904c63b1434a903511f20cc433c8cdd19c232ac66a87cb0a3e0e8438785850d4a335c47b856d0aba2374671875319b523e613190350c3219e41988e471a0623e4658503588aa372c66e436186c2079a6c6c5b9029a))) (q (q (ReplayFast.packedGroup 6 0xa5446681c3104206920a6c0bf0d160ad447c8321029a2d345bc82db05aa2a54590856b0d16261c59e414d864223e40a64321864215bc56e457786fe04bc3a8432191f21a2c05f8add0d2e0c845178d890ad62cf2190cadd0ad602fc34588f906422b7434b8bc705aa15dc5e4868b0ae22cf44d58a6b10b22a2a5e4cc4b186e21642b88b94978f1a2c66f4b3d841a2fb406d87a708ea06f406091ad1af21cda56ec321056a1a2c69a4321864215bc16e88f9056a337256ad3390e610c8616e88f9056a0c842b88cdc86430b7416c88f9056a02fc56a8bed064215ac34a87af0f66340c5e18a29182a33a468287cb070a478c2c286670dea0cc46588add0eaa1d4c66391a919f52b7638783a10cf2237448c877c86430b7447c8ce1017e0ad447c82dd15aa0c8406d868b206a2b745e38cf3025e3e7c6ea8bc895bb02fc15a88f905ba2b5419080db0d1640d43338f9f1baa335c28f8bbb025e359c2cd903e8643340c5e18d0519e207ac1c2851f025e1b9c59e891f0642248256ac2df05ba23e415a8f4b15ae2b7454e8ad50ad63dea56ac1eb070a04bc3738b3d124220940d3818b0abe2b525e4c4751acd206e3e1881a91df0a4c1488fb2903707ac28f812f0dce4602408c75324350ad615a868b16b2204415a814c9023030c34582b516b20ad416f8a92856b1a2c4088d3b10220b7467080c3056a204634b881b11f223bc1228e3b10221a2c29086951972337c0a18d4d00ee3a2c1c0837f1a7a15e45e44d4d99be036c2c78d4d17920dfc7b548118d160a940738811197138ee19888ef91f21a2c74c481b91f223bc16e82d90d2e039c1528e3b103632aa71dc8f90662396247cc0c30d2f1a2c73d833f0d163b7c19f8696902307dc71d88cf121a14843e6814311f2204498851bb85024152379c6f30f2546c63d787a708621e4a80cc29304f640626acc38d1ab1206e0fb8e3b119e243429087d1103546ae61581c3232d356617e8d58995f1ebc3d98cad195e329c8d4c49705fa1b7a8cbc12f242d28be51782dd151124f649e82df1391463e302863ca317008c1f7437586ea363a8c4c1f908b216622a8c1ef07061f242a88e0a9fa71c3c3e186e71fa5461e2c287550e1e486c3bd4dab871e0da23a8c1eb0ea20eba1b4c6850f5e0bf41b44859825e07d41c187c90ea321cc43a8321903220946d541878e1e050c1d187c303d6216440288dd236a0c840c38750a303050c3878eb6a2e7073c28351718a42363a868c193071a43421b4d0d106d2066c13a516d83ba04128a7cb41119e1652897c1dd0205449623b8100a1bb124c28350db8f4e0e1c86881cd0769434634287af06d60db410f82fd04ea00ac9054dd5841a375402781bca18b48dc2ca50b783fe037406390b188d6040a322c1f70c89419619f9036a06b194433b42f783260e3417b836aa00f196c714500183d6165446788cd103220846d5cdab02d53f4e668875506fa24643bd48e38b06491c3a988c111c53eb61ab837d03124b9a7cfc6050c71133634884cc9d3f150c8bb4e6385fa0daa705c7c30dce1cba6eac7bb0f72045409f4191829606426bcc53f0d2a1ecc8f1859322a113d648684f50dc24c4a627c7af0f66124c37a86de952f0f1c1e185029037050c40d8a97102320443b946dd843e0f1c36e85ce986b012404b44f58e2205243d787b3116a217427a4c2d86020daa615c51d03ee04bc91c920697db087410d8b7e95672acc74f4b7182a61422559c255156513d627a92d508fa0bac36f4ab3848e42da4f5c9eb18e91dfe55982c30efd09ae76282c518dd02fe05f826a95671dfc1628ad08eff319c16d8abc817f0d0405f40d181a20b5c1608ac481a32fb41628ab2817f2dc405f80d10cde1dfc3198c0482ab14240aa8502983702cc13a477f817e1dfc11340d18efe03445b880bf0d162ffc3198d79180b11dc08b4bff97fe0b0c1608c1a97ff31d416a8bee8eff2dc497f877e954f215c71490048eff0344553877e97eb156c0eb850a954f0b0419f8c288eff02fc3458b7101a21dfa42bd0351f591dfe97f8c8481a32dc405f868b0b66034458d850d0efe2a9c16088570c3217a435386310c6642cc59192a906e21ccc373856b16392a9e3bf80bf01a21a2c5538dd521652a9e3bf80bf0d121a2c597858516e2034458d850d0cf24aa442b86190c622ce43e1832f070e2c9c5ff8b288e672a9c399477f817e1a2c3bf88570c66425a5f9c75303161dec5f8d261034d2a9e14990c492370514386891a93d731cc3738c6a905705142ff477f817e034480080bf16e2034458d92a90d121a2c2d9867910ae186435386330efe20aa432c56b192120ae669832f070e320c1d182c118622e5c5fc8c090b0a0354415477f862614343bf82c10f860dc42b8856b0abe27ac1498299050221943738c2b186a2e3c19783870b0a062c0f58bf3180206a43878cd1103d27ae3e183710e661b9c6158c35065e0e1c2c292eb17e6300472e89188eff0c4c28687c306e215c42b5855f0efe0a4c14088650dce2f9c5d1832f070e07ac6288c5f1682219c9454865a0ca3e323bfc7c30e661b9c5f38ba3191a0cbc0f592eb18a22d0448f47338f861dfc3994857817e2a9c068482b83d606240a1831f10ca20aa068d007017e382c06842ef963e0b0459a40d1817e03443458b2d05822c62176c2ed0582) (ReplayFast.packedGroup 6 0x32444328ca10f8e1bd418381a70dbe125c64d41a793e627c4905867921b60cbc1838c6318ae313c1cf8c990a2e1c44364416d83d611dc4f889f3025e172c6508b1b0abe143464d818b034e208c40f8819117e05b49238077193204040828593018a03622e5c12f0f8e1474800454f82ce0ad42b780d102ce0ad458d850d25520dc40a6856b0ae2157c2a78bad17462e943e186e70ea61dec48f890d1c161c3c1978b9a8a9f03440b382b5255215ac188855f16361434189820b029a1a1423c92cb06e202fc86d83070de6172c2a789e313c2482a2a7c0bf0a9e31c423e89f713ea186a379c1eb06e21a2405f87af0cf21ecc86d833f065e0c1c2e586df073e11f42a78c93190e2f9c62887c30eaa16143878fb08a9f06240f5812f18e2069c64e881f0eba22fc2a745cb98ca31c462f4167829a320c0b3814d0b9615e45d045cb82ce15bc0a68c7f0a42172c1bf8d8e8b9719cc05f87af0f4e275c4ec920b0ae631ac2e583710de5172e05f89d913ae482c8cb81891b56316a0b3c14d02ce320a0d5c1cf225d059e0d5814d0b9615c42b5855f175a2e7c5d18ba50f8607d41c081670dce1d4c7b945cb829a1d442e58c848ea3053463f45cb8356053429085cb0ea20e046c747518aea2e7a2e5c1ab029a02fc2e583810f2e31e22e5c7af13ae27644f58c6b173e482c2bb8d5918b515de3aa837b162506ae068814d03561d4458d850d0ad6157c2e58c7519261f3c2bb45cb83d61f0c1c285cb18d632340b3818b10ea21c441288e711f206a22e5c7c303d604bc373875b17e631b2181c5cb0b9211e410686870f5e0bf4181836f03b2066c0828e4722a218fc08b475183d631bc65187cf02ce21cc43a886f116a21b43ad8c8f017e218c4f489ed24161a2464485850cf21d446308cd106ae1c341758c4f192d1d464f489ed24161bd417e8adc8357053464285210f9a07ac1c28595119a235c4738877061e059c636856303d61f34290859511ae21dc0b388cd10420e144f58c6b01e604bc14c81aa81a305340688751109a0b14160833f1519216618f826b10d20a6441288f6909b05340688a8f05ae2c4419f875195220b1416d8b2a84d70e1418f9153168d03460a6826b0efe1d44068477199a62eaa3adc51f10b109ae0a680bf0eb62b643448771109a24dc16d8c6913ae2764905856f04d61f342909189119a20846d58c5b0af22e7c05d88f6926f21340a6875b0ee22b6405f8941157624fc905856f1d8a14846d58ab906e6363a426c14d0eb61dc416282c3109a15bc56b484d817e0b0c162894d15b2253c9058dab159a21342bc8a9c909b06241bc91970ae62b4a3b8c771158a0b6c6394771858a0b0c56d475b829a1d64068c33f01a11d6615a8393041d1d4619f814d056a28bc3428751058a0b045568bd88ea30cfc0a683959af62af215ac12d25fe1d4416282c112921d640968751029a0e5416282c1056a0cfc54c42b5865e14843e681f70afe1a243b882c5058202fc33c82b521b60cfc555893712762a8c5528269031208ae0a1822a8eb304b40a692ff145d1b262bf8b7b240d08ae38783a301aa25f4426891111c20ab43b9872f0eb21d6c11585d51b1904b63a882c10cf21b244a28689131a4aa419f812d188d263616282c112930cfc55749458d921d441608321067e310a364c751058a0b041d18321029a02fc3d386790afe07dc3e685210d920e2437290db128a4aa4197833f060e2e145cc898d131e2e1c3878ef924161d5446f8b8f189e13d45c849458f4e0e2454f46e587120cfc5ca46c98a421f340fb875105820e8c190814d017e1e9c33c86c904160ed4197833f06260c1c1b88387056a1b943448945139e27346198bfb1876482c30d80d50286125c4d88c40928b1f3416085951196233443188e7063e0c3c60089b5136e300c90584970c351b963e6857f0746312c5fb8c070e1e2e0418f46c9945e02fc86d8689058a0b0433c832f0d920cfc55a46c98a421f340fb857f0746165446788cb10ba2434431831f128a25245638acf0e1e36a406a88dd0e5e1b2437281869363062c7c1416f8f761ee413a80af01ae079c07e814100ee05ba187c7cd061e23e614c92ea8ea305344d8839525fe0cfc3a888f9056a15cc55f82d717cd27468068281202526c6190814d017e19e454d89b113a2334c86d832f067e2e6c5d68ba717062e741d0870f0f8615fc0fb85211f9527463d3820b076a0e445d449b18f4e2a6c10583b50642053405f8679156e1a2419790db067e0c4c18389b113d227b46518c8918a63184905861b0f8616141d0870f10361d5423e8c8f11be313c45a82a3192d26c60f587cd0a420ad44d88c5917de2d044679206936314843e681eb0cf2165446788cb116a22fc56089d515ba26c45a089d093ab1f342bf89d51cba274a56ed20b0c36313c23e849705464b0c64a4ac197ce2d046284ab783d6327c3e685210b2a0cbc19f88cf18aa2d045f54a9b864205343d38a9b156e334c19f8750956f0e245d44a9b865e02fc33c81eb145e1a2486d8a9b1582328c6448c5318c21f0c3aa8585019e0e847bb4a9b867e14843e681eb15362a848a78ab695370b5c5f28bdd17be033c1d08f02945f0cfc56148f995820b5c5f4475195360b5c5c142b58f9a0ad234bc65b04e50c8634c814d20ca305a15ac52103ee46ac09792071856)) (q (ReplayFast.packedGroup 6 0xec363926f1cd50c861908bbb06f2330215ac75905690c861bf837317690ad619082b48f773fcc865828520fd0aa602e82a882db2c240b68b568f1f148466e4771880a11323acc32103ea07bc58647518eaa06245f8877c85df143417747338dce146c424472988b23352388c0ef25d11bd63e185210b290da638783690c32050c745927b19750bbe17783028de71a1413246e5a28e166c8a0469791ce1de208ec11d00611a1e38783688d0b0124049465b84061cda0b6c15f161205b428f8d1c8c371a8c48745cb8d8623ca2c9c81b19c5153e3d787b317e9153623b843282430374858411d8f761ee408e812089eb066c791446f841a03742378102865b097419644db8f9e0eba24bc11b027d0e5606e844c86d31f3c784432183f607c40fb8b06861f193c181cd2b16090bf60a2814319690bbe54b8b7085db073c8b642b5969607ac5e142ad899e2c2426d42a98bae1afa135ca4d148e145451f42678bba1afa0b7c7bb0f5e1ee43d3816e80e301c41f7422b86820b3a0e5c395058a37b20e1ced91f3104b632d827481a304b40e180d106823a620e1c12d01a20d04113418798460b0463f416fa3ea090a0a6c5151a4d04b61a280d1829a04b4068816f197e35d2068c0d103862c6c286812d029a05bc85992a9062611e411583710d0a1a2433c8cd3070e4bfc197856b030e2cbc59d8b0316622ca459385851fa5061e16081cb163a2c9433086e7030d072e1608b01162a2c943e1826a83870534096816f05de08ac06881cb0f9a42cc9548cd3070e4bfc19781c316762c0c5988b2703e23be20e5c0d1025a05340b7822b21664aa41c392ff065e0c1c8598cd3017e1f340e1896d12de482c62781cb0a2a2cca115cb3905822c8a0e5c57f017e19e43e681c312da25bc59d8b3316522c9c905870d073e1d5427a88de83870b045808b1510b22c920b7c33f025a05340b3cb2d05862d22096c0d1029a1e9c1908167058204b40b78be11892082c1da86e5070e4bfc15a831106261a5c6258c710ad630da0d6c1cd256d05be096833f029a305a096c16f025a059c1618cd319c105be096868902ce03440a6816f058230645cb8c3125524bfc1c381eb065e31346048bf9063e06240a1897d10d105be096816705860cfc670416d92ea34da096c12d0ae605b40968167058606b40b78685029a150c3398aa6835b15bc09641a78ffa41dc13e905c82db1d64096416989261502096c16902ce0b0c096816d0aea2eea0b6c1690ad60ad20b4c12d02ce0b041d180d102d20ad42b8816d067e2e620b6d2a90d1219e40b64187822e1864399416d8f860dc41c3833f065e2e3c5c38b8d170a1b9c8c3416982ce0b0c671812d02ce0b0c16080d1029a02fc0b4820d0d0a11e49658b1b074615c428687c30d121ebc33c8bbf177a2e244cb89990dce16149058331175e1c3c397890911ba33443a98bb302da2f020b4c16906f60a5413e837102ce0b0c0b7812d0d0a03440a680bf030e07fc23b80c72596150c7ed4187932e26645d98369241505be290851f19e105a60688477025a1a14343868902ce0b0c0a680bf0f6605a42bd81ff21a2031c96581030202077406b854d0a86357c284878f198209a486a90cf21a610dc66a41698ad22efc3cb8bc2825b04b42b580d1025a2c6c286820d029a1a1423c92cb02ce05a4954831102de0dc41608387067e0cbc61d8c0b17f604bc1348143201a0a445b4416fa5520c4c1b881eb05821f0c0b78387067e31c4600416981a204b458d850d03d61a240b382c3074605340b48bff19da33cc2c280d5025e0cc4659814302d6205c402818b0abe33fa0b6c2fd1eb905a60b382c3017e05340b681eb01a204b43e1816f041a1a1423c92cb0582157c0b4818701a204b4106814d0d0a11e496581a102ce0b0c05f87290e0e482c0168a1d027e31c20c3c7c303d6289450f812f0dce2fca0b4c303198a206c0b4416f863e06241358869053249320b4cbfd0662329a096c0bf029a059c161812d02da1a240b4816f19d2289c51482ed241603542c28d0503d60e8c0c38cc7063e062443483310396050c65841878b0a1f0c0f583a30cf2158c17e8cfb189e062c3a9891b19e905be05f814d02ce0b0c0b6868902de28dc5198bff19da482c06a8a31146a14843e6857f095207ac1d18679030e33241348189066208ac65941878ac60bf467f8c4f1362051467c416f8a421f342bf81eb05860b0405f87af10b2165446788cb119a239c187816f034e061c90541a7843a087c5118f5d1415061e25486f5030e32bc19885631825061e35e890d10ba19e438787731b5246d427a872f0baa086417582a9030e313c510416f8ac628920b6c6850d0e0dc41bc8385146e28cc66483690b9d05a60688477025a07ac0b382c3029a02fc0b48d05144e28a467887c30dce482c0978bf319f6206c5b18cb119ea126c74f416983d61a1434482c3017e1ebc33c87b30f9a14840b48ce5143a287c67980d5241621646628595119e232c46688191096239c18782fd19de06741b782671c5205bc1568101039e088c03b832d262a050c65641698a421f340f5812f240e465c46788cd03862064410816902da06b20b3c167029a0c84640416d80ee40a20b3c16702da4bfc068416d8a9e03440b3814d017e32943b889f313e2482c954837104161a243d787b302da) (q (ReplayFast.packedGroup 6 0x91412480a90d860a1c5898b33161202c40578ebc8153219c2c187ed0b0a0f8c14e8213020e0ee42e8879f0f3a1e6c0e281c701520a1c3318359105e0bc43018861064502a62c187ed0b0a0f8c4438b390ba22c441dc82130f3e1e740e281c703920a1c33180a9105e1fac08988d88027039c009809d80f626da009c5830fda16141f18213110e2ce42e8803b1622200c1dc85b50f3e1e740e281c70102091412488db0cc620bc36187f7002602745898b09166737fc5a58df6962738c471291b71c3d2c260da92c4899737fc6eb8df3098a380a002c4bd00090bc636182f087a717444818dcd1b4a011c8e54115822a03bc589404f9b8e174401d8b111eb616d42c1857f09960f4c72284bd07a2013c44084bf117a2ccc7b444cb8b0a16042a98f39120621ec4438b3907fe3de405084311c1100060008b0c809f160468d4001961216d42e885850b06000402b806d009e0f2c43d87ed110e229c1f18b3909123c6c78a8b4b168d0f4e26591fe809f00040368057161216d42c28583096e12f4258804f10f61fb44438b4707c62ce45b88e6d07a63c6a027c5a323963a0c70d8e7d008205ec0278ddc80032c2400085d116d221ec2d191cb079645f401984b71c36024c0bd8e8296d3229c5b484b109112da65848887167200042da85d1168e012c049815f02f62dc41e58b6911012dc625484b71eaa367c7994b69917a160c2bf85251eaa3ccc5a5c4cb1b3d2d1e58485850afe2d1c70d917d10fa227459d4b4796121a8455f4b0996120452588c4b116d104565a58e888003039c000805700da16142c1857f1626118444d87ed07c639b2000c0e70b6a16142c1857f168e12dc25e84b1022a2c4c230889b113a1fb443e91cb00020f8c7368e1b1cfa1314741411581ce17442c2857f022a2c441e74b4781ce17445a34b6987a248f42444b639c1e106c79e44898b02160c3608488822b011c08a8b4b8bce3a3a5a3c5850afe118443f83ca822b011402080330b7216dc2be8d971c12391407a80f1022a03040184b41816200c21e9c04707a60a7c6f943d396820f4c43d88871672106c78a4b41897a38c459ec17b009d2cee350845e967316142c0864707f92cce0b28524964f01fc40188a4961b2c347888e95085a2c9a598c5850b064b7a597c3cf165721f4594c89d16392c9e1488e14964b02841ff4b238d3a117a58ec6a308bd2c562bf85851a212c4e2c2857f0b462c4643f8460961b3a54584c5850afe168c55f887d113a0b7c2304abf8b0a15fc55f4b078d960bca582c6f10dee133238cc3a90e321efa581c7090f660c8c11182bc960311c406d916715bb01d456e46318c6218b42e744738fca1a2c2398ab695bb18541f74adb8e3e142256bc3c7092a4452566c35f25d92b06345916715820ae2511c5bb0b6618fa239ca2308e6167a511c68b0fca166c35b866d041e1a2c3f2859b0d6e1e442c383a5067e0e1c566855f14452b4e0f9807b124d2b3e74d9166959b083c345832f070e2b1413b8ac78572456c0708240958b007c06f824122cd1b5636c86d50f7d2b0606f8276957f168c43f845e957b47ac304807100ea459a55dc60b04812ae63058aa30676090243fc89f10fd2ade23986b8955b1b3c36687be954f060412e80989547097c9064a9d83da0e1405d81a895371b0c0888161152322b42454a8f8ea61de251bc7dd23211c562f386388e271c5438985ce946b0d241a286409463077422845998fa207e422e8598810b1c5c2844083810a00040414a298caa103a512c64d0c71288e8eb864c94432ec4018911500d60af215fc21b057d287e2e0918a943b16c42dd867693ef01b404a42bb83da0e1405d82ba93eb194c33b475f8f5e1e8c35b45378c5e18cc3af40a38146001a09cc2090a6e04ce3ef8736800b04e400281328c6b017434f85d304b218d24f9c10f021a4382306c3c30c1924265de8cc306fa33b2168c90905a124ee2f2893a809f06d402747598cc21d624f8c71b21b927ae30a908092931634715451b9292146c69b850f1a5127a63078d40921f1a9c487460d8c1a173a4f0c7cd0b29276607b811691f3006401080968f770a2c3dd451b9292146c47c46058c0a17ac31e49499a3a348428a8d18854329cc53c847f14d50a2e4a482a105160a747db494992923eec1438fd492930a7c4a440238036008c04b49d780da152a4eac17503cd273e6228c3d0a322c7a4e6c925204a12e4255903c936f179470c423fa3a208fa377c5e1008a12f437749b587264aa24ccc51719ed242648482c905c6327a168c2d1182926365908517187d25d614d8fde92db17644a7c05d1045252614682a120a91c0e38186f90a85029e053931e850b3fbc83d8285218d1bbe37783ce90970a9c4254945821e12cc880493f864a0c6249dc5dd0bae42922efc5d90bbe179488f423f8c1e08fa49bc03b2335212e1288d64892f0924425404f809e132c24b491b8d821bb2426c47f025e40ca113c84d25fe089c42692ff1d31243e30285e70c79242668082cd18dd0b4662182d117d123e62888d2491ef0bb40d6810509de01c2479c5430a72054428548b59a4a144c5ab4871984e308c28a8c2090cb309c6118521163121361a380d09097016c411c039232a088240bc9030076410a08ec21f02391ff602284bd23351d662ee91c286e73e8c882907f21da) (ReplayFast.packedGroup 6 0x40e0857f0f5e06545228d37179e332c26685350dbe2d5c175812f1f59122622a800100f20d64205857f078e118427c849b0896291426644618b0615fc692440b8b0a15fc1ac8d1087c7067493543db86b216042bf8d2d0ac60d642bf8d1c87a7160c2bf85810ac635aa1acc55f00262c3429585310ade16042af811e80a316142c080508647112c42284f907d20764178855a861b153c22542f18eca1da42e741998f3a07040e3879515a9014e78280531c8901e62c0858300f2348c2c285830afe157c2028d4a80f301e4586858105e214ac0cc42f180f207262c0857f1a590666298856f023f346c69986e71a61046e2c285810afe353c2958d4280f301e40018001161a066408d4115822a044c0a9813f0a160464304811e8333155c2a983c50b0a15f42bf84190abe159c202856314b235146ab84bd09621b9c7ad8f5f1b2238f46aa81130eee1d1c773864d061a047e36f85ce8237155c2a98079078a000c0008b0d0b0a15f42bf84130832157c2b384050ac63c146c58efb1e1629646a28d57096a1ddc08986e71c5a3b846aa830d0e8e1b7c32685ce822b006c016813e8227181c38d85ce80f3102c03c409d8fae1ada03ccb0d0b0a16042bf84071a9e14ac298856f1a8601466a886e71aa5000e03c8b0d0006014404e8def05e202c634e81c8813b01e4586800300a2045203cc0790006000426983d9085a104c04e869d03920a7c739409d9b360d646ee4079961a1754001869d00f216142bf845f113a23c439588a311da18842d280510392228445e86690eee027421684131ce60a7c6fb409d864612ec71683111dc101e6586800300a23bfc34e81c908263cca028c69d0baa013c0e48079113622743f6887d166245f41e591cb120612c402083d308360f8a001cb0d0baa01440018f0b00f23db405884bd096239247af811309f23c9459887ed013a21ec79e83cf008213ba089c11b0952160c2bf84a10abe3492058c5d51e1601e47b685830afe0f2c43d87ed114e2cc42448f251ebe13e4009855f097e356a001c431000502762c285810139000e2308051161a17542c28581083202c4089811f0a462cc444587ed112621ec1e7800300820ffc6fb411f961a1754258811f097a14342c2857f07b613e40cc869908be227443e83cf120601041e94199961a1754258811f09962c3425e84a90002066471a86770236159c250411f9bfe0ff47974113898237ba058c0510832118458684c51bde3bcc0028895112222ac444889d0912044c77d8db1097e047c05844c5961a175426283ca8a4737cc1fe8f1489830a44733446180a22c3421884190baa16142c1857f09821cac03c8def1de6001444a8891117a222444e83230a522cc408984610976057c7778db101ce38b4025929289833bfc70183fd1e6501462158050822716142bf852280a3180c70785c30c06383c02881131eda000458685850afe225444888ab113a12247af84c10a49180e20b8f3d015302a47474051800212a43018e0f00a2055a301c00109520f646e685850afe03ac230889b110e170e00284131e79044e00085850afe10ac08984a9085a104c7078f3d000a224444e852588c203ac1ec8dcc82272c342c2857f02260c8a291c0eb08c113be1fa8b62899717542c2857f165e16142c0857f00060ffc5948890898b16142bf8b2a87fb0104002888f079d066625b84bd096206621e9cdff099637cc6cd85bd07a50f8e6fb8f2f1b763ccc59e8e348333170c32a8f2f1e2a3ccc2628e34823f01b46c5926309f216f4749849f23de066400c811f0302024c29d820d09dd0f4e9318e0286b31a742c2857f08be229441e85a8839316142bf8b3908be22744484001800207242f785eb08aa045c35185810afe34d42af8d2e8647160c2bf8dfc839300040e485eb1d1217bc704829f1ef1072621680018002072419184191de50c8e73385e701523c120e4c0010b0a15fc78581c90646226c59d4323910e2ce4178c41b1de507260008f0b1bde045614f8e66822722ec44f8b1c81632cc477740a98b0a16042bf86a308be226c451888711da0ff42d28dc8809f16142bf8b22802716042c18d228003000458685b50ba2013c009804100f22c441e7887b0fda221c59880051cfa39b47398e830aa613e425f849e80272c342e880130962122445588810795004e0278ddd0862004a04ec88b0fda224c43d83ff00060f3a009cb0d0002013c6ee85b50ba216142c1857f013a2cc403c8013097a45f443e889d08be1a747af8f6d1e4a13e425f849f0abe356a03cc5830afe12dc39583cb1172148a009c5b50ba216142bf8013079621f444e8078813b17442c285810afe222c3f6889f112621ec22f83cf0d3a000c1ff8b62802716d42c2857f002601e622f869d1ebe39247b684c51e49004e2da85d10b0a160444d889d110e21f41e7800307fe004c5b8841b1e5e131478a404f80021a8c55f40058b0a16045924001961a000402785e707a621ec44380051b9a369459c8dbb08360a7c6cd400590fa227443d88870b0a15fc08a8b3908c2117c07580051bba106c7394005800a01e44db4013883638d2002c885053a220445e88150f3a07140e087950b0615fc00984bd136e199c03d86ef000a14945dc40138b0621ec3f6858507c6039c4438b390ba200ec5888885100616d4009809d0102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3d18455080a001622581151089000e0288005000615fc03cc5631a39014600281c8805b1c142e740058ad6000c2c0855f1a35000e01680030b0615fc08f8d730b0235ac028872509520004370879d0f3607043ca80a90cc24cd43bc86bd0d9e1b4448f8919121a218c03c8bd7080a10ac218855b07c60764667915506fa2f6c3a883571ade001425c84b30e5a3cbc30e83fc80f316042bf858300f102a600185830afe047c6b985811ad612a400086e10f3607140e08455015217c42f491751ade10142b4843317ae02e4097837106fa333c0ce83e3094602c2097d2cd23b902a602887250952000408f80030b0615fc6b985811ad61b843cd84550e0e1b3c368840524aa15a42ad83e3192e2f5c0ec8ccf22aa0df46b791dd124621dc16680a9187a0cfc67a411f8b0215fc2c180030ace35aa058c76d06d502a60e08795075d01e62b48d6a80a3000c01684d90002160c2bf86e10f3607043ca86f9068635cc67a80510ef6248c43b87c880a3160c2bf83811ae500b62af80130007160422a800303a2014401681c90e6e14c4698402d80a216042bf8d2d0006074422a87370a1a14cc392802d00a3000c0f1857d000201e455681dd080a157c2b38051016214d438b80a90f7d02c6254800108aa1c1c2f685e90d6200042f485ed0be215fc69b8d35009e3c2c7bc8e8f0c3e26da027c0010bd217c434e804f1e09014603c84050006159c2af81e30afa000455684a900a205b438385430be217b42f48eff009e3db2028c07908aa101422580030ace078c2be8001155a1e6c0e281c10f2a15fc38b91a10f7e1da402840a98aaa141a028c3e90786157c37085690152014203cc00303ba00042bf87b30d221a3422485090a160f1c36880790a62291402840798f66000c0ee84490a1600043688689095215fc99a855f0ad2159c69a8d39179e199c1c283131dd9000e03c8455023e000c058812f0d1212a42a186950afe0d041a282d0825f01e43d78003016204bc27c844507c606542b3813281532a144c189a501522842099c57f0f2a07040e2879b00021b8429a8d3916ae2f3c0548cca825f11543b840b18abe01e2054c37d258e494a03cc003039214c4299850d005b16045aa85811a620004370879d0382071c3ca802c80a31bec2e7402d9d6e04bc2b88bcc800b16042c18ef31df637bc088848f11520012001c0010b0215fc22a800300a21ecc01686d10a0e073c39b8d2c805b1ecc54b868d095200040aa8445005a17c40ab801b0c1900b634480010b0202c426685ed0bd2014c027802d1a5d014600184a9000216042be857f08aa2114228805107d202a403c8661016206642f486b11a5a196c39b82090ade11542cf84a90b022d5466d8bcd1a5e34cc097869d0eb6391469891ff026506661e283588163160452040a9878a17c40ab801b06b101e620c805389523c2c7b684b9095639248ff8f5e80071154001811e80a32ab436886cd03be141a001c003080a0142016c69d1e09000e0008455005a1b443d98a970d1a1a4400185ce80a300042f885e900a2013c77980b11e09013e0278b391e7239cc34e8abe809f221c43d8891113a013c2d18e8880a300042f485ed1e7a02a47bc402d8f660144283844503ad000e2bf855f14890006016855f0b0a15fc688802d00f20004586857d0afe115400183c708c2124424d8a451a3a133402984ff07d20bc42e7840d089e211463f81e301ba1efc573819905a634d20ccc57d0afe1d843ee8d390dce34da029c4cd0896114420681dd15b6173a001c02d080a160c2bf8199005a000c0008b0d08aa0c34101855b03b2211434483d31ab61b9c02984d9068e463a101c455005a160c2bf819914de29c40018001161a1ebc178844b0c12014c2b18d5a83af075c0ee84c30ab50666016807908aa01440cc87b30f5e1114587850683331154016819903ba047a0ccc45500f2014401685070f5a045408fc405108904560ec84470ab50146282850303ba1ecc228402d8392160c2c08d230ade00b403c800300022c3422a81990952047c1e1813300a20fa425080530c7211b434481cf0412080c4228507080e102420987ad02260c8c00d8114826704cc38b91728333066403c8455005a141c0e781330ade2c342c084888333115403c85850b021e943d9873703a20664422856b1a85066603c802d08aa1e9439b81cf0a0a0f0c38f87170e3615bc0008b0d0ad616042268a6506b1047e2c28581023e073c0e882090406142404287b308a2350c6a88b6117aa04bc28f8198823f04cc39b87a50f4e1f642848a31089900b60e4856b023e072403c845509821284000873703a6073c2c285810afa160c6918d0f0e2e0214016874d07d21ebc1a38948823f07242b78b0d0b02047a016c3c70daa1144422849f094a0fa4203802d0b9d13060e4856f161a16043ef811e894301e4586858108aa074409987370fb212262b5811e889b16142c080511a850d6620385ce80f30d642c0857f00f234b2191c3231df612f471e432389620c8a029c4a91eb612c425a80528817112c22687b303ba142a1edc1d90ab501e61ac80790afe159c69c4323896a38b2186c5830afe159c6b9407986b2160c2bf8d2500f2122422a800106b2102c2bf830d07860f6c522832287b7115403c840b09120c3427d83c307c62c341ed86e706b2) (ReplayFast.packedGroup 6 0x1400c806d15ba0c0406d834116ce309218cc15b0afa06048bb4301a5ae152c15e40198032154418085c306320b641e191f1000a0eac10d8add0c2a455c1f88407013201b461a846f091a122476590048633170c00c92c122ae056c1f883010a0e2b742a8809900da30d42378097009a23e4002924313d2185403c8319020607fc422925507a615ec2f989f12405170e00c8add0aa202644f480790b3f11ac1b1c41910890cae36885ed06c10c662358adc86030b6400c9157066a00649608add0aa202640368c3508de025c026804b2606455c1f88005248627a430a807904360eac8f883c30a86167c13785df06560734016830106c6173c3df87e90dfe1e1c2f9402d84de0eac73b87e90f7e2b343b3802d06310cae0ad83ab03ce0cac1ae836506321efc38187e88b3f00642a8809900da30d404b804b000a170c56e846f0bbe167c22a92d28b3f34d4286859f199a337c6bb837106ee0c643818d3c8bbf2b7423592008b8746dc00c45b590fe118a2cfc1f703f62d322bec3ab040a022c0f38123016a28822a8c0190a570ccc8ab4019800a0eac8f8806d25ae3a4c1f7854b0b7a184415e81d903a2036c9248099003206048ed855108f615ac295455ba0fa093c824452ba5ae1544295847a8aa32db47328ca88a57157c2524005800a08ae115809889871b5425241d79c1a2e2a090c471022d001684b84c301a201b42a88c35000a0e94105852b03ae1844090452b898614ac06880050152154a295c06d0aa24c0c61a800513d614ac24843f18c221c8c1f841d7841647c42ad81d70b6204822adc20b0b7604860908d5e83af075c2ab867683af1f6c0eb91ce8a570a4413f82990a5613122abc477250915560c08ab28aa740dc61245518aa20d045f0455188ee14c40029285212d153e29791da8a6b03742388102800b130c8f8806d078619043048db9243214c41f8863f01ba103423885b922b21e943d58535186a03d400281230302476a29ac0dd020608149818d1511a1130e1a184c317c114ae9799045049e4182261c477098512462958247092114ae7e882551f69130e261852b0fba14c43a586b88987130c295c34317c1130e03683c30fba14c435c86b70c1236e41f880dd081a195426182050a5514c634489d689871f7461a80230356040c31884c303a61b64186452b883a040a294c6510ca61efa291c52317c1149629081432629123e24783b4839f073c0ee92990769148e48b80d10889118634584608a070abc953844086c3478c2e7865722b50cae195836089ff194432b925089f70b5416e8c4287672b341d987be89df2d344cc8d00899b395422484cc89b7177c49d90890ba6421a26cc6f10dee173a266c4cd0d463aea266d10f0d42447a265c0ab25e113268a689ce898b1314127825520a1131685282472175130e38b850689832acc24d84b9096e1304261825520160c5482944c38982405c18a90bc8983093c1239011062a429a251c2bd22ce128605f9034889b195c226449f915a0bd224dc49b2096093c843449b84aa091c8574491849e3f22247c1d10579123662182c105aa327c0618d0089132c8416082d5166e030c5a644878d860bd2236c5d71ab911863eb86b8889b110413980b30579112616c89b6888f4254351909e888b036c15e440d81ba1a242388844880f101c24344098cae12ba203cb050dee471a202c6730fae48ba1fec14f1b290fae1b8828f176d0f4e26483d287d3079c07d817f013104be01a812e82ef01ac025925f1eb2025406d817687a71b442a984a486b308c415e435783120df40d4432383f62122186c58b25490bc62de85b50c7d0b460ff80c723c90b3606d83f70fc611e415fc4310d6d0aee1d081431019082633382ba84071d9c73141df943a46e20ebc7810f7d07260888b06838f16ec2d9863a822b045488441c5a1e243ec21b90f68383087415f41a587561f8c34587be833b1f7435b419993b21a120abc1e50b0e07542c68103195104ce081813282ab03b456f41338d6e32a2097c0e90c69000e2c5858d0005047e0238904822b44b4258912881631b0424640a98fca1aca03cc9eb01ca2b72028c1f11091013e46088b2802707c48d940038c120faa000c0010b0a1604687855f000500160248b4080072c54000c00108aa004c2f685e9022e01442028005002602a422a80030afe34d400085ed0be20144370879b038a07043ca878500f2013c69c856908663db43bc8f0b179e02e449084b9104a0692009c00300a2004c00087850ac61cfc38340058152014400187a70f4600043ce85830afe1154286873d080a15a43c284d50896001427c8d5b17ae14f46b88d730682154467a40a98abe01462c0857f00a234b2029c5e90c7101462c085831a46000c3f185811a5e000c3ec80510e4a004c00080530a561c1c2f685e90d421a8c7bc4053802600042c080a90be217b435080530e0a346a054c0030fb201443928013000215ac38340518392000c3ef85811a61004e001858100a202a43ef8d31000602a43ec8001002601443f3850d0b02336c2c08d330f3a1e54370872f122621dc0e0838109b5004e0288013000602a43ec87e30fbe014400086d10b6a16f43d291db0c7215ac00086e10f3a1e6c2c087951a3634c46978d3316aa147c3978f6912161a7434b40a98392014600086d10006)) (q (ReplayFast.packedGroup 6 0xb86170824507860c8c1ed85e505220b6c7c48ceb1ffd0f6e1e18f97211a3f1c02e80e904ce0f6c850432386460c141b880b905b60b744a98a4b018e2c6c4cd8ec3148d0fbe16d895286470fbc4cd837107820f1c0db85750af215c451e8a51148e40943aa832287df06841a983ad0056171413b839905ba215c3398a4a87d71f1c8d942e185aa26f2165c2e1059602ec4ee43db878642341e29091084a10c484a8fc7086e03ac51d839512a50e6e0b8839b0b450d9682084b322850ce630c86b2859b28246da8a7484130e841d189d283e714344e641cf88d205de1e183c502ed06560a8820881a711ac1ca40cb8d160b3205dc0bb0186286a05dca1b01760f6c0658cd31335032e4a983eb019626ac19f82e5131d032e4a983910686050c0f9815f07420c6c11080250b7e0f0c1e283c7041e488c1e9833f0f4a1e8c3d38241032a073c15e850b01960d942bf83390b2e232c44b880501a6272457f8a8881a70b944df89c11386272c21f854901a50fae4a98341130e0cfc172896a87b702ec50d8953065e264c1008391067e26cc172929f140d067e19482408177286c0cf80ba86c70d044bc435787860f1c2bf85830b0a296c4bc8a550a660c02104c3c3078e14cc28240bb841211cc4a98221148e28ec0f68a51070a02ec22c88c5119a20841ab835506090c664c083e312e50c161e283c7141a0f8c521420992a60684015801d01920884104833705be16dc2e2867701760f141e38a5f1516281c1c2830514f20f8c1f743058742033c2c281ed031606a440f880502860d2c4c3420992a60684015801d019216dc2e2867700560f141e383eb11a209dc1f18209070e083a104c0bb07820f14219845504120b7c53c8a8b06c60d52104ca81150e29dc3e28208833f286c4a981a1033e0cfc18c419f867e1f6c01585c5078a0f1c18283b507161e0c13b819f07b64912182c68b075607440ea830522ce1efc19485cc87e328146da8a7087df00ac2e2827711a10fa64a18db512b50f4e1e98a830fa22a221e9c7cb0f9a2a021b2c9c515062a044c28a710c3e2b4a1b1c821119a23144e282e515010ce622c845d14bd0cae4c98db513410c6616b893c860b00ac2e287af0ec609dc8ad419f805e009401585c50b7e2b0413b819f048249140e881e503ba0ca4813430182a2141217bc717152d088634a83c3078a039422941778d12112a03cc3c3078a19e433d845314a500b61e183c70286051400cc9ff1b6a298a002d1f1000a0eac00c853105ee00b43ee87bf06c64874203402d878647c400280190a62088406d846f06ca48748ab831907562c0456e802d0ffe05dc166886506364b4c1b1807909d246dc1b583130b3e40147c684f91bc212a418082991f8a2a6c7dc4301a0da2a6c84d4221800a0bdc04c817f04410bde30883f11abe455c96b422182ee47c400283ab003214c41b2806d012a005c110407982ee001400c853106ca0eac8f8806d00f24b5c180921d07de074406f86110443088412dcaa905b63032110c3b3253d01e600280190a620d9423791f100da0f0c03c915704b6088401989f70632025a12dc01922ae0014237815b0a622b74016861500f22ec41e185d10bb2179431f8291167e3fec1b085f913e20f62110c0190a6200141d591f122ae0fc41b187bf0fca1f040d2846f00f20d941e9831b15ba00b40bb8699054a01dc5be91b70522096c147844106660bdc110809910ca0ad441b80e7109e0ba41d7887511a620942ca8b1f17264acc2ff425b85260a441f588ef1fe63f8c0868d83062640220bbc00508de0cac1f480190a622b74016825b075647c48ab83f106c61efc3ee833904aa2cfc357920d0ba217a430a807909121ffc0bb806d07860d9418c80970066455c18d8291052623bc7fe9009097a46dc7f1810d0609122619980988673013491f812113ed096e00c853107d201e456e8489000a0eac8f8915707e20d8c3df87dd0c321f940d2846f06ca00b4111807707860ce418c853503d20b5412d884711a6337467089e121ae2d2219cc0990672126e16b82d515a10d8e29883650cba0d8a244c01907d22b74195848887d30cac002801900da4b5c90e8db9012a0124248829909890d8e298836508de2ec41d591f107860d8a1b2d14900f2456a1b1c0790c2a455c0ad83d304ee1dac1b283e88657001423784e9003214c45d8806d07860cac2d885bb0b7a182430a892d1582487404c809502f2057c0c08555006601240268491093613041b1824f04aa175c80583d1110222f4293872b20a60c2c912904686c70a448088363052a41f21b1c35306b641ac1898e71214d00b696b91572486039423791f100da0f0c61a804900590cae00c91f10a6200146af92d722ae490c32b846f01ca0f4c13b815b07560cac1ae83e906c50cae0028d5f2486195c96b915707e211bc07280190a622ec41e9827702b60f0c5be852b0a0e0cac49f452b9abe4b5c8db8531176201b41e18181154e30d458087ff0ed60daa246c3770e651226234811688df4b0496b8e92880f0d2404c43d3a3e20f0c00b9303005b0c644fb4019800a00646dc92d724820cd4320401980da001400c809901b60c048ab8335236e0fc461a8add08de490c4f48615012e012c0618023260647c41e1846b216e1ffc92a92d31b9600b42bd4019800a006429592d68033) (ReplayFast.packedGroup 6 0x62402c805114d602ec52687c30272235c2ca8a6901960b6c4ac418986fa0624413886b035209fc945426b8f861d541cf87a110ee0fe20a0c755073e1a0c3d0886b063d01e602880590442034c0e789e312b20b4c535402d80a2006452687c30eaa0d4c1cf80590056171413b802d13c6088405d8a5307f20b6c2c2886f12b2237406d8079249e29aa016c02d03d6062418f8869104a25f454e8a5301a62562028c37d149a1f0c3aa81a10b9216dc02c80130e0e0d4c09c802f0b8a0f0400e83c70dce1dec028891f12322434431826b027e43bc80f8399074a0eb405d81410abe1f9c3b7872f0e1203443df426b949a1f0c1be87550dce1dec491887706820fe450d4141863e27b2009c567002503362338a3a802715bc0094019949a01641e183c70031004e526826b019a29dc3e6813907820f14339814112ba15342bc80b9134606241bc801282830b6c05d82c513cd033613580cd148d033e02c8a3c819b016451e8579133604e406683750175033609c8a4d15f2073c33983530056171413c8289019a0dd450d40cd83e229343e6818f0eba16041cf80cd136a0ef2066c139149a0fa446b81f1031e160406689df073a033c15d8530819b29343e6839f00b204e41e183c7019a26c40a0836302d61a0c36487090a160d0429e436382720fa446b81f10f9a063c2c0839f0e1e0aec364868306c50ef64ab894102160d0406a86831d5a24ca135ca4b07a60ef453b826b14ae088406989e705a62572135c57f073e04e41e183c708ae15e44d181f10312481c46b82dd0176286c4f3834101aa26045af82bb04d50ef61de8a46898311fc5e543bd87a6293402c8139077a254c06984c10cf619f452989df15f202ec0b5903b119e1a6c33244c180b2130451e40198e1a1c3c00c44c187a60ef44a984c108ae1d742c0839f149a04e41e183c715f2164446588dd0e1e27ec6da8a3e8983034c1cf8a4d00b204e45298af902d61c3c364857913390ef60c7875d0b020e7c5268059027207e422e8599119613e438683bd098113e627c8a4c8983237433d867d0982294a27cc58109f204e42cc88d7119607e41e183c70a66152c46e87090a16050440680cd019e15222a5c67b0cfa15260b58221073914ce09c859911961c3c46e867d13ba0b9c05d4531868225ba295c67b0d0627ba278c43709e1147e38488f28a2340e4258902289e30f041e1902d09624082243c3c3078a0f1c8179033086e40aa1f8c195027d0fa63e6920687b7024c0e243b7867e286a02cc57300b107b61e283c711ba33443a981ec865717242db85c50b7e0f0c1e3870d0e1e13746da897080b315ac528857500b10c663878a0080b3266c02c8a470272383428242ab87860f1c386870f07e106362c1858114d9016602c856b148d034e1e183c501a5062e1e283c7063101664bb8a5100b2062c1ed8a1b0ac629ec09c87c703e21654467890d10ba20641978a03236a14943b98251067e270a0c5c18b0ea604e43e381f10b2a2334473838523660a643be416b87860f1c4fe8db514a9042e1e183c707d1016602c857512d1016602c8575135901660fb8a510f8e04e48628a5107860f1c02c8db50aea163c09c89a1028a4c5403b8541038901660fb87c702721654467890d00b214940c6405983ee1f1c2bf8139076e217402c810b031a050c3878da90ee646d40b5872f043204342ea82510bfa016c01b9179101e0564083882f0b2a13c415588cb0d0233420c6c5751325042e36286e30e5d016642e813903ee01640b5814313f5016609c81f70f8e15fc25480370b2a232c46b8059021604dc4078107031a290c0c789fb05571c3c6d484870e5d06361db83c5078e0f8c2b289951262264c0c6930d2369016645f8037095204e41e283c7243e290c1f18565132a0cac4c98cd10e6236a415d91b5055617dc086805904a208b409b881310850b361e183c7028a050c16643db827238321cec3c3078e274c6da89e486570f0c1e3870d0e1e0caa144c13910ad09ae5368db5140504e61448a3f027214441ce4139851204e41358a3f0a1a0e7428783db1479144628b8976873b04e452342f7873a0e8c05d89ec83db29dc1f18a12829319ec33e8a5b044227b209cc2f70a3e160c2b7856b0ae2157c5288a3d1336290c92385110316231c526833d027227ec23a8467074205244a98a3b03da033c406451f8ad625dc2898a3c85ef28fc144c50d05120bdc28f8977148e1484526451f8ad628f428682f70a56147c526452b8a1a0a244bb44f985ce0b4c27c452786820ddc50d43db87820f1c37e83da8a0b0d0450d44f981762792260c22113c5122653992a912b50c062b88968853719f452f428987860f1c180428385120a6c1418fda85133f1c144905e88e709ec1488fda88d7095493b443f8bca341a203c437168a223c6e843db827a139a191c19306cd029605288c285c31f1c4d841c585c20f6c30c81c5149a0c8c1a2833f066229444bb8a1b13f607d41c0868687b70b840e28a4d068a0cfc1988977143627ec1918a51070249e465d4323838a0d144bb833113f6050c1708a4d067e286c3e785730af215bc51e899b1856291a170c347038b0f040e28fa5137a094c84241c5838a02ec4ee8a1b05820cfc4de41c585c20f0c1e282db05ba0b0c4a98a4b13ba103423b80db14760714168837f1335))) (q (q (ReplayFast.packedGroup 6 0xe0405d413b8b9216dc02c870701a629343e68a510272013c01688cd11ce2a3c3a9877b0216234c2c7807d0b0a0f0c1e3820913a61a0c28f88e081a729340c480ce80fb033c526818900fa291c0278013149a04e43e68a5101a600b446688e7151e0c12069c013060a04e4526804f005a233447388cf121a1f3403e85c90b6e016438387530ef6042c06980ce821704e414e90a281a7293402c813907860f1c47987091c1503363878e0a80fb03340678a4d00f215c40c74079819e013c2e485b700b21c1c0098a4d078e294403c86e722750146067804f0026293402c802f003a0f141e380510dce285c53a898b07c615c453e813f109a26ba028c0cf009e17242db80590e0e00bc1e0801d078e444c89d84b30a2215c409f404f80b228f422a85c90b6e01643838013149a01440be807d031a034c027810b086e06fa085c4b300260164017801d07860524816404f80fa0164009804f0af5034e0c6807d00a211542e485b700b21c1c00983c3078a0f1c895843701a615ec1f18a13141e05dc1ca822081a7293452887c3078606342e485b700b21c1c1e3912b00a210dc7b1807d08aa004c1e2818f060a28ec4cd8a3f08961c3433c88e280fb05f422a8013149a15c403e86e7096212f450b8a8703260e34069898b03fa04ec24381bb14c2031c0e740d3827207dc1669239123901f62b8817d00a211542e485b700b21c1c526813907860f141e380d3228644ac21b810b00fa14f4274840b02d6298452d81a912f101f602283c70272450c0d0815f00fa06047d4407d87860f1c895805d00fa400c21891450bba03bc494407d814203ac03e410b82fa0f0c2e485b700b21c1c1e380d322563d8c09c9143034215a42b8805108aa0f041e2903d036a400c21980a1008219840c5815f02f63ea4075805d00f9034e2b4857102fa01442e485b700b21c1c52684b3021609a423f80d2821715c422a83c107860f1421b8f29205a06d40db843321ea19840858a7d14ee116422b895d14f24aa41c08a1a821710e42a3847f14a2000409c83c3078e1f0c54789211232234c46e870f0556116422b903b0216286c95484891b6a281a0bec17d0ad229340c481fa839f073c4b3845d151507ee2e485b700b21c1c1e083c7223205f41e284550786442c134847f0ae2034e06981cf1475034e02c8a3b08aa0f0c1e283c701a6102c4ad81fb14e109a622a805907860f141e38a570ae2034c0e7840b14ee25740fdc45d054105f62e485b700b21c1c52683c1078e05f40c4911882fb11542e485b700b21c1c00983c107860f141e3817d221607ec2bd83e3141e284c06981cf0443252c22e8a1483f70f042e485b700b21c1c0be83c508aa0f0c8858013149a06fe03c818f87860f141e384e9081606540b58a61133a206c4bc417d80a211542e485b700b21c1c0098a4d005e00741e183c5078e1b9c25a8a1707c629f42bd847f14ea102c0ca8a61027e13c2028c5c90b6e01643838a4d07820f14028818922190146028856900a215c42e485b700b21c1c1e2818d00a20f1c89a84b3206206d41e191231e7e04e489b8455078210cc330817d0317000422a8a4d00b20f0c1e283c70a7a36d4205818f0f86062c1558a77037e296a0c5ca4d0f86062c4b88a0303ee2a3c8fe891c831729343e1800100261c3c0d48979031606fe21d8811151d06a63878644831f04e4543898b14121f340fb9180831b06245264051949a01440c4c6e714a1014602885c90b6e01643838013005e00741e283c7226a12cc818857b029304fc0ca8079947e11fc18240518026013e2a28304805b1f342c8401982720f14899859b226d004e0098571005a266a009c019005a293402889a700b2267c02780bb00560d4c2e2827914361b9c2e485b700261c1c01783c1003a0f1c03c90d9219a12cc80d8341027d01e60168a4d00a2269c02c899f009e02ec13489908033016451e85690032293402883c3078e1b9c52380790e12142c0a88577065501e60a4857f0f861d541cf813900f2237a0a4c04f01761f0c09c83c3078a0f1c0a48189081611542c88079119d0626295829b13bd05260278a1b04021d540a48371253d052637387c3027205063bd891f00f32434705404f8eaa07ec24640198282293409c801900f229c41558a77140a1304027891480f3014452680190dce1d542e485b700b2004c38385c5078216fc1e3807906f615dc39984dd03f604ec50d8391203d00660c68a4d00a21f0c3aa839f00b204e400c4141949a01443e18755073e016409c83c3078e36d40c68141003300645348a6714c6063c0a48a53031221d4470868313c602ec1bb88b08313234c45b886d0b2a164492b81bf086e13da0a4c1390442034c0e789e312b229ac2cc867d23a905061e183c71b6a063452680510f861d542e485b700b2004c383839f078a1b9c0a08a71055629dc48a847f10da44d489588e1087a052452d81cf150105060288a4d0dce0f0c1e38db506361f0c3aa807914da063c1bd87330ef607ec48c80bb10c64a041ce4079831a01445268af900f2149c57c870d0dce1f0c3aa87330ef607e40fd891912ba02ec66880d313ce1a0c52b407980a229343738577130101460098a50805b004c528805100b200b44bd807903de141203cc02d00f20d5c028805914a6006452687c30282278c05d826b0cf6) (ReplayFast.packedGroup 6 0xade28c882a816f02dc32f82748557088c8fa860b01450a861b781e7055e48ea14dc3ad212e0b6c06d8aa88517113c56e428984aa176401c828580ba03bc68488f48507106c1f1426b8ea62374465916a84d317848ae42218c16086c2f4873b0e6a2ab432e8190805f182c01742098c561684314401380260d820fdc01309b107ce00992d88227004c08941f1802628820f7c0130a6d07b60098712823b004c08e41cf802613d2043c013010d036600980d8838b004c8d341c18026478a0dfc0130ed506ee009920a836f004c48341a58026471a0a5c0130295054e0098152832b004c8a84031802600c20c8c0130b9d06260c48f8c831f004c1d580ab03224bc20c6c2931edd062e14882931ff906261488293201105de0bb885482fb177449441779146118a0b5c7af0d71042e0f8810a82b707c41f541518bba101a0a4c68b06b105063f29190827f161c0d2413b815e2b32000c0011e8904e600982a501a6445202fc58100bd042e3e38c5c81cb1f348d540dd8f8e2162066c25712d903260f586f480530374422401b803615e4072401b803609f413d813a8037087c10e80e52422006c014810b141500a610f821d01ca484406980c9058a251a00dc0e50036473c10e802906f2415407280d305860b1c1498a2b0ce6432a064d1cf01c900a600d80d300520b1c4d4402981a64aa416189968037087407280d30052006c064828b019a24d416989a9027219cc10e897520c504e6072821d0ce61eea066c3790199042e16180d281cb0874072821b021610c409c80e5043a04fc82a8293219504fe15380d282170334072ca4f01ca087c10e8381070a042c19189968277034c10d821d20aa0a9c82441158faa034a072c115067e039495480d30582271a09cd0ab20920a1c8564115858e034a072c33f0f1a034e4ed821b043a2dfc4ed80e501a6045409c847a822b04544ed813b043608745f691491272258c19f82dd129904ee09d80e7022a276c10d821d1762452415b87a703a204fc4dc83b50b7200a42e3821d00360e241c980c90cee234209fc13b067e286209dc9db05ce292409cc21b043a452208ac9db043608748a489db01ca2fb409c813b022a258c22c8a5c827716e42e08245043618f45b6413993b62fb40698a7f05ca257a08ac0d313b6039409c811512bd04e606989db01ca117422d8a58822b115c4aa410b94660dec50540e581ca1a540e040d38ae2276c5f6821b043a4524014801b0ade032410e88d10b72171c33b40cfa37641fa066c21d013a02ee7dd827f20a9027613d82911fa901f629692ee80f3179424b40598c1609848fc405186d60d9c32e8e28809f17f42ec824b0c4d00b6812892503e60d92015c04d012900960ad8723223a193a009c02d004a0d1c00940258056013c4de8a4b12a600942df8241243a01640288a1a80b30d0c009405185922772027c335002500be130863c80570b2c4de4019910e029a009c013003200b45258673005500b616c82dd076e26f2015c02f00b200ac2e283c3078e11dc01687b30d1623cc13a8288805b027400c401d88ee0272009c0130af20062009c99b005e006402c81390056007401685390192004c33990048027004c1f780ba802700ac00e8139019200642e2801304ea0a0c142838b12c900b6016804f12a6292c17289bc809f0d14027402d87860f1c02781510a161eb43d987a50e1236d400c86730d6e0064339804f08aa141400c802d0f260dc401781391cc20b6c4b0402d8dc20ce40f78a4d0f9e00bc09c872d1222234c0168a0506fe1a1a009c0131419013e01780590272009400e854307b500be2b7801994a2034c526807d0b0a1f0c3a981390b9216dc02c8707009e033c3738079028201445478919022a006421e88dd0e1e1c34372802f078200741e384250ae2444c89d913f0966052481c83f1140101e602880cf149a1b9c3e180cd00fa161402785c90b6e0164383801307860f141e38a1305ee0aac1f18a77151e04fc48c81ed087a44cc212913880a301e409d8177027217242db80590e0e013c0678a4d0dce042c0a0801900fa045421e87c30b0a0f0c1e3877b1232237438780511b6a27ea028c139004a00740b58051038a11d40494177827217242db80590e0e013c0678a4d0dce042c0a0801900fa045421e87c30b0a065406987530ef60ccc48c88dd0e1a0c620a0cf710b363d3a08ac13907820f0c1e381150b36449a085c0cf149a1b9c3e180cd002604e41e283c714260aac1f18a770ea6050203cc0cd148e17242db80590e0e033c52686e70216052401285bf00f202ec12185c90b6e0164383804f0032191c067801307820f0c1e3859b2226449c89d91c1216a12cc10a860120720c2457290e480f305241c18079032a166c52680cf0dce1f0c02785c90b6e0164383813907820f1c889913b060212cc0fa91810ae2264a0a4c3c3078e36d40a480798b3601e20b5c0590a7d05261e183c71b6a016429c413fa24e109489840cd94a2033409dc75301a7004c18240cd949a04e4528804f005a1f3406983c3078e03346da88cd11ce163c2e485b700b21c1c3bd87790a72042a066c139149a013c0678a51005a233c4868013027603344fc413b8272293402780cf14a200b4467890d019a0f1c1e283e3027229340278a51005a233447380d30f9a280c3a9877b0276)) (q (ReplayFast.packedGroup 6 0xccc181409f857a31ea032c601105d010e032815f1012033477e8003078e05e47348f011c5e043c1f980431d9245bc41c812f019a000c1e38f0100ca05e471783f31cd2057c4048efd021e3b2440788a70b1a36e4778813106163b32032c0cd0b0e162c03283c50a763c02032c5870b160c0c06680651be2161c2c486fd0df210c42bd8f0d03723b8c14e8e6880cb03ac37e858b0b0e03ac1e283031012033477e80eb09c638bc087803d0952027c1df815f026a203c8b78e69114e20e410987eb00ca04be00388d50145019602b83c5095220240668efd000616346dc8ef1026201941e140eb819a000c2c3858b01d63c040978e2f017a1d0c0bc82ac826f161c2c486f9234504be06681290172161c0ea81db0b1204bc18981371e1904be066829f1cd1027e050809f06f503ae1e38002819b0f4c001407b86ea1ff2001c07b01d6033473483e3000e0f6c73780031bbe369c215812f1d210336001807b1bbe369c07580cd0e4a1d2c3a280bd1d2e0dd425e8936819b03ac066920e826f1e2c18b40cd80f603ac5a18e1d0b0e162c26a84bf1d2e39fc2f08c39128901ee148800301d601ec06689891bb23d241db40cd80f6000c07580cd085603fe1488df0819b03346f88e1107c60f6c20f80071bea37ec12b85a9253625fa066c29f1e1a0f8c1ed841f000e3c9c0668f4c80f7000c1488d9c800703fc00184271b81000e07580ff085a000c003840305ee109c77b8e79008e095c2d49277253a20ec2548725100246348fd40038006109c73c4003885a10e42f2874b1686000c09b84271c720c7c0af807b071647ea18fc9451e86202492c8f5107de3b4a001c74b0006161c2c5800d00ba0df41bb853902be38cc2549100826f1794129882281ff03fc20d8dbd1cea10b420d83911de903fe22a87b90f52161c2c680ff026e1ae46544137885a04dc128ce69052610c47864137800604dc6d38db70bca011c21b83cf136e078643e889d089205f616b8462826f03ac07f80ef0e96000c30c850d0b0e162c2c683911cde017421b8aef15e22bd4218870d0f9a1cc4748891102fa234c0fb859481ff115463b40eb81fe371474280eb083e0e4478040eb9d0a3714075883b026e3c04216842b1c0a0a7c7b7413784a610fa075cf471d0a37144008253026e001c0018f1f00ba00e403f80eb1c0a26dc2168f00826f161c2c6840305ee095c2d485d9104620d407387ef0c4a1a641ab40ff81fe07846e981370b0e162c28d8da70e4a1d0c003833908064a74023831f1b65078609b81e11b4212ec1fc41e18dc204dc5ba8dc30d8212b40f08251063f369c216842b1b3a0a7c6e742519b4e36cc02383ec83c31c9418f41379b4e12a409b86e104a236cc02383ad16ea370c36083ed0e4a07821d6cda709521b841288db3008e32f444088e510f6041c4428d811b42139c23e83e90d860fbc1f6805f0fe909466d385e3095213842638da11b86010c360810f06ca122c2758db7105a000c00384030e56094494e4365821e1b0425488af114e205447f8365026904de2548dd309c6137c6d08db3075a369c6e988091b86043c65e887b110a041c40a81371012370c189830b1b5e36b41bcc3790d960bd221dc58b0b12358a205cb7506123b52203ce7f16ea38721fdc3f307f63c4c72784ab16ea3d9a1fdc3f3096e12b47178b751df903fe3d487b5059a0fe407f931703c10b362c3858b0952146c1a488b50a1e14745a940ff83ca07541fc81e101fe02e407e8587059a2b9c1a4834716ae01ec61142cd81d2162c571851706922a4a07fc3f903c20b3407f83fb081610dc2038df1082637e2205c40b085a10e62138ef6881737c420f8dfa880f10b420d8ef4859b161c2c5858d1a220d2416643fb87f207843a1872500760edc74b8375233507860f085870b1607547b2830287f3161c2c5851b1a3a34640c1c3490a2e2d4207fc0031cde03fc77883b70006161c2c584a9096e146c3a18f2a81ff000c20f842d1e3207940f085870b1607546fa80ff01d62b9c571850f0a2e2b8454984e10305033607580cc87e323ac48043ef8bc24cca1f6cdb32336374a1f5d2591d690fa62c585891b5a3c3c6e143e389a6161c2c5874b0a710f6e2c5858d0b56134c2d883ec87873b341e18ea087a7137c6bf43c789aa0fea1e2c4d509be3c02124c06b0785020601c805b049202021e1c25f1c450f0692c8edc845f39fc275822e877b135418043598bb20d621dbc25324ed0eb61d68045007636821d6ce2f006e36ca1cfce7f269638721cecf0f1e390e5605580308557088c3de87b10f520aac05185e90e864be21c8c253136d0e2e254927680230114008438989d646621c1c18106fb161c2c5874b0a810dee77a8b6b1d710dde2c3858b0e962c2a1bac6c10d860d861b08e7e86d3191c3248e7516d6395a1b3c58b0b123b447878f3086cb1e6437543638b16162476d8f0f1ec10d8692c8e5a86b3092c93a4357995211ec7a34339800e028c128c2231c9609446d3432b9da23b4c21b8ece864702f4700431f8b0e162c28d43198d7a1b0436191f71da90c1670282911d090c063a0920e85ef016c02e81b283eb07d41b442e78cda19c40c842e5802e007c05a809102fe2752169c04925750b366868517169d0b2e08784b309150b1e39583cb110221f447287ef0dd10aee06982c512a1) (q (ReplayFast.packedGroup 6 0x182c17c819081d700f42f08045097a0f4443d88870b1a000c0068db90b16162407580ff0212085c32481290256106c790412b808611542c5858906ce029c1958437073904a601e85e1008a12f41e8888111ca21ec0838885001a186403283b90d860fbc08681610ffa1bb441783a10f8608a402f87f522c50426075803d0bc2011425e83d111022394442881510f6041c08486c307de043446482f50dda07ac321400b8802002c1f2410981fe0a4c1b040ff807a178402284bd07a222044728885102a21ec453800d0c32000c03b86c122f2246c4a282cb0ffa07ac3ba892681d70a7c14680b90cc2010c22a803d0792395c066cb6b086501861f58ebe801b0194003800d16d6106420d8061049602c672b8ddf051a3a42030c00d083610641fa80a300c23e0470b828d03450186003812b0146003420d841916d6018406680eb0e563dbc760828d1c090186286800d083610645b5800300c203ac0c080b081d7003420c8043007a011400392c910fa1fbc2eb84030c4209a434e86c306c502c639291fb097e380475f828d1ec1018600683f5007a011400392c911022394442881510f6229c2eb800300ee043c36091790162246c4a282cb03d623ec0a2881c801b03fc075800700ca093c6c38043007a011400392c910fa227444088e510f6221c3f685d7080601940d980a3025610dc74b83e506ea002c006806300c239343fe86ed07fe004430f82e108bd03fe73a80eb800e010c01e8045259221f43f784031b9101ee7c084191e81019601e804500ca01ec964800680f7019403d803d008a0f3443c917d095212cc07583011d2d03ae7ba88091ead019603280eb0e4a03fc43e87ef008600f400384030bae368a075c87d0fde00f407580070806479a075c06501d603fe442881510f61fb403d803d008a04a474b88091cfe12cc1cf815f01fe0ef474240ff8b1a000c6dc8e6f0b0e162c264838904c2394a075c06500f61d0c74b406581fe01ec09a80eb007a178443d83b900060dd40848e9106d204dc1308e53042a019209bc07b06ea00f42f0887b0772162c2c68c1d184226ec1ee882e821301ec3f680430006163420c8e75086e22647298261183903fe43e87ef026a03ac01e85e1008623d400340eb80f639ba066c03d0962175c57b888511022054472809e80f726dc01e404380f6010c0758f47084e0332075c1470005033603d80430006051c182409f807a12f402281290792161c2c4847d22f2246c273870a80f70d2403d8809008620c47ab803d013e12cc15587431d563a140998006813f01ec4188043062a390203dc0030f521ed404f874d04c601ea04fc725007a161c2c5853b0e9612a426b80071ad2100c2eb804507a221f43f791e70c420d0c19a809f05c6337204fc043000601dc17187d11692378c655407b8f521ed43a6804300063d1c04c87b903ca0d0c19a80ff057a2f8435583de8087000c3dc81e50a1a027c02184eb00f603ac09b81550212098c066834301fe0af484b4109807a0f2440483fb0006161c2c5858923c2098c32082f10d56129c08491010bba17847c04155807a0f2409b880907f62dd421380030f7207942c3858b1bb2393c21d80410d86466c3928515019a098c02c8cb710e2388411282bd18fd04de213803d0792161c2c58e010082055471f815709520fec28785130a3604dc5ab4157807a055c2718f6703061c948cd86c30815060e2c3858b027a0c0a0aac003007a0f242c3858b07e605540ab86fd04c60aac4388ea9048e39fa0abc5870b16146c0c18d1c82ab00f41e483f30252143427383f881d7027c02184eb1e86027c021803d10122dd492c8f511da638e436183ef0a321ff203dc07b084e03ac5ba8d690a1a1ea43da88090e9a00f400385d7013e010c2c3815481d701ec04f804309d6109c7a1407b813e010c275807b1ad202f45ba8e0080f700f404f804309d603ac0ea800715ee2204472815705223a5c395807a83ab001c40480a3026639fa0abce011012496470b930f1bd105568f0831e813f027c09a8f19084e37d209ad1f10005027e04f800323e2001c0d980b901d639bc099c3590079027e001858d1b723c642138df5084a3c9c001858d1b720a7c73740438b16161c02183030266000c13187b903ca162c0668c210682016466c82c9013d04ce0af8003000e04cc0bc8d68826700f42eb840307920fcc57b91011c0e21ea097c06b04c2496a07fc0030f521ed4111805901461d32075c03d07920fec25583f310120c8a021c3490a1a162c02182cd1a31010e25480030f7207943d487b50dfa1d341318343066a0164021809908ee0af45f04043807a3d4475385e1233246141e5403d81d610ac075841f0f721ea435b80eb007a10b420f8156807b03ac209812f083e010c7a88f4d1e5a3d1c2ed8647007a03fc7a1412f81d6000c2c3858b09a6060429d403d808603ac20f8f510d8210b46fd800323e23c6427584ad025e001c69f84e11c72043c01e8365091504be28680eb083e010c7a887a90b161ed430c872b0e9a34a207fc41f000647c478c83bb16ea49646df84c71c720c647698f471a7e086400384030b5e3932075ce6901d6109c07f40eb81d63bd477b82511be2000c8f88ef1086e07940ea858d02060552075c41b08323bdc3dc81e50f52161c0ea858d026503362c3858b066a) (ReplayFast.packedGroup 6 0x28c01841a3809a025c1a481a2836b169c371862283671074206414f8752053c00741a5840a036c00740258c9e14bc012419b84da066c947915a802717bc00941a38bd618fa0c7c6ad035501ce039806f001d060e36082ca821f175c2fd919305b21882083c10f008a0f4443d81072202057c0c1831b064a072486f418da20e12f493b418380b2441412e8183220601ac0c6930b21d9063683f84b908d5060e12e806b030241fc61a8e2682fb09642fe87f882f312f446491d90cfd058e30580590d5206fc0c8871d0021055e29087cd0ee645a429241558d161f941d2820b01b60554085917e82ab493c954868b0fca0e941ae80b50252110413b922f0e72288a07cc0f9014905462f381b713e9000e00182a0828f000c16941378006088209ac00305c904ce001818e8263000c281412f800614a2095c003098504a600183b28247000c35d411980062892085c003159d042600186d481ff000c55640eb80064922066c0030e3102f6001864c8163000c6f040a780061b5a052c0030389028e0018122813f000c951409b800646f203dc00323e90196001892a80c3000c429405f80060692021c00322f500f600191a48023000c3df400f8006079a006c0030daa1c02005c43700ba2c9c23140078baa0fc437540038b1a000c01e8043001a001c05e8db9001e002c7378151090639d2005c00f1d2200444c4800f0b1a000c0068007017a36e401e8043008210640058e6f1d0a101c73a83cd09d6028421b887b0fda221c1f085a50801004602f800f8522001e006803d0006161c2c580070952003c6ec8f530fe63812007c00d008600f4001858d0836003c6dc80111c6e38cc21b805f136e07842d1405f801a3872008c00302f216242c384a9036a10c42bd84ed0016063401e83c90b0e162c26786f907f5003e25485870b16003c008853b00150046709803c801f00346b481790005002e006803d080e12ac74240078006004420d800b00be05e40308007001600f40999277048a003c00180491eb101862c680031b72106c005805f16ea00f402380490f7249dc65e887b020e018478e82471d46086c0358059025e0c6c0e480651d9d0186005803d008e32f443d81070fda106c02f8b7500060184798807b1d4a0e241c18f3480f72dd420d8f31000601243dc821b00d60164097831b03923b44032c11907290186005803d008e32f443d87ed00862264030843105263ac2030c043007a002c0238cbd086e21f444e841b00be000c3dc81e5025e456c00181b50092010c01e809b01ce1124231405f807a17940068043000616346b48e371b72017c719400b807a002c2ee84311d21002e20d800d008600f40018061000e35a42018b751cea0f2c43d88810fda221c47280650366028c21b8e9707c2002c375822f0e4a2bf47424065807a010c1e5887b0fda106c73a800311321d5a030c58d000636e420d8049001a010c01e87b900c20164097831b1cde39d470e8407079610dc43d8107110e07240538e5b1cae046405781f080c316340018db91ca639bc20d8043007a39d41e59185113100466ef800d008600f4001858d0bca0044708841915f637e46dc8df500bf49d4221843703c1004601e804308aa0f243308287019a379a006c00d16d6106420d80110902058c7084011801a106c20c8b6b01610036030810f007a12cc02f858d000600346dc804500860ee42c3858b0b1201947a08d991e5610dc04f83cd002221ec6878d0d1a16344451c84f30ae602941708d1680cb019401e806109661634001800d1b7201141e6887b0fda229c03d8f351e2e0e240988ea504923b4203dc03d008a018408784b3079a21ec08380110b1a000c0068db900f6027c189830b1dca0de4767409f807a01842598045079a21ec45388870fda010c275843700160b2a03dc03d00c212cc02283cd10f6041c3f68065001a17a42c680031b72010c0f28f1f11323aac10d80590c1604bc18d81c91dae1b4c009818d1d0901961de800c80c31634001800d1b7200f4022804300c2472c43d87ed110e01ec03288091e3a3cc421b889900163aa404f8059064a3b52032c07b007a011403091cb10f6017c7a08f6700ca0f0203dc05f07ea106c03d81a304fe385a03dc41b16d6202475f827f1c01018602f80eb00f6018440484191ec103ae02f803d01d63d9c92c8edd00ca21ec2d18e9680cb0434021805f0b1a000c0068db91e5610dc3f68107110e22640058eb300ca0bca075c58d000600346dc804310123c7421b80eb10f61fb4443800b01fe027c76a400b8b5a169c00540eb901200f42d18e7e813f04342c68003001a36e478e80430fda041c44c82f31d52019618d805880c301ec4048f3080bf017c01e85e1008a12f41e8888111ca221440a86e10b0e162c04f86c1128a35243fe405f81d600f42f08045097a0f4443e889d10f6221c3f6858d000600346dc8065048a010c22a80ff00be0d8c76784190bce0d9c095832b1132018474e821d0cae182c0c886bd0ffa1c94902869902f9017e01e85e1008a12f41e8888111ca221440a887b020e003430c800300ee161c2c585890d860fbc086816111920bd43fe86ed0742364c0f587c300be249c3fa810b1ad503fe44387ed0b1a000c0068db90086162c2c4821f05d63c3c1b18f1d0832179c1b3812b11320184754865700b2))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0d6828520b2185497e88f7064a07fc02883208367006406e817525ea10bc15580e301ce41f47c990550bae096401d884b182e412434c81b308e22b7435290728367037400c8f9302ea4bd421782ab20fa038c07390551096412412c81a70366086a00cc0dd02ea4bd421782ab01c603dc07a81a7054e4aa48e783b5143a1e9c20e80291abe0b2400c827d20c2416c82c86a316c90b2612e925e854f05d407182a7182e031c16942a782ea4bd407180f7034e037421782ab20fa41543519097048a097482482a708d9006683e905520ea41cc2ad8018855b41d421b907282eb038c06e829f01ba02ec97980b302ea03f41058215020105d606e80bb25e602d405991f3055a03ec007817526060cfc10a82ad81ba02ec16492f30166095c08181ff055a0b4e169837f05862e82169cbbb0ce60b361c28ce28593037405d92f3016a02cc8f982c901f61084007907102ea4c0c122825d209217f48888fbb00821a64165c5d719cd0b2606e80bb1f764bcc0598103040a4c0c122825d209217f406e8279a0ee1a8c13c82c5885641c2156c0dd01764bcc0598257182d02ee05d827d052a3eda0bfc4371f8105be05b9074823f0cdc97e40e388621dfc06e829f02fe05bc22a80e3052a3e1412c811e81c7037414f877f041e3eec7c9825901d2038c573834d066e0d2c1328aeb15922a4c111856c82df05fc06e829f055a09f414a8fc31f0a1a8c12c80ef15d2038c0b78264855b037414f877f20ee3eec7c980ed0d46096457480e3250a0d34068417f81ba0ab413e82951f6e376c0bf42ad81ba397c7dd827f20aa05fe97980b3016a35f40bf8175001d0aae838827d20ad0a7e83e82951f9105be7e48fb71f863e149798657003e02d4139816f0d721e8c1b5832506120c2c97e803f1f9a3efc2ea828484f3175c67e40dd851e09ec149829101ba09e414f90cb1dd63fcc8038e290b7616cc32e8061154618fc856824504c60a3c1498fa300b600e41488ff301ce01fc40188850b460a8621690ec853f09e406e85e7053e082c95491cf076a28743a48638853f09e407380dd04f60a3c14f92f5085e42fc84b826304be3e7403c90aa853f0a3c04e92f30452005c00f80b3049206ec60b424984922f84355810084f30374148829304f60a3c13c90cb1dd63fcc8038e290b7616cc32e80610c7e0a3619f877e84f303743bf828d25ea09e2146c291051e02741148fcf048e28bc07181bb8d4e4bcc32b844d016a085a06ec293051e03740dd828d01ee0a7c5ae82a125520cfc2a942a1851e0a4c14f910501ba06ec14680f71f4600e42ec8b5d01ce305c84b869908e2099456e86a521e50a7e0dd842901b90a360dd80dd052609ec1478429219609d6803877f015228ba0ddc29105260a3c6f5809d1fe64bcc00b801f016602d40dd8275041603f40078175067e025a13ac1bb051e0a4406e82931fe610847f28ff104aa305c34c847104ea425c10982650bf62b747f34275851e0a4c1488ff3182e1a642108fe504aa425c12e8fcf0bfa084e2ec828d0c4906ee14782911fe209543bf811f867e038e55482c517c50376149827b051e06ec08f83a501ba082c13a92f51c5243f488285bb04aa17640718fa311ee00e414290f281c706ec08f833f0425037608f820f03760a4c14780dd069a0cdc1a580d1250a0a7c05b92f5015e43f46548d150896038c97e86f2853f047c0dd80dd069a0344942827b051e069c86486a31dd1047e0dd811f25ea073608b8c16823f1dfc0dd829304f60a3c86581a7219210bc85f9097182e047c13281b30399047e12e90ab0bfa047a146c85b11d906ee1488293051e02747f98ff11fd602dc9798255002e007c059828d053e083c12b834d01a24a140dd429f851e0a441498ff31fe2095404e92f3002e007c059828d1fd61dfc080825d1f9e17f4147829305223fcc6e488ed1106168c14ec42b1fc90a367f5909704ae0254143cf8701de2aa213cc27b05260a3c13ac4312195073613d828f034e43247ce828921810376109820f04f60a3c5618117253e4a8494292f5039a1ebc0d390c91f3a0db4339825501de2a9455a8aa1155e037454c421385260a3c002826901ea4aa407883b50f4e114413a80b725ea084c87c90fd21e6131421b914b185d09d6149827b051e432c0d390c9218210743518255218610dc617426980922b0c94f92a1040e467212bc20b0205094619292fc84971084838424997c2025c355822f840a040a114c60b00364bcc32b85e7003e02d41398191145a1d9c1b54213809201ac10942258076002a110cfe91fce10dc7f542139c5202bc2dd821304e106ce0d98adc843741cc00c841d20e900662eb88f5086e006447441bb908a32a20b7c01b0f5e02fc0dd8c2d02dd085e00d862f0bce1aa404f8190842b11dc60b4213803600c4121819705fe01420f5d13d052642520f0c781017906fe0e981e30205019e216842b0bd6068c13181bf083e019c0f0801f033a23420f3c52d0a161e943d687b30f6e1adc08c41a380d6182c13081a2833b09d40ce8a2283cb0d0c84b419da5e609d409685bb033a18f20f0d1670c0a0af20edcc211846145c58c41d58e522b420e4c63f144602f41d38278838b4aa418e41bf809a025c51a802b009a025c0d1860b243a11dc2dd8205037e03c460d842b11a106fe2168102836f) (ReplayFast.packedGroup 6 0x48612e800481bb123c0ec8217013f126c14d8c0c812b335c16d8ae0803310c400481210d16006432b8291051e006c04a921d1582459c96b8fcf04da07640e88247253e03742f386a90d56085c04f81910c0e18248d08a2904422aac16d8c0e81bb048404a80dd051e0a447e78ff10bfa091c34c842104263f9206ec28f05223fc404a81210012459c0ec80190cae2b0434586b91fd61e943d1836b0bb20a3c14880951f9e091c00481210d320a94338846d1fca10547f48fcf0bfa459c070921d0d161a64152801b0c4a20fc4748f870fda013444c81f31fce049423783d90a9e024a04ac0090242006406e809480b3179c32b860b0d56016413081630c7e09dc19e930281bb0a3c148868b075603744db829c81bb0a4414786a90bce195c00d860b032204247f680a71fc2044407f8ff50d563fac34c824505ae094c7c3805902c6001418d91e9044205dc0b040958242025423b80950202097414782911fe217647f58255012a04040028fe711ea23b4441801900120abc08182050b463d640268fe4812b0a3c1488ff104aa05f414782911fe2095400c8009055e088c090868b0d321ae47f592850fba02540a480dd1f0e03bc5688aeb159232ec1a28a9281bb0a3c14881210d32095412e80959fd60a1c0358005012a00ac7f3803301ba3f92090c0190cae002400d816f01b604840ba81310bce017e02f867682eb006c0ba4131824210a4004828f003205bc0908131048a10bc20e844f15ba09744db90e921d63e8414490e682630ac405783ab00363cec02480f500d630d40f8814b0261053e06d80f500d630d48fc81f1032e053a090c00902de036c00c8657003604842f381938cee017c11382bc80bf0eac158860b00bd04860048291051e0a947f8825502423f3c212842b1fd63f94351846c82430a3c14881211fe105f621089b71fc905d625182bd0cea03440e086f12361017e31c81ed00bd05be0b78009085e0a3c73d820f08523df412289b7083a43a42278ca882df0a3c148800902de4b5c0288feb006f00dc23d416f80320a44147800907560ac40b78ff1023f179c0a8860b023d05be148828f024300240908fe5084210547f5844f0d462b741108d12826b19dc27281910fb60c32090c255136d027603091b8803309ec14780092486027420e90c30032493c922914903a22b7494f90c10242201c35581a7086e2b7c16d8cd482431a6421790bf008e095406ec5fb05950066147809d0012006c00c828f013a00249218429034e01466548037841e39ea00cc4ff24a22dfc05f80d1206a183c0fd91b0801303740048121006e0e943f28019176e01448038e29015e16cc32e8061067e0722028c01901ba038c00c80dd019d00660908037253e07441d292a900321a6400480dd0d4e1aac02880b725ea4bcc1148845003e06ec8f58135052a3f0c7c28fb501de093455441359f763e4c83b9075209241cc0768035049a002a028c0dd02dd00de090800901ba04d45db817504fa0a5c8318e8d200e38a405782710cba01843bf8d610b7616cc31f82631f322a8c828805b048a11dc0738f99035a00dc028417581ba04d45db80091cbe41fc1409055200e38a42dd85b30cba018431f8aa3048a098c8248f9300b61dfc07382671ad904d621881210012037405d92f30cae08a460d81bb002e007c12482ce8243002406e81210bce305c09a816f886202ea09aca2f239e1212090c00901ba2edc09a827d052e418c7468120826b03745db80091cbe41fc14090550243401c71485bb0b66197408fc0610c7100de18586bf0bc242a2014c07f0ff6200c0ac8885045a168448140198012098c06e82cf158609a494f8bb70176074409a92f28013037400c8bb70052002413e829720c63e6485290071c5209642dd80370846136c844827501ce0854054855304ca0cdc12180570d7d00de06e8019176e002413e829720c602dc84990a500523e6412c80af04e2045c72a816f213206b40288c25006e0992004c02901ba00645db907d1f2641fc2e9869f04b20a0482a9007024202a451780e70012108c838803b0d8e18d40be8c2520e6047c82440098242037400c8bb7005241fc1409055200e02a4517820b1c5216ec72f88f70011048606e8019176e41fc83e85d300523e4c3bf80e702ea108c838803b0d8e18d40be8c1720e641240908adc82eb00640e6402981ba00645db81b304fa0a5c8318e8d016e401c71480af04e2424c2dd81750152064c07b80291caa42646af8b65211d06ce06e8019176e397c83e907f0d3e0a0482a80b7200e38a405782710b7606cc054819301ee00a483b8d5f055a344a0c9c04915864bc41a582010326026c04941b381ba00645db81758efe276460b403781ce0944184908f202600dc005416f81ba006472a811715b22b0c132834d066e034497e800904fa0a5c8318f992132423c05b80ef2126112c57940098032037483e8f9320fe41dc83980ef050218d482a800902dd038e13e829720c5006606e80e301ce05d405c92f5085e08f415580190366082c95491cf085228740d3841d11ee089413e90611f1e416c10d9058844b41f47c9907520e6086e3518259044906ce00c80dd02ea4bd421782ab017208f407180e7036609f48308f8f0bae096401d8c17212e1a64132821b08e22b7435290588437037413e8f8f04b2)) (q (ReplayFast.packedGroup 6 0x1ffc12b80e7176e02ec16286a30bae2d1443e87ef113a118c21a8add20e600a412288f4806f006414f829520ee002c00480db0202095c0738bb7058a1a8c14a80190bae01045a28e9910fa09143f7889d059623d423185f520e610d46af402b80562ddc1bf8381173100ae00c800b020200147df8fc31f76002497b80db020608140ff87ff04ae02ec16a8351064a0dac8f4817f121100a62eb8b4510fa22741a88463064a0ab41b591e8801700645db80bb0012006c015800b0d5600bc96b8036801700645db800b052a00a42158fbc8053006400582951f862edc01585e70176195c00483ab008a3e1407780290d161aa4027804722cd013e00d860b03221af407f81091f9a3f1425889370e4a2a8a022c01900160a547e1802b176e02ec32b80090756006c022868b0d52016415e80dd0899011600d802f00774b5c028402980760064005829500120a940228fb500b60934014404580322edc01580bb00120eac158811e805700645db84250032002c14a8fc91f861a8c004802b1f0a03bc574868b08c24a1401acaed07022b42015c01900160a547e48fc30d462edc05d86570012006c01a92f700a21a2c35c92850fc61e943ee849b0056459c560861703b2080c173402b80d601147de825d005501167df85fb059600cc02280931f5e05ec0b9813d1f8e142428d40358032002c14a8fc91f861a8c00482a5000a01b412281211f6a11b41a28f7f1f79002e01a80190016002496b8bb7009e1aac01b404f806a002400592d700322edc05d865720ee014434591670d52011e06e8ac0806b0064005904920fa17f42ad800925ae3eec5db80350106092a01acfbb2092156c83e85fd04f100be2f3865700bd002e00c80bb00120ac45db83ab0016182c01786ab02a2097c04e402f803200bc7c98bb70176195c00585e70036182c0c8800905620eac01a8add25824b4c0898767008604d473d4035803241dc7dd803501d22edc839805d009e01fc3fd88030fda221c44280470b4a16845a29071082a41d41568c8a808f41cc02383e4809f0064839805d07763eec01a80e9176e02ec32b85e70036182c0c8800905620eac12282d9009e029c084906720f2106410c811120ea0ab40508463113e1fc2027c5e70e921aa4902402f80322edc00585e7009e1aac017404f801609840028019176e02ec00d800905620eac83b92f700b20142005c01900123eec5db804f1f26019c8388421006a03a483e825920ee1a8c20a844f20ea002c02940679f2603a483e825904460a942eb806720ee0aa48398aa915ba205c118846908ce2b2473d8ae7069a15b457540678bae03a412c86a3168a205c442887d10a21fbc44e82e9041245c4232404f80323eec5db8009009e41c4210907701da10542278adf15ba0ab2027c01920fa02ec00482b1055e3eec5db804f20ee019c09090730bf6020c2088452810701040b74067848a0b5416b82d915a22ba404c87e52441013e2eb86a301da2d1443e87ef113a118c21a804f269e014e56e9072809f0914002804788320ab200cc00900360a3c13d8293052200647f990cb009e011c06d8053215a0af412380bf00ce0702040c7af0036012407a8089039e04741b5406781b602bc32c808121da108c03381ad0405020685692d701ce0a942f281251e0e3e8a029c009008e039c0278293051e09ec00c90cb05223fcc02990ed084643f40d18fa316ba46bc01c8417089e43e456e90f3086e002c16e8cd480a7039c2f280811f462d740418053129e43ca029c60b0562036c1d58b0100ea03e40b0813700a5020e0408b5d1f46179415880db01ce05d420d88448103179415880db015e0eac024806b01ea07c405280a3203a43fc2598106808f013c149828f04f6006486582911fe60024152808325ae42b41238091084643b402381251f4600dc3459167157a1abc879848f02e2223404f884309d21b6c4008883010232f40af84a90a2614fc8814091a5ae43f409890ed00ce105c7d190f901de014456f8abd012104c6856824725ae0a942f281251f46016c07786be824b36e41cd90f2810702bc00d82af0562020c5ae8125084626dc8764125803602bc15782b101062d747d190fd01de26dc8768417089e43e456e8adf012310dc87940838092098403592f1024a0242027c293051e006400482a5220a095404192d7215a04c406d82bd01a21c940bb815911d2013a0bbc64b02e23e8c4eb90f282630a4c147801905223fcc004808325ae42b4098842321da011c88285fd04aa05be1658699006d04c6147829321fa045c028408381060a4c147827b0032432c00491050bb209541488ff302de3e8c01c813121da108c7d1910521fa0a148798417051505d635f8add00ba43ca098c13102df0ac4157910504aa02bc1d5804900d607c407a80a50146407487f82a1096649da041c293051e00641488ff304f6432c0418117084643b400482b1055e02bc00d8131009201ac099d2f10d0a04960fe813281070a4c147801905223fcc041842321da04940984161831a4072098c3c906e50496149828f052200647f9806b1cf63df41a5868481070064004828f0526441487e82911fe6020c8768417089e0142041c6a304460954149828f054a011c2d182cb110a21f42fd880310a21fbc879820902423e8c0778ab101060ba41188cbb1595) (ReplayFast.packedGroup 6 0x1a2c01d92d7084a028428680770d721f04041c00906e2004c16d8b4919ba32ac0ea8de280ab0d141a38009001a00fc6be8441071a0cc404f40418a8605b4802403f8036003406d81490076487200bc1690161003600d800906220d1c1a28313002e045c020800d08462cfc02d8f8b03122d6c2699004801b002413282af06220c1c19f8313001a01040418017068a0d1c118803f0372015201fc4a90342091400483710a1a06e402d803f1f160624033817924ee004c0748fb8810706e45b94055967e016c7c5818916b64012020c01b002e48bc3f18009001a0e5c1a28347067e0994157823100820b4400d4017801a00241c6840906220994157833f068e0d1418983970882005c013857516e60994118801b0d160eac49780410fc61ae42b0859b025600b60168094808305b4004837100260b6c5a48cd71956337467081a919c5004e5498ad115d607d4564400d80120c4c1a28347067e0c1c13282af046608c411a801b054a034c1d58083001a045c91787a50f461f8c3eb8211106609bc136835d001e004c02a81910be60f5c21180410606150480240558dbe028c249815c802748bc3eb809e801b020c1a28347067e0994118801b0d16003402a801304221f8c2ce86b8802708d415280d3055e004c0048091046610840048313060e006c34582a501a60eac23086b910661e941ea826d036e1b7a02ac673013d0036004809108620114041831306220994157823300361a2c1d58055013a02943f1813f0d72166c273855d0b3a0034280800e814b0c4c1a28347067e0c4415280d30756084405284e70f22028c419826d0061029632b8541008209b48c1409d81060d141a3833f00361a2c04e80a18fc62ada04fc09f05b62d245dd8cd71956164c670409f95262a7c5758ae11592206c576409d80120dc404e82db16922eec66b8cdd01ca338204eca93153e2bac57080e515cd02463c0835f1065020e00d8c05003610c4892408186ba06bc1cc407f8e421c740c8407d854a034c1d5826d06ba052c007401b867e006a036d01913a1006e00d8e7a80cf062c8af401b868e006a02fc23504623a0200dc0d1088a08c400d803b846a3a0200dc0c304ca08c411180db003603f4934820d0075016e4778faf0532404a01dc00906e20d1c01584d122ca00de01d805a80370994118822300120dc41a3834500364594268805b007600ac21191ac80370d141a382650462006c01b916480b732e465d8cde80770b7401d8caa806f3944268822300120dc40158521006e11542b68e61195500de268802b03ee02e406d82ed1b0a133401b4059889a0ae200dc347003500ae66e82dd1a69006e068802b04ba0cfc00d4053a0c209fc7e4405188e63f1c13f905e809f013c14892771ff1013e8279085088e11b484f402b80562f12023c4fd0a81010615280d3075609dc0a98040808b0d7405a844080830d74007402b80561094080402b867e10a473d826501b602e4118822305da46b46c2922d056a00dc16e8cdd19562d24015803b8c3615b201ac2272069006e2228e7a800f1b0c39580068017184c0cf40098016109c00440198936096a004c00b00a2011405780090756016401a804900324b5c00d92f10ae232a48b3811703b2074413180ea8037002400c80350016014402280af01b603d490e868f057a1e9c04083b51d31006600580350092014402280af0012006c15782b100d604cc028804500120ac40058035009202bc00c8117146e182c130814f0053288c13b4019801600d40248051003200a416e82d91caa09847ac81c5181900a600580f500920144014820f076a097469a87a50fc200147ac8d3b03024b8c0a6804e806b01640058051008a02bc00c800900824b5c029803b0d16459c08b875f0d6e050404f8abd0fae4ad43178035008e3e4c15680ef15bd00ee01d800880b3014400c8b6e80a70024020800b0036036c0d6868f057a1ebc05f8e63038101060288045003200241588059022e1adc0a087d70082126c01a8f9320ee03bc12f8aa8806b0a5c7cc909901de00d2020c0091b0a014402282af245a039c02c82b10d6e1f8c3eb87a5028228dc34c800b0032014c7c9907f20ee01046b685dd0b6a240a020c00b00a201140578019003610d456e82ad0cbe103c02080c51f360bbc027405980b2016c12f8f7c80b7016402880191caa088c0048f7d1cf62ba4118820f069a0d2c65c8d351a762d642b6814303f2148438891b480b300248d7805904be3a6202cc051008a0024157810503d2361491691af235a0bb400580b90032395401bc2231d3234d401b8cdf16b22f4411887d319720ebc65d814310e621d469d8c2b10ba209468f869316060d54693807d1a5d014e02982cd1775014e1c0837f17a50146218800a809f0064850829720f5011e32f840f0082156432f91e900821b741b540458032038c0674041815e197c8f48283081d00ae1a38ce08053097474c400b80322edc212800b003202ec5db80090756006c080802900561a2c02c921c805700645db80290bce002c00480db0176195c00d81928053002c00480db020607fc3ff810104ae006400d829f00523eec7e186a3064200dc0cd868b08c21ae490e87a30fba0dac17d8195005500de5e8837f19bd00a601b80090d161ae43ee87a30016487400c829520ee0a7c06d8103040a))) (q (q (ReplayFast.packedGroup 6 0x3e00080070096001498192f3209a425c10583a510be40dc00d80530bf6008c47c80771eb2025c06c809500ae026c1fb810317c6307458c8185184610841d180d50b0a07dc01d85d7269e23a447687ed11060f9c27481450a76202c2548af68003001c1468009009600d400089d9068e034407b86b90fae4a14037800725ea02340448072800300d41a380d100021f5c8b04001806a301401a800f16360d1c025808f019e1f94053800f019e1e9401a80090176063c06e85070a121ab43f287c10cc22c6c1a3804b011e0914003837100a202dc97986571d0e1034013832d15ba357c2de842b0002158c058806a80030004252804709520b0c02740a7800e029c06f82c318fe148464140df8f1e338206ec0cf006a002405d87a5031e1ab43f287c1001e2c6c1a3804b011e001c181800100a202dc32b8e87081a0cb402583030cc201dc0048371014e0bf42ff80470ac601aa05dc035001e2c6c1a3804b011a023c00381ff0a6a033c3d286ad031e040c06b92f3017614242838a1f01b212540b680508177001c0ff810301ae4bcc01a800f16360d1c025808f06060142007c34701a2012c0468089006a001c004800f13b203dc97a806f0d724a143eb8073815200fa007c34701a200d4004800f0fae1e44359400f806a3014286834701a2012c0478035000e00243308073016e0284979804523e6195c20680d71d0e0fdc2a185410952037400787c10f4a1f940c7832d0ac6046c003804b011e0d1c01a840d00120dc402382c31b1e2cd465081f518a5011e15a804b00ee001c00483710176029a007c6b9002203ec023800e81bb0fdc0ff80dd001e011c0084073868e034401a800901be20cc8bf87a30d5a1ffc03940df868e012c0478035019e03763f185750a85033e01a834701a245fa05dcce119c6319c6558cdb19aa33745dd815701e61c9c1d1868304d502c61618d8f18fd02a606982c31431029e00381668143197405040a5839e054c007401b803609ec1488fd8814701240568146807f030406380310732065c01f409580a6124412a824f04fe4112025c007009602540e5403b807609ec1488fd681430d7c1394095867e0252029c05304f60a447ee4095800e1dfc025c04b224a031c04a409f83a6078c07e4095809602541a180d10aad025604a809d800e425a04ac009000e012c23b8117020206b497a867300de20cc039c30706dd01be3d1816a80cb00540568072809700d4003904c806b0cfc0038c16803f070c1498f3680171f5c00f878100c9001e01a868b0016493c0038019015210949424035800e3df4061804a803f1a2c15280d3075619ac3eb866f0f0201fc00840178012005c3ed878107560ae48ad806f0069005e50e84a1158d002e00b801f069e034400580a9000e027203dc07b05ae0b6454a401f800e005c00f80c30131007e00b801f233e002c00380950fc248bc7be409581a202a47be401f812a005c005809f056602a400f409f813e002400b83870d1d027e00b800b000e0ac4054809d9efa02560618016812730a40eb8c22802f001c025800b002e045a048c335064e1fa4106800e80f72a3416f8b2080cf1a2c15280d307561f740f6801080bf13ec60a40558a1a0c3a01ac07b0481002e212800900160e4c1c3844101be128c15880c3250a007e0038f7c8017195c00382a501a60eac004800b071e1e2433987810cea110448b8035003e1134008807b00fe0902005c00b0946001c033400b800e002c00bc05f0031002e15780070862002c11780188017001c02a809900160ac402a82af08620024168839906b606ac35c87dd0f461e943e08007000a01dc0508007054a034c1d5800906260d4411c82e70dbe11f400b850901222d246708cdd19c62eec66c80c9255e0a8a048c00906e20b546138b19056e3082035cb4919c23374671879719ad002e02a806b05620abc00384310756002450e891723f206f408181ff07320d7c19a87e900160042033c0db0031015602a80070032001c02fc4771d310156003843102020062025c0071d3100ee420905680373efc13f9058800f0cfc004803b0036012c91787d7000e0e640dc88d08097006c339801b000e4914004803b07320d148a481dd24861a2c1a38add0096109400486b90f4a1f8c284830303720142025c01b0d1620a400392430036452456e924503ba1e943f1911c8077006c003924503b200ec91787a306de0c1c004403f85f60dba01dc0090036001c8a48235248a076415280d3060e0dbc3b382e6801b1d9c0c8400780361014006801b0d16001c1a583370152195c01f8ac1088208d401d8d7c807f001c1c3800880773a0490e4007868a006c003922f0fc61a2c36d803f001a1a64122800900762cfc02084a90096459c07083110626024c02d8189006601342ea806724ea0f4443d888110fa229c47287ef00aa401416381b51c99015603380410a8213a40c184bf21360a647e2404b80be003201dc68b0756066426580810362026a003c345068e00fc02a801b0d1600340048d7d08820e34265835b06a612a402283310d3209141d582a50142084404d80930066012c026803b25ae459c0ee83130122109435c87a5009e0c0c2848d5f0bea025400382911fee24147fd4007a0d2422c0039086812b49dc1e682cb10f6429c8088d4720d5024600683310036) (ReplayFast.packedGroup 6 0x18dc00180090026004412f9167068a390c18885430a82077415d92db02722b5c0074011868a004c0048f8b200a00440b2831100b5004e1a280010c6e0034319862f04be459c96b81dd00e2004c00085430a82109c25f81e68027109c000800d04be4b5c317916700e2077431b80d1000600241b886b70f821e9428483030662004c0f580ef010500460018b4905b62a4a006c33f000d002e319862f0f5a07bc0068398800f1dfc001c0010012001c00580030bce00140088be107560052008c5e7074a1f8439c812f002219da00ac4ff0cee1e24008c781017a18f2002c5e703be48143c48523074a0042001c02101b6000400e8015000e002c01b82bd0c1647e419e8015000e0074000802101b6002c01b82bd0c1647e419d83ab00062344002800926062b3406681230fbe010c80240218006000446880150016001c0048be101420e94024401d800600748cf800b000e3a6200ec003013e00540058007000200245f0820b01fa1ce406b88d1025a04a200ac00b000e00ea005c003000e000400480150756036c5f6921d0d1600742f386ab09fe4804080810302c6002c0ff8398803b005400e8477146d00760008015243a182c92780db0756000c0038009003a081493383fd1446022c0d2807d016a09da00ec0150196000c0038155008200741a8800500aa40140128540803b000c8924015800e00546699096802b005400381e4802b001c00a80030002008c3558101000e00140d581bf0d4e1aa4330921911f2181c05e86730e9e00740c38b1b0ad6157c29f812b0a150076004837100420b045968c8317420074642402196322e2c6138c29003b03243e69212802300f40ef400380220d0400882050002001c004801d17c2013c1d580d1038e148c92884af0c161ad409d835d06b6000a00ec007022a0004004801d005e00aa00ec011040a001c0008009003a0eac06d924f0d16042c057804d06ba00a200ec0110692034400e8009000e04540088001018a030423b80330ebe008401a803e80230024000800700720044018804b009f00dc02640438c9e010c16a82d909dd010e021805e809b0eac928813b00c1012e06881c724a202ac6f240118072030c0188039000e0004008803724a100460048007007200c40088001075604ec024c03700c1010e02182dd1319010e58b85171821004606d83ab01a2148c1a89251065204ec0408091002100c601c8bed0756001c0008009249e4874345813b015e018401885e709fe1aac021844102c601fc8d78350806300e41d580010d160024927813b00c2487435a80af01962fb400380b9018a031c23b814123220d443eb8237010200c4007800906e2012416a8865012501265a48bbb00d6337467084991d8e336a023c781121e004201ec1e1237100e60038039209900ee3208000807310c4011c4770056008c47e402f81b6179c27f890f057a4944906813b00ce00ba01bc0bf231d00d671485b3033900ce04380d9245900ae84b8007867e0d14003402781fe0424273401b8bce1c5450e87890f020462007c3070622049a003c00104c60d1c003800f08ea46b460b400f81a2001c004837122ca00ac2688c17088a08c41118036801b0e9c008803d0019001e00380010c6e034423b800f0fc60afa007c0070862000431b801b0a82143400380c1018e031423b80b901a200241b886b70ebe1eac3eb8833001e03d407880a5043a087c069836f058606145138a3302b6265a007c009000e031c23b80010c6e034435b87d710660d4c3d2875f0036150c254854109d2091407382ed035a10b412f830706260c44222836f016e103488e84bf23d6015c007803924ee00ca007c293001e00d41338f91004e3e5201cd06d2152009c84d4035a0de405484e810d0d96127c75740339f4e00e48719121222e4c6c60f85ca801f403c845908320d227cc007401b800e10c40008263000e10b400080a90012001c23b863701a21adc3d280c1018a0914073801b05de097c189803b052600d47cb805d2119006e23b82ed000202a40048007018e18dc06886b70fae20cc3d587a50182031405c86330c5e0dc447b81d1006605b418185630a0e12540188075088a059c00d80de80670bb4198824501ce000400488570066111468a831323d6015c01a803ba1723eac88d8079214100d61498759210a1afc7cb4033a5fa4b0403a826f0a0e00c424e8190804f172c4568eae80370b0c63e8c7f19063b1c5d0400f8d862a442e54007a24a098c000c009000e012c000800f0092006c04c82cf015a0e9410380ea80370004003904d001e012c07b801b250a008e1a180d08037000404e400f80960004003822b0002001c8268c05001e001c00080158682425a007c00100960014003930325e641340078b1b00a2008c00a8033009a00ec00d886500aa08ec04a401b80a6175c00380010096001484b801b0e4a0cec087823b11da02544418b19184614741e8402380a2012c00080051eb2025c04a806910ca02140ed400f8002001c025800526064bcc8269097041640dc00d80530bf6003c00a8033009a00ec0119285047e025416540238002012c003930325e6014c007804d0076175c0198005209a40dc00d85fb00ee115423c80230a82150c27484a907a221ec43e87ed0fde0f9c087862500c60b0463f93011659008e000800703c9)) (q (ReplayFast.packedGroup 4 0xd3400d400b801e001e00880070002002c00685e70006072c922914901c22ae2008c33f000d002e0068001000e00241d2800b008a0ec408580b3070e1102005c00d0012001c1c39288800f0024188800b000e003400085e70012004c008914906924832009c34500170034215800300160062008c6a70bce195c008835f00b2007419a920c80230eac35485e700ce02f490c400b800e0004005825f2291002e000862f000e0eac00685e700060aec00486570322002c000800305760034003862f0bce195c0c886a907561a9c08480ff004e00b2005c6370d4e1aa400885710ad6002c186853e802318dc2a185410aea002c186400d801a0d04009400d801a00440018f7c8023004c00f801107560054006800100121a2c31688d106762b145668060803f00340008641002a23440098011001a00040048a23070e0cbc00ec2771582182c5624015801a000c0008009002a00441d5874b0622007442b806d00260ec419d80a3003e059403d92452292038455d401d8012000c00083ab027601843458343122d00560098001001a00440688015057200241d88003074a01941978aba802b00240098001001a288c1c384ae8027003400180188023003400181ca801b003419f800f800639ea006c00104c6003400787e324d9003e19f800d0002) (q (ReplayFast.packedGroup 1 0x2b0c48b8005001e0cec4878016801f002c0018007001200040068005122e1f8456183ab0bce0aec32b848503da011a005c001000e00340058009074a) (ReplayFast.packedGroup 0 0x90002000c00680070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32494 : (runProg 6 (evenMask 217) (s32494,get4 s32494 0) p32494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h82 h88 h90 h92 h100 h102 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z7007,(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z4448,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),Z5251,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2610 49),Z6080,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3637,(R Z7247 u82 82),(R Z165 u36 36)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4712,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2089,(R (R Z5470 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u63 Z2821 63),(R Z6214 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z402 u88 88),Z3843,Z7722,(R Z402 u88 88)⟩,⟨Z1274,Z4904,Z1274,Z1274⟩,⟨Z2231,Z5747,Z2231,Z2231⟩,⟨(R u90 Z3009 90),Z6552,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u92 Z611 92),Z4104,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u22 Z1515 22),Z5055,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5874,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,Z6712,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3452,Z7128,(R u65 Z25 65)⟩,⟨(R Z888 u26 26),Z4531,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1962 102),(R (R Z5271 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2668 u36 36),Z6108,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3692,(R Z7285 u82 82),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),Z4769,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2131,Z5504,Z2131,Z2131⟩,⟨(R u24 Z2875 24),Z6256,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,Z7768,(R u65 Z449 65)⟩,⟨(R Z1364 u28 28),Z4934,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,(R (R Z5772 u36 36) u100 100),Z2261,Z2261⟩,⟨(R u127 Z3062 127),Z6590,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4168,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5092 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z5960,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6829,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7166,(R u1 Z42 1)⟩,⟨Z967,(R (R Z4570 u36 36) u100 100),Z967,Z967⟩,⟨Z2002,Z5306,Z2002,Z2002⟩,⟨(R Z2698 u100 100),Z6152,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u102 Z277 102),Z3735,Z7435,(R u102 Z277 102)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4809,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2164,(R (R Z5653 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u49 Z2920 49),Z6332,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z3992,Z7832,Z512⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4988,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2293 u100 100),Z5817,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3111,Z6628,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z730 15),Z4232,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5143,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6004,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R Z6909 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R Z7199 u82 82),(R u1 Z101 1)⟩,⟨Z1006,Z4648,Z1006,Z1006⟩,⟨(R (R Z2052 u36 36) u38 38),Z5450,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2753,(R Z6191 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3774,Z7591,(R u79 Z343 79)⟩,⟨(R u24 Z1199 24),(R (R Z4861 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u110 Z2180 110),(R (R Z5715 u36 36) u100 100),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z2965,Z6495,Z2965,Z2965⟩⟩,⟨⟨Z567,Z4036,Z567,Z567⟩,⟨Z1490,Z5031,Z1490,Z1490⟩,⟨(R u110 Z2378 110),Z5844,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3152 127),Z6668,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4342,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),Z5211,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),Z6038,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),Z6960,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3380,Z7036,(R u1 Z7 1)⟩,⟨(R u79 Z791 79),Z4468,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1901 102),Z5256,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2623 113),Z6091,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z173,Z3644,(R Z7255 u82 82),Z173⟩,⟨(R u22 Z1084 22),Z4724,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2104,Z5484,Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R Z6223 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3858,Z7736,Z406⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z4911 u36 36) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2240,Z5751,Z2240,Z2240⟩,⟨Z3018,Z6562,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4116,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z5062,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5890,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,Z6726,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z7136,(R u65 Z29 65)⟩,⟨Z926,Z4540,Z926,Z926⟩,⟨(R u102 Z1966 102),(R (R Z5276 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2672 u36 36),Z6128,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z218,Z3701,(R Z7292 u82 82),Z218⟩,⟨(R u24 Z1135 24),(R (R Z4774 u36 36) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2136,(R (R Z5588 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2896,Z6272,Z2896,Z2896⟩⟩,⟨⟨Z459,Z3882,Z7782,Z459⟩,⟨(R u92 Z1376 92),Z4954,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2267 u36 36),(R (R Z5777 u36 36) u100 100),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3082,Z6597,Z3082,Z3082⟩⟩,⟨⟨(R Z695 u46 46),Z4178,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2516 49),Z5968,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),Z6873,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7177 u82 82),(R u65 Z62 65)⟩,⟨Z973,(R (R Z4578 u36 36) u100 100),Z973,Z973⟩,⟨Z2022,Z5310,Z2022,Z2022⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,Z7441,(R Z294 u86 86)⟩,⟨(R u24 Z1187 24),(R (R Z4828 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u110 Z2168 110),Z5662,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u49 Z2930 49),Z6344,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4003,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z5002 u36 36) u100 100),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2313,Z5821,Z2313,Z2313⟩,⟨(R u92 Z3115 92),Z6642,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z739 15),Z4244,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,(R (R Z5149 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6020,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z6914 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R Z7217 u82 82),(R u65 Z116 65)⟩,⟨(R u22 Z1025 22),Z4660,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u102 Z2059 102),Z5456,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2774 u38 38),(R Z6196 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u24 Z365 24),Z3793,Z7690,(R u24 Z365 24)⟩,⟨(R u24 Z1207 24),(R (R Z4865 u36 36) u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2189,Z5728,Z2189,Z2189⟩,⟨Z2986,Z6524,Z2986,Z2986⟩⟩,⟨⟨Z587,Z4052,Z587,Z587⟩,⟨Z1495,Z5037,Z1495,Z1495⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5850,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3164 127),Z6679,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z758,Z4354,Z758,Z758⟩,⟨Z1808,Z5218,Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6052,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,Z6984,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R Z7050 u82 82),(R u1 Z13 1)⟩,⟨Z810,Z4498,Z810,Z810⟩,⟨(R u102 Z1953 102),Z5262,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2634 113),Z6096,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z188,Z3663,(R Z7267 u82 82),Z188⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4740,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2110,Z5492,Z2110,Z2110⟩,⟨(R u127 Z2849 127),(R Z6228 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,Z7752,(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4922,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2245,(R (R Z5764 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u63 Z3037 63),Z6567,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4132,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1538 90),Z5067,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2475 u46 46),Z5931,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u110 Z3223 110),(R Z6751 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7151,(R u65 Z34 65)⟩,⟨Z948,Z4549,Z948,Z948⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5290,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2684,Z6135,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z227 65),Z3716,Z7380,(R u65 Z227 65)⟩,⟨Z1168,Z4781,Z1168,Z1168⟩,⟨Z2144,Z5604,Z2144,Z2144⟩,⟨Z2906,Z6288,Z2906,Z2906⟩⟩,⟨⟨Z481,Z3902,Z7796,Z481⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4959,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2274,(R (R Z5781 u36 36) u100 100),Z2274,Z2274⟩,⟨(R Z3096 u28 28),Z6608,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z711,Z4194,Z711,Z711⟩,⟨(R u92 Z1644 92),(R (R Z5117 u36 36) u100 100),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2525 113),Z5991,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6898,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R Z7186 u82 82),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4588 u36 36) u100 100),Z980,Z980⟩,⟨Z2028,Z5436,Z2028,Z2028⟩,⟨(R u113 Z2727 113),(R Z6170 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,Z7459,(R u15 Z315 15)⟩,⟨(R u24 Z1191 24),(R (R Z4849 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2172,Z5702,Z2172,Z2172⟩,⟨(R u113 Z2946 113),Z6420,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4010 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u92 Z1445 92),(R (R Z5014 u36 36) u100 100),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2319 u46 46),Z5830,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3126 63),Z6652,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4318,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),(R (R Z5154 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,Z6026,Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6929,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z7238 u82 82),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),Z4680,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2066,Z5461,Z2066,Z2066⟩,⟨(R u102 Z2791 102),(R Z6202 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z380,Z3811,Z7700,Z380⟩,⟨(R Z1257 u26 26),Z4879,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2203,Z5734,Z2203,Z2203⟩,⟨Z2992,Z6536,Z2992,Z2992⟩⟩,⟨⟨(R Z591 u28 28),Z4072,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1500,Z5043,Z1500,Z1500⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5858,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3177,Z6685,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),Z4362,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),(R (R Z5237 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),Z6064,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z6989,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7080,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4514 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5266,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2647,(R Z6102 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R Z192 u100 100),Z3686,(R Z7276 u82 82),(R Z192 u100 100)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4751,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2116,Z5497,Z2116,Z2116⟩,⟨Z2859,Z6234,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7758,(R u65 Z440 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z4927 u36 36) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2252,(R (R Z5768 u36 36) u100 100),Z2252,Z2252⟩,⟨(R u127 Z3051 127),Z6576,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4148,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1550 u86 86),Z5072,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2479,Z5950,Z2479,Z2479⟩,⟨(R u63 Z3238 63),(R Z6762 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,Z7157,(R u1 Z38 1)⟩,⟨Z961,(R (R Z4557 u36 36) u100 100),Z961,Z961⟩,⟨Z1980,Z5296,Z1980,Z1980⟩,⟨(R Z2694 u100 100),Z6144,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z247,Z3726,Z7390,Z247⟩,⟨(R Z1177 u88 88),Z4801,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,(R (R Z5614 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z2910 u88 88),Z6312,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z485 u26 26),Z3982,Z7817,(R Z485 u26 26)⟩,⟨(R u92 Z1426 92),Z4964,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2289 u100 100),(R (R Z5785 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u92 Z3106 92),Z6619,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u110 Z717 110),Z4210,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5137,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z5998,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z6904 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R Z7193 u82 82),(R u1 Z89 1)⟩,⟨(R u24 Z989 24),Z4634,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2039,Z5442,Z2039,Z2039⟩,⟨(R u113 Z2738 113),(R Z6182 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,Z7478,(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4856,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2176,(R (R Z5711 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u113 Z2955 113),Z6440,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4024,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R Z5018 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2339,Z5835,Z2339,Z2339⟩,⟨(R u63 Z3137 63),Z6662,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4328,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u100 100),Z5187,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2545 49),Z6032,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),Z6937,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z147,Z3620,(R Z7242 u82 82),Z147⟩,⟨Z1075,Z4700,Z1075,Z1075⟩,⟨Z2076,(R (R Z5466 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2806,(R Z6208 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z394,Z3828,Z7710,Z394⟩,⟨(R u90 Z1265 90),Z4886,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2217,Z5742,Z2217,Z2217⟩,⟨(R u90 Z3004 90),Z6546,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u92 Z605 92),Z4092,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u22 Z1508 22),Z5051,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5869,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R Z3198 u46 46),Z6703,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z767 15),Z4424,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,Z5245,Z1886,Z1886⟩,⟨(R u49 Z2596 49),Z6072,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,Z6996,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7026,(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4452,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),Z5253,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2619,Z6083,Z2619,Z2619⟩⟩,⟨⟨(R Z166 u36 36),Z3639,(R Z7251 u82 82),(R Z166 u36 36)⟩,⟨(R u22 Z1081 22),Z4716,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2095,(R (R Z5471 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u63 Z2826 63),(R Z6215 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3847,Z7725,(R Z403 u88 88)⟩,⟨Z1280,Z4906,Z1280,Z1280⟩,⟨Z2236,Z5748,Z2236,Z2236⟩,⟨(R u90 Z3010 90),Z6558,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z613,Z4106,Z613,Z613⟩,⟨Z1516,Z5058,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5879,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3213 110),Z6713,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3454,Z7130,(R u65 Z26 65)⟩,⟨Z917,Z4534,Z917,Z917⟩,⟨(R u102 Z1963 102),(R (R Z5273 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2669,Z6110,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z206 1),Z3694,(R Z7286 u82 82),(R u1 Z206 1)⟩,⟨(R u22 Z1101 22),Z4771,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2133,Z5505,Z2133,Z2133⟩,⟨(R u24 Z2878 24),Z6260,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,Z7775,(R u65 Z450 65)⟩,⟨(R Z1366 u28 28),Z4935,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2263 u36 36),(R (R Z5774 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3063 127),Z6592,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,Z4172,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5095,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z5962 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),Z6837,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7170,(R u1 Z43 1)⟩,⟨Z969,(R (R Z4572 u36 36) u100 100),Z969,Z969⟩,⟨Z2009,Z5307,Z2009,Z2009⟩,⟨(R Z2699 u100 100),Z6158,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z284,Z3737,Z7436,Z284⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4810,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2165,Z5655,Z2165,Z2165⟩,⟨(R u49 Z2921 49),Z6338,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,Z7836,(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4990,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2294 u100 100),Z5818,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u92 Z3112 92),Z6632,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z731 15),Z4236,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5144,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6008,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z6910 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R Z7200 u82 82),(R u1 Z103 1)⟩,⟨(R u92 Z1016 92),Z4652,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5452,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u22 Z2757 22),(R Z6192 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3787,Z7595,(R u79 Z344 79)⟩,⟨(R u24 Z1200 24),(R (R Z4862 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u110 Z2181 110),(R (R Z5716 u36 36) u100 100),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z2966,Z6496,Z2966,Z2966⟩⟩,⟨⟨Z576,Z4038,Z576,Z576⟩,⟨Z1491,Z5033,Z1491,Z1491⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5845,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3154 127),Z6669,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4344,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R (R Z5212 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2550 49),Z6040,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z6969,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3405,(R Z7037 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4470,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z5257,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2624 113),Z6092,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z178,Z3645,(R Z7256 u82 82),Z178⟩,⟨(R u22 Z1085 22),Z4728,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2107,Z5485,Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R Z6224 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3859,Z7740,(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4914,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2241,(R (R Z5761 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3019 63),Z6563,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4120,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R (R Z5063 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5915,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3220 110),Z6729,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z7139,(R u65 Z30 65)⟩,⟨Z935,Z4542,Z935,Z935⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5285,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R Z2673 u36 36),Z6130,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,Z7296,(R u65 Z221 65)⟩,⟨Z1148,Z4776,Z1148,Z1148⟩,⟨Z2138,(R (R Z5598 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2897,Z6276,Z2897,Z2897⟩⟩,⟨⟨Z463,Z3883,Z7786,Z463⟩,⟨Z1381,Z4955,Z1381,Z1381⟩,⟨Z2269,(R (R Z5778 u36 36) u100 100),Z2269,Z2269⟩,⟨Z3085,Z6600,Z3085,Z3085⟩⟩,⟨⟨(R Z696 u46 46),Z4180,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2517 49),Z5970,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3252 127),Z6876,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R Z7178 u82 82),(R u65 Z63 65)⟩,⟨Z974,(R (R Z4580 u36 36) u100 100),Z974,Z974⟩,⟨Z2024,Z5311,Z2024,Z2024⟩,⟨(R u49 Z2717 49),Z6164,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3758,Z7442,Z300⟩,⟨(R u24 Z1188 24),Z4835,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u110 Z2169 110),(R (R Z5668 u36 36) u100 100),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u49 Z2932 49),Z6348,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4004,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u92 Z1437 92),Z5008,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2314,Z5824,Z2314,Z2314⟩,⟨(R u92 Z3117 92),Z6644,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z741 15),Z4248,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5151 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2538 113),Z6022,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z6915 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R Z7224 u82 82),(R u65 Z117 65)⟩,⟨(R u22 Z1032 22),Z4664,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u102 Z2060 102),Z5457,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2781,(R Z6198 u82 82),Z2781,Z2781⟩⟩,⟨⟨Z366,Z3794,Z7694,Z366⟩,⟨Z1235,(R (R Z4866 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2191,Z5729,Z2191,Z2191⟩,⟨(R Z2989 u26 26),Z6526,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z588 u28 28),Z4056,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1496,Z5038,Z1496,Z1496⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5853,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3165 127),Z6680,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4355,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),Z5219,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),Z6058,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z6985,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R Z7051 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4500,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5263,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u113 Z2635 113),Z6098,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3665,(R Z7270 u82 82),(R Z189 u100 100)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R (R Z4741 u36 36) u100 100),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2112,Z5493,Z2112,Z2112⟩,⟨(R u127 Z2850 127),(R Z6230 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z429,Z3864,Z7753,Z429⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4924,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2246,(R (R Z5765 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u127 Z3045 127),Z6568,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4140,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1539 90),Z5069,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2476 u46 46),Z5935,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3225,(R Z6753 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7152,Z35⟩,⟨Z949,Z4550,Z949,Z949⟩,⟨(R u102 Z1973 102),Z5291,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2686,Z6136,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z232 65),Z3718,Z7381,(R u65 Z232 65)⟩,⟨Z1171,Z4782,Z1171,Z1171⟩,⟨Z2145,Z5607,Z2145,Z2145⟩,⟨(R Z2907 u88 88),Z6292,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z482 u26 26),Z3976,Z7802,(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4960,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2275,(R (R Z5782 u36 36) u100 100),Z2275,Z2275⟩,⟨(R Z3097 u28 28),Z6611,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z714,Z4204,Z714,Z714⟩,⟨(R u92 Z1645 92),Z5127,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2526 113),Z5992,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R Z7187 u82 82),(R u65 Z70 65)⟩,⟨(R u24 Z982 24),Z4624,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2029,Z5439,Z2029,Z2029⟩,⟨(R u113 Z2731 113),(R Z6172 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,Z7463,(R u15 Z318 15)⟩,⟨(R u24 Z1192 24),Z4852,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u110 Z2173 110),Z5705,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u113 Z2947 113),Z6424,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4012 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5015 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u110 Z2326 110),Z5831,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3127 63),Z6654,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4320,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u38 38),(R (R Z5156 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2542 49),Z6028,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z6930,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R Z7239 u82 82),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),Z4684,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z2070 102),Z5462,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u102 Z2793 102),(R Z6203 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z386,Z3813,Z7703,Z386⟩,⟨(R Z1259 u26 26),Z4880,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨(R u90 Z2998 90),Z6539,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z593,Z4076,Z593,Z593⟩,⟨(R u22 Z1502 22),Z5045,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5859,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3182,Z6686,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z763 15),Z4364,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z5240,Z1817,Z1817⟩,⟨(R Z2593 u82 82),Z6067,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3324,Z6990,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z7081,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4516 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5267,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2656,(R Z6103 u82 82),Z2656,Z2656⟩⟩,⟨⟨(R Z193 u100 100),Z3689,(R Z7281 u82 82),(R Z193 u100 100)⟩,⟨(R u22 Z1093 22),Z4753,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2121,Z5501,Z2121,Z2121⟩,⟨(R u24 Z2866 24),Z6236,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7761,(R u65 Z441 65)⟩,⟨Z1341,Z4929,Z1341,Z1341⟩,⟨Z2254,(R (R Z5769 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u127 Z3056 127),Z6579,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4152 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z5089,Z1553,Z1553⟩,⟨(R u110 Z2491 110),Z5955,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u63 Z3239 63),Z6777,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z7158,(R u1 Z39 1)⟩,⟨Z964,(R (R Z4560 u36 36) u100 100),Z964,Z964⟩,⟨Z1983,Z5297,Z1983,Z1983⟩,⟨Z2695,Z6146,Z2695,Z2695⟩⟩,⟨⟨(R u22 Z261 22),Z3727,Z7395,(R u22 Z261 22)⟩,⟨(R Z1179 u88 88),Z4802,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2152,(R (R Z5615 u36 36) u100 100),Z2152,Z2152⟩,⟨(R Z2911 u88 88),Z6316,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u90 Z497 90),Z3983,Z7822,(R u90 Z497 90)⟩,⟨(R u92 Z1427 92),Z4965,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2290 u100 100),(R (R Z5786 u36 36) u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3108,Z6620,Z3108,Z3108⟩⟩,⟨⟨Z718,(R (R Z4213 u36 36) u100 100),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z5999,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z6906 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R Z7194 u82 82),(R u1 Z91 1)⟩,⟨(R Z994 u28 28),Z4636,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2040,Z5443,Z2040,Z2040⟩,⟨(R u113 Z2739 113),(R Z6184 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,Z7481,(R u79 Z334 79)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4857,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2177,(R (R Z5712 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u113 Z2956 113),Z6444,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4028,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5019 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2347,Z5839,Z2347,Z2347⟩,⟨(R u63 Z3139 63),Z6663,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4330 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5190,Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6034 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z6941,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z158,Z3632,(R Z7243 u82 82),Z158⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4704,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R Z2081 u100 100),(R (R Z5467 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6210 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z397,Z3829,Z7713,Z397⟩,⟨(R u90 Z1267 90),Z4895,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2223,Z5743,Z2223,Z2223⟩,⟨(R u90 Z3006 90),Z6547,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z606,Z4096,Z606,Z606⟩,⟨(R u22 Z1509 22),Z5052,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u110 Z2397 110),Z5870,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R Z3200 u46 46),Z6704,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4432 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1887,Z5246,Z1887,Z1887⟩,⟨(R u49 Z2597 49),Z6076,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z6998,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3365,Z7029,(R u1 Z5 1)⟩,⟨(R u79 Z789 79),Z4456,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1899 102),Z5254,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2621 113),Z6084,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3641,(R Z7252 u82 82),(R Z167 u36 36)⟩,⟨(R u22 Z1082 22),Z4718,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2096,(R (R Z5472 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u127 Z2834 127),(R Z6216 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3848,Z7730,(R Z404 u88 88)⟩,⟨Z1287,Z4908,Z1287,Z1287⟩,⟨Z2237,Z5749,Z2237,Z2237⟩,⟨(R u90 Z3011 90),Z6559,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,⟨(R u22 Z1520 22),Z5060,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5882,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3215 110),(R Z6714 u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,Z7131,(R u65 Z27 65)⟩,⟨Z922,Z4536,Z922,Z922⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z5274 u36 36) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R Z2670 u36 36),Z6119,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z207 1),Z3696,(R Z7290 u82 82),(R u1 Z207 1)⟩,⟨Z1129,Z4772,Z1129,Z1129⟩,⟨Z2134,Z5508,Z2134,Z2134⟩,⟨Z2880,Z6264,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z452 65),Z3880,Z7780,(R u65 Z452 65)⟩,⟨(R u92 Z1369 92),Z4936,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2264 u36 36),(R (R Z5775 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3071,Z6595,Z3071,Z3071⟩⟩,⟨⟨(R Z693 u46 46),Z4174,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5097,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R Z5963 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z6843,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R Z7173 u82 82),(R u1 Z44 1)⟩,⟨Z970,(R (R Z4574 u36 36) u100 100),Z970,Z970⟩,⟨Z2015,Z5308,Z2015,Z2015⟩,⟨Z2700,Z6159,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z286 102),Z3739,Z7437,(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4811,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2166,Z5656,Z2166,Z2166⟩,⟨(R u49 Z2926 49),Z6340,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4001,Z7842,(R u15 Z519 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4995,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨(R u92 Z3113 92),Z6635,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z734 15),Z4240,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5145,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6012,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z6911 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7201 u82 82),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4654,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5453,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u22 Z2762 22),(R Z6194 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3791,Z7617,(R u79 Z346 79)⟩,⟨(R u24 Z1201 24),(R (R Z4863 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2182,Z5725,Z2182,Z2182⟩,⟨Z2976,Z6500,Z2976,Z2976⟩⟩,⟨⟨Z580,Z4040,Z580,Z580⟩,⟨Z1493,Z5035,Z1493,Z1493⟩,⟨(R u110 Z2381 110),Z5847,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4348,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),Z5214,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2551 49),Z6042,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z6982,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3408,(R Z7038 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R (R Z4476 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R (R Z5258 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2632 113),Z6093,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z179,Z3649,(R Z7260 u82 82),Z179⟩,⟨(R u22 Z1086 22),Z4734,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2108,Z5489,Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R Z6226 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,Z7747,(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),Z4917,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2242,(R (R Z5762 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u63 Z3024 63),Z6564,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4122,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1532 90),Z5065,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5918,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,(R Z6731 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,Z7144,(R u65 Z31 65)⟩,⟨Z940,Z4544,Z940,Z940⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5288,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z2678,Z6131,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z225 65),Z3704,Z7351,(R u65 Z225 65)⟩,⟨Z1155,Z4777,Z1155,Z1155⟩,⟨Z2139,Z5601,Z2139,Z2139⟩,⟨Z2899,Z6284,Z2899,Z2899⟩⟩,⟨⟨Z470,Z3885,Z7790,Z470⟩,⟨Z1393,(R (R Z4956 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2271,(R (R Z5779 u36 36) u100 100),Z2271,Z2271⟩,⟨Z3092,Z6604,Z3092,Z3092⟩⟩,⟨⟨(R Z697 u46 46),Z4184,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1606,Z5101,Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z5980,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z6881,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R Z7181 u82 82),(R u65 Z65 65)⟩,⟨(R u24 Z976 24),(R (R Z4584 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2025,Z5312,Z2025,Z2025⟩,⟨(R u49 Z2719 49),Z6166,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z7452,(R u15 Z308 15)⟩,⟨(R u24 Z1189 24),Z4838,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2170,(R (R Z5669 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u113 Z2940 113),Z6412,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4006,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 Z1438 92),Z5009,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2317 u46 46),Z5826,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3118,Z6648,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z742 79),Z4250,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5152 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2539 113),Z6023,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),(R Z6916 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7225 u82 82),(R u65 Z118 65)⟩,⟨Z1063,Z4676,Z1063,Z1063⟩,⟨Z2064,Z5459,Z2064,Z2064⟩,⟨(R u102 Z2782 102),(R Z6199 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u24 Z369 24),Z3799,Z7695,(R u24 Z369 24)⟩,⟨Z1247,(R (R Z4867 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2192,Z5731,Z2192,Z2192⟩,⟨(R Z2990 u26 26),Z6527,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z589 u28 28),Z4062,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1497,Z5039,Z1497,Z1497⟩,⟨(R u110 Z2386 110),Z5855,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3166 127),Z6683,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4356,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),Z5220,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2572 113),Z6062,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R Z7052 u82 82),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4504,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),Z5264,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2636 113),Z6099,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3666,(R Z7273 u82 82),(R Z190 u100 100)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4748,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2113,Z5494,Z2113,Z2113⟩,⟨(R u127 Z2852 127),(R Z6231 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7754,(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4925,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2248,(R (R Z5766 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4144,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z5070,Z1542,Z1542⟩,⟨(R Z2477 u46 46),Z5942,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3235 63),(R Z6758 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7155,(R u1 Z36 1)⟩,⟨Z950,Z4551,Z950,Z950⟩,⟨Z1977,Z5293,Z1977,Z1977⟩,⟨Z2688,Z6139,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z237 65),Z3719,Z7382,(R u65 Z237 65)⟩,⟨Z1174,Z4783,Z1174,Z1174⟩,⟨Z2146,(R (R Z5611 u36 36) u100 100),Z2146,Z2146⟩,⟨(R Z2908 u88 88),Z6300,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),Z3978,Z7807,(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4962,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2278,(R (R Z5783 u36 36) u100 100),Z2278,Z2278⟩,⟨Z3099,Z6612,Z3099,Z3099⟩⟩,⟨⟨(R u110 Z715 110),Z4206,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1656 u88 88),(R (R Z5128 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2527 113),Z5994,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z6901 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3560,(R Z7191 u82 82),(R Z87 u82 82)⟩,⟨(R u24 Z983 24),Z4628,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2030,Z5440,Z2030,Z2030⟩,⟨(R u113 Z2732 113),(R Z6174 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,Z7469,(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z4854,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R u110 Z2174 110),(R (R Z5709 u36 36) u100 100),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u113 Z2952 113),Z6428,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4018,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5016 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u110 Z2327 110),Z5833,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3128 63),Z6655,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4324,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1756 102),Z5167,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2543 49),Z6030,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z6935,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R Z7240 u82 82),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),Z4692,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z2071 102),Z5463,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u102 Z2796 102),(R Z6204 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z390,Z3823,Z7704,Z390⟩,⟨(R Z1260 u26 26),Z4881,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2212,Z5739,Z2212,Z2212⟩,⟨(R u90 Z3001 90),Z6540,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4081 u36 36) u100 100),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1503,Z5047,Z1503,Z1503⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5860,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3188,Z6688,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z764 15),Z4366,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z5243,Z1871,Z1871⟩,⟨Z2594,Z6068,Z2594,Z2594⟩,⟨Z3325,Z6991,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z7126,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4526,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1960 102),(R (R Z5269 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2658,(R Z6104 u82 82),Z2658,Z2658⟩⟩,⟨⟨Z194,Z3690,(R Z7282 u82 82),Z194⟩,⟨(R u22 Z1094 22),Z4757,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2125,Z5502,Z2125,Z2125⟩,⟨Z2871,Z6244,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7762,(R u65 Z446 65)⟩,⟨Z1356,Z4930,Z1356,Z1356⟩,⟨Z2255,(R (R Z5770 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u127 Z3057 127),Z6580,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4160,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5090,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u110 Z2495 110),Z5956,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u63 Z3242 63),Z6782,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z7162,(R u1 Z40 1)⟩,⟨Z965,(R (R Z4564 u36 36) u100 100),Z965,Z965⟩,⟨Z1989,Z5299,Z1989,Z1989⟩,⟨(R Z2696 u100 100),Z6147,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3729,Z7396,(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z4803 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,(R (R Z5616 u36 36) u100 100),Z2156,Z2156⟩,⟨Z2912,Z6319,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z501 90),Z3984,Z7825,(R u90 Z501 90)⟩,⟨(R u92 Z1430 92),Z4984,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2291,(R (R Z5787 u36 36) u100 100),Z2291,Z2291⟩,⟨Z3109,Z6623,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4216 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6000,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),(R Z6907 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z7195 u82 82),(R u1 Z92 1)⟩,⟨(R u92 Z1004 92),Z4638,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2050,(R (R Z5444 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u113 Z2744 113),(R Z6189 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3771,Z7486,(R u79 Z335 79)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4858,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2178,(R (R Z5713 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z562,Z4032,Z562,Z562⟩,⟨Z1481,(R (R Z5020 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u110 Z2375 110),Z5841,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u63 Z3140 63),Z6664,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4332 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,Z5209,Z1782,Z1782⟩,⟨(R u49 Z2547 49),(R Z6035 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),Z6943,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,(R Z7245 u82 82),(R Z163 u36 36)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4708,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2083,(R (R Z5468 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2815 63),(R Z6211 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3830,Z7716,(R Z400 u88 88)⟩,⟨(R u90 Z1268 90),Z4899,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2225,Z5744,Z2225,Z2225⟩,⟨(R u90 Z3007 90),Z6548,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u92 Z607 92),Z4098,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1510,Z5053,Z1510,Z1510⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨(R Z3201 u46 46),Z6706,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z785 79),Z4440,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1892 u38 38),Z5247,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2598 49),Z6078,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6999,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,Z7034,(R u1 Z6 1)⟩,⟨(R u79 Z790 79),Z4460,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1900 102),Z5255,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2622 113),Z6090,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z172,Z3642,(R Z7254 u82 82),Z172⟩,⟨(R u22 Z1083 22),Z4720,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2102,Z5481,Z2102,Z2102⟩,⟨(R u127 Z2837 127),(R Z6222 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3854,Z7732,(R Z405 u88 88)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4910,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2238,Z5750,Z2238,Z2238⟩,⟨Z3012,Z6560,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z619 15),Z4112,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1527 90),Z5061,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5886 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3217 110),Z6720,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,Z7132,(R u65 Z28 65)⟩,⟨Z925,Z4538,Z925,Z925⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z5275 u36 36) u100 100),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R Z2671 u36 36),Z6120,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,(R Z7291 u82 82),(R u1 Z213 1)⟩,⟨(R u24 Z1130 24),Z4773,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2135,Z5587,Z2135,Z2135⟩,⟨Z2886,Z6268,Z2886,Z2886⟩⟩,⟨⟨Z455,Z3881,Z7781,Z455⟩,⟨(R u92 Z1375 92),Z4953,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2266 u36 36),(R (R Z5776 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3073,Z6596,Z3073,Z3073⟩⟩,⟨⟨(R Z694 u46 46),Z4176,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5098,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R Z5964 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z6846,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3514,(R Z7175 u82 82),(R u1 Z45 1)⟩,⟨(R u24 Z971 24),(R (R Z4576 u36 36) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2016,Z5309,Z2016,Z2016⟩,⟨(R u49 Z2706 49),Z6160,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3741,Z7439,(R u102 Z288 102)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4826,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R u110 Z2167 110),Z5659,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u49 Z2929 49),Z6342,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4002,Z7848,(R u15 Z524 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4999,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2312,Z5820,Z2312,Z2312⟩,⟨Z3114,Z6636,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z737 15),Z4242,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6019,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R Z6912 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R Z7216 u82 82),(R u65 Z115 65)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨(R u102 Z2058 102),(R (R Z5454 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u22 Z2768 22),(R Z6195 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z353,Z3792,Z7688,Z353⟩,⟨(R u24 Z1202 24),(R (R Z4864 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2186,Z5727,Z2186,Z2186⟩,⟨Z2977,Z6511,Z2977,Z2977⟩⟩,⟨⟨(R Z586 u28 28),Z4048,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1494,Z5036,Z1494,Z1494⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5848,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3163 127),Z6672,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4352,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z5215,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2568 113),Z6044,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),Z6983,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7043 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z4484,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,Z5260,Z1923,Z1923⟩,⟨(R u113 Z2633 113),Z6095,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z184,Z3661,(R Z7263 u82 82),Z184⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4736,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2109,Z5490,Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R Z6227 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7751,(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z4918,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2243,(R (R Z5763 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u63 Z3025 63),Z6566,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4124,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),Z5066,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2454,Z5930,Z2454,Z2454⟩,⟨(R u110 Z3222 110),(R Z6749 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7146,(R u65 Z32 65)⟩,⟨Z941,Z4548,Z941,Z941⟩,⟨(R u102 Z1969 102),Z5289,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2680,Z6132,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z226 65),Z3706,Z7359,(R u65 Z226 65)⟩,⟨Z1167,Z4780,Z1167,Z1167⟩,⟨Z2140,Z5603,Z2140,Z2140⟩,⟨Z2902,Z6286,Z2902,Z2902⟩⟩,⟨⟨Z472,Z3886,Z7794,Z472⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4958,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2272,(R (R Z5780 u36 36) u100 100),Z2272,Z2272⟩,⟨(R Z3094 u28 28),Z6607,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z705,Z4188,Z705,Z705⟩,⟨(R Z1629 u28 28),Z5116,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2524 49),Z5988,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z6884 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R Z7183 u82 82),(R u65 Z66 65)⟩,⟨(R u24 Z977 24),(R (R Z4586 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2027,(R (R Z5433 u36 36) u100 100),Z2027,Z2027⟩,⟨Z2724,Z6168,Z2724,Z2724⟩⟩,⟨⟨(R u15 Z309 15),Z3760,Z7456,(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),Z4841,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2171,Z5694,Z2171,Z2171⟩,⟨(R u113 Z2943 113),Z6416,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4008,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u92 Z1439 92),(R (R Z5013 u36 36) u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2318 u46 46),Z5828,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3124,Z6649,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z743 79),Z4252,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5153 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2540 113),Z6024,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z6921,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7226 u82 82),(R u65 Z126 65)⟩,⟨Z1064,Z4678,Z1064,Z1064⟩,⟨Z2065,Z5460,Z2065,Z2065⟩,⟨Z2790,(R Z6200 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u24 Z372 24),Z3805,Z7696,(R u24 Z372 24)⟩,⟨Z1248,Z4877,Z1248,Z1248⟩,⟨Z2198,Z5733,Z2198,Z2198⟩,⟨(R Z2991 u26 26),Z6535,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z590 u28 28),Z4064,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1499,Z5040,Z1499,Z1499⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5857,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3175,Z6684,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z761 15),Z4360,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),Z5221,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2573 113),Z6063,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,Z6987,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,Z7065,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4512,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),Z5265,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2645,Z6100,Z2645,Z2645⟩⟩,⟨⟨(R Z191 u100 100),Z3680,(R Z7275 u82 82),(R Z191 u100 100)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4750,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2115,Z5495,Z2115,Z2115⟩,⟨Z2855,(R Z6232 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3868,Z7757,(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),Z4926,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2249,(R (R Z5767 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4146,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),Z5071,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2478 u46 46),Z5943,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3237 63),(R Z6759 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z7156,(R u1 Z37 1)⟩,⟨Z960,Z4552,Z960,Z960⟩,⟨Z1978,Z5295,Z1978,Z1978⟩,⟨Z2691,Z6140,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7389,(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z4800,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2150,(R (R Z5613 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2909 u88 88),Z6310,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z484 u26 26),Z3981,Z7811,(R Z484 u26 26)⟩,⟨(R u92 Z1425 92),Z4963,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2287,(R (R Z5784 u36 36) u100 100),Z2287,Z2287⟩,⟨Z3105,Z6618,Z3105,Z3105⟩⟩,⟨⟨(R u110 Z716 110),Z4208,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1659,Z5131,Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z5996,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6902 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3561,(R Z7192 u82 82),Z88⟩,⟨Z986,Z4632,Z986,Z986⟩,⟨Z2038,Z5441,Z2038,Z2038⟩,⟨(R u113 Z2733 113),(R Z6176 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z7472,(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4855,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R u110 Z2175 110),(R (R Z5710 u36 36) u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u113 Z2953 113),Z6432,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4020,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R Z5017 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u110 Z2329 110),Z5834,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3136 63),Z6656,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4326,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1758,Z5179,Z1758,Z1758⟩,⟨(R u49 Z2544 49),Z6031,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z6936,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7241 u82 82),Z141⟩,⟨(R Z1074 u86 86),Z4696,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z2072 102),(R (R Z5465 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2801 u86 86),(R Z6206 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z392,Z3826,Z7707,Z392⟩,⟨(R u90 Z1262 90),Z4885,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2214,Z5740,Z2214,Z2214⟩,⟨Z3002,Z6544,Z3002,Z3002⟩⟩,⟨⟨Z602,(R (R Z4084 u36 36) u100 100),Z602,Z602⟩,⟨Z1504,Z5049,Z1504,Z1504⟩,⟨(R u110 Z2393 110),Z5864,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3195,Z6702,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z765 15),Z4368,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,Z5244,Z1885,Z1885⟩,⟨(R u49 Z2595 49),Z6071,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,Z6994,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7127,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4528,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z5270 u36 36) u100 100),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2665,Z6107,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z200 1),Z3691,(R Z7284 u82 82),(R u1 Z200 1)⟩,⟨(R u22 Z1095 22),(R (R Z4758 u36 36) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2130,Z5503,Z2130,Z2130⟩,⟨(R u24 Z2872 24),Z6252,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z7766,(R u65 Z447 65)⟩,⟨(R Z1362 u28 28),Z4933,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2258,(R (R Z5771 u36 36) u100 100),Z2258,Z2258⟩,⟨(R u127 Z3061 127),Z6584,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4164,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5091,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2505,Z5958,Z2505,Z2505⟩,⟨(R u63 Z3244 63),Z6791,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7165,(R u1 Z41 1)⟩,⟨Z966,(R (R Z4568 u36 36) u100 100),Z966,Z966⟩,⟨Z2001,Z5300,Z2001,Z2001⟩,⟨(R Z2697 u100 100),Z6148,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z275,Z3733,Z7434,Z275⟩,⟨Z1181,Z4806,Z1181,Z1181⟩,⟨(R u110 Z2163 110),Z5647,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u49 Z2914 49),Z6328,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z507,Z3990,Z7826,Z507⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4986,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2292 u100 100),(R (R Z5788 u36 36) u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u92 Z3110 92),Z6625,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z727 15),Z4224,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5141,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6002,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z6908 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R Z7197 u82 82),(R u1 Z100 1)⟩,⟨(R u92 Z1005 92),Z4640,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5447,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R Z6190 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3773,Z7586,(R u79 Z340 79)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R (R Z4860 u36 36) u100 100),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R u110 Z2179 110),(R (R Z5714 u36 36) u100 100),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z2961,Z6494,Z2961,Z2961⟩⟩,⟨⟨Z565,Z4034,Z565,Z565⟩,⟨Z1482,Z5029,Z1482,Z1482⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5843,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3151 127),Z6667,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4340,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z5210,Z1783,Z1783⟩,⟨(R u49 Z2548 49),(R Z6036 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z6944,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3635,(R Z7246 u82 82),(R Z164 u36 36)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4710,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2084,(R (R Z5469 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2820 63),(R Z6212 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z401,Z3842,Z7721,Z401⟩,⟨Z1273,Z4901,Z1273,Z1273⟩,⟨Z2229,Z5746,Z2229,Z2229⟩,⟨Z3008,Z6551,Z3008,Z3008⟩⟩,⟨⟨(R u92 Z608 92),Z4100,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u22 Z1514 22),Z5054,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u46 46),Z6708,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z786 79),Z4444,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R (R Z5248 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2609 49),Z6079,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3353,Z7004,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32494 ok32494)
