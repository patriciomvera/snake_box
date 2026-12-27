import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s22748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 16912449612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852417045) (lf 115455096930372) (lf 7852417045) (lf 7852417045)) (node (lf 68727732084845) (lf 8707773031077955321912) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624500363) (lf 1080987068958376032) (lf 13624500363) (lf 13624500363)) (node (lf 12416606357) (lf 1008923970718318668) (lf 12416606357) (lf 12416606357)) (node (lf 123709890977949) (lf 6125057699778824273932) (lf 123709890977949) (lf 123709890977949)) (lf 17248952513)) (node (node (lf 1677910023) (lf 7084306412609045069848) (lf 1677910023) (lf 1677910023)) (node (lf 12416524441) (lf 828743701672427540) (lf 12416524441) (lf 12416524441)) (node (lf 16577781927) (lf 801722102096216084) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 778273) (lf 8043708243428550230044) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 1098983323579875366) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986896947) (lf 1062939679261524004) (lf 7986896947) (lf 7986896947)) (lf 878301992559493136))) (node (node (node (lf 1335435) (lf 107214061273134) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 819750794793762862) (lf 12416524453) (lf 12416524453)) (node (lf 122060220809366) (lf 122609640030278) (lf 122060220809366) (lf 122060220809366)) (node (lf 141304224653533) (lf 1098981670956597308) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85771370446980) (lf 7084306408210998558736) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443220117) (lf 9298276019115222040654) (lf 16443220117) (lf 16443220117)) (node (lf 1827031) (lf 6936804511016068513804) (lf 1827031) (lf 1827031)) (lf 3424537)) (node (node (lf 10268893333) (lf 7084333434206809341976) (lf 10268893333) (lf 10268893333)) (node (lf 7010609527555859234970) (lf 990896931314827284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906726059) (lf 81368558632980) (lf 15906726059) (lf 15906726059)) (lf 3195219)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (node (lf 1053962173196812426) (lf 1099000916034355242) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712114419) (lf 1062940778772873254) (lf 16712114419) (lf 16712114419)) (lf 878304192119652376))) (node (node (node (lf 11074183301) (lf 1008913531397734458) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 9150593962542034059310) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 1098989367538212938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 1062960569982206020) (lf 2105591) (lf 2105591))) (node (node (lf 1187857) (lf 6715398548333900709904) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 666609717040283660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 945832893065232396) (lf 1876131) (lf 1876131)) (lf 3227943)) (node (node (lf 14698111115) (lf 963853888912982040) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 860290893927120932) (lf 139100906021021) (lf 139100906021021)) (node (lf 139104396091627) (lf 6789149506826970382372) (lf 139104396091627) (lf 139104396091627)) (lf 3342691)) (node (node (lf 12953329809) (lf 102266258800686) (lf 12953329809) (lf 12953329809)) (node (lf 16040714443) (lf 122607895085112) (lf 16040714443) (lf 16040714443)) (node (lf 16577880247) (lf 846774591044419634) (lf 16577880247) (lf 16577880247)) (lf 878301993364799516))) (node (node (node (lf 1384593) (lf 138546787221539) (lf 1384593) (lf 1384593)) (node (lf 7583637521) (lf 9298276008120105762874) (lf 7583637521) (lf 7583637521)) (node (lf 53332555816989) (lf 1062972122370768988) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 1062960569982451786) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 7896134284241535614992) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 105012756545548) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 8707854071681992327180) (lf 7852630117) (lf 7852630117)) (lf 3522871)) (node (node (lf 121506572230797) (lf 100066027552796) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575929) (lf 1062972118612672548) (lf 4362575929) (lf 4362575929)) (node (lf 16040943823) (lf 8707691955289546227748) (lf 16040943823) (lf 16040943823)) (lf 3391869)) (node (node (lf 1315106069256880132) (lf 12482871354) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 105015977492540) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754200477880) (lf 9003074055346641010738) (lf 140754200477880) (lf 140754200477880)) (lf 11678277678)))) (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 136353267253326) (lf 31338833174565) (lf 31338833174565)) (node (lf 958533) (lf 122610311200836) (lf 958533) (lf 958533)) (node (lf 68726792364093) (lf 990893080071340088) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 42333143965709) (lf 1117024662070427760) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443220147) (lf 1117012562409111628) (lf 16443220147) (lf 16443220147)) (node (lf 123160135155868) (lf 7453223273088327909388) (lf 123160135155868) (lf 123160135155868)) (lf 3227907)) (node (node (lf 10268893319) (lf 95667712540696) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184553) (lf 105013293121556) (lf 136902151184553) (lf 136902151184553)) (node (lf 13282196226605860044900) (lf 828743699860488212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511)) (node (node (lf 1319063) (lf 8265123215508996046876) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 860290894329774122) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846332147) (lf 6936804525309719674918) (lf 16846332147) (lf 16846332147)) (lf 927848735286345744))) (node (node (node (lf 7158066364012550996100) (lf 1008913530592428078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 9297996778346138517550) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 991319) (lf 129755190755398) (lf 991319) (lf 991319)) (node (lf 139104127525053) (lf 9002920938456868274236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154255887) (lf 95667175669776) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675520901268) (lf 9150593984532266614870) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 17248821469) (lf 8117396131735627300876) (lf 17248821469) (lf 17248821469)) (lf 3522845)) (node (node (lf 12416458905) (lf 8855220865286147522584) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 81370840555540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250155) (lf 1062930883168206868) (lf 16846250155) (lf 16846250155)) (lf 3539291)) (node (node (lf 2214797329) (lf 8855220874082240544808) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 97862910771250) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114405) (lf 1062940778773151782) (lf 16712114405) (lf 16712114405)) (lf 107212584878104))) (node (node (node (lf 1237127) (lf 981890282822516800) (lf 1237127) (lf 1237127)) (node (lf 855780147877691534) (lf 9150422830154240180278) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733373595) (lf 115455701016658) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 1098993765584617540) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 8264925050528321617936) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 765688908842614796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 1098955282677530636) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 33537319477269) (lf 9298086838244058185752) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091037) (lf 122606552907812) (lf 16980091037) (lf 16980091037)) (node (lf 131957302051044) (lf 747687705076613156) (lf 131957302051044) (lf 131957302051044)) (lf 3309929)) (node (node (lf 319523) (lf 123156980039726) (lf 319523) (lf 319523)) (node (lf 1974479) (lf 990896933730746424) (lf 1974479) (lf 1974479)) (node (lf 2039929) (lf 909824986230325298) (lf 2039929) (lf 2039929)) (lf 1008913529384468508))) (node (node (node (lf 2885787659) (lf 1080977173353726030) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1080969471202000960) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 129755190755432) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 1062970465587101788) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944596496389) (lf 8855401004873196158992) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526455) (lf 1098983321835044876) (lf 12953526455) (lf 12953526455)) (node (lf 7852564517) (lf 6789140490831622602772) (lf 7852564517) (lf 7852564517)) (lf 3522875)) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118368) (lf 860280998456541222) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040714415) (lf 846766896878944292) (lf 16040714415) (lf 16040714415)) (lf 3359103)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 1089988771729391762) (lf 1004423675799896124) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 9002857885863061717048) (lf 8389615675) (lf 8389615675)) (lf 13087719478)))) (node (node (node (node (lf 1138821) (lf 16643981347) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 131956025983066) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241689621) (lf 129755190755396) (lf 6241689621) (lf 6241689621)) (node (lf 114852675792886373586534460) (lf 1098979471933636664) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9887797112474236461066) (lf 6420151563962208682000) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12685090981) (lf 1135039055815114828) (lf 12685090981) (lf 12685090981)) (node (lf 138553499295900) (lf 6936723446222775697420) (lf 138553499295900) (lf 138553499295900)) (lf 3178765)) (node (node (lf 14429642899) (lf 10201169944) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 81370236370964) (lf 1531963) (lf 1531963)) (node (lf 1925227) (lf 828743702276407316) (lf 1925227) (lf 1925227)) (lf 3244363)) (node (node (lf 1269911) (lf 100066832859176) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 105014769532970) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315731) (lf 8707691956389057855526) (lf 16846315731) (lf 16846315731)) (lf 1080971122617221136))) (node (node (node (lf 2483200005) (lf 878307492667850806) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 8855301942174068244526) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120885273) (lf 1004418179181199434) (lf 8120885273) (lf 8120885273)) (node (lf 9445872513899808129212) (lf 1098981670956892220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9731956871) (lf 9664299024) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 9298239996915272777818) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 846753700323491852) (lf 876645) (lf 876645)) (lf 3178789)) (node (node (lf 6107389979) (lf 7084387477402337886232) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1062972117538930708) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722712141) (lf 8117513229723985657876) (lf 62129722712141) (lf 62129722712141)) (lf 3440993)) (node (node (lf 6509830161) (lf 8855301938875533361192) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 990896933328093234) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147447) (lf 9002812842170206535722) (lf 8121147447) (lf 8121147447)) (lf 981891931351760920))) (node (node (node (lf 11342651527) (lf 1116999922857476160) (lf 11342651527) (lf 11342651527)) (node (lf 4362461225) (lf 9298023804341949300790) (lf 4362461225) (lf 4362461225)) (node (lf 8191345281055680184474) (lf 1062972121699680338) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 134148204068932) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 8855256889685120040976) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 122604942295052) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 7748542315054057996300) (lf 1990851) (lf 1990851)) (lf 3326257)) (node (node (lf 51131384569869) (lf 8265123213309972791320) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 945860936114782244) (lf 516155) (lf 516155)) (node (lf 1957999) (lf 801730898189238308) (lf 1957999) (lf 1957999)) (lf 3342701)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 1974497) (lf 1062954527768805432) (lf 1974497) (lf 1974497)) (node (lf 8121131065) (lf 1098976173398458418) (lf 8121131065) (lf 8121131065)) (lf 11275624488))) (node (node (node (lf 9597722763) (lf 1008923977362178134) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 9150548936441364922432) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057741) (lf 1099008059235991647) (lf 68725987057741) (lf 68725987057741)) (lf 17249050873)) (node (node (lf 10537312403) (lf 9150666003643397701648) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719529) (lf 1004392886789505044) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443547813) (lf 8707601874500905631764) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 121508719730829) (lf 6862972507520915324956) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231119008) (lf 105014501081126) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70926084186217) (lf 90166933356580) (lf 70926084186217) (lf 70926084186217)) (lf 3473791)) (node (node (lf 100617059377319) (lf 131954281152576) (lf 100617059377319) (lf 100617059377319)) (node (lf 680005) (lf 1099000917242314812) (lf 680005) (lf 680005)) (node (lf 16980599003) (lf 990893079265837112) (lf 16980599003) (lf 16980599003)) (lf 13087801408)))) (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 136355548954736) (lf 7046897705) (lf 7046897705)) (node (lf 5839151175) (lf 134148203995204) (lf 5839151175) (lf 5839151175)) (node (lf 139105067180221) (lf 945859281344299068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86321394720901) (lf 9150269686876188377104) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443187365) (lf 8265123242996786741326) (lf 16443187365) (lf 16443187365)) (node (lf 778327) (lf 6789167508031340363788) (lf 778327) (lf 778327)) (lf 3375377)) (node (node (lf 7896026202252887867526) (lf 131951596797976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 1004413777510744084) (lf 103916399648939) (lf 103916399648939)) (node (lf 7181262891) (lf 7748479269057321205780) (lf 7181262891) (lf 7181262891)) (lf 3408207)) (node (node (lf 1237135) (lf 113260972589096) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 1004423674591936554) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121131123) (lf 91264163282982) (lf 8121131123) (lf 8121131123)) (lf 878294296514854936))) (node (node (node (lf 1220741) (lf 1116999922186387510) (lf 1220741) (lf 1220741)) (node (lf 1053944578863022218) (lf 8265105211006091182126) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120967193) (lf 111063493050442) (lf 8120967193) (lf 8120967193)) (node (lf 1056863) (lf 129749620408388) (lf 1056863) (lf 1056863))) (node (node (lf 11745222791) (lf 123154966773776) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 9298276029010826690656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 8707709956493916209164) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 14698127515) (lf 8855301930079440338968) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 860280998322323492) (lf 12953559227) (lf 12953559227)) (node (lf 13429734148749317144652) (lf 9003001981259928535060) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539297)) (node (node (lf 12953329821) (lf 8855401018067335692328) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601153036) (lf 1098983324385181746) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712130791) (lf 93465468239914) (lf 16712130791) (lf 16712130791)) (lf 1135014318682636312))) (node (node (node (lf 1253509) (lf 123156241842252) (lf 1253509) (lf 1253509)) (node (lf 7583834159) (lf 8265069188806141919290) (lf 7583834159) (lf 7583834159)) (node (lf 1810525) (lf 120959097700444) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 129749620686918) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 945832893937762316) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315726437) (lf 9002920912068589207564) (lf 7315726437) (lf 7315726437)) (lf 3326259)) (node (node (lf 85837127663781805736230924) (lf 9298275989428408090648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 990882084351082532) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 828752495953510436) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 1315073083908046852) (lf 131953610063926) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131956429406352) (lf 1099000916973879352) (lf 131956429406352) (lf 131956429406352)) (node (lf 140754200477940) (lf 9002956961756329164850) (lf 140754200477940) (lf 140754200477940)) (lf 963877533915988008))) (node (node (node (lf 11476787339) (lf 1008926176385433690) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 963883575726948428) (lf 16308986035) (lf 16308986035)) (node (lf 6241755165) (lf 666609715228344332) (lf 6241755165) (lf 6241755165)) (lf 17249018097)) (node (node (lf 10537312389) (lf 7600761203478323494936) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297241) (lf 1004396185324437524) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047274567) (lf 8707610881700160389140) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 8117414157133615939724) (lf 927827290380402716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 990896932522786854) (lf 680003) (lf 680003)) (node (lf 140753663541484) (lf 909817291662245924) (lf 140753663541484) (lf 140753663541484)) (lf 878287698908119056)) (node (node (lf 127005875364007) (lf 14630469708) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852499027) (lf 111063492804676) (lf 7852499027) (lf 7852499027)) (node (lf 16846250203) (lf 101162049650744) (lf 16846250203) (lf 16846250203)) (lf 1597516))))) (node (node (node (node (node (lf 90117) (lf 14631067738) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 119860592590926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 761925) (lf 122609640030276) (lf 761925) (lf 761925)) (node (lf 68727329366109) (lf 9002920936257845018680) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7453250302387237781643) (lf 1117015865977405536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187379) (lf 1117010363385823308) (lf 16443187379) (lf 16443187379)) (node (lf 139103053766813) (lf 6789140486433576091660) (lf 139103053766813) (lf 139103053766813)) (lf 17248821441)) (node (node (lf 3691192343) (lf 7895963151853741735960) (lf 3691192343) (lf 3691192343)) (node (lf 16711622825) (lf 1004403881905946644) (lf 16711622825) (lf 16711622825)) (node (lf 135255904018598) (lf 7748434233061047418900) (lf 135255904018598) (lf 135255904018598)) (lf 3211591)) (node (node (lf 778267) (lf 8265069172313467502620) (lf 778267) (lf 778267)) (node (lf 12027736546106338197510) (lf 1098969576328912934) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332403) (lf 1098968476817358884) (lf 8255332403) (lf 8255332403)) (lf 837759150552727568))) (node (node (node (lf 1597579) (lf 927848737299611694) (lf 1597579) (lf 1597579)) (node (lf 101166412513444) (lf 8264961095818015064110) (lf 101166412513444) (lf 101166412513444)) (node (lf 1108007568553951382) (lf 120959097602118) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527069) (lf 909830483788480572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85771571798148) (lf 8264898028930557345808) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443023509) (lf 8265123247394833252438) (lf 16443023509) (lf 16443023509)) (node (lf 1827023) (lf 828739301813977100) (lf 1827023) (lf 1827023)) (lf 3391773)) (node (node (lf 12416393367) (lf 783709903146827800) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 990873288258060308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040943819) (lf 945837291111743508) (lf 16040943819) (lf 16040943819)) (lf 3277145)) (node (node (lf 2214830097) (lf 138549740404776) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 860288695843356722) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 909818391173873702) (lf 16980549875) (lf 16980549875)) (lf 864780748853870616))) (node (node (node (lf 1105927) (lf 1135014320964337722) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 9150666020136072118318) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439179) (lf 1099000918181838922) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 1098989367538040900) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971784716) (lf 7084333429808762830864) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 1004384090159480844) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 990868890010025996) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 14698373275) (lf 1008889885857775640) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 846766896274964516) (lf 12953559197) (lf 12953559197)) (node (lf 139104396091621) (lf 6936723459416915230756) (lf 139104396091621) (lf 139104396091621)) (lf 3178857)) (node (node (lf 15101075617) (lf 105564793733166) (lf 15101075617) (lf 15101075617)) (node (lf 13893197967) (lf 105015709057080) (lf 13893197967) (lf 13893197967)) (node (lf 16577781975) (lf 7748479285549995622450) (lf 16577781975) (lf 16577781975)) (lf 878304192388087836))) (node (node (node (lf 1384601) (lf 138551552344140) (lf 1384601) (lf 1384601)) (node (lf 7583834129) (lf 927847081589702720) (lf 7583834129) (lf 7583834129)) (node (lf 6241869901) (lf 1098999268176199772) (lf 6241869901) (lf 6241869901)) (node (lf 8658067553) (lf 9003074068540780544074) (lf 8658067553) (lf 8658067553))) (node (node (lf 7748434236364146507923) (lf 8043708236831480463376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 76972794044428) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693637) (lf 1062926485121990668) (lf 7315693637) (lf 7315693637)) (lf 3211577)) (node (node (lf 121508719730843) (lf 102265050841116) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 1098983323445657636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 9002839860469435924516) (lf 16040943791) (lf 16040943791)) (lf 3416479)) (node (node (lf 11342749829) (lf 119859250413626) (lf 11342749829) (lf 11342749829)) (node (lf 120410953375891) (lf 909830485197799484) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200461496) (lf 8117414170323392626744) (lf 140754200461496) (lf 140754200461496)) (lf 11677491246)))) (node (node (node (node (lf 155659) (lf 16107462768) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 123159664394326) (lf 57727112241189) (lf 57727112241189)) (node (lf 565269) (lf 12818645060) (lf 565269) (lf 565269)) (node (lf 114852675792889672658288700) (lf 8707854095871248138296) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9887580933094851559428) (lf 1135043453861691459) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12013838485) (lf 1135026961187029068) (lf 12013838485) (lf 12013838485)) (node (lf 1135030266232520860) (lf 738667311682322444) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260675)) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 81370236354580) (lf 136902151184537) (lf 136902151184537)) (node (lf 108807751488355205487820840) (lf 828743699994705940) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342663)) (node (node (lf 1319055) (lf 9298140883638609985564) (lf 1319055) (lf 1319055)) (node (lf 58829174317131) (lf 105014769516586) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443662547) (lf 828753595465138214) (lf 16443662547) (lf 16443662547)) (lf 963877532305375248))) (node (node (node (lf 1409392645) (lf 1080971124630487086) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 864786791067549742) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 712729) (lf 134153237332038) (lf 712729) (lf 712729)) (node (lf 9445872513900345131228) (lf 8117513251714218213436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5301739535) (lf 100065222246416) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476094877844) (lf 9298167937122211463254) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 15101304993) (lf 828739304229896204) (lf 15101304993) (lf 15101304993)) (lf 3359007)) (node (node (lf 828750302635278484) (lf 9150368770466037219352) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548349) (lf 122605479460884) (lf 1548349) (lf 1548349)) (node (lf 15772246187) (lf 1098959680724041748) (lf 15772246187) (lf 15772246187)) (lf 3318163)) (node (node (lf 4362346521) (lf 9150368779262130241576) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 122607492431922) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980549861) (lf 1098969576328986662) (lf 16980549861) (lf 16980549861)) (lf 927848735823216664))) (node (node (node (lf 1368199) (lf 1008911880586788928) (lf 1368199) (lf 1368199)) (node (lf 1071961176664260774) (lf 864791189114060854) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855819) (lf 122609640210514) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 1062970465587003460) (lf 2056431) (lf 2056431))) (node (node (lf 1319057) (lf 8855220860888101011472) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925142) (lf 860288693293219852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 909804095509413900) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 33537050976269) (lf 8265105198911463276568) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 105014366879780) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138554573168874) (lf 8707610890496253411364) (lf 138554573168874) (lf 138554573168874)) (lf 3342697)) (node (node (lf 352291) (lf 131953073193006) (lf 352291) (lf 352291)) (node (lf 1695889) (lf 990893079467360312) (lf 1695889) (lf 1695889)) (node (lf 66528440393833) (lf 945853783786160178) (lf 66528440393833) (lf 66528440393833)) (lf 1080971123422527516))) (node (node (node (lf 5033271307) (lf 1117005970372755534) (lf 5033271307) (lf 5033271307)) (node (lf 11289668611578869858322) (lf 9298086860234290741312) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510321741) (lf 134153237332072) (lf 6510321741) (lf 6510321741)) (node (lf 8657969249) (lf 1099008059235991656) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946361877) (lf 9150548910053085855760) (lf 1946361877) (lf 1946361877)) (node (lf 12416639145) (lf 1098955282677751820) (lf 12416639145) (lf 12416639145)) (node (lf 6778560549) (lf 7748371182666264117268) (lf 6778560549) (lf 6778560549)) (lf 3277117)) (node (node (lf 103914386137229) (lf 131951865233436) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 860285396503117862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8855513644349823500462) (lf 8707709969688055742500) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707)) (node (node (lf 30239724216359) (lf 12885524544) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970752647314) (lf 105015977771068) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 101159767932984) (lf 8255135803) (lf 8255135803)) (lf 12483584058)))) (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 131956428636256) (lf 3825541157) (lf 3825541157)) (node (lf 7852498965) (lf 129749620613188) (lf 7852498965) (lf 7852498965)) (node (lf 139105067245805) (lf 9003074058645175894072) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9887797112474035109892) (lf 7084234350616960499728) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12685090965) (lf 1135043453861691468) (lf 12685090965) (lf 12685090965)) (node (lf 1826911) (lf 747674510937079820) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 12282159239) (lf 113259898847256) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 122605479182356) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255283307) (lf 8707691946493453205524) (lf 8255283307) (lf 8255283307)) (lf 3342667)) (node (node (lf 1269903) (lf 102265856147496) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 909820589593149482) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 9002839861568947552294) (lf 16846315699) (lf 16846315699)) (lf 1116999919636250640))) (node (node (node (lf 4630683653) (lf 107214598144054) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 9150449847353957941294) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 991329) (lf 990902981514461258) (lf 991329) (lf 991329)) (node (lf 9335178535360133824700) (lf 9003074060844199149628) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745239183) (lf 113259361976336) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 9298276025712291807322) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 846753700457709580) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 10537361555) (lf 9297996766251510611992) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 1098983322371915796) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930637) (lf 8707809040083765051412) (lf 68727060930637) (lf 68727060930637)) (lf 3473761)) (node (node (lf 6510092321) (lf 9150449844055423057960) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 1004423675128807474) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986798647) (lf 828755794488393770) (lf 7986798647) (lf 7986798647)) (lf 1008913529116033048))) (node (node (node (lf 1253511) (lf 113262784528460) (lf 1253511) (lf 1253511)) (node (lf 3154452497) (lf 7600923351756606799930) (lf 3154452497) (lf 3154452497)) (node (lf 9224371956933029675162) (lf 1098993770618060882) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 1099008059235991620) (lf 2023647) (lf 2023647))) (node (node (lf 10403094675) (lf 9150404794865009737744) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 76972189859852) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 8117477196528920117260) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 8855446045267516456984) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 945846088077295652) (lf 516151) (lf 516151)) (node (lf 7584211023) (lf 8707664933691781955620) (lf 7584211023) (lf 7584211023)) (lf 3285391)) (node (node (lf 1400995) (lf 12214435894) (lf 1400995) (lf 1400995)) (node (lf 1843345) (lf 1062972119954849848) (lf 1843345) (lf 1843345)) (node (lf 8121032761) (lf 1098976173398474802) (lf 8121032761) (lf 8121032761)) (lf 13087604776))) (node (node (node (lf 10403029131) (lf 1080981571400237142) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 8855446067257749012544) (lf 12282388627) (lf 12282388627)) (node (lf 53332555702301) (lf 1099008066416705644) (lf 53332555702301) (lf 53332555702301)) (lf 17249050865)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 860278798225293332) (lf 106115288719513) (lf 106115288719513)) (node (lf 134156258156708) (lf 9002749779680795328532) (lf 134156258156708) (lf 134156258156708)) (lf 3440961)) (node (node (lf 6936696433977169445004) (lf 819740899189112860) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 122606687125542) (lf 565315) (lf 565315)) (node (lf 7584194665) (lf 1062939679261229092) (lf 7584194665) (lf 7584194665)) (lf 3506559)) (node (node (lf 96218610196615) (lf 136352327729216) (lf 96218610196615) (lf 96218610196615)) (node (lf 958547) (lf 12818366532) (lf 958547) (lf 958547)) (node (lf 16980598971) (lf 101162049634360) (lf 16980598971) (lf 16980598971)) (lf 622627)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 138554572243056) (lf 101716168335525) (lf 101716168335525)) (node (lf 7986667591) (lf 134155384815684) (lf 7986667591) (lf 7986667591)) (node (lf 139105067049149) (lf 990895278289092668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443187349) (lf 8855419053356566134862) (lf 16443187349) (lf 16443187349)) (node (lf 778319) (lf 765688909446594572) (lf 778319) (lf 778319)) (lf 3408145)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 945860935041040404) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040960235) (lf 846758100785922068) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 1564823) (lf 117659019165736) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 105014769811498) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389599349) (lf 91266444984358) (lf 8389599349) (lf 8389599349)) (lf 10939990040))) (node (node (node (lf 1351813) (lf 864793393975787578) (lf 1351813) (lf 1351813)) (node (lf 8633913991695749628042) (lf 8855401021365870575662) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549304248956272664) (lf 1062960575552520266) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1007711) (lf 945866977925742660) (lf 1007711) (lf 1007711))) (node (node (lf 13892706439) (lf 131951059927056) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 9298276037806919712880) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 9002857861673805905932) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 12550627475) (lf 9150449835259330035736) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 1004396186398179364) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314408012) (lf 1062930883168501780) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3162467)) (node (node (lf 15100813469) (lf 9150548923247225389096) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 860290895269298232) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1062942977796407338) (lf 16712130775) (lf 16712130775)) (lf 878294296783290396))) (node (node (node (lf 1384581) (lf 123158389325900) (lf 1384581) (lf 1384581)) (node (lf 7583686673) (lf 9150566947541339553850) (lf 7583686673) (lf 7583686673)) (node (lf 6510321755) (lf 120953259155548) (lf 6510321755) (lf 6510321755)) (node (lf 9445859000902036996286) (lf 8707809069770579001418) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161207443) (lf 8855301925681393827856) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 1004418175020449804) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 8707809035685718540300) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 86322065875085) (lf 92369446043676) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1004423674189283364) (lf 1564855) (lf 1564855)) (node (lf 16175194347) (lf 7748461263454904713252) (lf 16175194347) (lf 16175194347)) (lf 3449251)) (node (node (lf 1315106069458231330) (lf 136351656640566) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6107619411) (lf 105015977476156) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315284664) (lf 9003001997752602951730) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008913530189774888))) (node (node (node (lf 13624270987) (lf 1080983770423492698) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 981897974504865868) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369885) (lf 7453151215494289850380) (lf 8389369885) (lf 8389369885)) (lf 17249018081)) (node (node (lf 702645114753925252) (lf 9297861658262689251352) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953526441) (lf 860285395295158292) (lf 12953526441) (lf 12953526441)) (node (lf 7047274535) (lf 9002758786880050085908) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 8117414155484147122316) (lf 1116978477548535836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 105014501376038) (lf 1663171) (lf 1663171)) (node (lf 1990771) (lf 8707773020082839044132) (lf 1990771) (lf 1990771)) (lf 10939924496)) (node (node (lf 6715398561535624495238) (lf 15033172044) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241804309) (lf 111057050353732) (lf 6241804309) (lf 6241804309)) (node (lf 16846119099) (lf 1062950674377523256) (lf 16846119099) (lf 16846119099)) (lf 13825761358))))) (node (node (node (node (node (lf 286725) (lf 14631329882) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 123159127523406) (lf 1384489) (lf 1384489)) (node (lf 958557) (lf 120959097602116) (lf 958557) (lf 958557)) (node (lf 68727329366077) (lf 8707809059874974351416) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1155085) (lf 1135030264486920288) (lf 1155085) (lf 1155085)) (node (lf 12685041829) (lf 1008926169741606988) (lf 12685041829) (lf 12685041829)) (node (lf 139103322218653) (lf 6936714439023520940044) (lf 139103322218653) (lf 139103322218653)) (lf 3187075)) (node (node (lf 5838921751) (lf 8264898033328603856920) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 860290892853379092) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642343) (lf 9002812830075578630164) (lf 66528037642343) (lf 66528037642343)) (lf 3227975)) (node (node (lf 86441664369572614215221262) (lf 8265105201110486532124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 860285396771553322) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7718199347) (lf 801731997700866086) (lf 7718199347) (lf 7718199347)) (lf 878307490117713936))) (node (node (node (lf 1335443) (lf 963877534318641198) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8855256906177794457646) (lf 1400875) (lf 1400875)) (node (lf 135254830145686) (lf 120952655151174) (lf 135254830145686) (lf 135254830145686)) (node (lf 139104664527037) (lf 7748542341442337062972) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1171471) (lf 8855193839290336739344) (lf 1171471) (lf 1171471)) (node (lf 846777896962130068) (lf 9150566962934502342742) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1843297) (lf 7453313345080875483148) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 10805780629) (lf 7895990173451506008088) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 1004423673115541524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943787) (lf 990873288056537108) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 4362346525) (lf 6862972514117985091624) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 860290894866645042) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028069) (lf 8707773021182350671910) (lf 139104933028069) (lf 139104933028069)) (lf 878307490654584856))) (node (node (node (lf 4765048839) (lf 105564055633984) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 7084387493895012302902) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 1004423677276291154) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 990907372917112900) (lf 2105567) (lf 2105567))) (node (node (lf 1187983) (lf 783705505100316688) (lf 1187983) (lf 1187983)) (node (lf 135801968320663) (lf 860277698176778252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 76972793823244) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 1116976278525280280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 105014366863396) (lf 16980123837) (lf 16980123837)) (node (lf 1135039063399416036) (lf 747687702660694052) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211625)) (node (node (lf 8265006124671490523280) (lf 11677564974) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1071978770998050958) (lf 1004413779926663224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 9002857882564526833714) (lf 16577781943) (lf 16577781943)) (lf 107212853313564))) (node (node (node (lf 756688309946728580) (lf 981897981551394894) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1369155863667130408) (lf 981890277923455040) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6241869853) (lf 1098999263142862940) (lf 6241869853) (lf 6241869853)) (node (lf 8658067521) (lf 9003002015344788996178) (lf 8658067521) (lf 8658067521))) (node (node (lf 1220629) (lf 8265069165716397735952) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 1062954524816015372) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693605) (lf 9003074034455920082956) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 88521223348365) (lf 105563585773596) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 1098968476817285156) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911055) (lf 846766894463025188) (lf 16040911055) (lf 16040911055)) (lf 3506557)) (node (node (lf 15369314469) (lf 131953878499386) (lf 15369314469) (lf 15369314469)) (node (lf 1089990970954113218) (lf 1004413780195098684) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 846777891995222072) (lf 2056315) (lf 2056315)) (lf 13087653934)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044931) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 131955757547606) (lf 3825541159) (lf 3825541159)) (node (lf 958485) (lf 6980100164) (lf 958485) (lf 958485)) (node (lf 114852675792889672121417788) (lf 9003002001051137835064) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 81000833945388945089052676) (lf 1135043458626453624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443138213) (lf 1080987063388209228) (lf 16443138213) (lf 16443138213)) (node (lf 1135030266232520860) (lf 8707601870102859120652) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3285391)) (node (node (lf 14429659287) (lf 102264782405656) (lf 14429659287) (lf 14429659287)) (node (lf 136901614182553) (lf 122605479165972) (lf 136901614182553) (lf 136901614182553)) (node (lf 13282160193960349040680) (lf 7453313349478921994260) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162443)) (node (node (lf 1564833) (lf 9150593952646429409308) (lf 1564833) (lf 1564833)) (node (lf 58829979623499) (lf 93464864260138) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577880275) (lf 828753595599355942) (lf 16577880275) (lf 16577880275)) (lf 981891930814890000))) (node (node (node (lf 2483134469) (lf 1116988376039227438) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 7896071250339426730030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120967255) (lf 134148203995206) (lf 8120967255) (lf 8120967255)) (node (lf 9445872513900345131196) (lf 9002956967253887303740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5301985295) (lf 102264245534736) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675118133396) (lf 9150666042126304673878) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1153045214564941984) (lf 8707691942095406694412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490079)) (node (node (lf 3959660571) (lf 7084369463003828371480) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 1062954525352886292) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224444023324234301610) (lf 7748542319452104507412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)) (node (node (lf 6509830169) (lf 7084369471799921393704) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 105015306403890) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135043461982863588) (lf 9003074048749571244070) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 963859940656201752))) (node (node (node (lf 11208351879) (lf 1080971125838446656) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 8855301946572114755638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410684874907) (lf 1062964973599031378) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 1098999263142838340) (lf 2056415) (lf 2056415))) (node (node (lf 3422724115) (lf 9150368766067990708240) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 105012756250636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 76972793839628) (lf 1925315) (lf 1925315)) (lf 3326251)) (node (node (lf 51129237020685) (lf 8855401009271242670104) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 909832139095752740) (lf 1564735) (lf 1564735)) (node (lf 138554371817700) (lf 9002758795676143108132) (lf 138554371817700) (lf 138554371817700)) (lf 3178861)) (node (node (lf 417827) (lf 136351119769646) (lf 417827) (lf 417827)) (node (lf 16175079631) (lf 1004423675531460664) (lf 16175079631) (lf 16175079631)) (node (lf 8121131113) (lf 990889780730953778) (lf 8121131113) (lf 8121131113)) (lf 1116999920441557020))) (node (node (node (lf 2885902347) (lf 1135020368882270286) (lf 2885902347) (lf 2885902347)) (node (lf 11289920813158002606098) (lf 8265105220901695832128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389402717) (lf 134148204068959) (lf 8389402717) (lf 8389402717)) (lf 8657969217)) (node (node (lf 86321931657363) (lf 8265123208911926280208) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639129) (lf 860277698713649172) (lf 12416639129) (lf 12416639129)) (node (lf 16443613413) (lf 8117306064141126238228) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 121506572181645) (lf 136349911810076) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 860288695038050342) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1974385) (lf 9002857874867945439268) (lf 1974385) (lf 1974385)) (lf 3408255)) (node (node (lf 88859811120685952419553314) (lf 117660629778496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8929206034056095482002) (lf 1062972120223285308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 909828284765208632) (lf 16980599027) (lf 16980599027)) (lf 13087752250)))) (node (node (node (node (lf 1335429) (lf 16643981379) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 136354475212896) (lf 7046766629) (lf 7046766629)) (node (lf 7852302357) (lf 129757338239044) (lf 7852302357) (lf 7852302357)) (node (lf 139105067245789) (lf 103358791188540) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9887797112474236461060) (lf 7895891089861657165840) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16443220153) (lf 8043744299713359953998) (lf 16443220153) (lf 16443220153)) (node (lf 794719) (lf 8707610877302113878028) (lf 794719) (lf 794719)) (lf 3293453)) (node (node (lf 14429642887) (lf 117657945423896) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 909832138022010900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 9002839851673342902292) (lf 7315742795) (lf 7315742795)) (lf 3391821)) (node (node (lf 1564827) (lf 105564391079976) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 1004418177033715754) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 846767993974652966) (lf 16309182643) (lf 16309182643)) (lf 1135014318145765392))) (node (node (node (lf 4630814725) (lf 1008913531129298998) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 1008901980485681198) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 794649) (lf 990902975072010314) (lf 794649) (lf 794649)) (node (lf 9445872510601273245884) (lf 111055641034820) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745222795) (lf 117657408552976) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 9150666047623862812768) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 7453331359479384997900) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 10537361547) (lf 7896071238244798824472) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 1099000914557960212) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 110016824881924623630630988) (lf 9002956945263654748180) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490145)) (node (node (lf 10805813401) (lf 1008898681950797864) (lf 10805813401) (lf 10805813401)) (node (lf 59928551661581) (lf 105015306682418) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986667575) (lf 8707691958588081111082) (lf 7986667575) (lf 7986667575)) (lf 1080971123154092056))) (node (node (node (lf 1384583) (lf 117660831105100) (lf 1384583) (lf 1384583)) (node (lf 7583686697) (lf 9150449853951027707962) (lf 7583686697) (lf 7583686697)) (node (lf 9224371956933029609626) (lf 1098993765584724050) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 1062960569982206022) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 864770298393133072) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 909832137485139980) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 909804097522712588) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187)) (node (node (lf 85837127663781805736280076) (lf 9150593950447406153752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1004418176631062564) (lf 516143) (lf 516143)) (node (lf 7584210991) (lf 9002812838871671652388) (lf 7584210991) (lf 7584210991)) (lf 3482023)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (node (lf 1974417) (lf 1098983324787834936) (lf 1974417) (lf 1974417)) (node (lf 136905775554745) (lf 7748542335944778924082) (lf 136905775554745) (lf 136905775554745)) (lf 878301994170105896))) (node (node (node (lf 11476770955) (lf 1117010368419266646) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 9150593972437638709312) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057693) (lf 6789068428839538032652) (lf 68725987057693) (lf 68725987057693)) (lf 17249050849)) (node (node (lf 10537345173) (lf 6862891440528599253016) (lf 10537345173) (lf 10537345173)) (node (lf 136902151184567) (lf 1004393986301149204) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 6789149498030877360148) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 8117288054694580748428) (lf 9297996768450533867548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 909832139229970470) (lf 581699) (lf 581699)) (node (lf 16175194349) (lf 90166933372964) (lf 16175194349) (lf 16175194349)) (lf 3539327)) (node (node (lf 127005338443943) (lf 138551351017536) (lf 127005338443943) (lf 127005338443943)) (node (lf 679957) (lf 6375915588) (lf 679957) (lf 679957)) (node (lf 16846315739) (lf 1062950674377506872) (lf 16846315739) (lf 16846315739)) (lf 1335372)))) (node (node (node (node (lf 1597575) (lf 878301994572759086) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 138555109113976) (lf 11342766245) (lf 11342766245)) (node (lf 135804116164759) (lf 115461539381318) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719085) (lf 103361072889916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 79174300680324) (lf 92368640737296) (lf 79174300680324) (lf 79174300680324)) (node (lf 12684927125) (lf 9298140911126400680014) (lf 12684927125) (lf 12684927125)) (node (lf 1843423) (lf 7748434228663000907788) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 3825410069) (lf 138548666662936) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393259) (lf 945837291984273428) (lf 138001394393259) (lf 138001394393259)) (node (lf 16846266603) (lf 8707709960891962720276) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 1826959) (lf 123156577386536) (lf 1826959) (lf 1826959)) (node (lf 981897982089117834) (lf 1098983323848310826) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936103172250681444) (lf 1062940778772856870) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 107214866579514) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 9150548926545760272430) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 1062960569982378058) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 990902974870536260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892968591) (lf 136349106503696) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 12818571332) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 76970512121868) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 14698111123) (lf 9298023787849274884120) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 860285396368900132) (lf 12685107357) (lf 12685107357)) (node (lf 13429788191944845590604) (lf 1098959680724336660) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195235)) (node (node (lf 12953329817) (lf 9150593959243499175976) (lf 12953329817) (lf 12953329817)) (node (lf 12322920488879339945998) (lf 846777891391242296) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 828760192534904882) (lf 16712130743) (lf 16712130743)) (lf 10940022812))) (node (node (node (lf 11342651537) (lf 131954482479180) (lf 11342651537) (lf 11342651537)) (node (lf 4362412049) (lf 9298140900131284402234) (lf 4362412049) (lf 4362412049)) (node (lf 53332555817037) (lf 1062970471157170268) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105473) (lf 9002956974950468698186) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 9150449830861283524624) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 990868890211549196) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 9002956940865608237068) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 121506572230805) (lf 9150341751067296202780) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 105014367158308) (lf 1564847) (lf 1564847)) (node (lf 16175194343) (lf 8117396144929766834212) (lf 16175194343) (lf 16175194343)) (lf 3187075)) (node (node (lf 10773348921001831055364) (lf 138550679928886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7718264915) (lf 103360468910140) (lf 7718264915) (lf 7718264915)) (node (lf 1153058410315284664) (lf 1062947375842918450) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1116999921246863400))) (node (node (node (lf 11476885643) (lf 1117012567442522202) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1008919572671742028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718491165) (lf 8117234002149041668108) (lf 68725718491165) (lf 68725718491165)) (lf 17249018049)) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1004400583371014164) (lf 12953526425) (lf 12953526425)) (node (lf 6912794663) (lf 6789167512429386874900) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 8117414157133615890572) (lf 1134992876326453276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 91266445205542) (lf 1728707) (lf 1728707)) (node (lf 7852679251) (lf 8117513238520078680100) (lf 7852679251) (lf 7852679251)) (lf 13087408144)) (node (node (lf 8486322024707362447522) (lf 16107044940) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7852417093) (lf 122609103093828) (lf 7852417093) (lf 7852417093)) (node (lf 9298289549712696230074) (lf 1098979471933358136) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13826023502))))) (node (node (node (node (node (lf 548869) (lf 15033720928) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 131955220676686) (lf 2751782949) (lf 2751782949)) (node (lf 761877) (lf 120952655151172) (lf 761877) (lf 761877)) (node (lf 68727329235005) (lf 9002956965054864048184) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944059559947) (lf 1117024659922944112) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685041813) (lf 1080983764853276748) (lf 12685041813) (lf 12685041813)) (node (lf 138553499295962) (lf 738667309266403340) (lf 138553499295962) (lf 138553499295962)) (lf 3219847)) (node (node (lf 10268893331) (lf 9150341748868272947224) (lf 10268893331) (lf 10268893331)) (node (lf 106115288604825) (lf 1004406080929234964) (lf 106115288604825) (lf 106115288604825)) (node (lf 66528037642281) (lf 6936804515414115024916) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 1319067) (lf 8855401011470265925660) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 860288695306485802) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 9002812839971183280166) (lf 16577896691) (lf 16577896691)) (lf 107212048007184))) (node (node (node (lf 1597587) (lf 981891932828155950) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 9297978763947629002798) (lf 58827831894059) (lf 58827831894059)) (node (lf 794711) (lf 122610311200838) (lf 794711) (lf 794711)) (node (lf 139104664395965) (lf 8707773033276978577468) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1140973575) (lf 9150341744470226436112) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675520901284) (lf 8855446079352376918102) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 12987084341976450695200) (lf 7748461250260765179916) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 12416393365) (lf 8264925054926368129048) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 105013293416468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846250187) (lf 81370840334356) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 6509830173) (lf 7084333443002902364200) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 105015306387506) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980582645) (lf 8707854085975643488294) (lf 16980582645) (lf 16980582645)) (lf 89620398833688))) (node (node (node (lf 1171591) (lf 927847087293972544) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 837769591349788726) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 115461539561554) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 1062964968028782660) (lf 2105535) (lf 2105535))) (node (node (lf 1187981) (lf 7895990169053459496976) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 860278797688422412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 1062926485121695756) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 1286173) (lf 8265069170114444247064) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 90166329376804) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135039063399416036) (lf 7453232293481722200100) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3228009)) (node (node (lf 303139) (lf 117659421818926) (lf 303139) (lf 303139)) (node (lf 1843407) (lf 945857083193573432) (lf 1843407) (lf 1843407)) (node (lf 16577650871) (lf 97861233049650) (lf 16577650871) (lf 16577650871)) (lf 963877533110681628))) (node (node (node (lf 1138699) (lf 1008919579315667022) (lf 1138699) (lf 1138699)) (node (lf 1369155862459121680) (lf 1008911876090331200) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 51133398229021) (lf 1099000919389798492) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034801) (lf 9003074072938827055186) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944596496403) (lf 8265105194513416765456) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511308769138242404392) (lf 1062926485121916940) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7852564549) (lf 6125057704176870785044) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 121506840682645) (lf 10469605404) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197728441) (lf 1099000915631702052) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911023) (lf 7453331372673524531236) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 1026913085091496068) (lf 136351925076026) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981902380672499858) (lf 990896933999181884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 8707709980683172020280) (lf 8389615707) (lf 8389615707)) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 136353804124246) (lf 7046766631) (lf 7046766631)) (node (lf 7852499013) (lf 14966128708) (lf 7852499013) (lf 7852499013)) (node (lf 114852565098911132447113276) (lf 1062950674377801784) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9887797105876965343236) (lf 83572547584016) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443138197) (lf 1117015860944044108) (lf 16443138197) (lf 16443138197)) (node (lf 138553297944732) (lf 6789149493632830849036) (lf 138553297944732) (lf 138553297944732)) (lf 3293443)) (node (node (lf 12282159251) (lf 105563317338136) (lf 12282159251) (lf 12282159251)) (node (lf 9150449853405433495704) (lf 105013293137940) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 13282196222757368004648) (lf 8117396136133673811988) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195211)) (node (node (lf 1826977) (lf 95668786282536) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 122606955561002) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880243) (lf 828753597881057318) (lf 16577880243) (lf 16577880243)) (lf 1008913528579162128))) (node (node (node (lf 4630618117) (lf 1116999921649516590) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 8265006131814288850990) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510272537) (lf 134155384815686) (lf 6510272537) (lf 6510272537)) (node (lf 9445872513900345000124) (lf 1062952873401057340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9731956875) (lf 105562780467216) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675520786580) (lf 9150593986731289870426) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 843877) (lf 9002839847275296391180) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 6107144219) (lf 9150404799263056248856) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 1062930883168428052) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941613) (lf 9002920916466635718676) (lf 1941613) (lf 1941613)) (lf 3408225)) (node (node (lf 4362346513) (lf 9150404808059149271080) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 909824987639660594) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 801734196724121642) (lf 2023543) (lf 2023543)) (lf 963877532842246168))) (node (node (node (lf 11208417415) (lf 1116998271643877440) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 9150449851752004452406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675210) (lf 1062964968028889170) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 129749620686916) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 7084369458605781860368) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 76972189843468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 1062926485121712140) (lf 1925283) (lf 1925283)) (lf 3211569)) (node (node (lf 51131384569877) (lf 9150548914451132366872) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 1004413778584485924) (lf 532543) (lf 532543)) (node (lf 138554573168868) (lf 8707628904894762926116) (lf 138554573168868) (lf 138554573168868)) (lf 3244397)) (node (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 15101190289) (lf 105015709335608) (lf 15101190289) (lf 15101190289)) (node (lf 66528306077753) (lf 97863514751026) (lf 66528306077753) (lf 66528306077753)) (lf 1135014318951071772))) (node (node (node (lf 5033517067) (lf 981902379597906006) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 8855401031261475225664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321693) (lf 134155384815720) (lf 6510321693) (lf 6510321693)) (lf 8657838145)) (node (node (lf 10268876947) (lf 8855446040869469945872) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 738671709124853780) (lf 16711622839) (lf 16711622839)) (node (lf 15906676901) (lf 738671709728833556) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 121508719730837) (lf 138548935098396) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151776) (lf 860290894061338662) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129856946281) (lf 909817289648930852) (lf 62129856946281) (lf 62129856946281)) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 123158187999296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 761939) (lf 1098983325056270396) (lf 761939) (lf 761939)) (node (lf 16980599019) (lf 945857082321043512) (lf 16980599019) (lf 16980599019)) (lf 12886237248)))) (node (node (node (node (lf 1597573) (lf 16644595832) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 138553498501216) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 134153237332036) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 909830483788464188) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86321394720907) (lf 8855121781696298680336) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416491669) (lf 8265105228598277226574) (lf 12416491669) (lf 12416491669)) (node (lf 778331) (lf 9002758782482003574796) (lf 778331) (lf 778331)) (lf 3326221)) (node (node (lf 14429905047) (lf 123155503644696) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 909808494965243924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 846758098370002964) (lf 7315742763) (lf 7315742763)) (lf 3359055)) (node (node (lf 1826971) (lf 11274911784) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 990896932791222314) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 7453331373773036159014) (lf 2007157) (lf 2007157)) (lf 878287699444989976))) (node (node (node (lf 1155205) (lf 1080971125167358006) (lf 1155205) (lf 1155205)) (node (lf 1053937981793255562) (lf 1080959575597350958) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 991257) (lf 1004423676739420234) (lf 991257) (lf 991257)) (node (lf 1056891) (lf 6979895364) (lf 1056891) (lf 1056891))) (node (node (lf 13892706443) (lf 119856431841296) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 9298240000213807661152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 7748479264659274694668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 12550643867) (lf 8265006119719660945432) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 860278799299035172) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13429788193594314408036) (lf 8707854076080038838292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3514795)) (node (node (lf 10805813393) (lf 8265105207707556298792) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 1062954527366152242) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130803) (lf 846770192997908522) (lf 16712130803) (lf 16712130803)) (lf 1116999920173121560))) (node (node (node (lf 11342651525) (lf 119859854393420) (lf 11342651525) (lf 11342651525)) (node (lf 4362461201) (lf 927843783054819386) (lf 4362461201) (lf 4362461201)) (node (lf 9224371956382669815962) (lf 1099000918718709842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 990907372917112902) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 7896071233846752313360) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 909804096918732812) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 8707773006888699510796) (lf 1876069) (lf 1876069)) (lf 3277107)) (node (node (lf 85837127663780156267462668) (lf 9150666008041444212760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 990896932388569124) (lf 1581247) (lf 1581247)) (node (lf 7449927727) (lf 6936804524210208047140) (lf 7449927727) (lf 7449927727)) (lf 3195253)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 16175079569) (lf 1098979471933562936) (lf 16175079569) (lf 16175079569)) (node (lf 141303956283577) (lf 9002920932959310135346) (lf 141303956283577) (lf 141303956283577)) (lf 864783498371137576))) (node (node (node (lf 13624254603) (lf 1135024766928781398) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 9150666030031676768320) (lf 12550824083) (lf 12550824083)) (node (lf 8389369933) (lf 6936642381429482881036) (lf 8389369933) (lf 8389369933)) (lf 17249050817)) (node (node (lf 10268876933) (lf 7084252369413516525592) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297257) (lf 860280997248581652) (lf 136901614297257) (lf 136901614297257)) (node (lf 7986815079) (lf 747678908983590932) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 7600923335263932383260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 945860936248999974) (lf 614467) (lf 614467)) (node (lf 17248952557) (lf 1062939679261245476) (lf 17248952557) (lf 17248952557)) (lf 878285499884830736)) (node (node (lf 127005875314855) (lf 14362001484) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241804357) (lf 14965850180) (lf 6241804357) (lf 6241804357)) (node (lf 16846315707) (lf 1098979471933341752) (lf 16846315707) (lf 16846315707)) (lf 622659)))) (node (node (node (node (lf 1204363) (lf 878307492130979886) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 7084369475098456277038) (lf 12416524455) (lf 12416524455)) (node (lf 135254830145746) (lf 115455096930374) (lf 135254830145746) (lf 135254830145746)) (node (lf 141304224719069) (lf 1062952873400762428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85771571798154) (lf 6420223621556246741008) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443220133) (lf 9150593980134220103758) (lf 16443220133) (lf 16443220133)) (node (lf 1827035) (lf 9002812825677532119052) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 10330428900450345598996) (lf 6715398552731947221016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 1004418175557320724) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906726091) (lf 9002857866071852417044) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 8191210140627507527822) (lf 131952670539816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 1098971775352168490) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028083) (lf 1098969576328691750) (lf 139104933028083) (lf 139104933028083)) (lf 878301993096364056))) (node (node (node (lf 11074117765) (lf 963877535123947578) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 8855446057362144362542) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825608357357961242) (lf 1062972121162809418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 111057654333508) (lf 2105595) (lf 2105595))) (node (node (lf 7600842263877932630150) (lf 138548129792016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 860268902083624972) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 909804095509397516) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 12550627467) (lf 927825091357147160) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 860288694903832612) (lf 16980091067) (lf 16980091067)) (node (lf 13429788193594314358860) (lf 9003074038853966594068) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3228003)) (node (node (lf 15100813465) (lf 100067235512366) (lf 15100813465) (lf 15100813465)) (node (lf 12322920488879339913230) (lf 105015709040696) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 9002839868166017318962) (lf 16577880279) (lf 16577880279)) (lf 13087506460))) (node (node (node (lf 1253521) (lf 136352529055820) (lf 1253521) (lf 1253521)) (node (lf 7583834153) (lf 9298167921729048674362) (lf 7583834153) (lf 7583834153)) (node (lf 68725987057755) (lf 1062970465587028060) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 8707854105766852788298) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 1080943082922934288) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 1004423672578670604) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258149) (lf 990868890815528972) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 103914386186381) (lf 95667980976156) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 1062954526426628132) (lf 1581121) (lf 1581121)) (node (lf 16175194287) (lf 828752498369429540) (lf 16175194287) (lf 16175194287)) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 105565599039546) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222074355730) (lf 122608163520572) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905708437688) (lf 1098976173398753330) (lf 136905708437688) (lf 136905708437688)) (lf 11677319203))) (node (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 12416606373) (lf 1135020364117164108) (lf 12416606373) (lf 12416606373)) (node (lf 139103322218715) (lf 9002677717688710758412) (lf 139103322218715) (lf 139103322218715)) (lf 17248952545)) (node (node (lf 1677910035) (lf 6715371531134182948888) (lf 1677910035) (lf 1677910035)) (node (lf 16711688377) (lf 860288693830090772) (lf 16711688377) (lf 16711688377)) (node (lf 16040911015) (lf 9002776801278559600660) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 270363) (lf 7896134290838605381660) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 1062954526560845862) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852679219) (lf 8707854084876131860516) (lf 7852679219) (lf 7852679219)) (lf 878297594512916496)) (node (node (lf 8486285992611741450374) (lf 16643981388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5570600981) (lf 115461539381316) (lf 5570600981) (lf 5570600981)) (node (lf 2072701) (lf 8117477220718175928376) (lf 2072701) (lf 2072701)) (lf 14362632278))))))
set_option maxRecDepth 524288 in
private def p22748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a357c75d0d5d18f63b8863c8edb1dd431e47698eda18f23a0c7730c791cfe3b7863c8e7b1da431e44b78e7e12da39dc73d096d1abe39d84b68d5b1d0425b41858d5a0612355c6af03091a3e3558184801b1a3c006468b8d160032344c68900190c561a88314862f0d4418b443f892e10fa1dfc49b077d0e461bb839087270ddc1c9438f86ee0e3a736c40b1cd9050624f81409e0308747854eef86b23c0273fc49f1cfd3bb610e8eee9db30d5c76c437183860dc2775c49d1dd93b7e0e88ede99db0d646764edd86fa3baa769c2fd1da53af60d88ebc9d5b0dec7564eaf86f63aba759c5951d651cd61bd87349d530dec7544e9f86ea3a7a740c35d1d01092e1ae824a878b128c1e2423383a608ca11bc1d3046d08d60e98234889f127c22743a386f60e8a1cec37b07390e6e1bd839a85930d6c16442cd86b60b32167c35b059d0f961be83e486530d64194432386b20c8a190c359064108060e8820083fb07440fe420383a2080a11cc1d304710fb61be83ec87cf0df41f341fb83a207ea212c4a10849108e2508422858f0d6c16342cb86b60b2a13ec1d504f908ee0e9823a873f0dec1cf43a186f60e821f5c37d07d5107e250841e88431284210436b86ae0daa1b6c35706d90da61ab8368895b12742564457893e115a229c49f08a5114624f845088ab127c22a4e0186f6380217cc2f91e1d3b362778eb09d870df476e4e8983a63b32742c1b91d851d6e2508e848e630d6c74446a18e621d6c350424d83f6080427f824c8dbb1d6c36e4f198abe15e278bc1b906dd3c562a0854309a905060a08e7e848f196c123819e9e2707542f985ed04f93c4605c80b500513c3e1ad85bd02160b2a786c3f3081a102469143e986fa0fa2785c1cf00763b7c25c80a29e1304b40a94f0788023912782c1a70e72054c354c6f70d513c0e09885eb07b610fa780c5f30645252e21b84330852252a496c55d0ab61352480c35b02160b1a47fc92d1e02240416b88fe9e030b8c16e89ac925b0b9416d82e1125933661d383b519b13bfe69583f51c913bf669c8e4d07fe39924d7c6410c9218aa1f4c59507d124be4d7892e9de73bcc4b64ef989423be277dc4a11dbe3be62e184249def06fc09543e981c20fa277acef5131a11ac4bd4ef588de11e45474ef393e60cb44f34ef1893a06fc33a84ac864b0d641924eef8076012c0324eed837e12b2527c51700d212dc11687410d9b1bb436649af949e0b7c16a89ae949f26cc16c8a4e925f24bc48382d312753bae06b83ea9dd3005c00e80649dcf3b6c76f4ee5807203ec771c01b00c93b8613e8029046204fc1934edf8096080276ec49f09420f9276dc50109fe196a136c1cd04d928ce12d8a329afb0df406b83e899db17cc1924ceb9afa33ac1fb8cec9afb10441ff8d7c9d4319cc7504ed98cee0db276bc37d07d13b5627780a29da70d5c0de834506d90c9e1ac83269da30d642f983269d9f04dc0bc4ecd8a56020411c424f86ba093a765c35703720da2670c4dd0a1d335e1258cd38ace158c26a4cc3839601a411743718d060dc265fccbf19a6330c1d38ce099a732fc66983a5198d334e1d58cbf99ae334c1d88cbe9523192431f85e0950f2a1c548845f15193b26330860a9c970eb41d48e4a8dfb1cac37e45fd898613142fe4ec786ae1a0c0e1836c9d8b1a0c0e1836e9d870d1c760c67706dd3afe33283629d7b125433584a69d7707041b74eb989ca145c0e5806903c208b436286b09d6f01bc11646d38eba1b4a75ac9fb0a66285a461c25504be230a759c0e107d90ade1a982b69d6300fc0514eaf80ee0e72756c139026a0e72755c72f0d471d8c35141e78bde17b426a40a3839e079a04fc09f0022028a0ffc1d103fd3aa603b839e9d4f149c1cf839b004217d426a4ea586ae0dc239ac07707411bd637a87370e693a8e01e8e7b00513a862ad865a82fb070c1b8417b82f6061c0be4e95896e3a5429e41df89be077a74fc4fd008a0e1274ec0c701353a6e0e386b103bd178e2f9865a8bbf178c32085de9d331d3c35a4e97842a077274ac74d0eba1cea0f0c1c7005a0782749c5150a713a460e381e09d1f06d40954e8d818e0272745c37f0a7a1bec3a7c7590e9d3a262e3811705951c36386875d0df13a1e0928121033d3a162e3811708451a46386875d0d213a0e0c58189049e19441664e818abe093a73fc5f108a514fe1bd8e7e8a7714fc258853a9cff14ac040839e9cfb0a7c1428d049cf7034c068819e9cf30d741264635894615a41e246338c6618fc31a47098e561c22380c75d0e191a1634287008d8b1d74362470f8e061c3a3a2c0050006145c11646d7821a067a343c6870e891a3634686d68e071a1c3814e778b9a143a35fc75f0d7d39d62778e4e84930d741244e738d7e1d7c36346bd8eba1af2364c7590d91385e399869d8eaa1a722a7c111022a00a22a5c54f0976152a089c113021e00a2084c109020e00a21b7c35706dd253e21a8433084e253a6f6cded1be20ea46ff4ded875a0ecc6f64a83928a2a3c2178a829c0304d409c83a0909b213470083b51bd921361d783a91be920ae1da8e16903f074400e84c704051e160c5819302f107760e381dc8eff1dfc426878504b6207a3bfc77f1056095c3c8477f84b2098c3bf4e718c8e1914026804f033d39be12c8263119939b61f884031a61) (ReplayFast.packedGroup 6 0x3e3e2b981db0d6a1acc3a786870a7212cc2854f8d8c8e19542f04f8b89f233827c4c6470caa17727c3c31316d13e162c58edc9f07066c0c6812a9f03191c32a85d89eff0d6c1ae8f7d809607ea36dc6db0ddd3dee0e981d104953de634085b29eef19e42bc458f8b26163a306c5e90c19076601881d89eeb02240d181549ee706fc08684ad0c8210927b8c5210a893d8632086510af13c760de8368816319ec2ee40af815e02c40144ecf8cf63a2a18ac12d0bd20c52738c6431ce2093a75ac1c11c7b0c2471e4ea386622792734c47502a9369e23e8da69cbf0bfc71ec67d1d49369e1988f1c9aff044c01482730595047e063811e931b153c212495d80ea074c75149459d6a284a08fc061023d0f864ec81ed85ba040c2d881ec823f3dbc1f0867d0d021a0c08f8945142a017c2a58917142626741728eb50a0e383a4acc9591c1e174473549598b9a174c7094945823e0f8433e868305fa285421b89168d4304cc0b94179997e1d7471e83b51cbd037e21c8a8281b7037c06d819e823f0f847b7867d0166190c12786830c8a19740e08f7106ae25141a18ecb05a20bf41748edf098605e422c8487027205cc0cf80e501fa047c219891a823f06b41c086a1023d05e60bc8ecf026a08e24a2c1c101663dc44a283cb0a7d25161f086830d0219f47b784330922152c4ae89fe87c307040598f711ede0d5c1b78ea506560d0c19c829505220bf417482ff1d120f841278edf0972130c1ea83d30a8e12444ac843312ba10d44a2495d943225b4239895d143925662488d7f131a2a3a1f0ce8903a602cc32886570ad2157c12285250ace3c9c00c801f004601f40cf83d30232152c279841f09aa0f842488959086626346bfc969142e11f44ae8a12931b10dc4a1495d997e14cc3ae8e5e92b3152c4c68a190922257421a895892bb3d8452d8f731e1e369c7348d7f034e082c4ae4f738a6627fa4c6ca9f156a2ae4557898d0eca2a3a7b8ce790492190c2b38ea505f60ba476f4f6f868a3d0a7b6c137067a05ca7b5c137064d3da603a8f678a4208da768c3411da13d662b48f589ecb1a0c2564f638a5208e2795c1a71e553d867b0898d08fa2a3a7b0c47508e225ea7afc11708493d7613089a08dc31b843b64f0f8cc63c3a7adcf11049d11461be837b08a13d6605e824e9eaf04dc0bb471f8d561c7a7aac1050b6a061252dc5e90bce296a7a9c2f11d4a1b9e32086431e991a9e35386e69e3b04b42f48f1d02a93d463b3860a9e9f1a1c39d4f4d83e2093c0cc82cc9cfb02f473e46cb8d2e1bfa006c00d0d953d2e01c804700513d2602380649dc304e424081788d1b012c014468b8d023aea080c6751dc103fe08080ff04da1a343454317825a0c5a7a3c133026a00a27a2c10d08490c5e19883169e87070476047198e4a1c62768c1371da13d0632086490c613cfe34b87509e7b16fc32d4559871215641de458f8b1e196a79dc1b91e731a041b74f378a1e3cd634386b29e67190c1274f31805e024a797c5f108fe18c2796c1a31e560cc42ab4f2b88ea198c1c04f298c960c9a18bc5e9062d1bc629082348daf128436b40f38ea61bc2076c0f301da00a266bc66b19ae3af2793c249049e158c11c4f258d761bfa791c47f095911062f5838908813c8608982cc918717ec22b45b3837a0c1c75245578bd204b41a884750cc6069c24a872d0e5e1b943518753062e0c540a981550c1a182c46180690a2e15fc06680890a721d3436286d30d5e08b413685b30aae1cf278fc10b059517de01e809a84f717dc09d827b06511d96299866108fa04bc2f383890c1a1d942204f1d8c1a1d9e35487669e37012c0ff4f0f99ae0e02785c13908a91d9637687649d7f069c75f4f03828617ec22a4eff81d6054a77dc1a707013b9e0598e789dc312147454ebf9d7a3aac0aa46f58dea0e0275bc10b02553a9e03b80a09d43055475583809d3717c422a4e8b837612b221fc12f0bce0f6c21f4e838abe39e273ec5691cf11a9634e86a49c971d4c3b44cd78c1a1d4c397437186ae0dc2024c1b91d49011e0238049033d1d060de8ea4830b06143a04a4f80320192497c0b5049123fe2af824a8dd31ba439c48c38c161384306477583aa3b82273c4e71d35091e1ae82468ee7072c527477186e63a2a126c1d104991dbe1ae8cd68ed70744773476383a23bea3b0cf0d1dfd1d7e24b8f028ebb0ebc72545ef8bde3a823acc8ff125d1d5613088c28e6f0d3c75f472b8a323ada393c18d1d0505f633f817c83bf071c0ef46f786f63a9a253c4df1d2d0e5614e8e7c84d7073413541d9838e0762115c1cb045508be0e5822e845b072c116438586ee0e521c0c495094d0dd61ba838085730dd41c241ed86a60ae20e4c1c903d907be0e481ee83b7071c0ed4229839608a2137c1cd04dd0d8e1a7836286ff0dcc1bf438386ea0e0a1efc37907bd110624b8440877b126c1de46ab8dee1aaa374c6f70dd11b8637b86e0830b1cdc0c246a78e6e1a9a38ec7370e391bb639b87268d3f1cdc34f46d18dda1b4235dc6ed0d751a5e37686968db31bb436c400d8e56003234ac72b0d291c6e3aa871a8ea71d8c3b047258ec61c9238ac7630e291cf63b5873c8d1f1dac34747178ed61c5a372c76b0dc91b6e3b586da8e471d4c39146eb8ea61baa388c7590e211a4e3ac86928dc71d7c37146cf8ebe)) (q (ReplayFast.packedGroup 6 0x207e25c84c30a911cd61ac835b0573035413e400181c62d144a0800100872f44576400181c62d144a08b5d00022d2c0218b5709ce2cfc6148b630b9e3e9c7c5404380860a6c59f8b4b1efe08147d4400196962d7427c87430e921a1437e8bd115da30e45ab80010087103c5b1400196960d6c1ae881f03a213b414d82a1167e2d04000837f07ee0e941d98b51169a2b142c580d70a3e01dc01e84d50052010c39a40019696193c0ca835b06ba0d5c000802f05722b1420b804b04060d8426287351afa2d3422b8b51074a10f45324c3988122d8c614c4ed06b60d7431185ad098a3e725e8c3ff082a10445a88b6316ae162c5dbc4ed16f7188c2d6494189ce3e322ccc40b15d9139e10f8f7e81c725040718c0b168a30445f984f91efe087c1028bbf0ae6173c0ed8f350a15038e4a0859901c6139c5a58b7b1851139e07184e716be00d47bf821f040a2f440ee85cf16f31acc3438f8a89cf038c27385970cb2191c32a835d06ae3dfc10f8579167e176c2b985cf148629dc030825711e1139e7d384e681c709a40714599928216645da8f8307fa311a2ccc599175a3e0c1fe8c1c8b332edc7c1859907fa31322ccc599040a3e0c2738b7587fa2d422ccc35906b60d740fd81fd00362dd2273c035038e13e41b981dd09ce1ae435986fd0d0e0dfc7c5850d0b3214c4357494198723cdc0258bb706b60d740fd8203040a13d45bc8b45128230425bcc35906b60d7410184c504fa03547c18fad16f230741ff8b0e9f5b31341ff8b2c96f30d641ad835d0406131413e80d503f608147c18b7916a23eae1ff8aec96f300d45bc81de976f0d6c1ae8ba7175a2cf45db8035009607ec10281df040a2de279bcc0b18d62ed47c1828f188e0ffc5934c3984d23cdc60580e381c62d7211dc07504751cd626184f51d520eec1c140e3806a31a41ad835d103e07440cd81951efe012c10282030986077435c86fd06fe0ec41da83a718b22b8461c803700ee031c39a80290136110c0b680e29e6f3cdc7cf8fab18223dfc10289418ae625040ed4fab806a2dec6148f7f043e08145e881df0d661a1c7d4c5d31f152dee5bd8fa7840a3dfa5bdc03516f63e7e1ad835d09ea3e7602582029f0f1ae437e837e9e6f0d6c1ae8b4516962d7c7bf804b09f208141018573098a14343a187470e9e3cdc5a683a71d253cde1b981cd17022ce428b86af0a7216145a8835b06ba0ec41da8b57158a110c03b83eb0742006c261820296f313e45bc4b8186b20d745bfc52b010208ea5bdc1dd16f31acc3438b778ae614324a0cf350a19037e5bb8a8101be2502515c26304b628aa46ac6bb03bd231646a88c504b2237a5bbc417150610b4218894296eb131413e4b7189be3cdc0ef4a3d947a09645384b6d803202725b5cb6b0ba617446354b6b979e17345ea4af387360e7426180190405258628f8734844f2dc44b08b7916d62bcc113840f16d925864b08b7a96db2e0414d82a11f3a2db259bc6b90d2a024a4b0c96116ee0fc45b8496192c22cdc26f8b6b15e6191c32a8f8716e200d474886b90dfa0dfc2048b810536162c2f08edd0b5a110c3118b75074e2dfa7cbc4f906e93e1e5b58af312c22cdc26f84bd1dba110c5ba8b71006a3a4435c86fd12c22cdc01a84df06fe10241d38b8109da2dfa5b7c4430e692dae2058b7096d301ac0494a498af609ba113cf9f1f0e3e7c7cb8a4916de089c563c17106b20d5c313834a844f2dc45638fa716d229245b78961166e2dec26f8f9f00623a4435a874f0d721a541ac835d06ae270c4ef822716d62dfc7d483b307522de45ba86290a3e1534276841517013ea64b08b3716f6137c7cf80311d221ae434a86b50e9e29245b78fa716d20d641ab89df06ba270c1138b6b16fe10547ca8b81028e18941a54b6b86b20d5c1da853d16d63e527d3ca4916de258459b8b7b09be3e7c0188e910d6a1d3c35c869506b20d741ab8f9b046a08cc5bf851100ce0ed4049853d16d7051c2ff834a94930d5c7cf80e5031a06541958a4902e62b1c0a5896494933e9c5248b6a9f4f3e0c5bb8f9f07fe2dc27d2c33113bd3e7e5bd8af31f3e0a6c5c085cd1f4a3e7c181835713e53e961ab899516f6258410a8b369f3f2db44b08b3716f6085c1ab899512c2088a7c3c40716f13e0e1ac835b14ab03842ca827c94930d641ab89df1f463e1a4b0c9611f462da47cf8b6d06b2191c1ad865506ae2dec7c18af305460a2c14e8b810bb62dac5b785cf1de60c4c52480f514aa0b5448d4f839f3e2db47c18f97053e3e761b08b6e9f2f3e745c04f8381ca3e0c7d289611f462da47cf8b6d06b2191c1ad865506ae277c4e882dd13e6176c146829f1f2e2daa7c1cf9f1f053e961ab890e9f470d641ae8f9092c3258414f8b811f3e2db41ad8fa51f4e2dec2e789db1f460b4c48d806313413e9e14f8b811f3e2db41ab89f30b9e2dea7d2c961053e3e7c7c44961958e3e7c5b68359031a06541ad835716de3e941518af302e6052c4b0896312ca0b5c1978ef30b4e25ba7d2cac716de3e7c5b6818d032a0d5c7d28af302e6052c1b089649f4b2e047cf8b6d0c8e19545bd85db0b9e0d641ab8ef31f4603d448d4fa386b60d5c7d0c9f305aa276a7cfc299052e2e045798f9d882a2dc27cdc35906ba1bc27ccc5730a713e5e1898b6e9f2b01a40494f938d261ad27c8c0750465) (q (ReplayFast.packedGroup 6 0x13e42078c2e957f128424f8abe966727e45994b37818215b41ec4b3398ce297c62283fd18112cb60e381cd16b60a2c5d94b2b89f2309a4fcc9f9181229741f88c4493f32cac20183ad14ba127c601843d13f12cae52e8c31186e0fdc5fe41e189be0782574cc0f15d229741f88c4a9643011427e838295d331bc607841507fa2ba459544e78972139a58ac623160b127424f848693d312740c78197093e12244f4817295ff128424f84a3073a0e6c00f84cb07d92bee14e863095ef191432985e095db127c25180810a560e8a574ca5f18952b961a4862c9493128424f8a4895b70b2c166827503ee1352563c16d013d2af655e8ac587e2297c56d4abf81ae0fb255ec40b1585297e250849f149529762c58ec29497035c1f34a4986fa3aca523c49f0946291628f839a93d3127424f8629090d117e50089fb08be27e2498c333066224c24d6c1bd06163a924d2c1d1039e088a4bac33f19d925ce33c85e08bc719cc2f14971808a07ba274c4e9166e3a4248fc3d10a951cd62f8844e8dd714842a646d58a421522369c51f073d1ade26181fe8cdb14ac1d0458380d60ebc0474581890e04e42484537890e124409c8456869b145c66143378576080219ac4f90a1d0ad61da837e84df1924320826b8b5618b2121c07f01020c9a120c0cf04de0904748422b8d7e1aca036c4431db9002e005806d0455090636986b084572b340ef822b174d08ee36a8b8a84573e8c5c58b090002066c0c6835b06ba103460b8295177e04ac159811d047e247a036c00b045601b2117c3a715c908ae201840b16422b1c2048b32845313ac01a8e908017002c5ed840b1609002e0058acd00db102c55f400b8086077c0058b0900622e9c00082a5055a01b41148c1109ca1cd435886b30d8a1a1c1158b8b047612ec26585ad040e172460584fb17c108ae00083130a2e08fc1154229985213b45c58313019a00041ac835d040e08fc0ec89a50d620c0c3698a490b5901b6584800106b206340ca835d0bfe01b46088c290c462e2c60281770626053c11f897080db00c455e84e50e6a1ac435b86b50d8a1b4c375874f00da2e2c11d85110a6e05262b98c0a80db0334000834d0626145c115822f04de0cd419b826b0a6e090c120806d0b02160c3368149056a0612005c00b08162bea005c03509d61cd435a874f0d621b4c362840b00162bdc5c08c2904762c545968511074e3e64593400b86261b541158229096a002c13746d5847e0002021c1df168a010c36a46e394ba297c23089748dab102c5768b3f05362d5a2ccc33313d10b9e221839c80872b142cc8043167a000415982d106b20d6c1ab8b41054a0a9c1738b5106fa035c2c583eb0daa291459c46d5807a0004327819506b60d5c0e98b8100ea1154014816d041a0d8407d805113590b9e00082b30b0a033c13686d50dc608341b082e68b332d5c1508598808716640218b3d00020acc5ab897307e22d424b9cae90b16035c1f58b5f02da110c5a682a1074e2d041ac835b06ae25cc525832d148d010e2e48043167a2bfc5abc40916c52bfe6148b3900020acc1ac835b06ae0a845a08a4586260d845224ae988062d5a0efcf8303be2ba45a28b5115fe2d8c1478faa95ff077c7c18ae916ea2d12574c28b04fe2ba46238aff177d311e57482850516311c5668bdb1f4630e45c54c47882a2afc5828fa318722bda574c27f050a0a345748bef17aa3e8c61c8b9c97ff1af40f74b1b8bb6173c7794aff882a2bfa0efcf8303be13ac2748bff182e0a3c1fa8b088e6b1cd40ee4401803e004c04e41df83be10046238f831635311e20581de8e6b081c00041df83be302a200c73509960a041438401159a2efc11d8b8b17b630e6000835d06ae30ae11f836113852fce10381dc88030a3c7c1840097a308fc132423b86b20d7411d440188120fc462941df8002082c200803517e60a3c14081df0d661a1c00084fb17a12fce2008f8317e62c6e1f88b1a97e7102c200c0010416076c56686b10d661af43438bf3182215cc00084fb0416075c0f486590c8e0d5c2858401182e0a241418bdb177e15e4111836113612fce6148b8b000213ec105823f03de01145f94c2986b20d74290823a88033e0c5ff85cf177e0a042008b089847007c13e4c1d83b63a6429c4be18ae6142a5d6c4f90a19248612d826312412dee16a88aa844f3e1c0ee40e382da0282000c22701c60002532c2dd05c62742273c4c30a99038e10e8f7e8003000407184df09ba2d12071cc0b09d62d72000c22701c6000460584e714c92d2e4c78257132929961ad835d0096080c25c84c51f1a10242018c6b16f63162000c22701c6191c32a80011696176c27685a714c92d2e273822692831a1c6704001844e00044a08b4b17592f465b58ce09697038c00080351f4e0774359868706b60d747cf804b040612e42618b4b0a192eb61138fa703b61acc3438bf309f239da5c8c2af0e6a0a9a5a5c56d0a912996113835b06ba29942a64941844e00047d38941161f1d2c35d81da928325045f984f90a1a089c0718c1709da15b42a4835b06ba29962618f9c9283089c00080e3006a077435c86b70dfa1bac1bf894118563e6c5c88a65161e0a3c1508c29175a2f84611831308f211dc19b4a6589da0ffc2088c1d1846162c5bd494189f2143411380e30ada0d6c1ae804b0406) (ReplayFast.packedGroup 6 0x3b34102818f02e20aa45248b1f0afa121c26d897b0bfe16743ab89411619063e3268645093a063c0cb849f091a02843148075160e0db41938ef2869b023c049816d093a127c2444093800a2af4568408f8c9a1914047809315f6024c047834d05460ddc6398c670c122d5a1bbc3770c06181c59b437798c2181414e8be8869b024c04786570c8a15e4574865305460a5c2ed834d0ae631cc5e985cf14390d361bb849d093e2ac41a68ab686ef31846338bcd0ae6173c55d434d88ba2a1a049c08f000a2ba432686450942127c2518ac312f62cc459284d901262cd431586031d5e2c641bb8515075621844318a8b087a2c7c7598afd0afe12dc3a789f88127023c0028ac3164a2cc4251849f1d5e2c641d5864d0c8a127414f863108bd023e002864d031e065c24f808f15862c9401f89611632024c146829f15fa0c940bb8b070142297403a8b1f15f210f418989e281270014047849f1586258458c83771d9a08145928ae912f613bc3228653166a136c049828505222bf458185db039a15fc2e7834d0692152c1c6854c869b173c24e8ef4812700140478b35158600fc592864d031e065c0bb8b07014201d457c8327069a024c57e408f8546191414e864d0c5e0e2c047849d093e117a1c5c08f15d2191432982a3052e319c2ed8bcd0b9e27fa047c29d09de2ba4326864507160ddc0478adf16562cb476682a305160a5c102862f18ce2ecc5e6854b0a9a136c2bf85cf071b15b42888f4f0a15023e151829d0c9a1914317838b074a13bc2a68521011d0e2e523829d15d21934322849d0ca6127c61b8be505460a5c3178c430bb62f1430385cf15721174559434d966a2ba43268645031e065c329828504fe05dc583832716060db458d40938c9a191424e818f032e127c1958607062605dc31786e2811f0a740cb864d064e2ba43228653171e30245ef82a305160a5c60d85db0c5e2eac5e086070626173c5304005800a291c047809306232cd42048b0c812700140478ae9071a024c5768af90a2e13641ee8b0c8127023c0498a5d163d024e04783ef1649023e1c68093000a2ba4047831116b6100c5a4431195da2cec28b84d907ba2d22047cae9071a13640028aed093e128c1c98a5f0716023c5c78b3d1806072c28b83790e761dcc381823d073a0e6c00c84c317ee106474f8b73043a07fa047c00514be2bb404783f11729023e574838d09b200bc1da800507260dfc37d874f0dfe1a5c37c86c506e60e2c22c86450926194c24f81cb00d2145c15183ad069a023c3b88f950a721abc2ec83510622296c0968331034615bc2b884f702a61aa43b6438b896a0e2c26c83dd805e0ed43b885ff16090e2e52f838b18050e4e5768393171e100c5cc439395d22bb41ee857b157e13a4151839318cd0f761ee8ae909b219343228653054618ac2ec853d0a0a2ce459545058a0a1024633453d8a2e072c26c8b3d1812306c1db860311163a52282c3b5005e0dcc28b81cb096e3a54349847b1f2913a6274840f07fa3112274c517039613646018b3d18120de41db86030afa3a521eecae90b9a0f741518c6687bb2ba457682a307250eb628b81cb09b20dcc1bf86f90df61abc3a785050a710e4e1db84d918362e84017837f0a2e1bec3a78f98871b0014598809316c22bfc6288c1507fa2d021c5c5850afa2eac1478c1a8127001452386570c8a15e45748215093a128425183d900c2017c046c99d133610bc47e400595d2127424f83ad011a0014016838b03c21ae434a838d187e122403581471512024a1c6cae909be00b40f08b33075e1454035853c87172ba40f086b90dfa00b426f8a5f093a127c58a8489028e0e2c3658c3107fa310a1c5c1e10d6200b426f81c7093e128c5fe8c03167a306c1bb806b0afa1abc274838d0716280a003c6bb03c100161d6808d162600bc0028b5f16a10016574802f14be305460184d9005e001c001800517fa2cf428a83af1f321d3438086af07ba0e4a59bc29d17d92c4e3228b130b2e0234574818f0ca62cdc5af83a9169e0a741b78be5052e2f142ed8b4c96bf19140c78b49053a0dbc14e8bdf0b2e2ba43228653052e176c5e08b4d86c2173c4f94b378c8a2ba458985970ca617342ec89fe962702341d686570c8a063c5898579162a310c5b38c1b16be0a741d4836f13d60a5c1b08bd896270eb40468b37169a2c4c58a8c4296bf2d9c5abc29d17e12c4e5a883a916252d4658a8c1a96272ba426e86cb0dfe1a5c5894b4d96c22d061518c72966f023457486570c8a14bc2bc8b3714be2d342b98b40969b2d541518c569683128424f8a0d07b6284259bc3ad011a297c59b8c3107fa2ff259bcae909b214541d78b370d2e1d447cc4b37875e01ac24e849f0126051c244453d893a127c35c86b50d2a1d3c049853d028e17fc2454b3394be30c41f88bfc9627127424f84a309120f640a380c101292a261d48c1493d3148411c46cb87520dfa29ac6cb06fd02361d68b19161a00bc57484dd07520dfc37d874f0dfe1a5c0358085093a127c2518489090e27a40a385ff1662023428a8b370a6927e62b98534875b02140c7819713f22ccc5928b1902ea0eb24bdc4f916250eb61d68b3515d2191424e86530bb21734544897b08c22a3a544c49f15111c7e38f83bc967b13e45fb4b33966627e459e840518352cf62018b329673)))) (q (q (ReplayFast.packedGroup 6 0x17842e989f284870794328864309e2176c325862d06d6090c1b983270d1a25644d0468d841e08646c843278c9612fc34b8327027e04ec01d868c86e719141b9850704be27ca1b9c99513460cbc4c942439c66379c2e7821913410336121837301991b2e65a83a719610dce2b984bb13fa079427983730b561bfa364c6c91ade0ebc64346c9876a0e9c64443739aca0ed41d38c850ed6359a15dc3a91971033612180cd0d95065e03a809c819b07946b98d6b097a192c17d829b0b560a0c6788d53019a0c940a1813702760fac2478cea819b03340e6803306e612ec10f8d4b057635ec6bb8045032e32341d486899402278419789ea832f1cec1ee80671a9e1a2436481968d97090c0f284f28d5f3b141ec43a39ca6398c1d48ce4857712ec25c83c11d1215ac497839e84870e8c3578573133e083c4fe84bb0d960aec25d85ab0c861bec3228d45074e090c6a342bb8c96195c321862d143619143028d4d05761a52365c4bb0972350c78d85691aca0ed41d38c851d52359a357c3a30d5e35ac3258643041e1b2c6a547af80ea1cea3d6c1370ee70a0c19246af8c96190c13586ae8e77031c35cc0370139090e32583c104860e7a357c3a31ad6192c32189a30d5e1cec4c9832505060e8c27946a9836e05ca1d1c64b0c8613c431683a30ae61aa43ab89fd1436191410786050e56367c1da86b9192d1aa635483a28ee300ec3b6c0751d191aa62b984bb13fa267c10786a91b2a0e9c1da8d970ed63242354c80d13fa0a5c34b872b0bc613c426b84b90eda38846db8dc10afe3c6c3548e15047a32c427c87728edb13c425d83a7076a1db4354841518ed1aa632586570c861aa23b6ccbb1c521dae1e08ea88db304dc37143a38c96190c278862d09761b643ab820f0ed627f4322872b1b3a1ae464a83a904fe0e8c6d2476b8c96190c278862d0db21d5c10782970ed636b467c84151b391dae325864309e218b43ab825f0a0e194439586530bb227ca3abc64b0c86268c39d89930dc61abe4d1873b1326061c09b836f0d5d1cee1978331132a3c5c4ad46d9852e13c470f8e33082a3472365c6cb0db21694316472b897609fc34a46ff8c96190c3228a1b05f60a0c4f88325066604dc4b546fb8c86191414186948d2f12ec25c86968dc709fc19246d9897612e40258f1b066e091434a8d531a9e0c4c4f2850713cd1b2e25d84b90c86012c78d8337048a1a546a98d4f0c8a194c189825f13bd1ae6325803f04fe0c8c1928075026e3a72357c9a312b60ccc4ca46ad84ba27c2354c57b018e0bb4776464594362794322832f1e2e27c21d1c64b04860c8c1928237028615a41d14697848a07fc00c82368d2b192c1918325048a01f411b42bb857615ea329c36f1e2e191413081c1113622b419888be8c9b061c192464592d63a8c50d4603825201922f1c4bd09720aec19b801b04f916762728c1c8483161412042b5805e0ad22bec1a71cd115ee7bf876a89ef13dc3bd44939296124a2b8c02d03b915661ac85e2888302e473840ad815a1562098c131088110fe232843e8a0b13ac282456f8d023a9218ac331062915860dd8ee08397072c395417d86ae05f229ec6771da5141601a837e89ef094c3e844e98fde136e12887d0896f15cc4cf44b580d2145c11644a78b8e3d7a251c47519ad127e03a80711cf1032600f8013019205a404d43a38a460e8a105c4fb03dd0826000820b04122f3a24ec7ad0f5e1352249c94f12aa253c2158aa888bf158426a445d83863d9221ec07f08920e821eec07504710eb6321864b0c550dde33885d8869b19f44d6409383720db2047c263117100161c98093000a023c56283930126297c047849d093e0d341f884031889063e1318a6c811f0e4c1bb808f0126063c5a48a5f1806106460a86570c8a127425083ad0af215cc553843512990eb632284a10ca6049c2f08bc10ba6085c03189ba87270e4c205840d18350e4e1fa8a5d0816300a1c6c3410c5d0dde5fb83770126297c1f88c20871708741bcc03b01450dde2058bf6869b05b42444311843e3b7a136c4cb097a15320cbc1cb047e1caa0c7c093011e297c0c78b55162a2d241fb8b5a831f063c049829b15ed063e0498a5f031e300c0c78197000a2b445e08bf7093e25845fe8ae9162a302421e84a1093e174c20c8aa4831f063c57484df0126297c002849f006a2af40ee89610d721bf41bf8b1507e231141d28c30832f0a6c049418f842a2ba2049c08f000a2ba45618af101262cc418884df161a00d40c786ff0d76129a0c7c49f12c22c641bf83a5162a2c92049c08f15e200145618ae9161a127c25180931d5e2c62049c4df006a0e9c1bf86ff0d763a5a047c34d15d2023c049818f032e2cc458684dd14ba2c7c4bd849f09463abc58c851506f213c4146829915fa2c0c0e68585019e1ab436c826d1d620acc10e8af4832f2c3426e8a5d163e0de4278897b1d9a188c14682050a96153457e856d0a2207342c28f4f0a19063e1a68093031e065c59882211d99065e297834d0946024c24f8b351d5e2c640c78ae90c8a194c2ec85cd0522065a0c7cae9069a024c04786450ca6176c59a8b030b9e1274250849f09463abc58c818f1662065c0b8809f161a0e9c02f8a82832f2cc459a864d0c8a127c2518b070c5a18145508ab307122a4a0c7cb351606173c01f849d093e) (q (ReplayFast.packedGroup 6 0x2ab62178aac86330c64155499b843208346a4495586e20f62445c07701391b6e36d82488de735cc64683a91af51b6e05a809c8653050c1944669813a02d44aa42438ae634fa048c0910656090c4cd86f31116018403182231176246433489f106e2284c4fc85ce8cd306a412b89cb03e2276416a89f9143219a436d83e095670a24279488b8c86267c55987ad117627e44458a189567267c4f8825d117627e45594abb8c8619442f04ab986720d141a182e913ca286c4b589d906a204b42f4865f030b16c408181849567017c50c8ab312312ade08f83cb0ad52ace21c8ab187a6284a554c8b904c22672552caa504aa098445447099212095447e41ef9ce607ba361c6c30e123a7a552c89d04b6263a545c3af0779266e32186f313360dc47528189037a2a2a550c88f04b62422549c90908722722545c9f90ca2292621284928947223c486891d11e6245c2f484a293371bcc1218a4913352a26322805d121e09644844a87894e283a52dca5b13e52a0e12c89c48db71b6c1b14a4993f2088c524806100c6191439e894f03e22992530c5d11b05297616b890a94b709644e64a499ac215cc6af499b8de6195c4fc899b148f017c4ef49f98c8619442d485dc8de7024412186f293371dac32b899b04be10e44f1c3d31339266e32b897b88720f4c4f746f3852a13ca329c31b0471090e12186f30ca60242430c4391425194e27886430ca20794148829d133e176c50c886112f5090e37980910ca6090c3218ea5037a06243d684f10ca2176c0f2829d050a252c165897b133626b6447826111f9266e16e82e5132125ee7088df30d27105468842438ca6090c379809112f613c432886430bb60794142876b018e1a4c4d689df1e3e266c16d82d713291a4e6f986931955277e47e825f121d26b617182e51329266e4e8825f132125ee0f2865692c3019c1cf495580ea09224a7c90f04c6223a4a5cf5d117925064a0825904be263a4a0c99504aa270a379c243012215cc32981e50de50f860f481f107c11bce27886510c86176c50c899f111622ec379892f80be2462379c4f10ca2190c2ed8a19133e086444588bb0f5a27c4334820f065606ac1b186f30dba07b44ec82850e6222d62188a0c9117190c12e89f106e23a9450981bd0ee710e448c42438122090c3b9486185c20b944f8874112311dce2788e6b1cea0a7420a8d3a8487090c32984f10ca2190c2ed89591431090e27886430ca2194c2ed82430f5a13c40f287728f5b0704752477392b21dae4f9825f1341090e27881e504851d5e2b483d88e7b27cc395c2631179090e32886430bb6090c4d0865706e23a944ce81bd087223f2371c8bd0db3096c4e6465385220242322c64504b6096445746459386098c454417182e2027a300c9f50bc7098c45f424384c2141c45e40cd8c8619442ec40918c860334121809106d618042f189f11ad20d846af45e39ad2190c048836b0c96357c1b085e304d627d22f1cd5f06c2190c1b585e28c03190c1b5864b0ca213c431685db0c0227c450d8a190c8a0d843028e108c8b379417081e5133d1806321836b0c02079436c46018a66079434640918c96190c04884f11ad2180432289f106de3c5c0c3896b0ca61dcc751464589e235a432286538b56286a322c64b0c8617fc19986450f5a25aa300c0910c021b8c2788d710b56194c64546e3812218042788d7109761dac6bc83a70b562802360c26111351a4e1da868c8c03180417d8601040a13c46b48533043e35246ba804509fa1bfc64586c101821a4c4f546c189fa011429986e3115e1a4e12c833303de000c34986c08dff031c37dc6e31161180629986430ca21a34762836f037a06240e08425011a098444788b9085e22d204aca1d123a10e450b40918c0213ca001c09500060242377c28102e51b8e13189ea8db3268c326825f1d7627d232bc657115e097c44e4697911e1a5621c88b88d1b27ac12f89968caf098413189948c03192c321862d03ca1802329c3b51401180614b864b0c86194c30086570eae097c50d864506661b644b546578d1a38c2329c64b0c860dbc0c386570eae1b8c32946578cae38c2346cd1b082a387232bce1d052e105468d464d9346098445f460193e227d42f1c53313d5090e0668e2f0bc6090c321836b1c1e0d8432886430bb625644f945e389e23602121c0cd048607946c04243819a38bc1218d808b9f10e450c4327887222f2121c64b0c8618b41218a1b0c8a09fc1928187026e0dbc4b5833313e1090e3ab8e750c96190c12f825504c2090c13f832706de19343294327938622bc2b480b30492031c67189eb0a7e0ea473042438eae190c34b872b1b76178c32989df06263772066c0cd048615cc321836b13e20c9c27885cf1aae195c111804b0972192c32185ab0c02286c3228203066609147b5896a8caf13c4321836b13e2173c6ab864b0cae267c1078d410af6180625d86430b56191413886948b9f13c410c899f044616a450c82d705c624644ec805d03e2172e45d837384ae272a193c5730c860dac4f8864b0aa2194431685db1436286419383610c8a18141998d6312d607947b5899f0d2e083c6c943278ae60c9c4cf81e51ada173c6ab43278cca0d3c2b9821904ba2ef46f488bb0b96180402f873d12321bbc0d587368487190c066836b0ca2090c6b58d6106c2) (ReplayFast.packedGroup 6 0x80c16582890aea13ca0d0c0910abe068434fc1a9035a15ae4578251115106b644e81a99696097412989c2822f045c16741a181221bec1e8855f0db606842b581a9035a16a439941a98122157c21c869e8343068447e889d131e06a438d89a283430d140d0471b92b6265c044899d015225c479546fb8aea024236dc3431e751a7e45c8253139115ae4478253121106b64d088bd04a62732048c6430ad6128c04881ad123102462b586430122128e17e8740812306b42b5864301221eb408f82fb0e1102460d6856b012214bc32189ad05f60dac1b8832b06720d141a184a2835b02442a5856b035a3b1434f8090835b06b450981ad012213b42b587330b9d06b604884ed0ad61ccc36d86430e361bec0d64751942a0b744eb41ad929606b44ce47338c86194417f85da8e371b6c2b580910c861c6c37dc2fb0df51c6e21c894a8d2b3c141c041ad84c21a520d4c1ad0352228a38bc42f13751bee1b583450a951b6e048856b0d873dbc2a546b59172096c4e4469f8c52117234cc6c30af915ae2b586990cae24bc34c865707a6024427686430ca217642b5869d8b9e284a34cc56b012213b4321865100c624642ec863c8ad7024427686430ca215ac34c869d0ad6195c02f89df04be1a7c21c899c8d3f15ac1e986568d3b15ac32b809109da190c328805f13be25ec34cc5d90ed515ae04884ed0c8619442ec80610e7a018c21b894e8aaf04441f5455188721cf229cc1f105d6088a289c455089e04f476b41598cde056226bc47f08a90f8632288bb06e70dcc4f843bf8aae25044f8825113950d8e17d87ac830b39ec08c4091898202440308184848b14fc115c84d195a328c1d38ca4835f27bc12c89c88123061404881af06c622ec03189190c8608ac2b489cb04ae02a44f882fb06e20dac7528a13037225ac122808913f909160d480c30d3a1ccc7958345143508ae03189190352075c25d84d70972190c2a886510ad6281c11e80ab0a2608ac11185e114320f8421c86df14261a7c38e82451516030a115c0ab040a135c2a8821f04560efc06185710d6a1acc3a78687175a143425984fb0a720ed46cc43bf8d321c5c1df8669961e2eb2289c0631232081426b86430ca2144c36d821f0bc218f621b8a188a2700d40168cc6877b045c1664245840a08f4334849b0c861544328824503e2087c4ec837106a627c437d85710d6a1d3c29d85390cca145428983bd0e3618f42d885e114311bee10f82051932326c16b8f8e86c7190c1b181d70972194437d856900aa1d44111836b1d4a080c0c482cb03ae2aca3a8c6430b6615a418486e3078e1d16549825b0d2d08ae26b822b0ae21ac435e8745076a089a3a2cd9b0afa38da115c4d7192633343a2822b0af91bee1b182fb12a914c617d837086c719142b4823d040a135c298802d03ba1ac436283630ae612d437d83af076a38fc29f8db886c7081429884d7005a0774359868700c6253c1b186db83ba1acc34386b10d0a1b6c3a88da908563a7a3a8c4f9086e143a36dce591c72368427d875086c7018c4a78205043e0d8c7078df512c237ea298c063129e19142b4823d040a12ec26b89e30ae61d1466286b1044e1b1429883a70db6335429f8c9a93c7135c6718cc7006a07743598ccf0d0e258627c8751886e33823a2c1dd0ae200d466246ff97fe1ac236dc4b5039608b44b08cd48c03098c45841af835e190c4cc809e835f061430081af13e119a628b87450a7106be45d8257139615a450380ab035e0214321855101861a6438b83bd013e0f644f189fc8c0319142b48669013e0f6408086ff0a661802334c64500c600dc36d86690c8a087c12283631b691b6e3228037044a1d4436d4227806a089a3a8c063129e190c328821f0bc21d3621b873c86c719140f88363129e0b744fc873c8e8b1d343a886c50d761d140ee49e387123a2c2408a1092e3385c061457d89fa25c21b1c9d104c622aa0c2c18506c615f2406c6430e6f0bfc3d6457d830a15f449783d30deb10d450946dd834a0ccc39b457d830a15f412f805f121e0f4c326c43513dd15f60c289e3086a291a2abc941133d0d8e25d84b9156d09ae2e78918838f0d344b6417f886628620acc6f506c5055e0ab817f02b10686325864304d5061604881850cae071c32181a106d60dc47528a13037225ac19588bb101a0ce41a289e51436155c79541a1830a22ec3568569140e02ac24d86570aa22b0c4b581a305fa0bfc48c8a19157210e47628a12830b06143568569047a195c321826115861b0436e836b06e23a9445c81a106560ce41a288ad0c9a04b42f484751e563c3c396872f0dca1a8c18b8eb90af91b7613088b30936081c2a886dc8e7f116422e46dd85fa0bfc17489ad129622ac33383530b6210e40f688b90dba3b1439f8339068a22b42f4864c9587195c321899986863c5a0c2c6570c8606141b583711d4a06e419586ad047a195c19c8345133e1b0444e899d1326193423a8f2b025a17a43968ebf19ae1b9475c8316830b2b0c562865705fa0bfc1748339068a267c35685690aa21b0444e89990c9a264c47e89a11322068c24d80ab0cc20d4409685e903092b1656183430cad2b0e32b86431d8a0dbc0de82ff157f267447e8abd88722682552c4751e563aac0ac46c18d82256a356caa5133e22ec12989ca8caf195c4cf86ad1175))) (q (ReplayFast.packedGroup 6 0x240a38bc4390e2d28be4ca89a105ae2642516c99511fa0b8c4d04a2587ea101c732414182821b4a16dc2e105b62742508c2291e4a14124fcc2af109e0a9a26ec4e309ba36024b8c4df09ca13ac7274957807a249a4a9c5a706ed25364a68e5307e6391a4a6c3f10812399a2cac2830c5903862ca80e08e4f1c9c48749398e4e297448d4327864e27fa49bc32d13c1214606d83e682ff05fc428492f9a620ff4692492b83ca1522113c4eb044d05fe49582e302fd213e06a80fa8f47213c21c87a292530bac3718ada8e7b3bbc39e8cec8dd33cac3748316827b04f449b485190a21eda490c52307820e6a463c1b112411d7621688c682f332fc0bc875d076e0ecc72046ef8dde380a490c08908e63a82478c47b1dfd23be299860c91bb062425648d18b460ab2460c8d1118123662408f0a91a3234413188d88d4b1a9406140e181c20faa468c8dd1499233e44988910872225a460c8cf1182234246ec25b143d236612b8a249183096446048d7946e095c53448c791ba235c4634897912e236246ec8dd04b6095c5374897912e098c49448dd945a098c51d48d991b223ba46bc8d704b223a244bca7304ae28fa449c893112e29dc12b8a42912f39bc519489391ba23c2448c8971242224c12c88909253096c51748979272225c12b892891b3232412c88d891bb39bc46e492b82fe0b5c3cf485190a20b5441c46ef826e1bbc192488789da1512416c887109e0964416492781ae03ea492c925125624bc493842d129924ae4928971155a24aa492c953125e249c216893504b22492497c439086224ba4a9c971125610bc51e493789221152495c95712760964495492792a624dc12c8926931b291c4c6492f925e28e24efc1a715492776291839e92e32ad453a8259148124be553825914d920c60398071033d149629282368fcb01f40cf40a182b602823d2c01f01f51da64b883808e6f0bec1b546fb8a4a08d2360c01901723c9a1b9c55f0ac50b761a28ec482ff1e9416e883081231b044b5408f8ed228443b486430ca217840bf87690aba156c04780910c86194439b86fb06e51cde17f876886e71f94532417f8ed228440bf8769011e190c39b83be82ff1da40bf808f0d5a22ec55d830906e51da649780630ed124be4ee892f011e0f5434f49dd925e1da40bf808f077e0dcc02e88ba8e671ccc458494b85fa0dc23f2c7e509aa13a43f047e58fca09443e94941937e095c455492f92821da63b4817f123220361e881ae8ed306bc0bf843707a228623a6c23f1389193649789c48bd7126c09885eb0c991cf609f82368e371c6c4474725835a27ca2b2c18706dd054e23d8152835f252c4fc417f82fe023c0d7856d15120efa0bfc08f02fe06bc32187ad05f60bf4384445f8b4e17720d7c08f0ada117c1df8a11035d117e0d7880d02fd06be047845f14b6023c21c8565035d117e22f856587a605fa22fc64302fe1eb4047856505f6117a2b2c64302fe1eb404782fb0872159237ac51b0a8d1b8e0e881d505911ad6325864315c910fe24c843f0bce193639287688acb267412a89c88ac7146c2a4445f939a09544d0430d8aca117a0bfc08f0c8615b435686450b662a840bf874d086a1ad20bfc08f0c8615b435686450b662a8421b86e2811f05fc047855f0c9a0c3432880911016203c39e430d8abe023c3288a19061a24647a2842914190c362af808f0c7905fe2af808f0c9a05fc2b1830d1231158e047855f0de905fe2af817f1425023e04783d30ac50aee71382bb1c3d258669983f11a511cf60588cd28acf0b544ee45638c9a023c39e874d0ac6159c048865112c202c618185a101611d360e18e3c8e7b023c1e9864d0e7a1d34031894e8e9b1cf43a649bb826e25d22a8c2eb0aa11cf604785310c9915460f88a92811f154432689df13de018404745518c9a02442a8873d061a158c2b38a8b13750c361868aba952709d4164473d93be193403084330e792a2e3218651060616842ed496192c2098c532c7ef0fe213522a8c55114221932523c37d083d28461818aba8aa3277c32680610aa11c9e5328fa085e30bc47a981f10e4d277e32689df06122aea4efc9df0c9a190c2d989f9923610d450a49e385f60d141b549df8c9a190c2d9894a93771e6c3ce84d4902f204c40b84d49013201c40484d4935b09d416546fb8b421762326c55f0df6195c02f855f0df6195c1e9855f0c9a1bd448c464d935a1bec4ef825f0c9926b64ce843511f925ee67b820719dd1bee08f86fa929710dc21989168df7250437d837105fe157c2b58437129525863be877b09a9255619c836a8df7157c37d855f086a252e4d689188df72aa4509456b929628620d6c8bd04ae27320d4c6fb117106861e889ee81230684048855f12aa08140d483d50ad5068604883d512aa0684048855f00c606b24aac1a11283190c251492f84a622c22abc4250aae107a451c079046d1c66098871901591d9e2f3812f02a7182c3b38152909b07a411141a183420f5404844f393f60c9e21c8910834302441e884f3117213cc44781a1109a0c9a279c4f3012206842af86fb0e3610e4048855f1146095c42689f291472734426c30313f11dae2418f0a8e6727ac12b89c48e37242412b890e8df727bc12b89c882fb0bec0be44f3812206842af84b90c8619440f282fb06d63a9411181890096) (q (ReplayFast.packedGroup 6 0x373c26c8dc7049a372c1f98dd10ae607845d68d5104321b1a173c3b51b9e09346e583f31ba20ebc6e484c30a5636bc1738d851e3608f425a86c50d620fd468082a303c23542173c3b505ce373a1d0c3b51b9e371c1268dcb083213e41db8dcd075e3724224807f087a19b41ce84c31b5e0eec1ba870b0d9a12d411e8f1b03fd09361da8dcf000e000c5d583b71b9a0ebc6e4844315ee036c1268191087a132c1f684a70ec607fa126c3b5075e37241db8dcd1756000c003844315ee036c0cf8047049a0e841cd80110796019408683e6849b0ed4001800717560ebc6e483b71b9a110c57b80db1b9e130c26583ed094e3b7c0ffc2e71b09001e1da818b00060ebc6e48dcf09b215cc1738d850a1a0f541e4853f1d06001c29f804b0316062412681ff098614041cf82cb0022180a286c3b51b9e0b9c6c2857309b20edc6e683af1b921adc003c2051b9e371c5d6821d0e96001c6a842e7876a15cc26c83b71b9a0ebc6e4820f09f614343a186c50d0a2b7c6d7808105ce371a35bc4ab0312000c02580cb1b8e0f6435b84431b96108420c88e91372022412e8987037229ba35bc18b031219b435b824d1cfa00440ff80650a0204a416542e79d3e2c8420c83bb05ce372a363c2991b79099e36386cf04cd1afe27880a28a17083c2b984fb09b22b7c11f86c70d7e1a1c36781c90a160b5c5e846b787421adc57cc66d1cfa0e7257bc07b07860e7257ac4191b8d111e2238a3895e30fcc6e84aed8b16110c1f54ae983e2093a572c3071e390556096833102a90c2e33e830a95bf08fc25a4adb88863e12568c4cb07d512862508f3c8e6f0ce439b4acd8b1e09f2562c4ed0a9129b601c8a6c82070d4c08186aa95871a041b548ef8cc223ba55cc2e906d12ade17d83688fcb06440b94233846601e43f249618b4e177a4a0c2f50f5316f42f047a78f521e9c01441db89be076a3d2c51f074106160c2819e8e4f1e9415346ff81c23e1415344b389661c9a322c4eb09be37ca2e5c3f108123372045c02d1d223e4c045459d899a12fc2a242e393d627fc17189108b2b19e417b85e084e709cc16345118c960c9211dcf4702e506b64968578800700040018bbf041a1bfc608835d0a22165411d81ad131d16561ac8e891f462fe41d78acc8a23000c5df8001041a1bfc32c8997035a16747bb8510835b1bfc0018bbf0b2a06b41ad835d137e0b5402e89088b3b1bfc0018bbf0b2a06b41ad825913b2017416a8918835b19641ae83570c8a06b47bb85ca8b2b00041ac835b06ba0d5c4e189d104760acc11a8233174e132c61141ad86b60d740d682d7128114461ad83570293274c4f582d713fd000e1ac86ff182216547448fa3159a2fe41d789610292000c5ed825104b20d7411a8511052216745a241498dfe30440a483570dfe1964323857913e1000e12c825713c20cb4197800292c31bfc60885951f462b341ac8e8917f20ebc1ae89c48b2b1bfc5c5823b0b2a2f6c149859517b630441488b451d72002a2cac35d06b227041ab89c30c9e191c195832f0626273c2ca8ba68dff0d640c6819506ba0d5c37f832b1f362e2c11d8c39138627045df8313065a2e9c4af853b850214ec0ef493989f6143237fcbdb1f3608ec000835b06ba26fc49c8291177e0a1437f493997b624e400081e904460a5460b8293081a2c2249cc0011816083c7cd823b06ba263a37fc2b3174d12ce1af89388963258420583f51c8d12be03484b3096212bc0f7c1ef045912ce0ee86ff0d6212cc362822c8dff1bfc0ee4ab58d0215e2559c1891d492ab62dd841e95530a8414a812a954b0bec7634aa185121cc2549c08914f52a2e23f8e7e95130a341924a778e6203843ad48f183820da20a1c1430bf60c92185c30b037a0db2461cc4f07fe304a2fcc3330bf11e9626084d30b5917e623d8f5111e117d60a188c2804b17d42fc84d4802b005401280fa8e1b00443d245198a66304a1c2c02f00d61c341bf406f8936125c0378519070929d600d80fa94d300f4534406b8936125c03545f782da17da539c49b092e14541c74391893612647cb406b80d60e42536c0d7005129a60b58ea694cb19dc1b54a5d89d62fca0d9c67b1dd505660d9815894b7167c2d2830c94a70d6c2de865a8cdb02043364a4d869218ca18ec31d1ec516262af8e810b12092a353c12d062e1a9c7ba4a438a7e26c41cf4a418b22163432d45bf8b7e196c2c88422936302d473c4589816a08e22c3c5890b0e196a4d4c0f101f23c422dcc5b90b6e13524d3c67d05fe01223d6c67d0f59117e33b82ff08bd0e661cc83c48a7702140b940038a763cfc00148a58b761092450c33d1ed5227e44f89a9114a095c4d8489f9142098c12c889e9143269c12d88a0947f19ec2564a3d9ef600a4788804b049d28ee10382131b1d28e6293839a946f192c31f8578946718fc32485d8800b001457446a983163a022c0c5810d5212424f1c97714a60cc453542b589c60ad226ec4eb09b9255e0b6895689af17c426b49ad8cee278a2b8c5c1135915462e0855089cb13942b8476b8be21daa1dec5c707791c7e24d871e81ff040c07f49bd80763b5248ac427086a24524dbc87307b621ea49bc5230735241e4f5893712cd2416091819e920726f44db843112091d863b08f0d08160fc469a44ff84fe0b3a0fec4ff03f91c5e38b8907085a) (ReplayFast.packedGroup 6 0x10dc3d94131948e16bc1be875b16422c7c3208421031205fc07e877d056e1b7c376819906f619441e281910c92115c22c84d1097e1c7c3cc85ad091e10dc3d887b90f5604c42cd83890dde1e823cccb1f086e1e06013801d0046005c3d3477d86fa2c7c590875b0f3e20e421c883507a20f4c41b878104c6096c081881c82ff0b440bf471f86fa10840cc837b148e19441e281910c92115c07e8b1f16421d6c013801d0046005c3b487b10f3e1edc3d5835308661ecc1e8810107a61ed43cb87a70eee154c0978389034602ac38f476986fa10840cc837b148e19441e281910c92115c58f8b21004e005c21b843510fa21ac441810107a603ec3e6885f0f2603ac044838918f51aa61be8dd90832374a352c37d15ea372a2ffc37d0bfe0fc420586a505420a2468146a58bfe10241f8837d0ec20a1c6ec45ff86fa17fc3b0828706fa2bc46e545ff86fa0a841448d0107ea372a1efc5bd059104de09b832086db126424b83de82af055c0d186a482ff0db40bf45b38bea123a257c02d095d16560478ee68b1319f41b5456f8b7a16522b2c1031041077627581dc885b15542a98347904202f442942f18c9218fc2ee42b18c9218b2081c103023e1fc20cec47f0e69040e3f8810305e20ac400e84c7068e1b6c0ce82010f763a04216818b0f2e0bf42b7419d8d02157c01184cd05f61cdc0ce856e885b046c1028ee8868f15943df877d0686269c08d82b1003a131c1be8ec51d963c5c17d864104022c0c2118347085a10e4444442d84c21f6421687dc8acb1df43df83430b121ed476582fb04c21e62178c1030fe21df42b2837d0b661d6c17882e90bfe1aa43e58873134e10c444446a984c21b1c3dd45ff85d2008c266855f158615bc19c819d831606722d9c7c103720d0c76582fb0faa098479c88368acb1fc408185650f821e7c2c4c34305fa3b2a2b2c7f105d20bc4081877d0aca1e5c3dd81bd0ade09843e545658aca1fc21b7c2c3040105160dc8e3c82071fc40a2836f0efa068c05e84d1097e1334263837d0ffa206c24d80ab0b120bc43f483530a622024795872d0e7217fc081868f0f3a03f408285b31002190421145ff86f60df4097812d100a17d43f645898efa11642c480890ff116263e980bd0ffa02ac40d81a309a212fc26684c704c2203c1e888090cc61da21b7c7f1048e26b433b801d098e0d14174836f0402062c047824e8acb06e41a18ab8848f0d1453241458fe2091c0a2434791061ecc2188870866f06e41a38ed8848f3a1425f8023099a005c1bd809d0a9a2cda0a2c7f10046005c04d814484730bfc763419d847239e20a2cb3b0bfe12fc2668b410e6a152433b801d098e2cf40a2833b0aca2b0c79c83370d510516013801d004613342638589047205141008e83031606740cc8ea50586091a59ec023099a17cc30c8239167a3ce239ac37b06fa1cd25a0c4bf099a153259dc37b166d17fe1bd85ff167612fc26689ad0a992cf60c58e82967705e442e8b398d023c622ffc5ff0ada12fc26685491671159633b833b0aca33b259cc37b02f226b443145ff8ada12fc266837b0bfe151c59bc1790ff12cce23d846d0f912cc611286e8965b1204379460d8662183205ec56906f602f41e24b2b832206240bb4b25824e177a590c5bb148d2c7e1be8b1b821a1082379c13908a118d605e8634835b12e426281ac8b2316441f2431986320aba364c6c90de52c664b2825d11352c5632d844b14812c4e31086170cb52c3e2d485de96131ab434f8b078d02128a520ca4107d519fe33f8e8a9203186427342f385e62402230c1a708c21a52570cc69076a2b82582c9c5132e09544fe499b876a0ea461d475588ea069c78746038cf61782286c50d1336180a367c8cb0eaa0ea4103cb05040e1b3a582cc93042a320228dc51b0a3a196a57fcaff077d1d8e3b1836e960706240cc8f3306dd2bfe32b8afd811e0b9a57dccd309aa148473c4adf92ea152a55ec6710bc129be28d85211dcd277621c896c92e32af44ce45a59eb227742d24327864e27ea1b3c31d06ce196a2d2c53f049514b603c807b0a5913764b884dd1ae613646b8459f8b3e169426a4a3b81de04aa4a0c67d128109ae1358a129463218448c49b9831604aa4c3c9f30e571cac50c49039eb214fa38bc717120523a66f783f31bed237e69584051a49235e20584091a7d08b646b88de84170fc466d4009847e145c10580090459236e46d820f042a352a46dcd81040e36a2246cd27081a394209ec13d09190fb629083ec9197232c6a2820f1ae1232e10a82071b351d563aa8215040e368a3aacd79041e351a367c20f191509463aa82510d9d1d8e0c5824e84a3094c12888da8d9f232c12e8a308d8f0d0c76546b7887227ea301c50d1a82083c6af45c7932e27ac12e88b08a1b085451d44e59abe17346b14449843a3b3221ec23f062627021f6c9e9046a01e412743e78c46221a1d0c67b06eb16ec2f042e78166093a126c5bb084507fe29083dc822f171c08b4007800e08141da8dc71b9e13e4126874b0d7613946a8821d03fd093626c820516ed001e00383b500062eac1d78dc91b9e13641268dcb07e637441d0804705ce0044033807b07ea34041518e871aa2019438680c1028e022a173c3b51b8e373c27c824d1b9610641d78dc905ce0e7c1dd83750d0a1d0c38586bb076a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe61f78d22803b02b40138017068e0cec35480fb0cf60f1c256818708a210ac013801d0046005c3d887ab05f21e9a19dc33b015a11743f8834f08620f441e9888904c61e4a1a7c0ad08ba1fc41e883d30f6a098c3bb4347868e10ac21487b6868f02b476786a886771ecc218888285f30dec1be83db07121bbc2058d2c815b02b4011873a856f23a420483f11c0d09a60da8173032204aa11cc4350bfd082e2198874833b129426884bf099a131c3548435093904c65908b1f0dda220a056c19d015a04c20cec427056d04be1848222820b0cac199830b0fe1040e1a78355020620a205ec5530aaa219c05e8828815b0adc1e881050b3a04bc2b28105056e105c1e8859d025e218c056826907a61e1c42e842d0cc2067442b85e709321164214848f0b5e19bc17c86a510660cac2da8e4b1d9106760ce849906f60df42fa8b2d107a1f141a8812d0bd210a40d1885f05f23d54419419d815602a41a3412f86fa04bc33386ef075e1c7c660412f86fa17ac11c83a919b610646674105856e105c1e983d1015a09a422c8101033a0f1c082812f06761e343c483890dde1cac1da8623047104be15b837d096204bc10588648677040404487be825f0adc258838908521d6c2d3887c820b126442e878710ae1f1442981a3025e10a4055885f05f220cc1a981050d561ca43af883d04c61fc419d830a8e571bbc1bd837d07b6102472e471f883232f2377c37b06fa1bba333c3b5074e12c22f5c37d1c8e106471c420b87b61d6c6608623074e082a20bc3d10856105a2b2c34f06aa1592230c4610cce21a2230c4610f1a1e443ca83890a6608e2230c461071208e425880890f9614cc3e744b186f60df4665841919a111863b2887a882f0f4c1e38027003a008c00b837b06fa1ddc3d387ab082e04040ce87970f6202241ed838919a1105e00e8017004e008c3d387b5082e0df43dc859d08c214cc07d84b08b5f217c446859d111214cc1e38239071221aa15bc80116420adc3cc885e856f200415b837d084206441bd8a470c92115c58f8b210e3d0ade3958801163e2c8426884bf06fa16bc2f5859d056e1ed43dc85330b5a253215bcb210b3a134425f837d086e16b444682b7111117ae58f81010bd61e5a2d7c8010e5602b413481470bd616ba3b2c25b04c6040c41346678f12096c1318103104517ae1be842103220dec523864908ae1da424745af828e291c328837b06fa10840cc83c50322192422b877d06a616bc58f8b2108b2009c00b87b70f621eac3da86670aa617ac3d0832506561d943dc862701f61d82395c80106fa10840c8837b148e192422b8b1f16420f4438fc4870ed21ecc2ffc4330f6d05fe195830b0fe20ccc43b85a7060a0a9a056c0ad02fe20022d9c8730b3a215415bc533129905fe0bf80ad0bfe16cc15b842710b51c7621488828d53109c21587b2856f17fc056817f0b660dec1be80fd056e109c2158429090e220c44287b30bea0c2c420832f0fe10ade214837b0bfe05fc05685b30d521dac213842b110621e43d983db06161fc438e871f0712219c05e82b68e3f0dec1be8dd51c76334420584091a5a0a3c3bf471d87aa018c3c7825d0fb51aa621387c88b6710ac2d981010f2e10a43e683d307a20c2c3bc87cb04c61fc22d9c37b06fa16cc3e78b2d10fe218c1ed83d10b3a0f1c43683891c7633441da82388b6710a421585b30f02217c3e286a5837e0c1407a87e51ded19be1be80f51e1916ce21584d1097e0df42d987cd0b5a1edc07a87608b6703f4215837b06fa11843cb848f061617d43f8832f0f851186596837d07a20f1c2ce84610b661ec443d853301ea12c22d9c37d071221a41ed853319b60ea4723446186f60df411c8533136e33441da8e3a84730dec1be8e5b083239520bfc2390852118207ec0fd02fe0ea436f4461847202b4230843310e1118635283d110e6096c1318103104908e605685ff08c216cc43a866f0d5208e2337c37d0e3a19bc70c8dc11a2e0fcc1478e208d530ccc43b85a710aa1d6c04486a587a61e2a2d9c4610bfe1c7c39587f106661a943f886a906660cb40a3837b06fa25842d988428eff0dec1be8e5d075239223adc37d0b97172c66083f319911aa63f8833306f60df4446819d10be21f41e383db07a621ac3c9838901123342352c75b05360a0435484090d491d6e1be875b111a06743b0885f10fa188c14183db0962001c64e475b860a0df421587610b4e1ee2395cec705fe0bf421587b68e3f17fc07e817f0dbe0ea43fc423984721fc2337c37d0e3d118605685ff06fa118433786df0e3f1c741f884091b8634641478e2c8cdf051c1bd837d084e10ac44187b306161fc4196866f108111860a3845909a212fc26684c706f60df443a8871086a127418587f108c20cb441f866f8bea1222230c4cd098e12fc2688435093a0c2c3f8866f0e3a1c7c437812f08c11c7e0d3837b06fa17d441f812d0d291c761be83f508163862377ce3b083238d236fc37d1c32106470a42b787961dfa0bfc37d1966106465b413189a212fc26684c7101103f61bd837d1c46106471240ad8bfe0df43ad8a4708422c8458f8641031205fc0988b2106fa10840cc837b148e19441e2886b0322192422b887d163e1edc2d780fd0efa0adc36f871d086a220c42f80ad105e040c1e983d10e5504c62ff81308ddb) (ReplayFast.packedGroup 6 0x103c69143f987ee0fe469545bf925e34e2161c35705860b041b3807d033d00160028f4889a7001426944d5800a13520d9c0050365146e002851a8b73001458a45b7800a29022dac00516250d9e0028366830b00140c24233800a08ca2d9c005159916c600288508b5f00142df45a9800a20c22c3c0050b0d167e0028a528b3b00147434559800a15622c7c0050b1d10b6002842c81b7001406d4417800a105a023c005008d15ee00285ee8acb001476d4555800a15ea2a9c0051cf51546002865a833f00140cf4337860e0cda1c9c2211da9001600283930aa2306c59a83f114be315a2a8c39308120fcc5868a5f1805153e03184928a730ed4113441988323a7a295c4cb097a1522283c00f16d908461ea809e8413082410844f7926223d419788f689d30a5455044db8a7207c42a881e303ca043c20d849c89ab004400c807d00ca04a448244d3806e3d22268c29f15110f6e2d485a104710bce2dd85dc825f1dec1a9825b101613441ed877b06a6073c0e88257100e1fbc0978f7905e513461e8880a899f245448b842b141513363358efa8993119c0ba4237810214ac11b40bb817600a2263c2ed1d6d099e13384b4814301cc05044bf8ca2190c2ed4017802e2bea258c0170b3d06b600b81ac893b005c7ad448f802e29b2012c017004908ee00b823a88d3005c51e4467802e3d1a232c0170b71118600b89a888b7005c7904451802e296a227c01712510c3600b830c815f005c057443f802e35fa076c01701d910b600b895c8837005c6694417802e3d2a1ebc0171e290f3e00b892c8747005c3ba4389802e1dba0f3c01703cd044e00b81128213005c0844385802e153a014c017005108e600b84d481e70ccc36e80f304710bd629f8af9126e26c2108c00116ba084459f42738b7625ca0cec4050339094e1d4838483bb00d452e41cd806a0772087c10f04e5070600b823d06a63c420d3c1a70d29045e234876681ff073407f40b18b6e02c202ec1c1022e01741a98e8504b21fba0e0c1c103db0f5440541c18ef60e8c12982f5079e0e243eb83d7109607040f687a287af045c02e83530042133c1e68845073e211c3b5884908c61c62129c77b04a60d4a1e7c1d503a6045c7778783082e20ec1d1c25706a50e2602e81171d0a017408b8353047a040444b8131038207b44488439105907b608b81d5039e169c18182a6838301740ea81cf01ea07b202ec7bd03821dec02e83cf0ff60f5c3fa81d503a6045c77787eb06a6130426785490616200c2338718861719d479742f59d8a0172179c3a30f3501761a98117100e07043bd8f4309d2017426984c1099e13243cd8439102e0c0c4d241c1822e0d4c060825709ee26b43f74117822e07041a9806104ae1dea08bc1170fdd07b618082a48383045c3f784db06a5045e0ea81d30382106c08b88190cc20bcc19185e503d90bce20d88190cc2045c0e087eb0bd207b61a987d103d615541aa81d106160e24409879b0a0e16c40f68b7d0dc1045e3f381d503a2045c179879b0ffe0bd4218881285eb07540e882f48837105c345880a8383105c0e08ab6882f105c18583891d8e204c3cd8439100d105e17d83da87df0c242c443db89ee0d4a1d1c43910250bd617a83de85e707540e882f2837b06f476c430b934e0c2a1c4c1d5039e0bf429e8726861707540e782ff06160054152437d8492190c0c58ea486f718fc74543538fc20d3e0478f7a867717c4317425185920b1c3208ab28473184431b860e84170bec36341b38aea15dc2c3419d88120fcc722417f880a100c1f78e488263094444f41058cf2176a081c64b0c5d03f66f68ca8817b192431740ad8746336472183af199101260cc83c4804f1a040244023867a3d5a00ec3311e11005e00e8017163e2c8411c401d86fa005c2108189015a291c32084ad0261005e056801d067606cc105802706a622145998017110202f41a78661030e040c2288878802f005c013820b015a007419d81b306a62214599819d0f9204140bf802307aa2c94150885b013603f21a9c20b015a007419d81b3004e1f240bf837d0e6a21e41ed84651c8a10242d38e64869f02b400e833b0366082c05e80270f9205fc1bd837d166604143308305020621e4228844f03220bc455486df07e238aa081c20b015a007419d81b30206009c3e4817f06fa0f6c21f841b1cad0cee0bf8027003a02b4011801706f60df419d81bf095a3bc41e983d1078e18fc04d859d089e1184214885e8677082c38e817e8417109c0bfc0270f8e007405684d1097e0dec1be817f10e211740df84ad0fe228fc32e863f0cea069443a844f10ee16b4437833308f6166c512876682ff009c3e3801d015a0df4105846f033a0cec72284091cca0a8c150828f02fe38aa19dc0270f8e11bc0ce820b003a02b41f883f31c9a0a8c150828f02fe386a0cec0ad06fa0d1a013c01d015a0df437980271d9e0674437887108b60cec1a3ce6d1a4a0fd4722433b81ea00720cec0f5015a3b3c379837d084e39b443c83db1a46101c7224027803a009c07a8427015a134425f837d08521d844418ef10b59009e00e80ad09a212fc1be820b10e23bc41e888770b5a16ca00ec0ad09a212fc26684c7033a007424e8871004e3b3c21b8874804f067400e87c7099a131c25f84d1093a02b4013801706fa03ec0758e6d1a4a)) (q (ReplayFast.packedGroup 6 0x2b4204840d005a1dbc693455d80ca09cc34682ef103e3b7c066855d0aab019432b42d9878e0e72139c0650cae0f4c3ba40df9cfa3a2431a403180621e5a046c08d00ca09cc06f8abb0cfa397c3d68941152215540c5824f0d590b4e04784690d59037e046827306e20c9a018c2d313a20b64487402d805a00c463c408d80ca037c17f808c8eb324642158a0c8e8319b40a18b7e8e2f109420f811115d9037e06f80650d5a0c3e1e9832681bf1c5c08f80df061d1c5e03286fb9162265c13089fc8d2f098434b46dd8ece084c2348130813319c404c468d8b4e152a2aec2e7077d1496123854a89ff1d9c292867709fe1d8a20dc41b049d149619c89e889ff19dc3b3879b0aa909ce032808c81bf0f4c06f421380263b8a046c68d13f9019603282730a4a15741ea83c904e614fc032846f011a14941158f6107a21d9c0978759094e1c5c10986c900763bb408984fe8a4b0f5403282730ece1494032846f0e820c3a237c3d5025e11ba046c06504e602341ea85c70abb1a041b58ab51e320ce437d408d80ca09cc1ea8767011a14963408525156902361e880df061d0196139852107aa0f241e88767025e26f47b380650d160bbc3bf8e810332229429f82ff0b8e1b3c046406587aa15d43b382731ece006c032803913d226f41e8855d1f3614841ea812f06321b743ad455d84e63e6c1ea87671ece14842ba8577025e157436e82950e821d8c187455d87aa15d43b382731ece006c032803913d23e6c4de85770e820c3c19c8763055a0c7c3b24273901a19e413989bd0f2109ce406867907aa04bc2ae880d0cf21e7c2f085bd15221554286827307a202323cfc80d05de1dfc17f83d511fe1a7a3bfc67907aa04bc7bf804b0eca0dbc28e86dd0bb11d6e2868abe8e83129c371c3d10925136e17584da802f0d3c00b423b80ba08ea353c3d50ac512767bd849c88fb11f43534389869e0e222f7c0b50bdd199602d805500c204bc014456583d215922fcc6650bf10d9e1ab83668d4f0cc4353443f8dc610fa2fac79f13e502fe05f819e8b8b00dc5b6806485cb0b9451645af88060c6a2c1c5c511bd156e340874089ab01e426a431b88120c6a208c5f50f010b2e16586e302250fee1fd84111c91116e371845a81bb03740cf44b18b063cfc749410d821a3d1432a85ae84cf08fc13341ad8ce606b42bc855b096111b677e875b1e0e0fe2235c46b08d91cd606d85b688df19e42ae446d88da11bc4be455d8aba15e2250c5bb15790f5e2a1867307ae079c25041f78ce607a400081d103ed0cbe39a855082b3243c48b832f02b1184e155833f04f90266232877f0c26154203fc07f0739025e04b809900511e6e2f989e885bf10e448442d385be0b4c48541598f3605623cfc96d066628722ccc32d0b311e7632586308f3724742388910865f2474197890c8f3303c407c80288eeb0c3c308c4a70925109e2138a150852282a213c433084e283a07bc0f701de00a22aec55b0aba1dd216dc2db13e60b4c4ed42e585ca27cc16f891a85cb0b84172890e88cf119c3084797932a23f416a89908acb00042b241639d5a058a217c91113ee10bc4fd47958322020c089479388ce06121f4c3e90ec11e3e00f86d282330ab47b6827c808f011c08c45ad8b0e16b22d7c5af1df208e2281c5c30a0504fe0418467027e0d2a27fc4ff0599037e25380de8c2318441a545298a521542365c78f0d950f6e33c81ad1ec215e42ed855b07b51e462df80cd0af11e3e1d7882a8a4b3c64292478d89ee23ea0fbc1f70f111e2e339862c8b27164c15347898a82150c0f387788f0f186428e854c896312c406646a983d2000410189010d511e0e2e08f1e8f0306644dc465380fa194a18dc5c51a71028601e80a084670c6c119477f88ca17622b7c2230096088c4b986550add0ca62fd83288efb19cc2bc41b7836e05d230dc61b0be228e40bc477b8a260f923bcc5c10aa11dde1ae824b1cf201343b24365809a080200dc01900350b0e1b282c282c7058c0bc477587b603323b7c21516e104f609e81788ed716f41778abc8ed3157c11e835306ba19e423285508ecf004452747658aca08023afc5510aca1704100441188220fe23adc3f9082a3bf200dc00f00351cd625085c304711cae2e98cde8e5300fc0cb45d781b63b5a2e2c40b081a101c72645c18b8a170411c45278a4e15422eac5d50bae1542393c3ed04951c7e290823886370c6c0cf471d8ac6093a379c079017d174637985d30ba238c20b9c1b502e51c661b4836b03163cca379cde90b9a37922dac51b0b6a153225fc4bf1eed1bbe02e8193031611840b9450189de3dc21b7c50106dd1bb62d386710c59006e00d84688dc3064c0c581768dbf05a40b0819e823304640cf46dd89da153434ac5430ce606cc30986948d7304a409185a88adf19e4548856f0d53159410146a58b52027234ac56504711a2e4b985df09da1192337c0750d71199e233819e81ab0354014410982123a3a32ec8af11560b5c45e4385870a108232dc07f00f6167231fc36114a1009601284548c6f036c0144611827e183e09d80288bd700f409081250b5217ac04d815b008d17fe0f2854c8beb03bc07b81c08bdf08c409f8f291cf117ae09785a9007a03b404d45e78cea3c8a2f2c1bf021a04aa2eec04f009a067a2dfc03b0d7d0fe62df83f91a6a) (q (ReplayFast.packedGroup 6 0x150c2a085750aee0f44097810d084d046621989a080f715d42bb864d09ce09b403d84ed0a9a074c28e802d05da1ddc34f407b805a049c01682ed023200b41e4864d025e186c14881290246014c02c869508ce13241a58359033e01ec781831b0b8d186e2738edf0aea01644de82ad0d3e13fc13b8726823300b417683d1005a26f413685750c9a014c08c84910c361a7a08cc6950252046424846958252021400586c28c9b0bf4016461b85da0d2419e84e704021c9a2d6c4ed0b5917e632689968bdf125424c849b152d15c60cc857084071594101410588ca041226dc70d124e39fc3d2416386b6058a0e8c54103a10026107800888370d3c20d41ed869e136a0eac2eb0bdd03560ea80d483a7074c38f413f83da04ba00cc019027d058e339878882bf057c0b142798c32186a0e8c1d10d2906ae0d585f8846309e411846cf8846124a300c43911e5178e4fa85e3143505464e788bf04b6286a0a7c14d02a2053c63a448592be096c4b5414d9a0e378c0a68ca0801f152c007853d0677018c32b40bf93d618044fe400f805a152c4d686570dba207c295854b025e06bc33a833b078e1cf4277828b03c60a5c0f3862f1dba1214255800f0e1a03ec06980d1056e12cc1ad86cf017d1cf62a586dd0e7a00e44fc884f01f6087c0698ced0ebb023c39383e08e7b152c38ec101035d1bb6290873d0de11b7636e802c82331a8408c46dd8dba0bec37684ef0436158c36a871c8ddb1d742a586ed055909f6200809f1da209f23aec6dd05f61d6e1ec821f1eb20f823a0c08f0e3b092c1f046f39172284c13189ee8dbb0abc4de854b05521b74376c33b01c21d8236ec54b135a0abc27786d507b239f41f043079cf20f820dec30703791b3e0f882c703321c7219dc67508fe0cea364c903046d1b0e09180590d491abe0f883bc8d2f01640298028889f1704227468d85920b1c32088dc8c6f38342e68e088c2717f428d4083826a020a0fdc63503f5055e044815689ab135437986368c230c0c182406180c20e2602f802c84f70e2413d85828c1f00f418080fa8bfb06342564429885222522fdc8970eba224a2c8c8970866224a2c1c1c10491118e07c8792833b0674197431b88c60c6c2c142c18bba0b0405f41fd838239e203dc07b0da507ee0fd81fd009a0f1205dc0b70175040e321810281b303642d940bd8c8202f20a0c1411489144e1f28ed70f1e144a23bc16702ba067a174c5f10b21067632582e882ff05fc0ce446388ee11e4231898a833b067472683f11cc9003e0078a74860b0c1401645ef85da00b22edc09f01f2059435245d7917202244b445c594aa17ec07045af872e122216bc9c305ae26fa119c8a30465159e48e856713e914a6294888e8b4b27ac16a89d28b27164c48b459f8286121a2c9c9ef05aa275a294cb7b115d03362c982b88103020406643dd9f4614a41ee458185920b1c2e081990a3e1e52291c5230abb15741d983b51c15157665683b1195115564b28089115d154e6f882271ab9149e30982ae8a4737d46f883b719450ae615382b9055d140e4d98257135513fe2af849c89ef13dc3c6893d065a24ca27ac6230a9501060208ed485b70b6c517447d86e2195a20ec41d0bad11b6741869e868f0d1c45c4413877e34242068df687f70ce456143f98b820b221dfc409081634521cfc0d904f90d1e45e8439111d024e3408092864732040a58ce684630c8c19282310c1d0be67368347080e0be21cdc3b518f90dbe2d78582800b00e40b3815d00090d9e1b38429085624ea1b3ca71086e24d213ac27511a10b4e1c28492802b01740b5801481bb0f5457e83be805b00b406382d281b3036406e42e98a06079a169c5c5005909ce32b8e810d3d091623683f908260fea07ec67b0f5101966f680fd00ca0e94652421383c208545bc40cb81960e6a103c6710bb505663128a648197148c29340c58b3e1d92046c35b0b7a146a032cded194500c6338862e805b00b4018837100ca1eb40d7406580ca0dc41ec86ad011a037c33e8954811b0dc4065856a81170d6c3bc4031805a0234032808b018a2aec548865707960efc773853f045600c42cf84a70cf6133a062c08b005a02340328555018a0f2c04783bf05ca091473c408b8aaa01942a5808f077e29bc173854909723b7c3b583d30c2100b601682ff01160a4476281ae819b16943a040b38aae124a045c02d05d20bfc046808b0166047c7be83d3157e236c46583b5040d02ce016808b05d20bfc03287670ad61ab405985a51dbe130c1cf83c701972afc34b8a3081670194109876705a600e404786ad00360ba404681790c6a0f64762829506860ce41a28091016608941b3836f0d9e22744d1847d132502ce341824b0eee3b7c2fe84450ec1022e01680650d8600b417480650ece022c369808f0d5a152c27f8e7c811700b403286ad0a9618d41a286ae805b00b414c803b00ca09cc17780cd0dba0efc78082e6805b157413982d1011a019426e802d00720a4c14d8a33019a0efc32b86ed06ba3b9c05980c107a6032c1e585530a7e11a40bc86c9015a019c2f781590922051c045843508122514663402d84e61574032808d005a023c1df86571dce006c17383d307960dbc29f89530b0205e2016c2730aba019404682ef0b920a5406683bf0cae3b9c059824f07963b7c29f84f50d92) (ReplayFast.packedGroup 6 0x522049c01f1bc204a46df8ddf0ae6024c45d821d013a37141b089f11d8e162438c8f1d14261dcc264409d804e327c0948dbf003e37846ef8573012608746c3850b011e0e5404e80a107c20306208824e81430d0c19c834506e202444f28a1b0dd2284a04ecdbf023a2462049c01f1bc215cc26c808f040a009c64f8007025203040498395005608746c382e704ce36c411b84b11bad024e6df8dc511e20d844f8402780c2024c10e8027013e04a404e82a906860f84394808f0495027604f8027003e378414e816d1b8a376c31986090bc604a43634093804e04a46df801f1bc2377c020c219096d009e0948027055200fc00f8de102e2027404f87291bb601dc03883431bae0eac7418732804f00fc00f8de102520a746e2809d013e2b1c3948077012629346ed81371bae0eac344401f8252007c64f803f004e0aa40208ac307aa222c6eb8dd102a237145dc80a108022b1c0cb83211bb61a2433981031d3616dc1fb8dd88083007c64f81290082070c29283e082a30e945638dda8083007c64f844909de1a9c09480271b0e0b9c1608db11b8a36fc4788c2a804f007c64f8ecd025236fc1ca821d0386361c7b48db1047e009c08e8908804f007c64f80631d99007e03089bd004e04a400f821d02760f842c4800e803f009c03089bd003e36c42978129043a361c09d823f07c222a419c834506860dc424289c102a2061c4e44027803e02142778129039e009c01d89bd043a1602013c01f1b6213bc29781291b7e010434080270122091c2ad837106f208746c385df0e6e13f447f823f139e061c4e04041808204a42ef404187aa007c6d881291b7e0b6c10e8d87047e04ec16b8724803f04a46df8521008217fc16982cf00fa007c0948dbf0082078c4ba86f1043a13fa169c521025236fc4958040859f3d9c0948dbf00820b1e10e813a8083148427781cf1daa010400882a91ece27a418e8653067225d42a3876905b61e0c172412984ee04a215cc4430cd90ac635c876684f7102c68241299bbe08840168053039e378401d805f025209ec6c381d51e0109ee6e984f90ae613645dc8045041e2eb43a186c50d0a1af40048383083215f46d883bb1bb208f426a427780c201ea12cc0dd0d3d08ce33b86730cad08c617f83fa830f17a4198875482af192c3be41218c820ac208bc9c513fa096c458410d85e218aa06fc06100f6037a079c2b9054e09dc18f83a281bf13b42ef806101e6037c48f8675021a3bac01680df123e13b42ef806101e60434090811700b613b433a8eeb02fe13b4277892701c20aaa08bc0df123e19d427685df00c203cc08684ad030e003c09084ef097a0f1c48f84d70da6007c0088a8b0c3219d4775851309b6129c29340df82ae03cc030811707b213b42ef800f067e037a0abc0f302ae152a0d2c4e50ba629820abc4ed01e601842ef800f068a0f82090c0610241049632a819b1f021b3a090c07b022e13b42ef80f30692003a08bc54b01e713b43b185df046203cc07a880c81e708c407284ef0ec613b42ef854307aa12f425d852f04b211ec048815704f622c445f88af08f2197c2cd8333086e069407985d1022e223c32e82e1050e0d2c45b8121024a0b1c44e832903e208ca13dc5df01ca055c04883d5013e0f4424882cf0c6e05fc3958d7d01121ccc2e386af0291055e04883d50bea22f44ff8a1d08f202240ab89df015628541e68a0884b31d8c11880390aee0dc425184ed0bbe1304386892705a508c63b184ed09de150c155876107d2129c52a85c5063222841e8849106dd07fe31185ac83e7180c5878464838f023c7bb83e0827713bc09d83730e4d04ee01d84ef04f6148409d855f0a9104ee277827b0a423b5424e813b0e7a25d42ff41c389de0d3c766803f038e070c0ff852100ea17cc19f81f315fa02720f9c1f303ea08c411c41c7807e13bc0e3849f0a960f5404e41c78abe1bd20e1c03f09de1654200837303f902460e188f300be024403182588123070c47981c7038623cc03181c311e602441e8830912d102460e188f300be0242184c30912cd113e2a08543089d0e0603d85788387070c21a896883870f441c081c30d063a941e982fb01210e064b5896504c60f4c44d43098702017c184853d12dd0e064b58b070c010c262388663113606c41c0872f0ea61dac2b684a501222b9447983090cfa2772184cae506d60c243ae476b865623bc19c89628a6b147c562402f805e14d4798475194420b54491422f933608bc56a44fd8ea2245a0f7c4fd03dd190e321879c8ecb036c576476387aa01ea1ebc57507ad096658c895a827f1fbc12c813e8ebb25b4479843912d11cf600f827713d10dde2dd83768e3f3e944fa46ed87aa023c17386dd93d62a0c4fe41ef847e01140f7459f9376167a325c6430c9618b2083c10714751b2e1f482aa88d717cc33a862c859f11ac167447b86b20d2c5c842cf942e11ec4b442c18dda3dc215dc6cb0575044e097811305820b3a0f5c8d3119a07ac453407b811e1b7403d805b043e0bec1f0875d049e12740c9827715bd1b7603d83d100c60c0c0d746d98c460432361c09f02d21a9234ac08f15d20f82326c4c91179186e04783e106ba1542264c6d914310c1618081ae80f70c1403d43659d060d941254467824e00b218dc43311790436314800e80f7193432b802d00f6)))) (q (q (ReplayFast.packedGroup 6 0x119c6738043081a3532021c00b041e085410c82951a81002e1078219053e007c6c9829d1b16105467a4009855a007c15440078e861b1435e80088007157c3ab400180020214003813d00150006030800306ba0d640008b7f1f3608bc32c864706ae15e40214001808a04f400081e906ba0d5c168822304b1011632786470caa0d5c0228195170d011609e81330002083c11f819b15962cfc25780451785066e32786470caa0d5c0cac19500c2186a0cac6590c8e06361ea8380827b018432786470caa0d5c30d801f03c6066c323865500c60f4421285e1092504ce0998beb06b2196400081e9027a0fb4099818d032a0d741ab8b9b187208fc5e789c313820c4c1968bb50a76024209ec00106b20d7409e80851f22077c5cd843d176904f609e8ae1000504f600081e906ae1bb41ae83570e6504ce09982a1026604f414e8b5c827b04cc00081e906b60d5c0eb829304462f3c7c482da8267000c5938133082a31aa099c133000207a41ae835704b20a541114133833606341ad8357003e2f3c14f8f89025612ca06ece850cad0206099844d15a2380200fc221005a0bf402f82210076075478081cf052209fc14c801f0cae1a7c2e380dd032e02041e88a3702ae13fc377813c839f00ec1c941c987120ac20e3c0c7013d06760638ac682ff001c2ed41058312041206ec0dd04e5053e17d83fa816f02dc1cc414d832e0f54051401981ea118a008c011003104160cc841c81b7053c0a68ca90296343a064cb6f0886132c57b83eb0192036a051c0df0da901066958105008233cc69e8061014634fc03d8d15042e177c2e989a0820b34f403080a31a7e01ec68a80630bbe174c0d783d106e2261a051c04119e634f410a8061008233cc1138539074e05fa020c03b1a7a023c0828ed5005a028c69f805f014212ec00f8041156a0f243948a43038e171a020c05f0082195c17e8d14803f00ec047802d0142028c25c824b1cf2007c2084105811e087467d819d020a33fc125874c820b067469e821d19f613ec1108d15040a01840318105039e34fc26c8573127224643a1874b0e8e1af4368874f1d2634bc11b823d03920b5413241cf843a140409d89ad07c1041603182211a2a087404781cf03ba13bc1f6852107f60414259827107f107761e88063097e0c9a0cec21d00760674364876d038f34bc63f83a91a55067610e8cfb044234540478d3d19fe092c11f806300c224240ce8395050a0acc4df83bd04a20f7c4e384310e49067668a8d1f06c2270c56185891396003c121417f98fe34bc023c037111500a62aa8089065a22b2012c09f053a00a414b80f502da009476581c707c219fc0d74029800e056c0b280f509a60a2c14e812f043a0772012c4ef01e203d40b2815b02da0a2c14b829d054604bc00385df004a040c05e80290592105c00780710af619cc0ce804680530a740b682a3004a02f401e888b02b63a6c08182970bbe3b340788165025e001c2ee802900e2003c07a867303ee1cd420f8462804b0a8c0ad803d111613bc0b6812f04da139c0128edd02fd0776078816502b6001c01e846103ba10b42c141dd8bba1b04288849c82e305b43194125800e17aa021c8c5145608b2003c007158e010a003c3d3000d010e0f58007800e05c402182931f11010e0ee8125033619541ae83570412108c4ab805f0b21001e0ee812502e2066c32a835d06ae001c021842304020826492805f0bf5080614b8f88808704941ae835712ae017c1f0400783ba05b404281df024a05c41ae8357000e035c4ab805f054e183c09840078006021402184eb006a07740b681df02e2193c323819504020ff40038bef04820c4c5ce8c29170218b422b848a8403000c0b8840918a5077604282010086077c001812502e200041ad835d06ae00f4104816b03ba0a4c20783f7000e2f5462982b3124e017c46041dd9f46000400181dd0d621b145cb823f039629a4619420982e2087c0928be7010a077c5d88c630c8e193c3178fa30a962e5c62e86050411087e2018002840304941ae835704020f82104c00106b20d7410f420184023e8c04281df02e2000432783590c8e0d7414b829d0c5e08245ea8bbb170e2e8c303821f847e0c4c51442099f4600041ad8357043e0acc104823f173a2e24303863e843f2e9461c8b848413017c1ad835d06ae289c50f8a2308e21d42100cfa3172e0a5c14e8bc918722f9a0f5c6470bf904961ea86590c8e15e40f5807b02e200040f4864f0c8e065432a803d04460a74445809f158e18bc2ff845501ea09b43098edd024907ae32c86470af20f540b88ecd00f6082432383d500020d6c32a835d06ae17645b5850303d505c6151817103c700040f4835d06ae09620b8c29b109a00020a4c14904d105460da805f025e1a8434b414980be19ba09bc03f055d04a61918d42818b0804262839e8143017c584409d95222aec0624093833200dc3524027843e00b200fc1d50621001e6ef80070ae637846e88277003d001e6ef80071aaa137c10a8dd1039a1acc3438bad1ba5007e6df80071aaa377c10a81cd0d661a1c7d48dd2800f377c00f8de1004e001c09480411b7d009e013827b1ba1009e14e81291586377c14e8dc5000e007c0948dbf039e0f6c1b082190ba626ca003c027193e024c00f8de1000e04a46df821d097e3d8404782c9156a) (q (ReplayFast.packedGroup 6 0x126c24b83c707a2040448f8c1304262a6c53d85331539052e58580330936063c1e383d3049225e40a58bdd01d6078449f42498122126c04488b2831f126c24a818f130629f4044806111c9063e01383cb092a175a0afc06d093212540af8175130a17bc1e58a810112239a0bac49b09320f4c1e3897f14f20224470415f8936125c24c815f02ea0f1c2408a9482eb125c24c8495154617bc24183c915022aac2a58519154d057e0378c07031e05ec24d849907a20f1c08081bb0a9629e40af81748427120409c81bb02e9078614a85e4809300cc1fa8c010b16110c0e58c1309da2edc18680491149063e22c84970932125455185ef02720f241e58175154e239c0dc818e80d701ac3488b68827b2354385406f80da2fd460683910e161aec0198c0d03c20a8c5a3406d959e2b4c1098ac100660924382871108060fc456e8ad90542162c02e806d15ae04f40378ae7159213b43118bb70a423dc414d868a84930e4457140cf8b0a033c1b6421388162b3a03bc447095205f203ac07700ea084a121c12512ad086e24c84951501072e1d783b517f500ce10d81cb1826086c606803304362fd42e684e1093212541c884f90e0e1a1439187430876143c2068405023608140308b0b180e00160028ee48437102401941cb806610240e54213971a01bc5fd41cb8066126c60685cd03960f4c1e3807b0bbe28220e5c495039601ec2ef8a148397126c24a83d50796152c2f78377153d04ae33d82f2806700cc638812b16ca072c6208c6d00c230b460c807b008e2f5c57585d30425072e63681cb15d61ebc6168b9f07221c3c03741cb82562d9460c84eb04a504ae0958151893612541e883c9140904ae24d849502560f2c1e98a04825700cc63884ef0daa2e7c2a4851f188201bc38986cd039608fc5c1823d0a96009c24a86ad07c2086c7428371013e175c5754033806630b2064c4d900162dda019c0c90d0a1be460c8033056a2baa019c12b16ca031c012804100661be434280c9872231b2019c03309c60dfc1d383b107fe310463280c918a904f61d38a72825704ac5758237183104ae60c80c70256310403b8027076231942fb80c900820ffc62a412b8936125c28a83a7071e1c0437c85048213126c5318495078e299a076c05900a603b408441239ab20ed46b040ad815a0ebc1da83f31c75031607a81b5018a048c554812a82470f4402f812300c611f2062c05f07a2031417e83010cad04ae0da805f00a60164042813c818b0f440da84c702a204ac0318371055e0aac0298199067a031457f415182a20f4402f8343067505461e881b500be3b14263801f0256018c0a48f0103320924098413582e604d40a8424185fe091a11dc5430a8202620bcc179004d08de1da8026819705f42f880ca83bf19846d341118b7615a421286350222077c5564231811e0c1a0e4c3031579000600081c881930004064422f80020e7a062c001018908b6000865a8127000404941ff800207fa04ec0010139088600083d6843f00043b2420f80021b0a089c001022500660008018841b000423b40d980020362104c0010dbd04160008104800b000400240cb8002032a100c001065d0266000809883d700042ea41d1800207420f4c0010b6906ce00081b283c7000428d41df800216e20c2c0010309077600085b283ab00042d841cf800216a20cfc0010b0d066e00086d6832b00042ce41878002163a0bec0010aa1053e000819e81df00043af40a181ea09a2021c0910b321c7a013c0ef004e010c0508303029d04ce12586730ab20fb478c404382660f44021813312e616ec077842e808703bc0a7830f0085053e4ff80ef12220f4435b40bf88621a62013c13301420bec09980bf004e1bb20a2c5a30b5608e2099c061008702fc1b880a1008603bc4d6820b011e24444fd8a01012210e44ff8e3d0cfa062c39b8e7916622782094c0df0a99049e00081b50ccd03be03180a181de028208bcb07005903be08b8b0707a213cc077411787aa171a077c9ff01de045c4cb83d5008627f412f811f13d5045e02185c714021bec59c852f022e1b6c048411787a227ec0c3823113c103be021834f011e02841ea86730af215042a185c713fe119422f40a187121bea021c1170142010c4d68a008143010c05080ef022e05f44fd40ef81de045e05083d50bf103be25280ef00860514050856d07aa053c3f987f71162024479689e081df010c0508b07064d028608b8b0500863ad402f83630d060c9a021c9eb138a095c45883d50db9002e021800b003e232a042c0010d49002e00582050086119c022c40908160102005c0430532232c102800b08ce102c4bd40438a1a002c021820d1b36011467b82a3081236aa022c00b040a1434021820d1b3600ec35f84151b55010e00582050a1a00ec0168df3011e1afc050849d1c2203bc349400b840a00b402f8219041e002c021850d191e009467a840b1b15010e102820f042a007c099400b8016021410782150432010c0228129003e36240a58cf48087010c1078219040a00b4093850d1b223634151857309b213e46c985cd0a121d2437e82b51b150116022800b010a08140168053012204f60da823a808b083c10a803900760112021c20f042a086410280431a8204ce233804599ce102c4654043840a26f2005c20f042a0864102800b1a82) (ReplayFast.packedGroup 6 0xabc7668a4d00c20664107404d86920184097806d0326062c0cc803700ea01341078176809b01c41a4816d0f3202f4026845a80eb00dc03680710316064c1a48061025e01d40b680f10502118405e80bb022501d617782ed003e01b40c5819306920404004827502ee0afc24180b280db0d240368075007a04da03ac061025e01d4016810b024d01b6030808100f601b2040c34900c2002415e820900f6293203ac0610a0d01ce09f835280db05ac0b8406b858e26f2024c089012100d6047865704660e02019c5410d1500ae1ea807b005600b458387af005615d41ea869f0cf239e447f80b9013900ae015801f12e616ec1e88063099d00ae1ea84010aea00dc3d781fd00f615ba00ac07b0bbd000600a840b0001005600a800180022fd200ac035009200ac019858b1afa0054036806b031205fa036c02b000201c4201806d184901ae01580330b1635f400a803d00d601cc0ad809a80d700ac019858b1afa00040cd89570806309200ac0d7007a017c493801502b6059404b80af022a053a024c001162100d600083f1183d000601580010102031c5948049189201d409289570806316a000c07507221a143a184f9010201240158033018e000458e802516a6039403540018056031c03a83910d0a1d0c27c8081000200d40678b010ba6086467040cf80560094092895708062d6201ac03305320a6c57740018056031c03a83910d0a1d0c27c80e5019e00d410280010e7500d603a8391006a04f2072c5d3042e3382067c08100ea00ac0b98243160102062058075805630341c887050e2201d439d406f80c2011a036c95700be17da035c29b178d01261f8803307ea2c2c03580cf009101ae390870307e20e446064049851e2ea2015c04907e200aa024c03300d601b402484ab010201bc015840b163902062218af7043d01b6037802b0816100c591406b805601b403583a9004d01ae03780810055012624b849500d603944c4849b153201b41e5804915090396072806b0936126424a8109150229f41e48a8d0272110c22283e30922125424c8a81093629f431a8a3510b205044a18f450ca20f1412a80bb00ae26d20a0c495093629f424c8a8110b200cc21b8a8f08a207ac2504139893212545408b1b12862ab421b8a8e821301ac036810900da00ac1da80e500de00cc0a584f508860542084c3d50792126c24a898314fa022447240e581ca017c1e5806b00de00ac036849b092a260c53e8947076603ac59140e580d601b424a85d713f501ae08480e500d6009a072c06f021205ec0198497092a13b4312854d0f0e147c78580e482130424019814300de00ac0368497092a04e454283b508162cba09cc109079204e40a580268273120c08483c9092a110c4a2815e821301bc015806d0936125c24a8a99021229f41da81390886120c0a0815191862cba0a0c151006504e624d8495092e2a6409c806f036e0782084c495093601bc015806d14fa0ea4040c40b162d01be015806d0066126c24a806f010205041d483b5021230f414784ed0c462ebc248816f0b3e2f8c0a98a590dd60c4c5c9415380de0504084803300da00ac1d483b5187a050e31183c90a950506040849513f503960848a84810301b424d84970102017c06283c701ca238c549898081cb0f1c04080c5037e01bc07280330b2e18ec24d8183030218e41e8814b0bce25e453f815306620cac52b828f02850426015806d07520ecc61a408180de00ac019849b092e0f1c1e8814b14f60424781808108ba241c15082a30281042624d849714f624fc01985970c76060c150847f090229fc0848978829700ac036803307520ed41d98c3d09ea30d20a0ca111685042614d81ab1d8e0422040c37b11b101be0a583c7029600cc15080810ac201ba040c49b092e280a037c08100660a840a1814102960c2c037806b02ea0a6c76380e50b2e18ec24d8183030218e40c8818f12ee29ac4f18152832300cc2cb863b0936060c0c0863911f2252427b8152831f00cc0a582a100de0504035830b093629fc019806f028201ac2cb863b0936060c0d5897882eb126c24c8f7314f1052e037814100d6126c24a814b14f905ce2018bca82970f0c1e0806f028201ac10d8033092a052c7c2844d016e21640ca83270b7600e44c6414b80de0504035821b092e125420f8aad08422c6c324819108a62abc21b8950828300cc28f814b09da05042c58d7d1f0a0a84225805d04020f3c2b14141806601bc0a083c90a69052e276861d0aee15120a0c51f09da05042a6406f82960f1c0a5803315b600ac0368497093212540b98a8115460ed41cb83c907ce01ba0b9c14b078200cc56d802b00da1c5c5568b1b0c8207fc0af83b5064d052e0198adb0296126c5568b1b141210dc48941518a3e0544443415f80de00aa0a5c06d0936125c24c8a950bde12040ba4081851e00ca037c3f1189d01ae015806d076a0ecc62f4049811223b2015c03304260f2412484f5182601b40378b0b02be052c0c78249005600cc0e587170b7601b40378b0b02be052c0c782490056072c036806f1616057c0a5818f04260f2c124802b025e00cc24b849500920fd42438aaf1802189c21b808102e62542015c1470056125c24a8a8507ea3004035844317f509260378b0b080e301a109c18f00c207860a883d8831f01b4037815f0296))) (q (ReplayFast.packedGroup 6 0x1d62045c00f00c610d448c4089834602240454097840a003a03fc063001d00fe180800e80470f5401f8211011e065c20081fd001e008c105807f001d01b6030806c805316340824021828e00a2008c0210021024e00b856e811b37e42e68dfc811714cc0ef40858816006a03fc72500c601fa041c5df01031c9403fc71b07c210e41e881a880fb0bec007407b91ae34a42068e5280ef08b407b407580c2261a039c00f05f601843ad800e80bb0174455406d929e246202ec9d104c62762023c2f515e500ce0308eec802b005401b8047098a18a402e80330442109a023c6290c2e150402e80330a8618841e78201084d01061e38076806b1bdc03f839d126e14b40a7401580c213d400a8034806f0f4c03d83d10082177c1e983710a9619d401a80370959010602083d306e20f44051874080830f4c1b8891f0cea188c25681d1006f028c0c58230806b1b642a540178cf23c642af8035098612ec2658017006e10440f185bb07a2133a01bc679031900d61ea812f0cf20e04345401b9a1200d400d8d12806b08dc63a80c7004e0e9c01a401b9a12003c102801b19d213ac0e686b31a221a1c6858403077e2eb4687856d09e900d60238d0c8037087467a806100d613bc03182051a16006c67e80370dd5006e11f869908562422007c00f00ea00d4036899d003615b402084330ad501b600d856d008215ac01a8261086622e2020c05f0036003c08f8709006a25c402f801b0e1200d412a89c90872273201ac04100da006c01a8261001e0dc408f82fd111d01b600d856d0d5a017c38440418082006c01a8261001e3b142b683d30ad6166c1a288be8083003c762837100e60a54036804080e7003c341807280db003c762829306e100d600783711d8a1a0c4d08035134601b447e859b052a01f4149804080fb003c039c0eb1332024201ac2dd001d006e00d800f022e267a00dc00f00360ce4007807d003600d450c8ec500e63c745184073801e0bf400d8035001e01f4762826a806b003c34083d5011e0ce41c08ac28037003c00d80910db6003c00d8091006a01f450c82fd123226643418860806b006c04886c7001d006e00d8117001d006e00d800f00fa15ac01a891900da10cc509406d9296003a01ac01b001e01f445d86ad001e023c0368e79049e3a2434e83711d8a0b0c0fd8a07015600d2036c11b001e0294135803593ca04b4762832b1176068c013808901861a6c351873f1ee9006e1ea8ab107aa017c48c800f00fa173a007c38900da08cc32b869f00e6023c2bc85410a86003c0b181f90b8204ca007c06d0cae08cc04785790a86009c2a0800f01021a7c03982db006a0f24521802d0036019430b80ef01810206036865700e6023c040406d8cae01b433c869f00e6023c2bc826d09ce037c0e98239011a0d92036c65700da0684036843313e501b60418657023201b2041c65700da097418d406d87a201b2040c23b035901f61028075869a00b2038c0db0121013630a861f02f900de03d8521046a17cc7b3807d044613bc4ba84d1048e148411a85f3025e023c1f0857704020fa2015caad0b16155a011c02b08dd003e1ea8003013d00266928d29076e31e2001c00f005a002400185a3069201c403080f500ea0a940408023009a052413e402381ea06d41a48f4116561b8401181cf045e00dc21f804b059902061a480f5036a002400180610c462cac01b808480eb018403d800f00c208cc0018283137603d40048349001e018474280810c863d0437083dd00e902060048061036a040400185a702c2024c0cd842680130d2400480f5026901c600785bf00050006000868e804b0004355401386ea133a007c0630013000c2d3871c8007000c0408061025e3a140048483001e05bc1f0808f0ce625840ab85430a82185c07a82010116292c25982b6801f01840018e8507c20024040801300c204bc080867312c20d24007815703ca185c2a0808f0402153a004c081004a0024007c349055d00265268349004a003c001808300c2040c0bd803f001201c4339840103b9020e76883411ed205ea007ca4d004a004c030812f06922cac227800e804b0094526403181aa0b2a012c349004a020403080bd0061003e05e81c9001d00960018081002601843398097013615e4378809d053a00941e480bd01e21e1406580830cc902763398579044607dc02582030d52033204dc5750759025e2f9838c809f19c40864031840e003a001c003002601840978349149a040c01881e5038604ec3c281f51cf2079c31786730da900c6040801300060d2408180bd1e9a293403082af054e03c478980310c5e19cc00740038202018400183490026013c04b86ef043a093a027c10100c2000c1a484830102004c09782af0dfe013c230816702ba03d432086e70882107c0c2404f855e0a9c23080f9041a061c1278e79009e07c40794097807e10040e187290382192c73c40818102004c080830481030c0c009407588da195a036c8b904ba2672026c10b006e083a009c04d00260d24050802c809b0d2403a827702ad004e03a804d00da004c1a4803d00123c4c01f82af00c201ec3c5406d80c201b403a807b0692055a03ac06101b901c60a6852b04f901b603680f5005901b6026834900c23a1400482af1d9a293435a872902d23b4403680d91cf219cc098406d8692) (q (ReplayFast.packedGroup 6 0x3c00a8003001a11fc25580290076258401280b4807b005419f846a804b0b8c2598025015900ee02880d6803f3b747c285ed0c59000e0578003003e179400586ca803f0034255800308fe007c3b0802581c21cc40ea857107c9007e006808b000611fc3b08413005a12cc09580b107c9000e2d1800d0c2a189c04584ab0006041c26380530016016415283a30065000e2d380030116015a001c08b001a11fc08085e5004e000c53b85a70965000e0018623038e08aa008c00d000600940908040801b003400a86750c620c2c08083c7038e28e40bc400d802a04040068675038e0f1c14a862b04f2009a006cef10076007c0088675068a013c25983bd001a0a24346403b803e00441a282a1050e26bc1648abd0965007e0808027038e0192008c67500223bac027834509660012008c00f03e20d14019400d8c560ba41224007802a006c022857300f50016003800b002a00442048403001a384c15b8d631c1a0014029800700ee02e45084005800e00144ab82050a7232ba006c00707e2100c008800b002a01fc016820500aa00346b08e0b1c0a089c4ab8adb045500360168205000e003400f8553044e255c6ad401f800e0e9c0ce806f1bfd003600384e3005a08140068a110a7208ac2ae8adb194d003601c80071ab6027c64180c7124e019c006400b803e13c414c803b0b7e0a8c146829f0716018c026800b0b1216841ef8033007a00dc023801108360b5403c80a900bf10ac4f6400b801600ba026c5c9003e16fc031829f05460a64005805d0021007e00a801f0bbe017c4ac800f040a018c10e804d00d200cc01b805d047a023405f8d8e80d3007c2ef8371035d017e007801f0bbe087400d80b300be0dc450a89ad143a082c0488f2b04b61cb44e686e501461c641128339062e279a02fc01f0bbe00ba005c371043a1c64005405d896607b4019400b8016026a026c00b00bd006e005801a806f002c01b40478016017201ec00b01b900d600580d08067002c065402f801601d2001c0350066000c017803d001e088c03182fb018100f6005802f006a024c3138ec107861b2406d40358016189c23f866d006900ce0058627006614fc049847f006b3b1457b80da8067009402680330b86169c007801f00c601aa019c4f10006187c012819f01560e5c1e38488805f187c012804d0c2a189c311856504de020c001802f08fe12ac1e38047058a00d2017c00b0b5e024a012c00b0782248423f80928047002c03940178016024a008c085000d002e00580170045002e047807f007a00440404007800e35646f98215002a37d42b986451be619a46f5400780161dc400a8df51be637ac27c8db3004a362c00380c8804b0874007400b802a37d46f58ca300fe00cc005807f006600546f58df31b1637d427c8027019208ac032874305721a1420c8dee801736cc28b80691b16002c0f7400d828e00ba004c00908060e6c69b400188ea3af439787530d461cb437287390cc60d443068315025a05542f486e9010e182c2bf80ff004a0004053800c809f169c027403780fe01b2008c011156900d628f8034802b00dc0078277002a177c0524015802a09dc00780630022056406f843500d902a62dd80c2804b0d54054802480c301841a3408180c2020204dc0610135020e041814481bf0184379405d80c2017203bc08300ed03760308740800b018400240db80c208c206cc0830f310086030802081af020c07b40d5810607ca068c061119d00660418018819f018429440cd81060e12065c06107c1031e041848e8187020c4c640c180c2071205ec061117102ee030888e8167018445e40ab810608e2050c0611151027603088c8812701841ec408380c204ba035c49306e2015e1b3806100ae1b8c131801a80af0274050403d80223dda014c03d01c5008e03f880c802b152c008c2770126004400a8ac3053a0a7c1b740158022024c4de80df0aee00540d9806307aa04bc01189bd043a00ec13b828d01060a7c03580570d1600a202bc023054609dc28e851f03c6015c25985bb0ef60be2041c5810a420fe2014c3d501010056049801507aa01ac13b8082802b024c03189bc802309dc00a857501be15dc0f48093004609dc09480110a3e02ac1b88028815701ac2bb83d504ee020401b80128053192429b8029016500461ea812f160e004401b84908023037c13b800301ea09a409486eb0f02147c00880ec8127003c13b8093015500c63868030808b011424640b99c2637dc1d38e02816b08ac01340b3816606ba015c5bb005502b62e580ad12990036034800d096902ce45284ce815f003c17d809986060c040d783d100da10dc1e9898680cb01842918065025e147c007808f0252037c04c80ab806e029603181ae81470df412540a18852226204fc12319050276215843711d5026e00d87450c99022e1a28ec680e3076c11481d91a4d017e2b9801a80af05ec038401b8116284c00d800f05d60dc402b809b1432246445a8371001e1abc1e983e080af003c175808f00be1a541f080b503e2015c08784688137006c0458a13001e00fe17b80fc8037006c01f8919001e0c0c31e401b803601fc48c401b8116284c1b889f113b20b5408d809b012203ac00d8039124e03ec068811b086e1d641268a188137026c50c808b1426031421b89188137022c50980c50742) (ReplayFast.packedGroup 5 0x300fa00041b880028003000c0008005069a02cc21980bc800b00040068060800301fc005800300fa000c000836b0c820da40c485891491000600183450002001417f8094800b000c1a2800100120252000c02300060cac19c834301220034000802d000e124c2748011000a10e427e400780060cac19c8343012200340038000801b000c17f80098012000a000c01b102220544f38a150002246a001c00f00fe0264002805d0036000c07e83a1019e00dc131805e8007003400180cf0b2610d400d8263121d001e00381a4800707b4001400d847a00ca003c07f001e001c29882fb001206ba003c0070c22007c0d74007801e001402e8007001e00340258005002a00e44b085df15762a44150828f0026036400b80d5074200fc0dd852d0031004e00d801d002a071c07d802101a6033c2b385a5064a012429980431971001e0578006801319f4009400780fe00540028007012e003c00e805b004e01c43598687004a102c21b842b00521b1c1238371038e1244004402980522a1c2594029803a2aec00b83a101fa27b416a89d4802f005c01484ce804b075c26e80250ba6047419a8d20805300ac05b80a8804b0474693401180c60072001c097131e0044014800306722a92008c0251386000c19c8010805300944e14011804a270c04b898f07de00444e4402586be00ca001c02512120d344e080251212000c00889c90036273c05080c5012202244e240039212000c04b898f066e06f4048832b1392006c050812d0cd6231c4e240258052273c01280031391009608d8025005209044e74029805200bc4e481b9012e263c71e8010805f02444e08029003600bc04e8089146900be19887e30fbe00040504029812e14c44c7402585be2732008c011094a025c4c7820b00c600d2008c0270036273421c807f002100862de8f1f0061007e0078531005e10dc01b4001825a198423a8000803b009c00d801d122e00dc298800e803b0044252803700461b1a008c4a50176005c0088533123a096c48481af094a19c408884ce8023129405d8049002e096c048890908e61334397871507720e1c31a40018002039c0d3400d8016088a000cebd0e5e1a8c0d8800101d20072001c00f002a00a433a800d004a000c149847f003e00f4080819d154a009c04880110042172a008c00d004a000c1498027002a067400882ba8053000c14d8025801e018c0018025001a040438686271d8e11fc7c285a70072033402b4025801e018c012800d08fe000c080870d05b1004600a8010804b003c0018101004a018c38640258116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22748 : (runProg 6 (evenMask 217) (s22748,get4 s22748 0) p22748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h68 h86 h88 h90 h100 h102 h104 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u68 Z1851 68) 100) 104)
  have u98 := (R u104 (R u100 (R u68 Z1857 68) 100) 104)
  have u116 := (R u104 (R u100 (R u68 Z1863 68) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4292 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R (R (R Z5389 u22 22) u86 86) u102 102),Z967,Z967⟩,⟨(R u42 Z2146 42),(R Z6547 u98 98),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3182,Z7665,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z239 65),Z4712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1317 90),(R Z5803 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2378,Z6901,Z2378,Z2378⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z517 15),Z4926,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1434 90),Z6123,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2635 113),(R Z7097 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u15 Z730 15),Z5167,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),Z6290,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2927 49),(R Z7290 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4336 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z5434 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6580 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3217,(R Z7696 u98 98),Z3217,Z3217⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4773,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1333 90),Z5837,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6971,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434⟩,⟨⟨(R u68 Z593 68),Z4955,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1494,Z6154,Z1494,Z1494⟩,⟨(R u113 Z2733 113),(R (R Z7128 u98 98) u99 99),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩,⟨⟨Z758,(R (R Z5206 u22 22) u86 86),Z758,Z758⟩,⟨(R Z1922 u102 102),Z6348,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u90 Z2995 90),(R Z7368 u99 99),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,Z5504,Z1141,Z1141⟩,⟨Z2319,Z6627,Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z7746 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z353,Z4800,Z353,Z353⟩,⟨Z1375,Z6031,Z1375,Z1375⟩,⟨(R u113 Z2529 113),(R Z6995 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3501⟩,⟨⟨(R u79 Z659 79),(R Z5023 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z6190,Z1536,Z1536⟩,⟨Z2781,Z7176,Z2781,Z2781⟩,Z3774⟩,⟨⟨(R u79 Z792 79),(R (R Z5315 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2006 104),(R Z6456 u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3057 127),(R Z7578 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R Z4617 u102 102),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨(R u24 Z1201 24),Z5707,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2352,Z6696,Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7815 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4877,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z6090 u116 116),Z1412,Z1412⟩,⟨(R u49 Z2546 49),Z7032,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3579⟩,⟨⟨Z706,(R (R Z5075 u22 22) u86 86),Z706,Z706⟩,⟨(R u24 Z1617 24),Z6228,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 Z2846 127),Z7236,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3874⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5354 u22 22) u86 86) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2121,(R Z6498 u99 99),Z2121,Z2121⟩,⟨(R (R Z3122 u108 108) u116 116),Z7632,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4300 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R (R Z5395 u22 22) u86 86),Z972,Z972⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6556 u98 98),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3197,(R Z7682 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z262,Z4724,Z262,Z262⟩,⟨(R u90 Z1321 90),(R Z5809 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6909,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3321⟩,⟨⟨(R u79 Z543 79),(R (R Z4937 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1438,(R Z6130 u98 98),Z1438,Z1438⟩,⟨(R Z2668 u36 36),(R Z7108 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3649⟩,⟨⟨(R u79 Z743 79),Z5183,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z6306,Z1873,Z1873⟩,⟨(R u113 Z2943 113),Z7332,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4356,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),Z5453,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6594 u99 99),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3223,Z7711,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4784 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1337 90),Z5858,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u104 Z2494 104),Z6978,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3458⟩,⟨⟨(R u68 Z608 68),Z4963,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1499,(R Z6159 u116 116),Z1499,Z1499⟩,⟨(R u113 Z2744 113),(R Z7135 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3741⟩,⟨⟨(R u15 Z763 15),Z5219,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,(R Z6411 u98 98),Z1931,Z1931⟩,⟨(R u90 Z3006 90),(R Z7395 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4534,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1176 u88 88),Z5596,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2330,(R Z6663 u116 116),Z2330,Z2330⟩,⟨(R u127 Z3253 127),(R Z7758 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4809,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1389,Z6043,Z1389,Z1389⟩,⟨(R u113 Z2533 113),(R Z7000 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521⟩,⟨⟨Z683,Z5035,Z683,Z683⟩,⟨(R u90 Z1545 90),(R Z6196 u98 98),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7185 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5323 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6478,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3071,(R Z7589 u98 98),Z3071,Z3071⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4640,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R Z5722 u102 102),Z1235,Z1235⟩,⟨Z2358,(R Z6702 u116 116),Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R Z7849 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z470,Z4891,Z470,Z470⟩,⟨(R u90 Z1421 90),Z6098,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2550 49),Z7041,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3596⟩,⟨⟨Z712,(R (R Z5084 u22 22) u86 86),Z712,Z712⟩,⟨(R Z1653 u88 88),Z6234,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2852 127),(R Z7245 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3880⟩,⟨⟨Z917,(R (R Z5362 u22 22) u86 86),Z917,Z917⟩,⟨(R Z2133 u106 106),Z6520,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),Z7642,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4264 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4305 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z5409 u22 22) u86 86),Z979,Z979⟩,⟨(R u42 Z2154 42),(R Z6562 u98 98),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3203,(R Z7686 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R Z271 u22 22),Z4736,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1325 90),(R Z5815 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6921,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3372⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z6135 u99 99),Z1447,Z1447⟩,⟨Z2700,(R Z7115 u116 116),Z2700,Z2700⟩,Z3665⟩,⟨⟨(R u79 Z747 79),(R (R Z5195 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z6314 u99 99),Z1893,Z1893⟩,⟨(R u113 Z2955 113),Z7341,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4428,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,Z5461,Z1063,Z1063⟩,⟨(R u44 Z2252 44),Z6608,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3227,(R Z7731 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z5867,Z1341,Z1341⟩,⟨(R u49 Z2510 49),(R Z6982 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3488⟩,⟨⟨(R u15 Z634 15),Z4991,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6164,Z1510,Z1510⟩,⟨Z2756,Z7159,Z2756,Z2756⟩,Z3760⟩,⟨⟨(R u15 Z767 15),Z5265,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,Z6434,Z1941,Z1941⟩,⟨(R u63 Z3025 63),Z7422,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4104⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4548,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u24 Z1187 24),Z5607,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2343,Z6668,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R Z7767 u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4835,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z6064 u98 98),Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z7010,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3551⟩,⟨⟨Z691,Z5047,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6210,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2806,(R Z7217 u98 98),Z2806,Z2806⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5341 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6486,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u44 Z3087 44),(R Z7596 u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),Z5741,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2362,Z6711,Z2362,Z2362⟩,(R u127 Z3291 127)⟩,⟨⟨(R u90 Z491 90),Z4901,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1425,Z6104,Z1425,Z1425⟩,⟨(R u113 Z2576 113),Z7051,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3615⟩,⟨⟨Z717,Z5090,Z717,Z717⟩,⟨(R Z1657 u88 88),(R Z6254 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2870,(R (R Z7254 u98 98) u116 116),Z2870,Z2870⟩,Z3884⟩,⟨⟨Z948,(R (R Z5370 u22 22) u86 86),Z948,Z948⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6532,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3153 127),(R Z7648 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4272 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4310 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z988 24),(R (R Z5415 u22 22) u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u44 Z2191 44),(R Z6567 u98 98),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3212,(R Z7691 u98 98),Z3212,Z3212⟩⟩,⟨⟨Z284,Z4749,Z284,Z284⟩,⟨(R u90 Z1329 90),Z5828,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6934,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3392⟩,⟨⟨Z562,(R (R Z4949 u22 22) u86 86),Z562,Z562⟩,⟨Z1478,Z6140,Z1478,Z1478⟩,⟨(R u49 Z2719 49),Z7122,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3682⟩,⟨⟨(R u79 Z751 79),(R (R Z5200 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,Z6336,Z1912,Z1912⟩,⟨(R u42 Z2968 42),(R (R Z7353 u98 98) u99 99),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z4056⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4464,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1074 u86 86),Z5495,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2261 44),(R Z6618 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3235 63),(R (R Z7739 u98 98) u99 99),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4795 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z5871,Z1366,Z1366⟩,⟨(R u113 Z2525 113),Z6990,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨(R u79 Z648 79),Z5009,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),Z6174,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2776 u22 22),Z7169,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3764⟩,⟨⟨(R u79 Z787 79),Z5300,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1948 u40 40),Z6446,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3049 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4120⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),(R Z4606 u102 102),(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨(R u24 Z1191 24),Z5683,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2348,(R Z6690 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R (R Z7794 u99 99) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z6079,Z1402,Z1402⟩,⟨(R u49 Z2542 49),Z7015,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3561⟩,⟨⟨Z697,Z5056,Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6219,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),(R Z7228 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5349 u22 22) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6492,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7622,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4696,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),(R Z5790 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u42 Z2366 42),(R Z6891 u98 98),(R u42 Z2366 42),(R u42 Z2366 42)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u90 Z502 90),Z4913,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1430,Z6112,Z1430,Z1430⟩,⟨(R u49 Z2597 49),Z7066,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩,⟨⟨Z721,(R Z5157 u102 102),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6278,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7269 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3980⟩,⟨⟨Z961,(R (R (R Z5385 u22 22) u86 86) u102 102),Z961,Z961⟩,⟨(R u42 Z2142 42),(R Z6538 u98 98),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3164 127),(R (R Z7657 u99 99) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R (R Z4280 u22 22) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4294 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5392 u22 22) u86 86),Z969,Z969⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z6548 u98 98),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3194,Z7666,Z3194,Z3194⟩⟩,⟨⟨Z244,Z4716,Z244,Z244⟩,⟨(R u90 Z1318 90),(R Z5805 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2384,Z6905,Z2384,Z2384⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z518 15),Z4931,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1435 90),Z6124,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7101,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3644⟩,⟨⟨(R u15 Z734 15),Z5168,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1788 u36 36),Z6291,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2930 49),(R Z7291 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5439,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2238 u108 108),(R Z6586 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3220,(R Z7697 u99 99),Z3220,Z3220⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4780,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1334 90),Z5853,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6972 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3452⟩,⟨⟨(R u68 Z599 68),(R Z4957 u102 102),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1495,Z6155,Z1495,Z1495⟩,⟨(R u113 Z2738 113),(R Z7131 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729⟩,⟨⟨(R u15 Z760 15),(R (R Z5207 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z6402,Z1923,Z1923⟩,⟨(R u90 Z2998 90),(R Z7374 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4078⟩⟩,⟨⟨⟨Z88,Z4512,Z88,Z88⟩,⟨Z1142,Z5506,Z1142,Z1142⟩,⟨Z2326,Z6628,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R Z7747 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4802,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1376,Z6032,Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R Z6997 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505⟩,⟨⟨(R u79 Z660 79),(R Z5025 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z6191,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2790,Z7177,Z2790,Z2790⟩,Z3793⟩,⟨⟨(R u79 Z794 79),(R (R Z5316 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2007 104),(R Z6458 u99 99),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3061 127),Z7582,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),(R Z4620 u102 102),(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨(R u24 Z1202 24),(R Z5717 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2353 42),Z6698,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3267 63),Z7817,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z455,Z4878,Z455,Z455⟩,⟨Z1413,(R Z6091 u116 116),Z1413,Z1413⟩,⟨(R u49 Z2547 49),(R Z7034 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3582⟩,⟨⟨Z707,(R (R Z5076 u22 22) u86 86),Z707,Z707⟩,⟨Z1629,Z6230,Z1629,Z1629⟩,⟨(R u127 Z2847 127),Z7237,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3875⟩,⟨⟨(R u90 Z904 90),(R (R Z5358 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2122,Z6503,Z2122,Z2122⟩,⟨(R (R Z3123 u108 108) u116 116),Z7639,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R (R Z4255 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4302 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,(R (R Z5404 u22 22) u86 86),Z974,Z974⟩,⟨(R u44 (R u42 Z2151 42) 44),(R (R Z6558 u98 98) u116 116),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3200,Z7683,Z3200,Z3200⟩⟩,⟨⟨(R Z268 u22 22),Z4731,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1322 90),(R Z5810 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2397 u106 106),(R Z6914 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3323⟩,⟨⟨(R u79 Z544 79),(R (R Z4939 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1439,(R Z6131 u98 98),Z1439,Z1439⟩,⟨Z2669,(R Z7109 u99 99),Z2669,Z2669⟩,Z3651⟩,⟨⟨(R u79 Z744 79),Z5186,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1874,(R Z6310 u98 98),Z1874,Z1874⟩,⟨(R u113 Z2946 113),(R Z7333 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4360,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1045 u22 22),(R Z5455 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6598 u99 99),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3224,Z7719,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4786 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1338 90),Z5859,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u104 Z2495 104),(R Z6979 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3460⟩,⟨⟨(R Z614 u108 108),Z4964,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1500,(R Z6160 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2745 113),(R Z7136 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩,⟨⟨(R u15 Z764 15),Z5220,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,(R Z6412 u98 98),Z1932,Z1932⟩,⟨(R u90 Z3009 90),(R Z7396 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4092⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4538,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1177 u88 88),(R Z5599 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2338,(R Z6664 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z7764 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),Z4810,(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨Z1390,Z6054,Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R Z7001 u99 99),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3524⟩,⟨⟨Z688,Z5043,Z688,Z688⟩,⟨(R Z1550 u86 86),(R Z6198 u99 99),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7186,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5324 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6479,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3073,(R Z7591 u98 98),Z3073,Z3073⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4644,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1256 u26 26),Z5731,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 Z2359 42),(R Z6706 u116 116),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3272 63),(R Z7852 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4892,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u90 Z1422 90),Z6099,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2551 49),Z7047,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3602⟩,⟨⟨Z714,(R (R Z5085 u22 22) u86 86),Z714,Z714⟩,⟨(R Z1654 u88 88),Z6242,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2855,Z7246,Z2855,Z2855⟩,Z3881⟩,⟨⟨Z922,(R (R (R Z5364 u22 22) u86 86) u102 102),Z922,Z922⟩,⟨(R Z2134 u106 106),(R Z6522 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7643 u98 98) u99 99),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4306 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z981 24),(R (R Z5412 u22 22) u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u42 Z2155 42),(R Z6563 u98 98),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3208,Z7687,Z3208,Z3208⟩⟩,⟨⟨(R Z272 u22 22),Z4740,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1326 90),(R Z5816 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2401,(R Z6929 u116 116),Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u79 Z555 79),(R (R Z4944 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z6136 u99 99),Z1452,Z1452⟩,⟨(R u49 Z2705 49),Z7116,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3670⟩,⟨⟨(R u79 Z748 79),(R (R Z5196 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,Z6319,Z1896,Z1896⟩,⟨(R u113 Z2956 113),Z7342,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4436 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),Z5462,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6614,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3228,Z7732,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4791 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,Z5868,Z1343,Z1343⟩,⟨(R u49 Z2514 49),(R Z6983 u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨(R u79 Z645 79),Z5001,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z6166,Z1516,Z1516⟩,⟨Z2767,Z7161,Z2767,Z2767⟩,Z3761⟩,⟨⟨(R u15 Z768 15),Z5266,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,Z6436,Z1942,Z1942⟩,⟨(R u63 Z3036 63),(R Z7424 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4108⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),(R Z4592 u102 102),(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨(R u24 Z1188 24),Z5655,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2344,Z6670,Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R Z7768 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4836,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z6067 u99 99),Z1399,Z1399⟩,⟨(R u113 Z2538 113),Z7012,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3553⟩,⟨⟨Z694,Z5051,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6211,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2814 63),Z7225,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6488,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u44 Z3091 44),(R Z7604 u99 99),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R (R Z4192 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z5747,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2363,Z6712,Z2363,Z2363⟩,(R u127 Z3292 127)⟩,⟨⟨Z496,(R (R Z4905 u22 22) u86 86),Z496,Z496⟩,⟨Z1426,Z6106,Z1426,Z1426⟩,⟨(R (R Z2593 u98 98) u116 116),Z7052,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3616⟩,⟨⟨Z718,(R Z5118 u102 102),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6256 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u24 Z2872 24),(R Z7255 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3885⟩,⟨⟨Z949,(R (R Z5371 u22 22) u86 86),Z949,Z949⟩,⟨(R u44 (R u42 Z2139 42) 44),(R (R Z6534 u98 98) u99 99),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3154 127),(R (R Z7649 u98 98) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4277 u22 22) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4312 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R Z5416 u22 22) u86 86),Z998,Z998⟩,⟨(R u44 Z2197 44),(R Z6568 u98 98),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3213,(R Z7693 u98 98),Z3213,Z3213⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4752 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1330 90),Z5829,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6943 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3393⟩,⟨⟨Z565,(R (R Z4950 u22 22) u86 86),Z565,Z565⟩,⟨Z1481,Z6146,Z1481,Z1481⟩,⟨(R u113 Z2727 113),(R Z7125 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨(R u79 Z752 79),(R (R Z5202 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R Z6338 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u42 Z2977 42),(R (R Z7359 u98 98) u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4058 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4470,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1075,Z5496,Z1075,Z1075⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6622,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3239 63),(R Z7742 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4796 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,Z5872,Z1369,Z1369⟩,⟨(R u113 Z2526 113),Z6991,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨(R u79 Z656 79),Z5010,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,Z6176,Z1530,Z1530⟩,⟨(R Z2777 u22 22),(R Z7170 u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3765⟩,⟨⟨(R u79 Z788 79),Z5301,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z6450,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z7486 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4124⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),(R Z4608 u102 102),(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨(R u24 Z1192 24),Z5700,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u42 Z2349 42),(R Z6691 u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3263 127),Z7806,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z6080,Z1403,Z1403⟩,⟨(R u49 Z2543 49),Z7025,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572⟩,⟨⟨Z702,(R (R Z5057 u22 22) u86 86),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6220,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2834 127),Z7232,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3861⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5350 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u42 Z2084 42),(R Z6494 u98 98),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3119 u116 116),Z7629,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4700,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,(R Z5791 u102 102),Z1280,Z1280⟩,⟨(R u42 Z2367 42),Z6893,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z507 u106 106),Z4920,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1431 90),Z6118,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2598 49),Z7067,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3635⟩,⟨⟨Z722,(R Z5163 u102 102),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6282 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2912,Z7270,Z2912,Z2912⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z964,(R (R (R Z5386 u22 22) u86 86) u102 102),Z964,Z964⟩,⟨(R u42 Z2143 42),(R Z6539 u98 98),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3166 127),(R Z7658 u99 99),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4296 u22 22) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,(R (R Z5393 u22 22) u86 86),Z970,Z970⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z6554 u98 98),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3195,Z7676,Z3195,Z3195⟩⟩,⟨⟨Z247,Z4720,Z247,Z247⟩,⟨(R u90 Z1319 90),(R Z5807 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2390,Z6906,Z2390,Z2390⟩,Z3318⟩,⟨⟨(R u15 Z531 15),Z4933,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1436 90),Z6126,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2652,Z7106,Z2652,Z2652⟩,Z3645⟩,⟨⟨(R u15 Z741 15),Z5179,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z6298,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2932 49),(R Z7322 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5440,Z1023,Z1023⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6587 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3221,Z7706,Z3221,Z3221⟩⟩,⟨⟨Z300,Z4781,Z300,Z300⟩,⟨(R u90 Z1335 90),Z5855,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2454,Z6974,Z2454,Z2454⟩,Z3455⟩,⟨⟨(R u68 Z602 68),Z4960,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1496,Z6156,Z1496,Z1496⟩,⟨(R u113 Z2739 113),(R Z7133 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨(R u15 Z761 15),Z5210,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,Z6406,Z1929,Z1929⟩,⟨Z3002,Z7375,Z3002,Z3002⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4518 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5587,Z1168,Z1168⟩,⟨Z2327,Z6660,Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R Z7755 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R Z4804 u102 102),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1387,Z6034,Z1387,Z1387⟩,⟨(R u113 Z2531 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨Z669,(R Z5027 u102 102),Z669,Z669⟩,⟨(R u90 Z1539 90),(R Z6194 u98 98),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2800 u102 102),(R Z7178 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3794⟩,⟨⟨Z810,(R (R (R Z5318 u22 22) u86 86) u102 102),Z810,Z810⟩,⟨(R Z2029 u99 99),Z6464,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3062 127),Z7587,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4632,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5720 u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u42 Z2355 42),Z6699,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3268 63),Z7839,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z459,Z4879,Z459,Z459⟩,⟨Z1414,Z6094,Z1414,Z1414⟩,⟨(R u49 Z2548 49),Z7036,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3589⟩,⟨⟨Z708,(R (R Z5077 u22 22) u86 86),Z708,Z708⟩,⟨Z1644,Z6231,Z1644,Z1644⟩,⟨(R u127 Z2849 127),(R Z7238 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3878⟩,⟨⟨(R u90 Z905 90),(R (R Z5360 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z2130 u106 106),Z6504,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R Z7640 u116 116),Z3124,Z3124⟩,(R (R Z4256 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4303 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z975 24),(R (R Z5405 u22 22) u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R (R Z6559 u98 98) u116 116),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3201,Z7684,Z3201,Z3201⟩⟩,⟨⟨Z269,Z4732,Z269,Z269⟩,⟨(R u90 Z1323 90),(R Z5811 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2398 u102 102),Z6915,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3324⟩,⟨⟨(R u79 Z545 79),(R (R Z4940 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1440,(R Z6132 u98 98),Z1440,Z1440⟩,⟨(R Z2670 u36 36),Z7110,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3661⟩,⟨⟨(R u79 Z745 79),Z5188,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1879,(R Z6311 u98 98),Z1879,Z1879⟩,⟨(R u113 Z2952 113),(R Z7334 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4362,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),Z5458,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2248 44),(R Z6599 u99 99),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3225,Z7722,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4787 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1339 90),Z5860,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2503 u108 108),Z6980,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3465⟩,⟨⟨(R u15 Z621 15),Z4980,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z6162,Z1503,Z1503⟩,⟨Z2750,Z7146,Z2750,Z2750⟩,Z3758⟩,⟨⟨(R u15 Z765 15),Z5236,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,(R Z6414 u99 99),Z1933,Z1933⟩,⟨(R Z3012 u106 106),Z7397,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4544,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),Z5605,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2339,Z6666,Z2339,Z2339⟩,⟨(R u127 Z3255 127),(R Z7765 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z6062 u98 98),Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R (R Z7006 u99 99) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3525⟩,⟨⟨Z689,Z5044,Z689,Z689⟩,⟨Z1553,Z6202,Z1553,Z1553⟩,⟨(R (R Z2804 u86 86) u102 102),Z7187,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5325 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2064 104),Z6480,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u44 Z3085 44),(R Z7593 u98 98),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4648,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1259 u26 26),Z5739,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u42 Z2360 42),(R Z6707 u116 116),(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u63 Z3273 63)⟩,⟨⟨Z486,Z4894,Z486,Z486⟩,⟨(R u90 Z1423 90),Z6102,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2572 113),Z7049,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3613⟩,⟨⟨Z715,(R (R Z5086 u22 22) u86 86),Z715,Z715⟩,⟨Z1655,Z6246,Z1655,Z1655⟩,⟨Z2859,Z7247,Z2859,Z2859⟩,Z3882⟩,⟨⟨Z939,(R (R Z5367 u22 22) u86 86),Z939,Z939⟩,⟨Z2135,Z6528,Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R Z7644 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4268 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4307 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z983 24),(R (R Z5413 u22 22) u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u42 Z2156 42),(R Z6564 u98 98),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3209,(R (R Z7688 u98 98) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R Z273 u22 22),Z4745,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1327 90),Z5823,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6930,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3378⟩,⟨⟨(R u79 Z556 79),(R (R Z4946 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z6138,Z1470,Z1470⟩,⟨(R u49 Z2706 49),Z7117,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3672⟩,⟨⟨(R u79 Z749 79),(R (R Z5197 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,Z6328,Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z7343 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R Z5477 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6615,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3229,(R (R Z7733 u98 98) u99 99),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4793 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,Z5869,Z1355,Z1355⟩,⟨(R u49 Z2518 49),Z6984,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨(R u79 Z646 79),Z5006,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6168,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2774,Z7162,Z2774,Z2774⟩,Z3762⟩,⟨⟨(R u79 Z785 79),(R Z5281 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1943,(R Z6438 u116 116),Z1943,Z1943⟩,⟨(R u63 Z3037 63),Z7432,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4112⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),(R Z4600 u102 102),(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R u24 Z1189 24),Z5661,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2345,Z6671,Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R Z7774 u99 99),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4850 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z6070,Z1400,Z1400⟩,⟨(R u113 Z2540 113),(R Z7013 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3555⟩,⟨⟨Z695,Z5052,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6212,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2815 63),Z7226,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5346 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6490,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3101,Z7606,Z3101,Z3101⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z5748,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2364,Z6889,Z2364,Z2364⟩,(R u127 Z3293 127)⟩,⟨⟨(R u90 Z497 90),Z4909,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1427,Z6108,Z1427,Z1427⟩,⟨Z2594,Z7056,Z2594,Z2594⟩,Z3618⟩,⟨⟨Z719,Z5137,Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2888 104),(R (R Z7262 u99 99) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3886⟩,⟨⟨Z950,(R (R Z5372 u22 22) u86 86),Z950,Z950⟩,⟨(R u44 (R u42 Z2140 42) 44),(R (R Z6535 u98 98) u99 99),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3162 127),(R Z7650 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4278 u22 22) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R Z5417 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2231,(R Z6578 u99 99),Z2231,Z2231⟩,⟨Z3214,(R (R Z7694 u98 98) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4768 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1331 90),Z5831,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6965,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3395⟩,⟨⟨(R u44 Z581 44),(R (R Z4951 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1482,Z6147,Z1482,Z1482⟩,⟨(R u113 Z2731 113),Z7126,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨(R u79 Z755 79),(R (R Z5204 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),Z6346,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2987 u26 26),(R Z7360 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4060 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4480 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5497,Z1129,Z1129⟩,⟨Z2300,Z6623,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7744 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4797 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5915 u98 98),Z1370,Z1370⟩,⟨(R u113 Z2527 113),(R (R Z6992 u98 98) u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨(R u79 Z657 79),Z5011,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1532 90),Z6182,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2778 u22 22),(R Z7171 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3767⟩,⟨⟨(R u79 Z790 79),Z5308,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2001 u40 40),Z6451,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),(R Z7568 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z4612 u102 102),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u24 Z1199 24),Z5701,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2350,Z6694,Z2350,Z2350⟩,⟨Z3264,Z7807,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),Z4857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z6087,Z1404,Z1404⟩,⟨(R u49 Z2544 49),Z7026,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨Z704,Z5071,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6222 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2837 127),Z7234,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3866⟩,⟨⟨(R Z887 u22 22),(R (R Z5351 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u42 Z2089 42),(R Z6495 u98 98),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3120 u108 108),(R Z7630 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4704,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,(R Z5792 u102 102),Z1287,Z1287⟩,⟨Z2368,Z6897,Z2368,Z2368⟩,(R u127 Z3297 127)⟩,⟨⟨Z512,(R (R Z4921 u22 22) u86 86),Z512,Z512⟩,⟨(R u90 Z1432 90),Z6120,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2610 49),Z7070,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨Z723,(R Z5164 u102 102),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6283 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2920 49),Z7279,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z3988 u22 22) u86 86)⟩,⟨⟨Z965,(R (R (R Z5387 u22 22) u86 86) u102 102),Z965,Z965⟩,⟨(R u42 Z2144 42),(R Z6540 u98 98),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3175,(R Z7659 u99 99),Z3175,Z3175⟩,(R (R Z4284 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4298 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z971 24),(R (R Z5394 u22 22) u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6555 u98 98),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3196,Z7677,Z3196,Z3196⟩⟩,⟨⟨Z249,Z4722,Z249,Z249⟩,⟨(R u90 Z1320 90),(R Z5808 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6907 u98 98),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3320⟩,⟨⟨(R u79 Z539 79),Z4935,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1437,Z6128,Z1437,Z1437⟩,⟨Z2665,Z7107,Z2665,Z2665⟩,Z3647⟩,⟨⟨(R u79 Z742 79),Z5180,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z7331,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z5442,Z1038,Z1038⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6588 u99 99),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3222,Z7710,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z305 15),Z4782,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1336 90),Z5857,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2478 u40 40),Z6976,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3456⟩,⟨⟨(R u68 Z605 68),Z4962,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1497,(R Z6158 u116 116),Z1497,Z1497⟩,⟨(R u113 Z2743 113),(R (R Z7134 u98 98) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨(R u15 Z762 15),Z5211,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,(R Z6410 u98 98),Z1930,Z1930⟩,⟨(R u90 Z3004 90),Z7393,(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4522,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1174,(R Z5589 u102 102),Z1174,Z1174⟩,⟨Z2329,(R Z6662 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3252 127),(R Z7757 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z4807,(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1388,Z6038,Z1388,Z1388⟩,⟨(R u113 Z2532 113),(R Z6999 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3519⟩,⟨⟨Z671,Z5032,Z671,Z671⟩,⟨Z1542,(R Z6195 u98 98),Z1542,Z1542⟩,⟨(R Z2801 u86 86),Z7180,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3795⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5321 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6471,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3063 127),(R (R Z7588 u98 98) u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4168⟩⟩,⟨⟨⟨Z194,Z4636,Z194,Z194⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5721 u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2357,Z6700,Z2357,Z2357⟩,⟨(R u63 Z3269 63),Z7842,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z460,Z4890,Z460,Z460⟩,⟨(R Z1416 u26 26),Z6095,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2549 49),Z7037,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3595⟩,⟨⟨Z710,(R (R (R Z5079 u22 22) u86 86) u102 102),Z710,Z710⟩,⟨Z1645,Z6232,Z1645,Z1645⟩,⟨(R u127 Z2850 127),Z7240,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩,⟨⟨(R Z913 u86 86),(R (R Z5361 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2131 u106 106),Z6518,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),Z7641,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4304 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z977 24),(R (R Z5406 u22 22) u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u42 Z2153 42),(R (R Z6560 u98 98) u116 116),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3202,(R Z7685 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4735 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1324 90),(R Z5812 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6920,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3325⟩,⟨⟨(R u79 Z550 79),(R (R Z4941 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1445,(R Z6134 u99 99),Z1445,Z1445⟩,⟨(R Z2671 u36 36),Z7114,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3663⟩,⟨⟨(R u79 Z746 79),(R (R Z5193 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z6312 u98 98),Z1892,Z1892⟩,⟨(R u113 Z2953 113),(R Z7340 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),Z5460,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2249 44),(R Z6600 u99 99),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3226,(R Z7730 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4788 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1340 90),Z5864,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u49 Z2509 49),Z6981,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3467⟩,⟨⟨(R u15 Z622 15),Z4989,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z6163,Z1504,Z1504⟩,⟨Z2753,Z7151,Z2753,Z2753⟩,Z3759⟩,⟨⟨(R u15 Z766 15),Z5245,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,Z6419,Z1934,Z1934⟩,⟨Z3018,(R Z7413 u98 98),Z3018,Z3018⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4546,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),Z5606,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2342,Z6667,Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R (R Z7766 u98 98) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4827,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z6063 u98 98),Z1393,Z1393⟩,⟨(R u113 Z2536 113),(R Z7007 u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3546⟩,⟨⟨Z690,Z5045,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6204,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7200,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5326 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2065 104),(R Z6482 u116 116),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3086,(R (R Z7594 u98 98) u116 116),Z3086,Z3086⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4676,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z5740,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2361 42),(R Z6708 u116 116),(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u90 Z488 90),Z4898,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1424 90),Z6103,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2574 113),(R Z7050 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3614⟩,⟨⟨Z716,(R (R Z5087 u22 22) u86 86),Z716,Z716⟩,⟨(R Z1656 u88 88),Z6250,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2860,(R Z7249 u98 98),Z2860,Z2860⟩,Z3883⟩,⟨⟨Z940,(R (R Z5369 u22 22) u86 86),Z940,Z940⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6530,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3152 127),(R Z7646 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4308 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z5414 u22 22) u86 86),Z985,Z985⟩,⟨Z2189,(R Z6566 u98 98),Z2189,Z2189⟩,⟨Z3211,(R Z7689 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z275,Z4748,Z275,Z275⟩,⟨(R u90 Z1328 90),Z5824,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6931,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3380⟩,⟨⟨(R u79 Z557 79),(R (R Z4948 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z6139,Z1471,Z1471⟩,⟨(R u49 Z2707 49),(R Z7118 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3680⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z6334,Z1911,Z1911⟩,⟨Z2965,Z7345,Z2965,Z2965⟩,Z4052⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4460,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1072 u86 86),(R Z5478 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6616,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u63 Z3232 63),(R (R (R Z7738 u98 98) u99 99) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4794 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z5870,Z1364,Z1364⟩,⟨(R u49 Z2524 49),Z6986,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R u79 Z647 79),Z5008,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6170,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2775 u22 22),Z7168,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3763⟩,⟨⟨(R u79 Z786 79),Z5299,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,Z6442,Z1944,Z1944⟩,⟨(R u127 Z3045 127),(R Z7434 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z4604 u102 102),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u24 Z1190 24),(R Z5672 u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2347,Z6672,Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7783 u99 99),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z6071,Z1401,Z1401⟩,⟨Z2541,Z7014,Z2541,Z2541⟩,Z3559⟩,⟨⟨Z696,Z5054,Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6218,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2824 63),Z7227,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3843⟩,⟨⟨Z864,(R (R Z5348 u22 22) u86 86),Z864,Z864⟩,⟨(R u104 Z2076 104),Z6491,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3110,Z7611,Z3110,Z3110⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4692,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z5750,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2365 42),Z6890,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u90 Z499 90),Z4910,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1429,Z6110,Z1429,Z1429⟩,⟨(R u49 Z2596 49),(R Z7065 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3620⟩,⟨⟨Z720,Z5140,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6270,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2899 104),(R Z7263 u99 99),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3976⟩,⟨⟨Z952,(R (R (R Z5384 u22 22) u86 86) u102 102),Z952,Z952⟩,⟨(R u42 Z2141 42),(R (R Z6536 u98 98) u99 99),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3163 127),(R Z7651 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R (R Z4279 u22 22) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z5432,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6579 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3215,(R Z7695 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4769,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1332 90),Z5833,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6970,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨(R Z586 u4 4),Z4953,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1491,Z6148,Z1491,Z1491⟩,⟨(R u113 Z2732 113),Z7127,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩,⟨⟨(R u79 Z757 79),(R (R Z5205 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),Z6347,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2992,(R Z7361 u98 98),Z2992,Z2992⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4492,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1130 24),Z5503,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2318,Z6624,Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z349,(R (R Z4798 u22 22) u86 86),Z349,Z349⟩,⟨Z1371,Z6030,Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R Z6993 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500⟩,⟨⟨(R u79 Z658 79),(R Z5021 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1533 90),Z6186,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2779 u22 22),Z7172,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3769⟩,⟨⟨(R u79 Z791 79),(R (R Z5314 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2002 u40 40),(R Z6454 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),Z7577,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),(R Z4616 u102 102),(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨(R u24 Z1200 24),Z5704,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2351,Z6695,Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7813,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4873 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,Z6088,Z1411,Z1411⟩,⟨(R u49 Z2545 49),(R Z7031 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨Z705,(R (R Z5073 u22 22) u86 86),Z705,Z705⟩,⟨Z1606,Z6226,Z1606,Z1606⟩,⟨(R u127 Z2841 127),(R Z7235 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3868⟩,⟨⟨(R Z888 u26 26),(R (R Z5352 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2109,(R Z6496 u98 98),Z2109,Z2109⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7631 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R (R Z4253 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1316 90),(R Z5795 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2377,Z6900,Z2377,Z2377⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z513 15),Z4924,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1433 90),Z6122,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2633 113),Z7081,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3641⟩,⟨⟨(R u15 Z726 15),Z5166,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1735 u36 36),Z6286,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2921 49),Z7288,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3992⟩,⟨⟨Z966,(R (R (R Z5388 u22 22) u86 86) u102 102),Z966,Z966⟩,⟨(R u42 Z2145 42),(R Z6546 u98 98),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3177,Z7663,Z3177,Z3177⟩,(R (R Z4290 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22748 ok22748)
