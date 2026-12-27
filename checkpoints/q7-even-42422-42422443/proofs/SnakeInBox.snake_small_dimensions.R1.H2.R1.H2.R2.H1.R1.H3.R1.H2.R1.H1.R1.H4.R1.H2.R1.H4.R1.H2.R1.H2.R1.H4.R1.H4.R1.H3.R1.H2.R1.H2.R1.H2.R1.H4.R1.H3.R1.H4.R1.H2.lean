import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s29990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047745040) (lf 9002983994349209714758) (lf 57349)) (node (lf 3154485265) (lf 1116994970222805036) (lf 3154485265) (lf 3154485265)) (node (lf 119311441649815) (lf 1004410480989077554) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 972854492574449676) (lf 8389615723) (lf 8389615723))) (node (node (lf 9887652997286160605188) (lf 878307492936286266) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 68723570860077) (lf 9150449853951027707962) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853205) (lf 1004418178912763974) (lf 14832853205) (lf 14832853205)) (node (lf 8658067553) (lf 1044956066809085972) (lf 8658067553) (lf 8658067553))) (node (node (lf 14496825480) (lf 1134986279256424464) (lf 14496825480) (lf 14496825480)) (node (lf 7047012361) (lf 105012487421960) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266164902) (lf 7748263089678137262088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 8560136024794692288562) (lf 3309867) (lf 3309867))) (node (node (lf 1319069) (lf 1134992876326191132) (lf 1319069) (lf 1319069)) (node (lf 120410953392339) (lf 12818251796) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 9002983960264349253640) (lf 16846315699) (lf 16846315699)) (node (lf 3359067) (lf 8117450201319434911804) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 878304192388087836) (lf 8117540285406610391122) (lf 872488965)) (node (lf 12550856883) (lf 1117009263874179116) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 111057050353720) (lf 8120967257) (lf 8120967257)) (node (lf 68727732019293) (lf 891806189405683732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13892706439) (lf 1135014321366990912) (lf 13892706439) (lf 13892706439)) (node (lf 16980091037) (lf 9298113881832055013440) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 1044946171204460618) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 8117414160427787976742) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043618171440365453450) (lf 8043600150440423374864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15772278987) (lf 1004418174752014344) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 6936741458422261956616) (lf 16040943819) (lf 16040943819)) (node (lf 3326265) (lf 1098976173398786098) (lf 3326265) (lf 3326265))) (node (node (lf 10847144912192639614982) (lf 8855301932278463594524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51133264076883) (lf 122610311200788) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104664576213) (lf 9002758782482003574796) (lf 139104664576213) (lf 139104664576213)) (node (lf 3195235) (lf 7969939299124273365052) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 113262784528428) (lf 1099005860212736104) (lf 11208417415)) (node (lf 65424767508519) (lf 8855256906177794457646) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072629275) (lf 945859282216828988) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975708) (lf 909830483788398612) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570207763) (lf 1008923977362178134) (lf 5570207763) (lf 5570207763)) (node (lf 1153027620231151776) (lf 8855392031758801862734) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005191840) (lf 1044953873624399960) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 9002812842170206535722) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 7822347307946563190800) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14832672909) (lf 860280996711710732) (lf 14832672909) (lf 14832672909)) (node (lf 7449927759) (lf 882780298319167496) (lf 7449927759) (lf 7449927759)) (node (lf 3293509) (lf 1098986069003108408) (lf 3293509) (lf 3293509))) (node (node (lf 102816082649227) (lf 9150566931048665137180) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 1004411579695415334) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 76973062160396) (lf 16712130775) (lf 16712130775)) (node (lf 3482023) (lf 7969885260326791331908) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403029131) (lf 954870335063883822) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550600218) (lf 9150548926545760272430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 972885278027612228) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 972886377069330452) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 7084252365015470014480) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 127558314983528) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 8117459198623085019178) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 8855446040869469945872) (lf 1269903) (lf 1269903)) (node (lf 1695889) (lf 990868890211549196) (lf 1695889) (lf 1695889)) (node (lf 7584194665) (lf 9002857859474782650376) (lf 7584194665) (lf 7584194665)) (node (lf 3457359) (lf 115455969345592) (lf 3457359) (lf 3457359))) (node (node (lf 7315234829) (lf 1116988373152940076) (lf 7315234829) (lf 7315234829)) (node (lf 1098997070630109380) (lf 1099000915765919782) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950812216) (lf 882782500026875916) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3391869) (lf 9002983993249698086980) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 90119) (lf 878307490117713936) (lf 1044943972449714246) (lf 90119)) (node (lf 7583686673) (lf 963875879145439276) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061472918) (lf 990889780932476978) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 9003001976861882023948) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537279629) (lf 981891933633462330) (lf 10537279629) (lf 10537279629)) (node (lf 68723839311901) (lf 9298140900131284402234) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853149) (lf 1044943978019749958) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 1099005860212703252) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 7600842263873569800208) (lf 6107144219) (lf 6107144219)) (node (lf 7047159817) (lf 1004393985495842824) (lf 7047159817) (lf 7047159817)) (node (lf 13282196226605860044900) (lf 9002641686692668473352) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211569) (lf 8117459203021131530290) (lf 3211569) (lf 3211569))) (node (node (lf 1319057) (lf 8855220867485170778140) (lf 1319057) (lf 1319057)) (node (lf 120410819158163) (lf 122608163454996) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867123) (lf 1044909887589253128) (lf 68727597867123) (lf 68727597867123)) (node (lf 3244381) (lf 7453376421863937851452) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 8560280157574954451026) (lf 4630618117)) (node (lf 16308986035) (lf 1117010363385823276) (lf 16308986035) (lf 16308986035)) (node (lf 14564384981) (lf 12818677816) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366077) (lf 103358120001556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140973581) (lf 1008919579315667022) (lf 1140973581) (lf 1140973581)) (node (lf 516151) (lf 9298122889031309770816) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 1099000918181838922) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 7969876236634862157862) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 7084387473004291375120) (lf 51129237020685) (lf 51129237020685)) (node (lf 15772246155) (lf 1004423672310235144) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 765686710691774472) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 972880879511109688) (lf 3522875) (lf 3522875))) (node (node (lf 12282290311) (lf 8265069172313467502620) (lf 12282290311) (lf 12282290311)) (node (lf 51132995625029) (lf 14966161428) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 765688909715030028) (lf 16712114389) (lf 16712114389)) (node (lf 3342691) (lf 9002956967253887303740) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 123158389325868) (lf 1122313) (lf 1122313)) (node (lf 855784546461073558) (lf 7822284274044454305838) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733439179) (lf 1044938474623066172) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054572732) (lf 1044938474622779412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 1008926176385433690) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 8855401038958056620110) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1098997064119550015) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 1044928579018096682) (lf 3260685) (lf 3260685))) (node (node (lf 270351) (lf 8855364976076177129488) (lf 270351) (lf 270351)) (node (lf 61028197556239) (lf 1004406080392364044) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194343) (lf 990866690986672136) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 1044943972181000248) (lf 3227975) (lf 3227975))) (node (node (lf 102266259726474) (lf 9298167905236374257692) (lf 102266259726474) (lf 102266259726474)) (node (lf 121510599237843) (lf 1004418176765280294) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781975) (lf 7453331359479384997900) (lf 16577781975) (lf 16577781975)) (node (lf 3277173) (lf 9002902928456405270596) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13624270987) (lf 1080971124630487086) (lf 13624270987) (lf 13624270987)) (node (lf 138001394393259) (lf 9298239972726016966702) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 1004423676336767044) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 1098987168514752532) (lf 2056431) (lf 2056431))) (node (node (lf 1761431) (lf 9297861653864642740240) (lf 1761431) (lf 1761431)) (node (lf 56630151012359) (lf 8855446079352376918102) (lf 56630151012359) (lf 56630151012359)) (node (lf 7047274567) (lf 1099005867393450088) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 9002956957358282653738) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 9298239956233342550032) (lf 1564823) (lf 1564823)) (node (lf 1974417) (lf 1044957718492545036) (lf 1974417) (lf 1974417)) (node (lf 140753663541480) (lf 882780301003620360) (lf 140753663541480) (lf 140753663541480)) (node (lf 3227987) (lf 118754504278072) (lf 3227987) (lf 3227987))) (node (node (lf 3154468879) (lf 927841584031383596) (lf 3154468879) (lf 3154468879)) (node (lf 48934106587207) (lf 1004410480452206634) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 8117459182130410602508) (lf 136905775554777) (lf 136905775554777)) (node (lf 3506557) (lf 1044942872938086468) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891930814890000) (lf 9002956974950468698186) (lf 77978150488493595035746308)) (node (lf 7583834129) (lf 1116998268757737516) (lf 7583834129) (lf 7583834129)) (node (lf 5973401685) (lf 122607492759602) (lf 5973401685) (lf 5973401685)) (node (lf 16846315739) (lf 91263223513108) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 1135014320964337722) (lf 5301739535) (lf 5301739535)) (node (lf 12953559227) (lf 7896134310629814681664) (lf 12953559227) (lf 12953559227)) (node (lf 123709890928797) (lf 1098987168514957382) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050873) (lf 882796790993584166) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 8264925050528321617936) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 891787497707831304) (lf 16712081641) (lf 16712081641)) (node (lf 3195187) (lf 7969939293626715226162) (lf 3195187) (lf 3195187))) (node (node (lf 15100813457) (lf 8855274910680699322396) (lf 15100813457) (lf 15100813457)) (node (lf 133605092909203) (lf 122608834625556) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 846753699786293260) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375457) (lf 8560181066288524214332) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 8560280160873489334360) (lf 4764803079)) (node (lf 1548467) (lf 1135026961187029036) (lf 1548467) (lf 1548467)) (node (lf 136904298930389) (lf 134148203995192) (lf 136904298930389) (lf 136904298930389)) (node (lf 114852675792889672658419772) (lf 115454224302100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9731956877) (lf 963886874261880899) (lf 9731956877) (lf 9731956877)) (node (lf 1564855) (lf 8855446067257749012544) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695256) (lf 1044950569250971730) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 9002956955159259398182) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 7600923328666862616592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1810635) (lf 74774039224328) (lf 1810635) (lf 1810635)) (node (lf 13429734148749317144620) (lf 7453286321284087955464) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408193) (lf 1098981670956531768) (lf 3408193) (lf 3408193))) (node (node (lf 1908903) (lf 8265096193911231774748) (lf 1908903) (lf 1908903)) (node (lf 46734814781461) (lf 860285396503117862) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 846753699786588172) (lf 8121147507) (lf 8121147507)) (node (lf 3178861) (lf 9002983988851651575868) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1122439) (lf 136352529055788) (lf 1122439) (lf 1122439)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 1098983325056270396) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 945863679390810132) (lf 1056863) (lf 1056863))) (node (node (lf 945853788618670227) (lf 1080987068958376032) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1614019) (lf 8043744303011894837332) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1044957723861254236) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 8560136020396645777450) (lf 3457297) (lf 3457297))) (node (node (lf 188431) (lf 9150539902853831098384) (lf 188431) (lf 188431)) (node (lf 13893198023) (lf 891817738975625228) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 7231970428395444469768) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 972888576092618808) (lf 3162443) (lf 3162443))) (node (node (lf 1053944579064422538) (lf 837765192095219756) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134705007206611) (lf 1004423674323501094) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 8560136003903971360780) (lf 2039929) (lf 2039929)) (node (lf 3424633) (lf 9002920942854914785348) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029082) (lf 8855401025763917086774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 107764958199876) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 1098989367538040852) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 864770297587662864) (lf 14429905047) (lf 14429905047)) (node (lf 1035941177349128326) (lf 9150593986731289870426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 134155384815724) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 1044928579286925354) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 864776894657429532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618231379) (lf 1098955282677751820) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 9002902895471056437256) (lf 7718199347) (lf 7718199347)) (node (lf 3424597) (lf 1098999263142838328) (lf 3424597) (lf 3424597))) (node (node (lf 96218744414351) (lf 1080963973643681836) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 1044957720505810986) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185305) (lf 8117477196528920117260) (lf 141303956185305) (lf 141303956185305)) (node (lf 3408255) (lf 909835983628353606) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 990902975944425546) (lf 1204363)) (node (lf 1369155863667114000) (lf 1117005965339246636) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 8120901719) (lf 107764957872184) (lf 8120901719) (lf 8120901719)) (node (lf 16846119099) (lf 972868784883023892) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 981891934036115520) (lf 13892722831) (lf 13892722831)) (node (lf 139100906021021) (lf 7896161332227578953792) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832803997) (lf 1004421477716131914) (lf 14832803997) (lf 14832803997)) (node (lf 17249018097) (lf 990883183661088806) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 6863008529720864587792) (lf 14698111123) (lf 14698111123)) (node (lf 12175328513094792527882) (lf 1004411577682149384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 1044909887320129544) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 972875383295377458) (lf 3424567) (lf 3424567))) (node (node (lf 417827) (lf 7822284264148849655836) (lf 417827) (lf 417827)) (node (lf 8929188018558074372242) (lf 122609640030228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 990868890009632780) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3490145) (lf 8117477222917199183932) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 107214597963820) (lf 9003056061838852423768) (lf 11208302727)) (node (lf 16376103090) (lf 1117024657037197356) (lf 16376103090) (lf 16376103090)) (node (lf 1117015867454570708) (lf 1004410481660166204) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139105067245789) (lf 7248216084) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1204243) (lf 1080980471888609364) (lf 1204243) (lf 1204243)) (node (lf 4362543137) (lf 9298239982621621616704) (lf 4362543137) (lf 4362543137)) (node (lf 12987084341976450662432) (lf 1098993765584724050) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178761) (lf 8560280133385698639910) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228684) (lf 8265006115321614434320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14832722061) (lf 76972189450252) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 8560090965708674318344) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 972885277557686328) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 860290894061338662) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798647) (lf 945832893065134092) (lf 7986798647) (lf 7986798647)) (node (lf 3309933) (lf 1044938474891575356) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2885787659) (lf 864786790262095907) (lf 2885787659) (lf 2885787659)) (node (lf 33539064487979) (lf 8265096203806836424750) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 909834883244310596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 107759387836436) (lf 909407) (lf 909407))) (node (node (lf 1243039678052057092) (lf 1135039060579942512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1613893) (lf 8265123246295321624660) (lf 1613893) (lf 1613893)) (node (lf 133056612319426) (lf 1098999263142862940) (lf 133056612319426) (lf 133056612319426)) (node (lf 3277077) (lf 8560172049193664806954) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 9150548910053085855760) (lf 1319055) (lf 1319055)) (node (lf 13893165199) (lf 945860934504169484) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 7969840191345168711688) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 1098989367538040888) (lf 3293515) (lf 3293515))) (node (node (lf 59927477723179) (lf 963865983540641836) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704738771141) (lf 91266713640998) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306077753) (lf 7748515293456293724172) (lf 66528306077753) (lf 66528306077753)) (node (lf 3539321) (lf 945863681135755332) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9887580933094851559428) (lf 981891933365026870) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35738222026797) (lf 7896071256936496496698) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 1098986069003329604) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445859000902036996286) (lf 1098993765584617492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 118757994446984) (lf 981863889644126224) (lf 118757994446984) (lf 118757994446984)) (node (lf 7047012421) (lf 9298240000213807661152) (lf 7047012421) (lf 7047012421)) (node (lf 16040911015) (lf 630578718380752904) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 97863783088178) (lf 3326247) (lf 3326247))) (node (node (lf 6509830173) (lf 981870486713892892) (lf 6509830173) (lf 6509830173)) (node (lf 102157552558725185994768402) (lf 122606686879764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 8117513223126915891208) (lf 16443662547) (lf 16443662547)) (node (lf 3473751) (lf 7305793462074738245692) (lf 3473751) (lf 3473751))) (node (node (lf 1071961176664260750) (lf 954865381221548076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 1098971775352168490) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315186392) (lf 945832894810177548) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 3539327) (lf 9002956972751445442630) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90117) (lf 878297594512916496) (lf 8560280150977884684358) (lf 90117)) (node (lf 7583686701) (lf 1135009369000722476) (lf 7583686701) (lf 7583686701)) (node (lf 9076798002144061571270) (lf 1004411580500721714) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 9002983962463372509196) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720907) (lf 927848738104918074) (lf 86321394720907) (lf 86321394720907)) (node (lf 68723570860061) (lf 9298023806540972556346) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 1004421477447696454) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067521) (lf 120953527566356) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 6715398548333900709904) (lf 1269787) (lf 1269787)) (node (lf 7047159877) (lf 74773166194696) (lf 7047159877) (lf 7047159877)) (node (lf 1908841) (lf 8117197971152999383048) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 9002857882564526833714) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 7084333436405832597532) (lf 10805813393) (lf 10805813393)) (node (lf 133605092925651) (lf 14965735444) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 8560280116893024223240) (lf 16309182643) (lf 16309182643)) (node (lf 3391835) (lf 8560172059089269456956) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 878307490923020316) (lf 8560262143176444936274) (lf 1409359877)) (node (lf 12282388627) (lf 1135023662652096556) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498068) (lf 115461539381304) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727732019261) (lf 1098971775351734292) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13892968591) (lf 954876383787122766) (lf 13892968591) (lf 13892968591)) (node (lf 1135012671898730652) (lf 8265105220901695832128) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778327) (lf 1044957722653294666) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 8560136018197622521894) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 8264961079325340647440) (lf 1286173) (lf 1286173)) (node (lf 13893197963) (lf 972882532000006152) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 882808885621522488) (lf 3359035) (lf 3359035))) (node (node (lf 12282355879) (lf 9150449837458353291292) (lf 12282355879) (lf 12282355879)) (node (lf 48933972369477) (lf 127550328922132) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549875) (lf 765688906225369100) (lf 16980549875) (lf 16980549875)) (node (lf 3228003) (lf 8117513251714218213436) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355901063) (lf 116561319460908) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855654) (lf 7084387489496965791790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 972880879981101116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975676) (lf 945859281344233492) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5570256915) (lf 1080981571400237142) (lf 5570256915) (lf 5570256915)) (node (lf 1153027620231151776) (lf 9298113889528636407886) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 1044953867785855064) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 882798990016839722) (lf 3178765) (lf 3178765))) (node (node (lf 990895282853224588) (lf 7896134284241535614992) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120959836651660) (lf 1004400582834143244) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449927727) (lf 891787497708126216) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 945864778902454328) (lf 3342661) (lf 3342661))) (node (node (lf 129205167055019) (lf 9298140883638609985564) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 909818390569893926) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1098955282677432332) (lf 16712130743) (lf 16712130743)) (node (lf 3539315) (lf 8117459212916736180292) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11476770955) (lf 963877534318641198) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124557991190806554) (lf 8855446057362144362542) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555816989) (lf 1004421477313478724) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 990900775847247892) (lf 2105567) (lf 2105567))) (node (node (lf 1237139) (lf 8043483056850111528976) (lf 1237139) (lf 1237139)) (node (lf 5839118407) (lf 9298167936022699835476) (lf 5839118407) (lf 5839118407)) (node (lf 7315693637) (lf 1099005860212703295) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 8560181056392919564330) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 9150593946049359642640) (lf 1564827) (lf 1564827)) (node (lf 16174932113) (lf 1004423672578670604) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 7748515291257270468616) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 1098993765584617528) (lf 3490127) (lf 3490127))) (node (node (lf 59927477723149) (lf 1135002771930857516) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269653364932) (lf 860290894329774122) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643491687329514818043960) (lf 9002893890470824935436) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 3416479) (lf 8560280149878373056580) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 927848735286345744) (lf 9003056051943247773766) (lf 155655)) (node (lf 4362444817) (lf 981890277923356716) (lf 4362444817) (lf 4362444817)) (node (lf 9076798001593970114710) (lf 1004423675128807474) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1044912086612508684) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771571798154) (lf 1008913531397734458) (lf 85771571798154) (lf 85771571798154)) (node (lf 68723570745373) (lf 9298167921729048674362) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 1044957722384859206) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 134148204101652) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 7822203192758487072784) (lf 6107389979) (lf 6107389979)) (node (lf 1477237858288320580) (lf 105012487716872) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 136905372803303) (lf 74770548949000) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309873) (lf 8560181060790966075442) (lf 3309873) (lf 3309873))) (node (node (lf 1581217) (lf 7084369465202851627036) (lf 1581217) (lf 1581217)) (node (lf 133604958691475) (lf 107758515421204) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867109) (lf 9003056017858387312648) (lf 68727597867109) (lf 68727597867109)) (node (lf 3277149) (lf 7748524327043827548220) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630683653) (lf 981891931620196380) (lf 990907373990936658) (lf 4630683653)) (node (lf 16308920467) (lf 1135024762163740716) (lf 16308920467) (lf 16308920467)) (node (lf 136904298930391) (lf 7248535608) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329235005) (lf 107756703383572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140957193) (lf 1080977173353726030) (lf 1140957193) (lf 1140957193)) (node (lf 516143) (lf 8265123235300205346880) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1004421478253002834) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 9002893904764476096550) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569877) (lf 8264979093723850162192) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 6936777487219280986120) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3326269) (lf 990895278289027128) (lf 3326269) (lf 3326269))) (node (node (lf 15503646887) (lf 9298086840443081441308) (lf 15503646887) (lf 15503646887)) (node (lf 64327672045651) (lf 134153237331988) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549845) (lf 9002776796880513089548) (lf 16980549845) (lf 16980549845)) (node (lf 3211625) (lf 8117540273311982485564) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1140924421) (lf 131948911886371) (lf 1140924421) (lf 1140924421)) (node (lf 1107989974220161190) (lf 7896071250339426730030) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003542139091) (lf 1044957721713770556) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204125884) (lf 103361341259796) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12013756563) (lf 1080983770423492698) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 9298122896727891165262) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1098997064119607384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 7231970447087142141994) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 8043735258429244735504) (lf 221207) (lf 221207)) (node (lf 12322848423038629232654) (lf 882810539720867852) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194319) (lf 1044909887320424456) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 108858899480632) (lf 3260743) (lf 3260743))) (node (node (lf 128655344124075) (lf 9298239962830412316700) (lf 128655344124075) (lf 128655344124075)) (node (lf 119311307530437) (lf 972868785353195558) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7748479264659274694668) (lf 16577781943) (lf 16577781943)) (node (lf 3309941) (lf 7969903274725300846660) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11476885643) (lf 1116999921649516590) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 8265006136212335362102) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 1044942878508122180) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 972888576092618772) (lf 2056415) (lf 2056415))) (node (node (lf 12282159251) (lf 783705503087034384) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768159698950) (lf 9298167937122211463254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 134148204101695) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 972870985248866346) (lf 3440927) (lf 3440927))) (node (node (lf 1826967) (lf 783712100156801052) (lf 1826967) (lf 1826967)) (node (lf 16175079569) (lf 105012756578316) (lf 16175079569) (lf 16175079569)) (node (lf 1990771) (lf 9002893888271801679880) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 1098997064119550008) (lf 3277139) (lf 3277139))) (node (node (lf 7449468971) (lf 954863182198259756) (lf 7449468971) (lf 7449468971)) (node (lf 65426915254355) (lf 891817740988891178) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775456473) (lf 8560181039900245147660) (lf 136905775456473) (lf 136905775456473)) (node (lf 3539325) (lf 9003056050843736145988) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 1008913528579162128) (lf 8560262138778398425162) (lf 1138823)) (node (lf 1369129474180087824) (lf 1135012667535654956) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 66526426882133) (lf 1098983324385181746) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 846767993437601812) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 927848738507571264) (lf 5301985295) (lf 5301985295)) (node (lf 139101174472891) (lf 8043708263219759530048) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980386013) (lf 1099000917913403462) (lf 16980386013) (lf 16980386013)) (node (lf 17249050865) (lf 891803990382542886) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 8855220860888101011472) (lf 12550643867) (lf 12550643867)) (node (lf 58829979639883) (lf 1004410478170505224) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 909801896485748744) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227955) (lf 8560235103986494619698) (lf 3227955) (lf 3227955))) (node (node (lf 15101075617) (lf 9150422815860589019164) (lf 15101075617) (lf 15101075617)) (node (lf 133605361344659) (lf 111057050353684) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681428) (lf 882782497342128140) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3408225) (lf 891816087560699964) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 990910672525819992) (lf 4765048839)) (node (lf 16443220147) (lf 1080987063388209196) (lf 16443220147) (lf 16443220147)) (node (lf 15101272277) (lf 134155384815672) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792889672658288700) (lf 118753161838612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731940489) (lf 963886881576763476) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 9150593972437638709312) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517664) (lf 1044957723190165586) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 8560262118987189125158) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 7822284257551779889168) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663117) (lf 1098983321566609416) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314407980) (lf 7748434226463977652232) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440961) (lf 891820483057057848) (lf 3440961) (lf 3440961))) (node (node (lf 15637733513) (lf 9150539909450900865052) (lf 15637733513) (lf 15637733513)) (node (lf 64327135158293) (lf 1004400584578973734) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 882782497342423052) (lf 8121147479) (lf 8121147479)) (node (lf 3195245) (lf 8560280145480326545468) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1187977) (lf 138551552344108) (lf 1187977) (lf 1187977)) (node (lf 171528109367350) (lf 9150449847353957941294) (lf 171528109367350) (lf 171528109367350)) (node (lf 9224371956933029675210) (lf 891820491177246788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 972885277557686292) (lf 1007735) (lf 1007735))) (node (node (lf 1243008891726479364) (lf 1117015865977405536) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 120953527591004) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 846770195682263082) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614215221262) (lf 9298113855443775946768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16040714443) (lf 891789698409218060) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 7305757404690416893960) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 990902974870536248) (lf 3195211) (lf 3195211))) (node (node (lf 4094009387) (lf 864786790262095916) (lf 4094009387) (lf 4094009387)) (node (lf 134704470319301) (lf 1044940128051331110) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393785) (lf 846753703007846412) (lf 66528440393785) (lf 66528440393785)) (node (lf 3449251) (lf 7969939303522319876164) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 927848737836482614) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 9150666024534118629430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 107759388057668) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 972892974139195412) (lf 2023615) (lf 2023615))) (node (node (lf 14563860617) (lf 927820693310373904) (lf 14563860617) (lf 14563860617)) (node (lf 1035945575395639430) (lf 9298167939321234718810) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 630578715964833800) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 9003056036550084984874) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 927827290380140572) (lf 1318945) (lf 1318945)) (node (lf 63228026200147) (lf 1099000914021089292) (lf 63228026200147) (lf 63228026200147)) (node (lf 111830139851395719213236274) (lf 8117477194329896861704) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3359063) (lf 127550597431352) (lf 3359063) (lf 3359063))) (node (node (lf 131403384971407) (lf 1116992771199516716) (lf 131403384971407) (lf 131403384971407)) (node (lf 103366625961301253300994070) (lf 105014769844266) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284712) (lf 909804097791148044) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 3441023) (lf 7969939304621831503942) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597579) (lf 107212853051420) (lf 9003002010946742485066) (lf 1597579)) (node (lf 1466419) (lf 963886874261880876) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 107758515421240) (lf 6510288981) (lf 6510288981)) (node (lf 9298289549712696230074) (lf 1098969576328445972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 12953559197) (lf 8043735284817523802176) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 990902975072010314) (lf 16980353181) (lf 16980353181)) (node (lf 17249018081) (lf 1044926379994841126) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691862294538) (lf 909832137216704520) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 74774038609928) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 9002983983354093436978) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 7896071240443822080028) (lf 1368103) (lf 1368103)) (node (lf 8929206032956583854226) (lf 118753631862804) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 76973061865484) (lf 139104933028083) (lf 139104933028083)) (node (lf 3514795) (lf 8560199080687033729084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 107214866432044) (lf 1098997064119713880) (lf 13355786375)) (node (lf 1499191) (lf 1135039055815114796) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 891816086688284732) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 134148203675668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1543675923) (lf 1117009268907638868) (lf 1543675923) (lf 1543675923)) (node (lf 8657575993) (lf 9298276011418640646208) (lf 8657575993) (lf 8657575993)) (node (lf 15101305049) (lf 1099000918718709842) (lf 15101305049) (lf 15101305049)) (node (lf 3211529) (lf 9003001991155533185062) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 8855301925681393827856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1810629) (lf 122604941901836) (lf 1810629) (lf 1810629)) (node (lf 7584211023) (lf 801715507710803976) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 990899676335603768) (lf 3178821) (lf 3178821))) (node (node (lf 32438747504683) (lf 9298122869240100470812) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 882810541465698342) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 972854491232010252) (lf 7986667575) (lf 7986667575)) (node (lf 3342701) (lf 9003056046445689634876) (lf 3342701) (lf 3342701)))) (node (node (node (lf 5033271307) (lf 864786790463569966) (lf 5033271307) (lf 5033271307)) (node (lf 94902964506261946789871642) (lf 9150539919346505515054) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 1004413780731969604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 1098986069003108372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046450943836164) (lf 1135043458626453624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5704818693) (lf 9150566961834990714964) (lf 5704818693) (lf 5704818693)) (node (lf 7315726437) (lf 1099000919389798492) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 882798992701292586) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 8265123208911926280208) (lf 1564833) (lf 1564833)) (node (lf 8781650092016033906830) (lf 945832893937762316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 8117414143935113560072) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342667) (lf 972892974139195448) (lf 3342667) (lf 3342667))) (node (node (lf 59926403964941) (lf 981880382318559276) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206597) (lf 122606687453222) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305946681) (lf 7969876222341210996748) (lf 66528305946681) (lf 66528305946681)) (node (lf 3187075) (lf 9002956971651933814852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887652990688889487364) (lf 1008913531129298998) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738222026781) (lf 8043645209526441345082) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305051) (lf 1099000917779185732) (lf 15101305051) (lf 15101305051)) (node (lf 2105473) (lf 990910671452045332) (lf 2105473) (lf 2105473))) (node (node (lf 14496825494) (lf 1008885487811002384) (lf 14496825494) (lf 14496825494)) (node (lf 4765294601) (lf 9298276029010826690656) (lf 4765294601) (lf 4765294601)) (node (lf 16577781959) (lf 6936606350433440595976) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 1098976173398360114) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 1008892084880769052) (lf 4362346513) (lf 4362346513)) (node (lf 102158438002440724053245970) (lf 105014769303572) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 945830695786921992) (lf 16577880275) (lf 16577880275)) (node (lf 3490135) (lf 7453367414664683094076) (lf 3490135) (lf 3490135))) (node (node (lf 1071961176664227982) (lf 963872580610506796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415315) (lf 122607492333618) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410180968664) (lf 9002956940865608237068) (lf 1153058410180968664) (lf 1153058410180968664)) (node (lf 116561319460899) (lf 8117540278809540624454) (lf 116561319460899) (lf 116561319460899)))))) (node (node (node (node (node (lf 155653) (lf 878301992559493136) (lf 990900776921169990) (lf 155653)) (node (lf 4362461201) (lf 927847081589604396) (lf 4362461201) (lf 4362461201)) (node (lf 8191327264458147414166) (lf 909824987639660594) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 8560280119092047478796) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940491) (lf 954870335869190202) (lf 9731940491) (lf 9731940491)) (node (lf 35738221912093) (lf 8265096210403906191418) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733455517) (lf 990900776048754758) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034801) (lf 1098999263142838292) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378251) (lf 6862972500923845558288) (lf 1946378251) (lf 1946378251)) (node (lf 5973254153) (lf 122604673466376) (lf 5973254153) (lf 5973254153)) (node (lf 8121032805) (lf 8559919828922833928200) (lf 8121032805) (lf 8121032805)) (node (lf 3359023) (lf 7969876243231931924530) (lf 3359023) (lf 3359023))) (node (node (lf 12953329821) (lf 7822203199355556839452) (lf 12953329821) (lf 12953329821)) (node (lf 118211795902611) (lf 105015977410580) (lf 118211795902611) (lf 118211795902611)) (node (lf 9224480056519836713138) (lf 990866692060708872) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490139) (lf 882808888305942588) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 927848736091652124) (lf 972892975481421906) (lf 4630585349)) (node (lf 16308953267) (lf 1008923970718318636) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509781) (lf 122609640030264) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926889492541) (lf 846774590507466772) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7600842263877932630150) (lf 963883583041880142) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 532543) (lf 8855401031261475225664) (lf 532543) (lf 532543)) (node (lf 778319) (lf 111057922941002) (lf 778319) (lf 778319)) (node (lf 9482761497348356702400) (lf 846767996659007526) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15944730714125) (lf 8855256889685120040976) (lf 15944730714125) (lf 15944730714125)) (node (lf 15772377291) (lf 972852292678778888) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 7305676339897124077576) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 891816085010481208) (lf 3391803) (lf 3391803))) (node (node (lf 11745419399) (lf 9298023790048298139676) (lf 11745419399) (lf 11745419399)) (node (lf 64327403610195) (lf 127558314950676) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662549) (lf 6936741460621285212172) (lf 16443662549) (lf 16443662549)) (node (lf 3260771) (lf 8560235109484052758588) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13356032135) (lf 117660831105068) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 8855274920576303972398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 990895278490615868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 972880879511109652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5570453523) (lf 1117010368419266646) (lf 5570453523) (lf 5570453523)) (node (lf 140750441922720) (lf 8043744299713359953998) (lf 140750441922720) (lf 140750441922720)) (node (lf 876645) (lf 1044957723592818776) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 891806189405798442) (lf 3195149) (lf 3195149))) (node (node (lf 270363) (lf 8043708236831480463376) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 122604942196748) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 909801896486043656) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 972886377069330488) (lf 3162439) (lf 3162439))) (node (node (lf 129204361715851) (lf 8855446047466539712540) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 1004413778718703654) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 7231970430594467725324) (lf 16577880279) (lf 16577880279)) (node (lf 3178869) (lf 8560181070686570725444) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13624254603) (lf 981891932828155950) (lf 13624254603) (lf 13624254603)) (node (lf 103916399648939) (lf 9150593962542034059310) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 990899676335603775) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 1044943972181000212) (lf 2105535) (lf 2105535))) (node (node (lf 1237127) (lf 8264843985735028801552) (lf 1237127) (lf 1237127)) (node (lf 6912860231) (lf 8265123247394833252438) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 1099005865245966440) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 891806191956049962) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 9298167898639304491024) (lf 1826971) (lf 1826971)) (node (lf 1974497) (lf 1044940126306500620) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 8117450172732132589576) (lf 16175194345) (lf 16175194345)) (node (lf 3162451) (lf 990910671452045368) (lf 3162451) (lf 3162451))) (node (node (lf 1433647) (lf 837769590141796396) (lf 1433647) (lf 1433647)) (node (lf 1098999269854716100) (lf 882810541734133802) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445145505848) (lf 7453376395475658784780) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3441021) (lf 990899677409542212) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 954870333050617872) (lf 1098987168515063878) (lf 155659)) (node (lf 7583834157) (lf 1008911876090232876) (lf 7583834157) (lf 7583834157)) (node (lf 1777753) (lf 1044957721042681906) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 9003056020057410568204) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 11658630518499585654812) (lf 9298239979323086733370) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15101305045) (lf 108864469827654) (lf 15101305045) (lf 15101305045)) (node (lf 8657969217) (lf 7748434242956652068902) (lf 8657969217) (lf 8657969217))) (node (node (lf 85232590957988797898440714) (lf 7895990169053459496976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1477229060987322376) (lf 860290892048072712) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175145191) (lf 846751500763037704) (lf 16175145191) (lf 16175145191)) (node (lf 3326257) (lf 9002902918560800620594) (lf 3326257) (lf 3326257))) (node (node (lf 1843361) (lf 7084387479601361141788) (lf 1843361) (lf 1843361)) (node (lf 133605361377491) (lf 122608700391444) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 1098953083654602760) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342685) (lf 7969885255928744820796) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 9003002015344788996178) (lf 1105927)) (node (lf 102816619585683) (lf 1008926169741606956) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272279) (lf 14966161464) (lf 15101272279) (lf 15101272279)) (node (lf 68726792364093) (lf 108856349229076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214731789) (lf 1117005970372755534) (lf 2214731789) (lf 2214731789)) (node (lf 1581247) (lf 9150566950839874437184) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 990907373118521426) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 8117477210822571278374) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569869) (lf 8855274904083629555728) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058124478159274122) (lf 1044909887320743944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 7231925392399170682888) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 1044938474622779448) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652230) (lf 7896161312436369653788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132995624981) (lf 134155384815636) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 7231925394598193938444) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3228009) (lf 8560262131081817030716) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1188959098322862084) (lf 131948912074796) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1107989974220161174) (lf 8043645202929371578414) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439131) (lf 105015977803836) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 1098981670956531732) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 1117012567442522202) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 8265123242996786741326) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1044956072647655516) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 7305757423382114566186) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 8265096187314162008080) (lf 221199) (lf 221199)) (node (lf 12322920488879339945998) (lf 882782499154460684) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 74774038904840) (lf 16175194287) (lf 16175194287)) (node (lf 3424585) (lf 1098987168514752568) (lf 3424585) (lf 3424585))) (node (node (lf 128654538793098) (lf 9298275991627431346204) (lf 128654538793098) (lf 128654538793098)) (node (lf 134704738771155) (lf 1004421475300212774) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 7969840193544191967244) (lf 16577650871) (lf 16577650871)) (node (lf 3252619) (lf 8117477227315245695044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624369291) (lf 1135014320159031342) (lf 13624369291) (lf 13624369291)) (node (lf 7010609527555859234970) (lf 8855301946572114755638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 1044942872669577284) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 990902974870536212) (lf 2056383) (lf 2056383))) (node (node (lf 14429642899) (lf 819734300642869264) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 9150666042126304673878) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 134153237332076) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8560280135584721895466) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 819740897712635932) (lf 1564815) (lf 1564815)) (node (lf 131956429406352) (lf 76973062479884) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679251) (lf 8117459179931387346952) (lf 7852679251) (lf 7852679251)) (node (lf 3293523) (lf 1044956066809086008) (lf 3293523) (lf 3293523))) (node (node (lf 7449468967) (lf 963870381587218476) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587159) (lf 909820589593149482) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283609) (lf 891789699281633292) (lf 141303956283609) (lf 141303956283609)) (node (lf 3359103) (lf 1098986069003436100) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 1080971122617221136) (lf 9002983996548232970314) (lf 1204359)) (node (lf 1369155863667130412) (lf 1008919572671741996) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 6510288983) (lf 1099000916571226162) (lf 6510288983) (lf 6510288983)) (node (lf 16846250203) (lf 882796790993436692) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 954870336271843392) (lf 9731956871) (lf 9731956871)) (node (lf 12685107357) (lf 8855365002464456196160) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 945866978798223434) (lf 15101304989) (lf 15101304989)) (node (lf 17249050849) (lf 909818389160460326) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 9150368766067990708240) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063694914) (lf 891817738707189768) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 945830694041583624) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 945853785531105330) (lf 3277107) (lf 3277107))) (node (node (lf 319523) (lf 9297996768450533867548) (lf 319523) (lf 319523)) (node (lf 8929206034056162730178) (lf 122609103093780) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 945832893064839180) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3440993) (lf 9002902924058358759484) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 107214061027372) (lf 9003002018643323879512) (lf 9597689991)) (node (lf 2007219) (lf 1117015860944044076) (lf 2007219) (lf 2007219)) (node (lf 16711885013) (lf 882810542942093372) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 120952453529620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805715085) (lf 981901280086278228) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 9298167925027583557696) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 115455969452114) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 972868786225610790) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 7896071233846752313360) (lf 103914654638221) (lf 103914654638221)) (node (lf 14832722117) (lf 1098953083654496264) (lf 14832722117) (lf 14832722117)) (node (lf 13429788191944845590572) (lf 7969795155348894924808) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506497) (lf 909834881834975288) (lf 3506497) (lf 3506497))) (node (node (lf 1908873) (lf 9298113862040845713436) (lf 1908873) (lf 1908873)) (node (lf 51133264076869) (lf 105014500982822) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 891789696731381772) (lf 8121147447) (lf 8121147447)) (node (lf 3244397) (lf 990895279363031100) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1138699) (lf 878301994572759086) (lf 1138699) (lf 1138699)) (node (lf 171531867521081) (lf 9298023799943902789678) (lf 171531867521081) (lf 171531867521081)) (node (lf 8191345281055680184474) (lf 891820484734795844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 990899676335603732) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046450943836164) (lf 1135030264486920288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 8855401042256591503444) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 122610311331932) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 7305793452179133595690) (lf 3195157) (lf 3195157))) (node (node (lf 1319067) (lf 8265105194513416765456) (lf 1319067) (lf 1319067)) (node (lf 13893197967) (lf 909832137485139980) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 7453331357280361742344) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 1044946171204288568) (lf 3244363) (lf 3244363))) (node (node (lf 3020251149) (lf 927837185984806956) (lf 3020251149) (lf 3020251149)) (node (lf 121510599237829) (lf 1044926379995160614) (lf 121510599237829) (lf 121510599237829)) (node (lf 66528440295481) (lf 9002857861673805905932) (lf 66528440295481) (lf 66528440295481)) (node (lf 3473785) (lf 8117513256112264724548) (lf 3473785) (lf 3473785)))) (node (node (node (lf 15944059559947) (lf 954870335600754742) (lf 15944059559947) (lf 15944059559947)) (node (lf 9224227823600260169882) (lf 7600923351756606799930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 122608700719172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958111) (lf 990907372917112852) (lf 1958111) (lf 1958111))) (node (node (lf 14563942537) (lf 954842291477250064) (lf 14563942537) (lf 14563942537)) (node (lf 8486466157489704943750) (lf 9298239996915272777818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 6124949611188743929864) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 882803388063350834) (lf 3260711) (lf 3260711))) (node (node (lf 2214830097) (lf 954848888547016732) (lf 2214830097) (lf 2214830097)) (node (lf 50033483997203) (lf 105014500835348) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577896691) (lf 909801898767892488) (lf 16577896691) (lf 16577896691)) (node (lf 3408215) (lf 1099005860212703288) (lf 3408215) (lf 3408215))) (node (node (lf 855780147877691534) (lf 1135007169977434156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 93465736896554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284696) (lf 9002920912068589207564) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3473791) (lf 8117513257211776352326) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597587) (lf 878297595318222876) (lf 9003056054142271029322) (lf 1597587)) (node (lf 11289920813158002606098) (lf 1008922871206674476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769429) (lf 122608700391480) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 93462246801428) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 1080971125838446656) (lf 13892706443) (lf 13892706443)) (node (lf 16980123837) (lf 8265096213702441074752) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976811344028) (lf 1004423676739420234) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018049) (lf 7231970444888118886438) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 7822239221555506102288) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 909801897895477256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 1098953083653881864) (lf 7449960523) (lf 7449960523)) (node (lf 3211577) (lf 9003001997752602951730) (lf 3211577) (lf 3211577))) (node (node (lf 10847144912193109418018) (lf 8043645193033766928412) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8929206034056095482002) (lf 122610042732564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 1098955282677137420) (lf 136905641320661) (lf 136905641320661)) (node (lf 3539297) (lf 909830486070214716) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 105557613084716) (lf 9003056064037875679324) (lf 11208351879)) (node (lf 31339772796967) (lf 1135043453861691436) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 909830485197799484) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 882808885621522452) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1812111379) (lf 1135023667417153620) (lf 1812111379) (lf 1812111379)) (node (lf 96718788228421268288241696) (lf 8043735292514105196622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821465) (lf 990910671653404760) (lf 17248821465) (lf 17248821465)) (node (lf 3227913) (lf 9003056034351061729318) (lf 3227913) (lf 3227913))) (node (node (lf 990895282853224602) (lf 9150449830861283524624) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613965) (lf 860278797688422412) (lf 1613965) (lf 1613965)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991)) (node (lf 3227973) (lf 1044942872669356088) (lf 3227973) (lf 3227973))) (node (node (lf 58827026571307) (lf 8265123215508996046876) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327403610133) (lf 882796792805621798) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130803) (lf 990868890009927692) (lf 16712130803) (lf 16712130803)) (node (lf 3285391) (lf 1098981670956924988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033517067) (lf 878307492130979886) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665770) (lf 8265105211006091182126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 945863680263340100) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 909835981346619412) (lf 2105595) (lf 2105595))) (node (node (lf 1243039678521843716) (lf 702640709660016656) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 11953940565910645915652) (lf 9298140914424935563348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 127556167499880) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 9002893906963499352106) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 9150566924451595370512) (lf 1826977) (lf 1826977)) (node (lf 1843407) (lf 972854491702034444) (lf 1843407) (lf 1843407)) (node (lf 7584211053) (lf 8560136001704948105224) (lf 7584211053) (lf 7584211053)) (node (lf 3359055) (lf 990907372917112888) (lf 3359055) (lf 3359055))) (node (node (lf 4094009357) (lf 1008901980485435436) (lf 4094009357) (lf 4094009357)) (node (lf 990910679573217476) (lf 1098983323579875366) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66527500640313) (lf 8117450174931155845132) (lf 66527500640313) (lf 66527500640313)) (node (lf 3219847) (lf 8117540277710028996676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887652997286160605194) (lf 1080971125167358006) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 68723839311931) (lf 8265006138411358617658) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 909835989198389318) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 1044953867785797652) (lf 8658067577) (lf 8658067577))) (node (node (lf 14496743560) (lf 1080943082922672144) (lf 14496743560) (lf 14496743560)) (node (lf 7047159879) (lf 860264503768612872) (lf 7047159879) (lf 7047159879)) (node (lf 16577781927) (lf 7231754255613330292744) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 7748479285549995622450) (lf 3195179) (lf 3195179))) (node (node (lf 6509830161) (lf 1080949679992438812) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020455122562727954) (lf 122606955347988) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 9002956938666584981512) (lf 16577880243) (lf 16577880243)) (node (lf 3539287) (lf 7748515319844572790844) (lf 3539287) (lf 3539287))) (node (node (lf 8781505959233624260750) (lf 1008908577555300396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1004406082942500914) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 8117540246923703418892) (lf 2056315) (lf 2056315)) (node (lf 138551552344099) (lf 8560262136579375169606) (lf 138551552344099) (lf 138551552344099)))))) (node (node (node (node (node (lf 548869) (lf 878304191582781456) (lf 9003002008747719229510) (lf 548869)) (node (lf 7583834159) (lf 954868679756480556) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571222) (lf 945853783786119218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 990868891083964428) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537246859) (lf 963877535123947578) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311917) (lf 8265123232001670463546) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353243) (lf 1004423676470984774) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 127550597431316) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 7084333429808762830864) (lf 3959660571) (lf 3959660571)) (node (lf 7046995977) (lf 747672311309844488) (lf 7046995977) (lf 7046995977)) (node (lf 8121098345) (lf 630578721870413832) (lf 8121098345) (lf 8121098345)) (node (lf 3457327) (lf 9002893911361545863218) (lf 3457327) (lf 3457327))) (node (node (lf 15100813469) (lf 8264925057125391384604) (lf 15100813469) (lf 15100813469)) (node (lf 133605361361107) (lf 103360468844564) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 9003001974662858768392) (lf 2007157) (lf 2007157)) (node (lf 3178845) (lf 9002893916859104002108) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1409392645) (lf 954870333855924252) (lf 9002984000946279481426) (lf 1409392645)) (node (lf 12550824083) (lf 1080981565829988396) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043093) (lf 120952655151160) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727329366109) (lf 1098976173398310932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 981897981551394894) (lf 1187857) (lf 1187857)) (node (lf 516155) (lf 9150548936441364922432) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 1098989367538212938) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 7748515307749944885286) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 9297978747454954586128) (lf 33537050976269) (lf 33537050976269)) (node (lf 14698504331) (lf 990866691188293640) (lf 14698504331) (lf 14698504331)) (node (lf 16846250155) (lf 8560054936911655288840) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 909830483788398648) (lf 3506491) (lf 3506491))) (node (node (lf 15503581351) (lf 8043708243428550230044) (lf 15503581351) (lf 15503581351)) (node (lf 48933972369429) (lf 7248535572) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582645) (lf 8560054939110678544396) (lf 16980582645) (lf 16980582645)) (node (lf 3309923) (lf 945859283089244220) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 119859854393388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 7600923345159537033262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1044940129527726140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 990895278289027092) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 1135024766928781398) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 8265105228598277226574) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 118754504335448) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 972870983906426922) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 8265069165716397735952) (lf 270359) (lf 270359)) (node (lf 61028197556295) (lf 860290892316508172) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 972852292208754696) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 990900775847247928) (lf 3211591) (lf 3211591))) (node (node (lf 129205167022219) (lf 9150593952646429409308) (lf 129205167022219) (lf 129205167022219)) (node (lf 102762089264516544363790356) (lf 945847187588923430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 7305757406889440149516) (lf 16577880247) (lf 16577880247)) (node (lf 3195253) (lf 891820485607211076) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11476787339) (lf 1008913530592428078) (lf 11476787339) (lf 11476787339)) (node (lf 103916399583387) (lf 9150666020136072118318) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 990899676537126980) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 108858899480596) (lf 2056439) (lf 2056439))) (node (node (lf 1499287) (lf 8855139796094808195088) (lf 1499287) (lf 1499287)) (node (lf 56630687948871) (lf 9298140915524447191126) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1099005860212703327) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 9002902914162754109482) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 9150666003643397701648) (lf 1237135) (lf 1237135)) (node (lf 1843345) (lf 1044912086343999500) (lf 1843345) (lf 1843345)) (node (lf 17248952553) (lf 8560172030501967134728) (lf 17248952553) (lf 17248952553)) (node (lf 3195219) (lf 1044953867785797688) (lf 3195219) (lf 3195219))) (node (node (lf 3154468903) (lf 864791188308672556) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 882798991828877354) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 7969885229540465754124) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3473789) (lf 9003002007648207601732) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286739) (lf 963877532305375248) (lf 8117513259410799607882) (lf 286739)) (node (lf 7583670289) (lf 1080969471201902636) (lf 7583670289) (lf 7583670289)) (node (lf 53332287348821) (lf 97863783407666) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 1098955282677858316) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 1116999922454822970) (lf 3154255887) (lf 3154255887)) (node (lf 11658900736126696652828) (lf 7822347334334842257472) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 139103322218709) (lf 108858899685446) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657838145) (lf 9002812839971183280166) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 8043564121643404345360) (lf 10537361555) (lf 10537361555)) (node (lf 1477237858288320520) (lf 882810539452432392) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16712016103) (lf 882780298318872584) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 9002920932959310135346) (lf 3162419) (lf 3162419))) (node (node (lf 12953329809) (lf 8264979100320919928860) (lf 12953329809) (lf 12953329809)) (node (lf 120410953375891) (lf 108858027065364) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306045013) (lf 76969572204556) (lf 66528306045013) (lf 66528306045013)) (node (lf 3318163) (lf 8117459208518689669180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 1080971123422527516) (lf 9003056058540317540434) (lf 2617319431)) (node (lf 1089973376620322962) (lf 1080983764853276716) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711885015) (lf 134153237332024) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 111055640920084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035172900632860393480) (lf 1135020368882270286) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564859) (lf 9298140903429819285568) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 1004423677276291154) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 909818391442309158) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 9150422809263519252496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663173) (lf 105012488142856) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314408036) (lf 7305712368694143107080) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 103361341259832) (lf 3375425) (lf 3375425))) (node (node (lf 1368201) (lf 8043735265026314502172) (lf 1368201) (lf 1368201)) (node (lf 64327135158341) (lf 860280998456541222) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 9002812825677532119052) (lf 2023543) (lf 2023543)) (node (lf 3260777) (lf 972880880853516348) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9731907719) (lf 131954482479148) (lf 9731907719) (lf 9731907719)) (node (lf 1107989974220062870) (lf 8265006131814288850990) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003407855819) (lf 103361341546556) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 891820483057057812) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 1135026965952036954) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 8855419053356566134862) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1044956066809110620) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 7969840210036866383914) (lf 3440913) (lf 3440913))) (node (node (lf 778267) (lf 8855391997673941401616) (lf 778267) (lf 778267)) (node (lf 12322920488879339913230) (lf 1004410478438940684) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 1098953083654176776) (lf 16040943823) (lf 16040943823)) (node (lf 3457353) (lf 945866977925742648) (lf 3457353) (lf 3457353))) (node (node (lf 128655344099466) (lf 819750793317302316) (lf 128655344099466) (lf 128655344099466)) (node (lf 121510330785989) (lf 990883183862710310) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 8117414146134136815628) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3375481) (lf 909834884116725828) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624500363) (lf 878304194132918326) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029098) (lf 9298023804341949300790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 1044957722250641476) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 1044946171204288532) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 837748699420786704) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 8855446081551400173658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 134148204101727) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 9003001993354556440618) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 837755296490553372) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1098983321835044876) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 891787500258377736) (lf 7852679219) (lf 7852679219)) (node (lf 3342675) (lf 120953527566392) (lf 3342675) (lf 3342675))) (node (node (lf 91277957943849737030778894) (lf 1008906378532012076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 945860936517435434) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238745) (lf 9002902897670079692812) (lf 136905641238745) (lf 136905641238745)) (node (lf 3383707) (lf 7969903275824812474438) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 1116999919636250640) (lf 8560280153176907939914) (lf 1597575)) (node (lf 1369155862459154448) (lf 1080977167783411756) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 66526963769431) (lf 105015977410616) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 945847186716147732) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 963877535526600768) (lf 11745239183) (lf 11745239183)) (node (lf 16980091067) (lf 9298086860234290741312) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 972888576562495562) (lf 16980353237) (lf 16980353237)) (node (lf 17249050817) (lf 972868784883171366) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 9297942718657935556624) (lf 12550627475) (lf 12550627475)) (node (lf 12175256455500754599946) (lf 891787499385962504) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 990866690986377224) (lf 8255283307) (lf 8255283307)) (node (lf 3309875) (lf 8560262125584258891826) (lf 3309875) (lf 3309875))) (node (node (lf 352291) (lf 7600923335263932383260) (lf 352291) (lf 352291)) (node (lf 8043744303020015894674) (lf 115455096930324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 972854491231715340) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3473761) (lf 7969903270327254335548) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 100060054863916) (lf 1044953868054364248) (lf 10134560903)) (node (lf 2007229) (lf 1135030259721961516) (lf 2007229) (lf 2007229)) (node (lf 16711950553) (lf 882808887433527356) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792886373586534460) (lf 127550328602644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 720655664502898824) (lf 1008922877850550356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362575929) (lf 9150666030031676768320) (lf 4362575929) (lf 4362575929)) (node (lf 12987084341976450695200) (lf 122609640243282) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 9002983976757023670310) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730829) (lf 8043645186436697161744) (lf 121508719730829) (lf 121508719730829)) (node (lf 13624713357) (lf 105012755857420) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314358828) (lf 8117369107938839773192) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522881) (lf 945863679390810168) (lf 3522881) (lf 3522881))) (node (node (lf 15570616456) (lf 8043744272225569259548) (lf 15570616456) (lf 15570616456)) (node (lf 51133264076821) (lf 122606687027238) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896951) (lf 909804095509299212) (lf 7986896951) (lf 7986896951)) (node (lf 3260781) (lf 9003002003250161090620) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1812045835) (lf 878304193596047406) (lf 1812045835) (lf 1812045835)) (node (lf 1531963) (lf 8043735274921919152174) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1004411581708681284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 1044942872669356052) (lf 974943) (lf 974943))) (node (node (lf 1243039678521843730) (lf 1117024662070427760) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1728707) (lf 9298122900026426048596) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1098999263142838335) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 8117450191423830261802) (lf 3227925) (lf 3227925))) (node (node (lf 1319063) (lf 8855401004873196158992) (lf 1319063) (lf 1319063)) (node (lf 16040714439) (lf 909804096918732812) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 7748479262460251439112) (lf 16040714415) (lf 16040714415)) (node (lf 3260747) (lf 111057922768952) (lf 3260747) (lf 3260747))) (node (node (lf 7315234859) (lf 954858784151683116) (lf 7315234859) (lf 7315234859)) (node (lf 134705007239381) (lf 105014501408806) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528306077785) (lf 7305793435686459179020) (lf 66528306077785) (lf 66528306077785)) (node (lf 3506553) (lf 8560235113882099269700) (lf 3506553) (lf 3506553)))) (node (node (node (lf 24740957921293) (lf 963877534855512118) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548349) (lf 7822284280641524072506) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 1098986074036666436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 1044950569250865172) (lf 1958079) (lf 1958079))) (node (node (lf 10738647176) (lf 963849490866208784) (lf 10738647176) (lf 10738647176)) (node (lf 5973270597) (lf 9298276025712291807322) (lf 5973270597) (lf 5973270597)) (node (lf 16040911047) (lf 6567671468958578475016) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 945853783786061874) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 963856087935975452) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222141603906) (lf 91265840758804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 9002920909869565952008) (lf 16846332147) (lf 16846332147)) (node (lf 3424599) (lf 134148204101688) (lf 3424599) (lf 3424599))) (node (node (lf 1071961176664260774) (lf 864793387331960876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 1098983323848310826) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521933528) (lf 8117513225325939146764) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 3506559) (lf 8560235114981610897478) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 106662426919046) (lf 878301993364799516) (lf 1098989367538319434) (lf 106662426919046)) (node (lf 11289920815357025861650) (lf 1080980466318344236) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901717) (lf 122608834625592) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 846770192460890132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745222791) (lf 1116999922857476160) (lf 11745222791) (lf 11745222791)) (node (lf 139101174472861) (lf 8855392024062220468288) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 1044946177043005514) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 7969840207837843128358) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 7896026197850478526480) (lf 14698373275) (lf 14698373275)) (node (lf 14698537163) (lf 945830694914506760) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 8117315064743311228936) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 9003056040948131495986) (lf 3277113) (lf 3277113))) (node (node (lf 10847144907794593103878) (lf 8265006121918684200988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 120952655151124) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 6936723446222775697420) (lf 16712114419) (lf 16712114419)) (node (lf 3162467) (lf 9002920938456868274236) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 107215269134380) (lf 1098999263142969436) (lf 13355835527)) (node (lf 31339772698647) (lf 7084369475098456277038) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694859) (lf 945860937725395004) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 891816085010481172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3422724115) (lf 981902379597906006) (lf 3422724115) (lf 3422724115)) (node (lf 106115624304800) (lf 8265096221399022469198) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101272225) (lf 1004423677678944344) (lf 15101272225) (lf 15101272225)) (node (lf 3260681) (lf 1098969576329019430) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615939724) (lf 9298023783451228373008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1810573) (lf 1004393985764278284) (lf 1810573) (lf 1810573)) (node (lf 7449960527) (lf 846751500763332616) (lf 7449960527) (lf 7449960527)) (node (lf 3260741) (lf 107759387836472) (lf 3260741) (lf 3260741))) (node (node (lf 90068884478223274941366282) (lf 8855419025868775440412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045637) (lf 1004410480183771174) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 1044912086343680012) (lf 16712130791) (lf 16712130791)) (node (lf 3457393) (lf 7748524331441874059332) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597722763) (lf 927848737299611694) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665754) (lf 8855401021365870575662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 1004418178778546244) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 945864778902454292) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 6420169578360718196752) (lf 1237015) (lf 1237015)) (node (lf 14228693186) (lf 8855446078252865290324) (lf 14228693186) (lf 14228693186)) (node (lf 7047258181) (lf 127550597431391) (lf 7047258181) (lf 7047258181)) (node (lf 3326235) (lf 7969885246033140170794) (lf 3326235) (lf 3326235))) (node (node (lf 1269911) (lf 9298140877041540218896) (lf 1269911) (lf 1269911)) (node (lf 1974479) (lf 1004421473555382284) (lf 1974479) (lf 1974479)) (node (lf 7584211049) (lf 846751503984590856) (lf 7584211049) (lf 7584211049)) (node (lf 3440975) (lf 1044950569250865208) (lf 3440975) (lf 3440975))) (node (node (lf 7315365933) (lf 1080959575597105196) (lf 7315365933) (lf 7315365933)) (node (lf 1098999269854716114) (lf 1098969576328912934) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950943320) (lf 8560172032700990390284) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3375485) (lf 8560262135479863541828) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9887652997285959254020) (lf 1135014320695902262) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33539064438813) (lf 8855301948771138011194) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 909835982755938374) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 1098997064119549972) (lf 8658067569) (lf 8658067569))) (node (node (lf 118757994446984) (lf 1116971880478507024) (lf 118757994446984) (lf 118757994446984)) (node (lf 5973270537) (lf 630578720997998600) (lf 5973270537) (lf 5973270537)) (node (lf 15503777959) (lf 7305541231908302716936) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 7969840214434912895026) (lf 3244331) (lf 3244331))) (node (node (lf 6510092321) (lf 1116978477548273692) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020456222074355730) (lf 122607492284436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 8117540244724680163336) (lf 16846315731) (lf 16846315731)) (node (lf 3277145) (lf 7969876248729490063420) (lf 3277145) (lf 3277145))) (node (node (lf 4362461229) (lf 1080966172666970156) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415303) (lf 882810542271004722) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 8560262104693537964044) (lf 8389615731) (lf 8389615731)) (node (lf 878287698908119056) (lf 972886378411655238) (lf 878287698908119056) (lf 878287698908119056)))))))
set_option maxRecDepth 524288 in
private def p29990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196a3d3c7f70cb51e963f9865a8f471fb432d45738f8615ca265c7a509951e863d184ca8f3f1e8426546ef8f3e132a376c7a909951bae3d384ca82a71bb40a946e78dde054a36fc6eb02a51ad63738152821b1b7c08640118d6a0042358c6b100211aae35580108d4f1a9c008511b86a20cb2131c2a704c5096e153825a84bf0a9c12f4261854e0982222c4a108890fc625183f087eb128c1fa43f389460fca1fbc4a307ed0d2e252834a869f12941a74317859a0c5a18dc2cd06350c56166831486fb0b3c1be44b5893e12d2258c49f096112ce24f84b29d4f05fc75350638952418a162c193058942de25590b6a1a30abc868509f8b06427a838c2c920e1050e0c38142a11b0a9c846509189524242832c2b320c9412e245904a83ef0acc0fb41fd856607f21adc4ad06b5114e2548452865b0b54196424b8562092a127c2b1049d0e5616b839484eb0abc13a426f855e09ba136c2af04d90e7616b839c872f0b5c1cb42f385a60bca205c4ab081510262558408880f12ac203424985620922126c2b104990bc616982f085db0b4c17642ef85a60bba1cdc2d70735100e2558402880b12ac20242bf855a0afa260c4a70981116e254845a88af12a422b44558952115222cc4a908b10bd616982f4a1b30b5c86c50a9830a42a2370c49f096a1e4c3f186e1054e041c8368131011a01cc05b46e98dd2054a36dc78f0db603623bdc79b0ef51c663e987189d5715342b44e179c2e3aaa88cc1850585445e0c582c2a22b42c43e542f5808a13fc17a5113813e026c00f51118562170c073824c9d4f127c34784b4874b3a9c1d283bd07723942753cea707660ebc7294ea79ce60f147e94e198c1a122c322439985ae0e6270ace151d520f1470c4e15877a0ee470a4e17a222385c1e28ea6a2230ecc1d78e14a21f0acc04b9064a21b05dc13d910b820e04ba884c3b31fa93f5e1e283b31fad051e34384a3220a0dc43c087830fde1f8c3c88775215a051c1fa510782f21e7409786e58e721b92882c10b0c0e0dc42225103831203da25cc49f0971440625584a7087143fe2a4854709b143f615880e7049143ee087801ea1f305e423690f7893e1a1c85690f58bbe43ce3ca87d18fa61f42878c49f02f211b425a50efa1de43c4095812d19e543c668b81271a0543be6868cfb0252356a876ce5b1fc20e9c7ed50eb9d0a3f9c1d8902c9503197c33386408733160c1cc49a385ae0b441f049939502268c4c9827912fd43a634986429d57386c75883b11d55439e7268fa907623e1a1ccc0cf07314396349849109fa1362871cdcb1b220ec46e24a819502284413d8a0084e30abc13850e182aa057c07b47038a36016426581bf0f521cb438150df82ba05ac07b50dda1ae436e0c0815f0279436625484ab072913f627e84f90cf108760cc821ca1af060407b50d58412294a540c27f050a2a02869c3b11f454346307827089231a4c24850cf85ae0e62360c78f0d8143360c480fea197039c12750c985a613cc17842c1855a062c14e82c084e70abc13950c7855e183c13950c58a5201bc0e741fb856607ea6d4c2ad030a0afa6d2cda91b4a075c6e94da983be074c6d44ed383ba3b4a861c51b0a3e3f3a860c1f7217f15542a884d8a17b258c03b89c6858b1a8c16250bba0be1b0a85cc6670cba17e285bc0e9080d42d601490b389c60b723a0c78f0e8142c63c786daa15f1d0c36ec72d0db942b620e84b4a1571a8c0c982c2a1530a7c853c6970585429634182bca147127c34584b68f5713843d550a182021b4a387c05d037d04063ed870e81fb03f40ab8100a13f033c1ce424585520912382c7ef0e0942763c9909b8fc61b8284cc0e901fd425e305860909b1425615682c4a127042422350918c220e1c22b508f8e6a1e663cd8798a11b181c085825ea1170abc30b84918a8e19e20a1c4a7092213020a0c14102aa050a841c4cb210614d235dc06b09a213340e88117003d17ee3ee86ba8bef17ec32f85f6a1131a4c32050878c4e14d2842c4cb21071ec43ed879ea103189c1e18596a0ff1464298507d831603ea83dc18101f541e617c8f38a0ef1cf43dac7cd0f6941d631485968ea31d443ed873aa0e71584298507189ca00ac1e282dca0df0ecc06080daa0db05e40a984b50dce1fbc3c846d98f7a1b62835c7510fb61b0a834c1290101419e0ac815703f619bc12750658a9a07ea831c60d08ad17ae031808a8a6f144c299c5eb0be219e2262c537098a14ca830c5190a69417671482371c75414e11b82311c4d07e615981f88c9712b42ab835a8c93192432e864a800f001c001905c8df3039c07b46b78d6e1be237dd0530df51d163ed87508d531aa43a2505f8fb61bea3d5c6290a691dae07481708e431adc39046af8d5e1daa356c6ad0f551c5635787148e8f1ab43a3505d8a320c6282dc7550f9a1da2379c6f30fba1c4282cc6b30e01415e29a90558ea2414e3ed87b08eb31f7437941f5856607d2359c6b30eb11c4e37987dd0df91bc63ed86f085bf0b4416f46ff8e261f3437f50518f2e1b463e086d0a09f03bc075801ea09b0394071801e85870ab4161504b8c1a045422b50498e461fbc3ef4ed383c207547695047802e13440d6404180822274404820910b901060208869040a2052020c2070422200a01ec03d008205c2822c20704222452821c17f0579) (q (ReplayFast.packedGroup 6 0x48c236dc21d0db61c5a918c0d9222a1652839c4db20e548be3e9922da30601fa915c05900fd48a615b8254a44f018c0e4522587f213cc179522387b20b7a910c56f0b29487e15386050f45487626782f10722102a90dc6a12101160634c85110ad115f62c0857ca433181431a5217831a03a4260865f081148562d984190bbd484e35386d301b145fe049917ea423197c3378568a37b05f404891bd0971193e04887790ee61d843c8834f0c9e47f2907c18b057d483608f861908ad46de34091b6a4171a6c2fa52038d36480a904c107240f181412f52058d02118425b5203830e1302900c68f23f947fe0ba87910f2e1ad43688125015d47f60be84b8a3f716ec0708246a3f3063c8f95163851606ec8b151f785160a0c4ff51ed831e025c8f681f90cc242528fac46f026147ce34e9094a3e3413c00f8223049947be1138270a3db063c15f91e700c60a440e7805309aa47ae82680f6a3d305e40848463224f449c25a51e7812e44fa8f2d1e51ee6176c82051e58bae17747bb51c9820e0a0c30291c89b2f04ac0968d96a3c73e347bf91e185f23eb24bcc9791462118c4c0497988c211bc4bc46378a5a18da83ccf6720f23d128efc0f10815477630190c0a3b716cc2f051d9821e04e2064c0cd019205c28ebc18f2129475614e90a69b530a6c6d451d382260a5409c51d1855e044c0b851cf822609ca8e6c43305bd0c9608a832508b1472e345852d0c06118431a51ad81c246b2863c299218d47263918260a38f126c323513b864e047c89d8272a38b1abc1be51c38702101a8d8c5572361470629381cea37f180c31a51bd869a46ee3b087968223007c0888087226146e60748408a36f12d48598632a1831a0486051b5a22607ea8d9c2d705aa11528d8c0a303f546be089813ca0db12640af80e501c641b489851ad8b760912193c327023a11628d5d04d01f545668ac875ea35310a420451a1a12a197c33091a0a34f44e409851a58d5a1e7a8cfc1a303ee07d4337919ea3470d3c1a684e922ea0c6a8d0c1a303f6467e0b3824ea33b42c4380519b89fe011417950f9814643e28ccc503036d465e85984b4a32b039c07d5193823e09c289dc1cd039214a489d51918eee1e528c7c7830f2546363718734a3171dcc3c884b8a31303a42055161820e45828c3c10f0222007a8b0c28322c1429e0c790a6a18f044c86351858cbe199c32351838d9a1eea8c0c5c50cf145fe2a2834c8afb15f433c517d830a45ee35082c2a2f319840fd51778e6a1e6425c51758d661baa8b9c02900fd45c630b8272a2df0e0422b8667080d45b6083827b026145ae0ba91690a870a0c2a1516988de1a0425b51678d2e445a8b2c66904e5458e08391618c0a09823b5c4ab0ed51cc63e48730a2bf1d3c3cb515d837609828adc7630f4d45663bb83f6a13310b484c512b811a053489551578cba198422c8457218a0e2488981f8a2ab07d40fd8551039d454e02991518312453e89f914d82ce03da8a5c18d09814526049834ea28f186422d5145882a450e17191418b7603841fb45438c0a041c153846f0d0205e424f87910f261c8c84d87c904c2097c09781310c6a18cc3fb80590a3615bc05f85310f62417c08086ef037e08742dc85430f4544fe0298189016d44f6073824ca277047c22c51398dca1faa89bc10b0c0e0982223c10b088d430686084b6a26b045422c51338c06111a898c181027544be18f912d823e186422c512b84c206e40fc5129812e07e2893d09d0261449604b9104a247041c09851218dc604c288fc60d08b1447629d82e3069d44162a681f8a1f3155c0fc50f788661302876c6af0e7d432e3018444a18318d4859c7c90f250b1615682c4a15b1d0437550a58f461e42849c185212900de01a803702e1421e35886eaa103062c84a506d810e007a3c7c6030f1d41a6340846f0969419e2f5808b013607d2821c54d03ed1fe6394879c8fef18cc27086348dc305e43704703832e1c0a3fac49f20d9051e2d981468fe7107487b47f18562432a3f7c2b321811fb620e90f88fc70e9487647e18d0e42b23eec02720d11f6e27090808fa7138484347cd89424412248c60b09211f0615290a48f370b24859470f8a3e1c3a3c7c4a121251e160ad9066837f065c0df431d859a0c7225bc49f096d091e1548246834306540d0419d832a06720cfc195033d0c66166831884870aa4121425d854e09720f7c2ab03dd087e0cc821e8e730a9482142bd854a0af216ec2c905b90dee167837a85d70b2c1754377859e0dda1bfc2cf06fd0de61678378888f1284223434d894a0d32221c4a108851b9e39c86e68e6f1ce439b47298e721ca238dc7390e35054e3cd81528dc71e6c37147638f361d8a396c79b0f090436396810c80231cb4008472b8e5a1caa386c72d0e191b3639686cc8d631e3c35846cb8f1e1b2a3b6c78f0ed91efe3e087be8ec31f043b0474f8f821d3a383c7c10e0d1dc63e987708eef1f4c3bb474d8fa61d323e4c7e30fc11e0e3f187828e4b1f8c39247a38fde1e8a35ac7ef0d691e063f787808ee71fbc3b9475d8fde1d72391c7ef0e451ef63de87c88f171ef43c5477f8f7a1dfa38fc7bd0e3d1e263e687888eab1f343aa46c78f9a1b1a38ec7dd0e391c263ee87088ddf1f6c37746a78fb61a9a3b2c7db0ec9196e3fa865a8f871fe432d47a98fe2) (ReplayFast.packedGroup 6 0xac63e51158026022a575c7d10bc92b461f48ad095cf12ac2548ce495a3322c25584a9095a0bb417784cd00260cb254cd1150b2d06ae0d584d891632a6419d8c6f15a22da4458839f19c20cc4651924d059242d43a186cd0052129c25691df24b12b4619f8a99894e12ac2548cd115322b9457389b908d22b445754ae7895612a42538a9915ca23044588ba519a20e7c0b2812322620cf41998ce118de328c01584e305ba10f43a18cb30dba427c06a80bf18192a665d28cd102ca2a64898812311620e7c25384ad01120db419e83330ab233846378ca30056138c16e85190e761d0c39e87450dba1ed406a852f001a118418d4a9999a22a64568c8b10cd6198c2d586409533495425584a924ad22c64588a9915a2334256bc32f18dd2b465d283c105be31ba54cc33b18de22c44d6d243174922c64d688b118de0cec4d6c4a909562b442538ad30cd6198c6688ae715ae26b4651843d196643642bc8640935b334425584a915a2129c5698463135a05740b28333027522c64588331194522c625588b10cc605749268ad5067e33845b490b500521d0c36692590422425454c525983c2305a573c4ab095211842358ad095af12ac2548ad708be2b9a92bcae708c626ea92ac4ab0952118423789b6a4a742bc06a524d8cea198c2b45243878a0ec46748ced1965490603c923b8d8e1af28efc0a706d942860b5815d01f141d60f3819ea0af1ef43d74ced8af24362672c2d7213d337601d82ee935f11844d74ccd8c32047c1394cc18a32314e2718c52993f127c235858d0fc243cc2f04c8d852e4342644c3d305bd31de34c85f898a302fc2b780d92142087a61fc033033d30d6264837c985f1b6406c4c298eb61b7406a4c238c1a114a60bc05b00f52fde08a845a8633016c28c831896ab2d5409387cb216241ba355c7590d552fce2e691de97d7016c28c905706312f9687682dc97c71a2415e87d90bc12dee5bd8be4976b1ad43974b85818a15c41be4b8196ea2f923ecc7370fb12a265448a8b08c626525bdc1e715f92dbe1448a0296b3036c36c873f05b91c5e272802b0e2e1d0c16e4717817e1c5a5a8c43d06f91b6e05f802b0db52cde3a187178dba0362336cbf318ee2ed41188b6f0cda30645c08c2317d6305a336cb6f04622fcc11a8c77176a19b45a58c3516ea2d445f2466d8cda2cdc5c28b7516a22dea336c6650cda190c5ac871717d62d1a38bc2ad16ea1c5c5f18bef8c520adc0ef8a128e2f03042b683c500562bf415982ad03ae079c5f7871713a52fbe15882b3139d2fae5aa8beb0f952d665ac8c3f16ea2d445f74b6f846208d45b78c51185e2dd45a88bf697e72dac6148231189a2dd45a88bf298fb036436c873f20e12d4657e82b3055a2d4263bcc7709ca13846384c7798ee138c11a8cec96a3074c5a84c77846a31da635c51b0a61314e16e90770a612fae3a0907096cb00bc0264b55876615b483a4b5183ce0adc4e94b4183ce085259ec5d90b292cbe1d882dc9657146c3e94b2380b610f418d4b1b803208ba58ac39f161f02fc06c4b0b886e0db2580c0ab00f52bf69268b3d16162c3c57e8b65035e00845954afd967a06bc5858b0f167a48ec57e802116a12bf65858b0f15fa009c5804b0b96162c3e9218b0f167a0cf46294a518402082c5284b0fa49a0cf46354b0ba486493459e923b035e2c2c6358c89165633745b280ab03c20cec1978ccd193e146402d807b0d9a1eec3e982ff19ca0b7c1ec8cc0961719dc332924d167a15a40b6815b035e02dc58a8b0b0a36146458d8561161d2c6e5a0924116a92c3e59e81af03c223f40558b0f065e2c6a58acb3d247632341808b2e96172c2c26d8b3d035e48ec5a8856103c214c2585cb3d035e48ec3dc87b30d961ab46298b5124a6136c2b081e1162a13a42848b0b05bd2c5659e923b162a2fac055924100f6016c63e4b0b86020bf458583d91645494e3dc86cb0f62417c02c81db037e01ec1568561040a283a5a8cafd06022d42921cb3d035e2cf4926923b24a6490c5955253a49a2cf491d830705f63222928c579219d493e06080d8a49b06c459e524b8c4e4182924c4d303a1491e316828ea48b17bc2894c53a476314c0d78301161d490e17c8307162948d615782b105662cce0e5923503912c2e59985d91615490615782b30a5201bc0e84bd389ba2f4a91fc4a50126054a5e9c56f17a548f62b886eea4770ac4159923989fe01140d65235899a004c0d6522780760bca5eec05d0a3e0c6a5ebc05b00fd2f4e2eb83bd0b292eee1508970977315e42d64bb5855e0ac45d7c0cf0b0608ba59ed239176a2cf45d78237056e2ee25d7cb3d17a62ed40b4866502b619cc5ee85f30bb203dc1598baf03fe082c0298914975f2784029820511fd2cf65d886770cca0acc1568053167a274c47882090ad2283a59ecbd3167a2dd45d78bb50cca19cc15982ad03a62ee411b8bdd0be6176449e820114a52ec60b4815b01ed2dd615782b3244d2cf659e8b7503c22f5a5bacb3d246a2dd4013823717ba08c45d88bb5247648f491c8bd309ba2eec919523d846e2f745da816902b60ab450885d9246e2f4a91dd235046e199433985f3247305a40ad9237836a03da5ddc39f078a0b7c5dd5235967a2ee491a8bb502b6058c1568b750272049c15b8970a46b078c5eb52338ade02fc36d871784a2))) (q (q (ReplayFast.packedGroup 6 0xcec09d850309ce32fc09484ab095212b419789a719312ea619e8ba496a303045a84ba596262cec07c4b218eca0dea589d2231642003c07c81af16252e2661786be967f1a1c8f4400f8a062b6c07c800f17112c6621e8c351645003e5d28bc916322dfc5e68b8305be0f641ea8be117a213742b6833d167e0cbc5e28bdb0a32003a5d2cb7f179a03e45958b8985f22efa5bfc2fd01f12c4e1808b1296430be407c4b1985ea2c845bf83c516322f82590cb89073e03e46768bc9035e0c045904b8985ea0ec45bfcbbf163306bc86f4b09876e0eb465545958272190c24e42f5873e0b7a07cc2f509be2e2416f82f509ba2e9426f80f917110bd65db8bad05a22f045d28ba9073e140c56d82f516322c2401180d921621f2c2ca85d916fd2f065d68bb701f32c640b5815d07b203e25dbc2df175b2c645848307171312ac2568c0c85eb030405f8bad1712160c17a4bb38a0615a25d6c4ab095202e4060839d17112ea625584a90ada15bc5c4909f05e92e561d9859485eb12ac2568c0305ea2eca5c4c4ab095a2f2417a8c80970713a427590df1633493c0d78bc0961312ac2568b1905ea2c225bfc4ab095a307c17a8bb696fb018c0e64b798b2a2bd682b850895b72b6c19f8af496770bf417c8c6295eb139c59d4adb97422ea456d8bad0c4e19ac331864109ce2cec5bc8af508c62df40448ba9000e19d4331815d0ad2158451d89690416425455c4b7d9752001c33a86630ad215844e54af59752001c33a8663095215a42b08af496f32ea400386750cc6129c2b4856115f12c1658289ca95b7001c5d484db17422b6c3358663094e05740b284a9046a08dc5bf8271027a2e243238b83058606643168b7915122e6412c82cf0ae22df49298b950a32077c8414c6fa34a14225bccced079a16a45ce85dd1325139e00384e716f20cbc5c64c4b87a233b25c8c2c9077e2b4483b90b496f32de417c8b90960b2bd42318af895bb187424e44e789ce2b7419d8b8d05f2001a56ecadd09cd2b862ac836c95bb001c5c8924f160a0cec1838b8c89cf001c56e8ba1172a139c5c68ae117222de6927830716092b8617c8b8c95b712ac25684eb09d22de417a8b90936726cc56d44e7975a001c2738c4b173926ce57084631365312e18482fd160a493c5c844e789ba2cac5cc856d0756139c5c884e91895139e25584ad05da139c625c00f0a322ea2007c43d059a2c8c3ab86b30d5e1bac007837c981b2efc17a8c56974b12ac2568be105ea324a5c2d24f190d2da65e882f5190d2b7656e807305be0d0a56ec073000e05740b28ba1172a04ec5b48b850eca0e7c0b5815d046a2dfc56e8b99079a03ea5c2c5a900b612a4361823717122e0c096807f00522e341e983d917322e7421e85dd13812da611b81dd17112b7621e8b84953301cc1a149b78bbe1f443d249ad8ada2a6483749a7887a269c17189b6916343cc2f2463f8eee1b7a19ac7510f35001e5d2800718de0cd466888b119660ea4670802b018218fa458c33519a233840038c6f095612a416b909f181a2e9401583c1017e18fe59b879a866b0cd40b5815d174a26b4659863f07ae331445880f88c7f18fc3a186dd000e31bc5d2802b066a0e7c4d690d907c126b60038c6f005618fc3a186dd066a0e7c25584a905ae427c5878c0c9163322c458463f866a0e7c670800718de1e6c0158ba4866b001c63789ad094e12a419a849d0246001c637833f16d200a467084ab0f361d0c36e8ba518fa035465980b9072d0cd60038c6f067e2da401483351946338427185190c3a2b7431f8ce918961e6c39e87b503c214d2625c3c517492b7630e800718de00a419a8ca300b633842718519116219ac3318c4b0c86078c676853519661ec43dc87450e820c6c1b8879a800f0cec8e28007196649646748ce1066a328c33586630952334432083ab087a189c56e51c5a4b233a40038cb30ada0cd4651839f24ae0f5492e8cd1174a1d5c21e80c1238949760038cb3066a328c670851907aa3344591833d16d1495e0038cb3116205ac0ae92571989322e1f4924f19150b9e28c843d0629001e670925919d2138416883351946146416688b102d612ac0ae84a9213e30345d281990ade02fc16f839f079e0f2c66880f90fb6493c3e287cb19161d1437790b105ce001c06c5259a4b232cc92dc3d319d9496692c922319894966458816b02ba103492bc3e9191603e4927c4ab095a337286cc3c9249e32ca5f8c07f0d921b6406e4b2b87960b7a19ac33517492b460ed8b2a8673134c1ce433599c20ce45b4802724a62fc402c84ab09520b545688cb3213e303405f81db0a364364637833519a204a403f86c90d9a1b643dd80d50fa60e7c6768ce8a1b30ce45b48027095612a416a8ad11966427c60680bf095a0b2486c832d0032495c1cb50d985920ce45b48027095612a416a8ad11966427c60680bf09a6436492bc39f166e42d219cc4ab09520b545688cb3213e303405f8ce106720cdc6688c6f0782138c0158b3705b92b46568833316d1495625384a9136a2b742318ae295a32b445d25253895212b456bc06f0a520cb2568cce115a22b5c63ec02701820b3c1d8925321692b4645884a70952048c094812719a2312c63e8ce90c7e12741eb8ad098fb04a4668802701820ecc63e4ad195a2331263ec33518fa31ba921c0c123bf) (ReplayFast.packedGroup 6 0x1c3428387bb227e49f44f382a90b6a02244b88179261a49d43ca87910fa21e8c2ef85170c3e138429a53738b3a17d29b8c5570a9a0db210fc6f3043d43360748053085e4332112c22504954d76330866f26b94dbe9aa8211107e1362201c2d705a6100a9b6c2d70b0613628d0d1a103461e129b5c85109b14da642084d8a6cf212426c5365908613629b1c22504994d863b1911c95d70944575535f88f6114a9aec59f0be5179e2dd80e10cd219bc3bb87190bcd4d6e112913ca6b344e45135357944a28d420a8a28944b108420c8a249437289420d8a1a8c9b024489c45e787ea46b41b7821b0b090e0e1c190b68bc7179c32685e2a6ab200426c535385c2427a99fd33f14a94d4647f820513c14cc699888faa69f4cdc1008a4ea69b106489c534b822a04ea9a4c27d0c0a4d1e2c68632a2ff1e643b184b121e245fc22f88e10622122c49b5345814a05c28d4c0e923514d0e074842923854c8e99184b2a683019c0e65159812644e60709158825f180c0848633227204ba99fca530b1a292299ec28722ed4cee302825ca32f465c90c515985c616ec8ac5339851225ea99bc939266b07fc488448b891644d2999c9e3040a284a998ca0d265f08144ee532d8d0e12e2995c3c906854ca607083f4a64f4a948aa53258cc219bc2f95107a20e12da84ed09d09694c8e84e8ba8a6430a444ff531f8406083c48a531da63a083c10489dca63b244410188faa637055422b5159a2b20d3a98cc4eb0a114c5e2378289211d4a76246929ca62b294494253139ca6398417c8e7ca62310bc176512382f209fc891530f924a082c536530d8d1612e2985c68b096149d62839274a61311f422c448f8866123c260530782a20d3a982ca51250a23f4937d26f141d49d62109274a6070c0477252758d1649d425c53018c5a18a47b852ff941a081c4ee471383ce30fc389870ea5fb13b417552fb823e045c1cd52f98de230fa97bc0f1049d4bd617d8deca5af382c96b8de0a1ef123487b52f3940a084447952f19c16341c1808deca5df198484050098d0e4bb26c4cd891fd20bec80452ed82fa1084975c4b920a341440574c3f89da30fa974c9e7042223b2973c17705121f02972c49922614b8e6af83011f254b8633091d6a34f04248d391bea5bf2f344bf52dd810a007a96dc6690cc2095c5d292bb05454b662498a3aa5af0be46f652a988664aa231bc46f22d242cc31b52d588b61272969c20d041e24ca968c20d041e24f2967ca670402259a966cdc303c23dda528ca51041a083c1018906a59729a4100896882670184099527f8d0e49fa964c4870c814b1e08f8274a54b026c95252c5857a1f642f252c38b6a327a957c161255e07d26b8cd711b160be46b552c18086100417952bf956207fc5314a5194a224ec0ff8912a54319a433092a0a57b395c64c8e88a577117432041338266022a8bbc17f22ed4ae61ab804505e14ade21691b8977709dc5068a13227e12c414b8bbb00e61e4c4fb909b020e2ea2958d2b114214ad60299284a567014c94852b1840e27828afd15f09714abe133806b22a94ab613381cea5571cdc15e52a9891a3032953c17f24fd4a9603181f4a5470b8c1fb52a18926190294fc17f084245da94ec8f50422281a94dc167016d4a6618083071f8d423e753908f0e7145de34791770e7110c6218836ca52f35340558dc0a52b176481d529389760db2948ca11251f084447f528d8c0e4292945c20913c14a2600c808aa50f125c3205285a50a082410388f0a50b274c10888eaa5070844480528181920e7293fc421116322c425c527d83461fc2575c5b50bc902062da8aea80fb0204001807ca15b42b4838527b80764322879d0f30971060e0c18089016d49e60898270a4ef025c0fa52758f2e49ce3df8562a4e323f4937c20513bd49b64b5820712e149ae0aa8161016d49a60c18138a4cf00ec178526586ae32ca931c029198149861838de0a4bf036c006807ea4bb060c05b4b13817e2c4a8fbc7a30f9e17824d6ca3b13fe26b413e9119141d26b64be91f714751c0e1d989ac83b7076c3814b3d89ba2cf25e0c45f17812cbe0158b2e993f19f464f4b5589c22d528eec46123b918de33f8636a3eb05e48fa513b8c3244ea0a3c417028d31f60bc8c7c978b118c5e24b51875a2d4292cc02905b9495e271906097770a745dd523f855648fa90ec18b01ed1f8624f87e0a38b076c8e24ca38d424252077c0ef1945485e2169216a4130a0c904432589120c928b4c17922d142660c69098a16b0b2485a470f832e1c3a39cc68f0e710b0634b82c0a09712a482551c580b2146c0df51a5a2aa07228b6c4ef09e219e264fc41d193d4366031805f03f1427e25b91bb069d41de08a8456a0af19bc334858521fd33a6268851299c3010c1774cd182be055c09d4cc5802a03b490e4cb389ee0bc2655c03f02e1328e0d4824e99330efc1e28e80991713ac0cf4c7d88c612d25afc41716bd30d63c48768985f153c26c4c0d83261a8c2604ae1863214641a28ae10a612f8603181ce97b719843348640979b1a748404bc98b5217da041c18122a6014c04191ea978b04245d44bc1881e1f348c784b2976f05e40974bad82fa48125d4c17902612e960bb916c96ff083410888fa96bf1a1c8ed4b138ade08724d3c0f902ba05945898ba524b62ea45bf8b5f1956)) (q (ReplayFast.packedGroup 6 0x466604c81030cc2213c51c8a33143e420493788fd2332020c4be519980a606243309081141e107434390f10f2a1f4437c89f109fa1f668cc8aea8f8305dc14487c10fb22dfa8fbc67d13a627dc4f382ab0c0a16d48fb52b5852e2752958c5490a8e040c9aa90ff24eb081441a49d7940e275c10288f4a4db4ccc48049d58a8e19a411489d4a41720ec87f504b871a412a8c9c229232530be2a4854726ca43fc878881a8883044c14a844097772ed464f85b513ce4c5c4b64bb5940e4c5c4ba49d5888209bc08d81cc8ebf20e487f46e190a61362322d35114211676102896a8883151c334827104e608a40e6801b21fd02662ce83670cc219bc04c8645086a1102322c10325c24ad42ce864521ae059c0c146df835a06da322d2e102064ac497f80990d1616740c492b50cd21984936875f0dbe16ac07b864501be09dc14b8bb525761b823afc10325c24bfc0bc80990d16127c2ce8189256a14e4617846f01fa03dc206842901ce12d490593590f2a1e4428392750b660aa43e887a30c3e485236fc10325c2108497f40998ebe4bcc2d392e902064b8497986610ebe4bfc36f85a70b3a433490584110c3a1a2c334926d08da43c43c887930eba426c3218099052e2eec89f8bb500e64b6a04cc08d013244744ea537381fa435c9b7c0e908714bce970810325e6156495a859d09fa1d840db44fd831219dc33486750cc213f4985c1ad01ca03da979c10325c216740c492b50df11d7e08192e10dbe4bfc2ce92b50cde30bc235875f219a482c208930b0f2a1e443bb872326de49b49799359228a0d844ea536fa5fe11ac208930b0f221d741b089d50306023488e475f82064b8436f8c2f08d61a2c24f859d03124ad429c92b1083a1d7c936930b21ae43843c880e926de482c5da85b3243d1d7e081859d25c24ad42c6841d08d61a2c24f81890cee19a433a86610a7219bc87887950f221e4c3e887230f921d7c9799359055216d412887ed25b21e8c2818bb50c0606dc50584fd035a047c01e52f381ce4bca831c15f20c54b86970859c93ab2754502536f8cd20a548e7930902714bce979824ca6b3273c10389e693ab081c4ea531589320502984c52316f94bce10d822124122ed2322c6690cc2125c32252e98cd219841508642a5b3487c30282830fbe18ca2f2c5070bc9482e4ec8207141130be509820713c52ed64fb820713a126b671984bb1c691d8627785128ebf1a2c2c6846b16fe178c32985610c5d1b7e4eb8207140d167608186610ab2420498a44418b5217d2209c553185d0e0e10489d08327082447741038326040c2a6884f25b9050e0bf83828207155c2a68193142e129442790bf0cc219bc47e80910206420493e8a0f13e20a940bd8213144e03842098a3904a21104519818d08661304247814308f228ec4be8a2f05121f040848bb4888323f40bd838288271984337859d086a17d21c1c68f04a2105c25c85e70f29084e2148382820715340c988fd143e084c0c9854d020619bc3af884f241642fa081c75f0aae15340c98a170122129442790bf0cd2198429c866f1472420493e8a0f13e20a94128817b0d1216d43b08a27082603842f384410e661b7c15e810304ee26b494ec22904e11d860c682a50982129485b91b9071a0b84517834f0ec2196c30192d8a52325f41448a3a96ff19f42c685e08ebf064c20685570a9a285c04885390cde49f42168b7e88830aa42d984a50cd214e42f3875f0dbe1e941a6810308820c449848a2e842715340c98a1f0aae285c47e8091109e42fc33085390cde28cc109929124fa27c42fa8579083644e485b8a26a523064c109854d0aae285c47e80910a7219bc206927d085e2dfe9ac89f08427153451988fd143e28e420e817d0d0e12e43ce87370f2a1f4433486610cde420493e8a0f13e2094439c85b5193e178413b8a3b0b0e190a0c9c21306ce084c5bf81930aa21554337936f086e482e2cf920a8327064c8f95077870e41da5bfc21306ce2dfc109866125d210340c692910982107c94e52e9842615342aa85570a7219bc2898b7f25e64a44283927d25d24adc176937311e223dc12882e31e914dce10880912272282295bd2b724ce42629b8c0e125452dfe16282128bcf1f442f3858723b5084e9778213109228345bf92dd812e062489f805326f1286e0d28046842715442aa86610cde4dc4109840d0836108420a92dd219a286c4229373217d4b76510936b070628a2109d37125de084c029866f0aae4b749ba817f261a1e543bb80970aa21554866937709ae062489f9379810a47aa9bbd36909b24514422537580a615542ab866f219a0bb42a8937502fe4c343c8875d0f2a1ddc3a680970cc2060c2cf935d0bea140c11289e912da27b489f8435223a0b8c4f5815107e60c2c19f846d075e401a112c1a304494b7604b8a0524fa014c86689e7030628244b8914502f21dcc3c8930ca56712741a14213a6e2025c34592ef0a9a15442aa85570cee19a433a866f0a26084c0bf930d0f2a1ddc3e893770e1a2864428936b256644fc8a281b71452069466292dca6ef144c04b937509ae49f44f98189227e014c2838085209a05c40db81a5003e331406480cb13da16142c39214a6eb136493e88388e1b141c575451785ae0b4c4228bf31071084e9b88097014e1a2c24f81e525de14e433782131422) (ReplayFast.packedGroup 6 0x420404c820103fe4cdc404891b09b24ad449485b50a9624c404985490a8e202426c8687093e0aac33485390cde10848ac893501d2154c499917f0f4e181c49b904b071a2384205817908da4d4a109c907148e193451f41058a8e15242a68661210202643378369122a09744f0810502234d6c26c410581321984840854d06d2245412e8707022215342a485470132198484089e109b2275413b856b08822454343854b0a721084109875f0cb6241c523885b10b2295451f8983267e29240be807723fa024423785b5193e46dc3f68b3f0f22041430085050eba468a109c54d0882152c3309081013219bc10989d9185e196c5da4c2f8a9a110404c8661210227842a385490a9619bc26c821313b22ed4105891711be243420b9316976b1a1c4838a47147e260c5258a4d01220aa483b411181321984840854d06d2245412e89e10e0e151c2a48539176a30bc26c85a51b4a06042d286690cde1264836912101ee01441188585071604426d2c2a31da608e46d2936d067e0cf41f1464d8c9a292a617c687093e1d7c32d890714aa28fc5218a4902fa16d490f846b0f221f823afcc2f041605fc3af4c2f920e295451f8c2f149144860c090dd027a43de028918693c3217410588028ebf245c48192c312151c1e488820b269d196e105834d84a2240a12ec5470a9215342a580990cd214e433782ab040207fc404934f127e24c426c849f0d0e024c9ad891b0b6a097447086e3125245a43ca87910eee1d743d1834d0c060c4449b811f08b60dbc1c3838d126624d420e932884bb16d42a5893101261a1c24f85490a8e202426c82ab0a9a19a429c89e1088224a40dd86050cb61ea4383872503de0974130823d028a042c96189370ebe24ca83bc41701c241da84ed163020e427439381e1224143362ec90348dc711bc8b1909d0e4e07843719122a13b0a2c8b190492431294e0f091dc922b427448a820b14a5427610081ff1279424624f928d18f9276608f89d8a0ef118c08487f49b4f12049064c9f88de42748fa4c2f82fa4b0a5ddc1d71b4d2ed629181ca9563004c04f9154944b2ac4105896093c30a043ec892893b3120484848499da636923ecc2950fb118de296868b051645a431b87970bb249ca123c179096e1e543c987192136091c0a58ba88fb308a493c475f890a41da370c25110f9153e44f820d11ad050e0a1889d041620520a1c20d041e2022081c8a1041a236204cc143013214449ae81430132144433786610bf210bc2068bcd0a92152c2a381030a724da42a787d90dc245643af47d990920262370c84521fd153e41a90fe8133050c04c810313be2f3493788fd00a6153c519843701f9153e8668a27179a283c29c817f082a1a3c2458361142d13f627b92b889170b8c37084b88287026408185390cde122c0a189e1147221442a590ff1432084c51492ef0c8a1f644f9836b146a10548ac4143891619840a1818d21ed050e2a783690a9e152424585530cde151c27e92ef02064cc45da81428dc346ec8a44143820627642a585390dc24ac40a192e093b3282447b820513b1154e33782130852100c87f454fa5de122c04c810313be28cc507926f11fa062402986f913e2153c513842901f9153e210884f0a72456450b85530a9e050c26c44fd8842289410993668917122c1b284fc976b19bc9ad8849a56220fc87f46e193a62814504915913cd13f6245809902060b14937836711f9122e8cc92ef0916040c32285470a924dac029866f26b613f2245d2ef23322ed420f919925de2ed4081848b10924cc4506818900a61b84041897a8dc319bc2a3854926ce4d6c4f782510b6a1a242a58a1513ba05dc3e08a37256a27f413d8107057a1cd491f80df01ed122e8cc92ef176a040c24586e104a2040c3378bbb26b64b8402984fd89fa15940db4bbba5621d7e3af87d98312014c37c46e1820646649778bb5091605fc37087d91776135c04192e10b6a327c974926c97774664958805326e5280e9b780fc8fb3060433780e726b603dc02992b08dc3040c245817f0d0e19a433091bd17761b843ec85a3140619a433092ba9407423c13b86428fb3040c95880530ebe1a1c61790ff0f2a411c3e887d88dc315242a386e1130211b4847827704f6275450151bd8cde039c9ad824d185e43fc110879d1036482c39b827b0e71122e343849f0a92152c2a386690a7219bc4e9883f140a0aac26c935b13ce16d48fb92f312e2110404189f711e246f48fe83110f221e8c90f86071426122c50552f38cde15242a3883f09b24d6c4f385b513a6152c502809305561a1c24f853902f211b487887910f464bfc50992b513ee041c30387f51416037c07092f314114bfe2da86870a72127c4e982ab21e21e443d187050f2a1ddc23686690b1a4b6430189f7141608a408f82750372073403781ef08b608fc1b7838d07ea28228fbc66f0a92151c41f84d926b6127c29c92ff088247dc50992e98b464ba28fbc58d23ed4bfe33785490a8e20fc26c935b13ce16d44e9854b140a024c1558687093e14e44b8817908da43c45dd87950f22284c2f387a3256a28244fb80e90c0e282c979c38d26a6102a970c9cf25b708144764bb5820628744eb8421140e15242a39365108619bc9ad89eb04a2020c50385490a8e4d94334866112ea2ed451185a3256a27e413d92bb211d)))) (q (q (q (ReplayFast.packedGroup 6 0x2bbc57c846913892d960118b6496ab009c5aa414788be051a42cc68710b108962e38224a32718648c9448f831a123a8a4c545229133162e28cc48fb3184c3ec526f8b9a4bda192c6150649455e8d99156a4db36fc6da82f91b6548fe2d583e2a417230c4658371117132ce01d8cb2a3ef1f8c1d283bb074639e28edc15f08ad46f616e847323471e2439e4dd987663762828d02f07623a2256ac41f08322b5270ac88d04f620ba682ce151d6d263e26485908c9b263c82846378c9a18da67fccff05f23412805c30705f6402a816c3a7076e40b28ccd04f141d21c6438870093f3281c4ba827b13f1421e0199086a207413488151979c5638ec1d78e30a2ff45fc1e283b11ec545fe7a083b31e6d358e6b18d0f1a2a0ebc68e4d639ac60f141d88d7c9ac735ac1d98d62a2bf1ef42cbc56d0b2d45568c48438a27319a433086430b4643fa879d04d01fd43962b685909483160c52050d59abe43367dc83071f094146828899ea0af16ac943485b82f2216a828ca7d04fe2832501ca0301ed413e827897d04f2264273ace75075e39523bec7290ef92ede0848463176d090e2da8242a0970bec6f5498fa096263c13c897aa09f0a1413d89fea0970a1413d89fc835703c497b93630355411686690309ff716cc1f84a8b951609f4144898e95172a2c13d89c89fcf180c084846908893b4e8b487f922c11fb62c387ec9b4b1a1c20b90f316bd35fe0af816700e24132617c58d083a11ac8db410d821a1bb25dac033034129ee4098867040a226a42cc68910b1242e485896294e310b407d4a6da07612ec81f4a6784122962532c60314f52676230899c94bf05fc25c4a4f867e191a524d051096d22c634385b3082e22c2520c0cf0735278623e864093b3353c17d8f4093ab091c205475f8b6a09443af498780664bf2492c17d24fd247e34492a692371a24342893a921b247c48d890c923f247c10482051549247e525821114bd246e49a820712ad242e53282051565240e481890b156e0814533490ba08a4352481c90312cd24262d9891e9207411449e48718d9601ea0f7c09303dd216e083932290b319f455a47a588de465a187d15f061d1de634482bc8ee7267c53e828315691d8615390908ebf1a249624095812a011a3a7cf690ac23d9a38dc5b30b6a29c2383c0ef23e1196e7ee8d7f05f63fea326c64d06060c246a8464d9f060c146ae46379f5a3dfc1838d58871b0e344cf45e789ee0bb22a9c157253506a600981a9209e011a2a7cab913420a0c53f45238cd219842d0864289f3168c8744441888213e446944418842110227cc4151189110620c88c0871b27141038986869f3f9c81e82f9200d0c2e80182fb1fc50976030805f02e1091e01f82f0842716cc171930707ed052629181cc820b01ac0b84083820a026412e820d0106082c4b3866f0cc24204528927d124a16d412886890aae25241098143217e15543348539048e4adc4ab84190291097604186612102026412e92d10cde0414528927d041e246c2da86850aae24c410985550ec24adc283893505da106417193711ffa1de43b9843309761d3c3e792d320060c2c1df85de84bb084c337810501321984840808314a249f455b930f127629442ab8a950122155429c866f256e4d345524247850a09e447387d91259084e3309081010602640828a510aae0db20a4d13926e20524955877c820710cc07e408386ce020c04c81050206083410988d125b9084e02980970aaa44fc3b081b7257219bc93e821325ba097446c88d710fa094499e4213881a46e4210841515d9020e04c8103041a014c0c481050cc2420495f86f901050446236908e8107026410681ff020a299c520825110d2020c4c48285253d040e02981890df2084c33090810206293c44d92dc82070414330908101320444081854f25b9040e1a7868700a6044404b913f00e6062408286612102026429c8761030606dc042819b23d62274081887110460a2c23786370b6a091a1a7c111012e44fc12ec6690cc20cfc32082370c8d04460298111031204143b0930b036d084e02981890df2084a122c23104e9084e04c8203020a19848408a6d06c2198484081050132080c55b81e5257e0914552841704250916029818901d203da109c2030cc2420454a853922b22a92088c4ef09f206da082c66121020264337854d0a92151c0828213122a091412e81ff022109762a385490cde153404c825d02232784088425d8cde151c2a4809904022024088424584ba153433090810a8e15242a58539069e0a9410581ff0cb61a2448189e1121224342da84d9094a106407093710bce1df43b987a50e361f3c12291db0436161c82b838d122e180c5bf890f070e242a1c6c58725410d3e2a6854b0a720d3c4838a3f148e292c048934c869f152c29c82011262246c49a8093269909762a4854b0cde4ada109c36b020b15343309081013219dc33486750cde04141b4891504261fc41a789e104b90d3e33786770cd219d410081ff101209769ad90e48427151c2a4854d0cc2420404c825d0e0e2784109820b0cb6136495a890504f24a7a109c0990cc242042a6825d13c2151c2a484d9256a290c2a68a3f0b6a0aa438389070a96291c0488687093e14e4337842123fa084c3c880e90eba1e8c1a7860705c229341c6840a84bb151c2a4854d0cc2) (ReplayFast.packedGroup 6 0x9449704b298a8a456207cc5a725a500460088c6901f2001c99f8b8516510e762f7843881f3004463481b526a5004619e832f16c6327466a82cd00b6146407c80070022009c5d0401185be0e7c9aa8c87073a336c92d9223195e32fc5d09323002206c45e8401187d2065401980110ede302c1bd439da6aa321c270933703622f442768b6926462e8207cccd5065e327428c833d16c6016c16685031706136c56d9323004e03e4594924f190e0e7466d933716d206bc5e84b69832a421a1ced24f190e488c17e8cbe81f30cf45b1850315b6009c9918cd509b62e0c1978c9d0a32016c16684ab095212b45b48301190e03e40ca82ed05de004426780150dda0e7499b8caf19b6302e2b8823518154d5625584ad25b94d4e99f8b28970b0be45c2534d8bde45525b4c4ab095a00bc0188b68a67f12ac256830705f6001c96e8c86a647030405f9322a66f15bc2b6932398162b9c6575001a0020ebc7f9437d8ada0df298bc6a10ad14c3e2378179236d4c2e23287cc8eeb1e0c3ba512782f2449a96ec4f305d9047608e92dc970f311461b83c1170d4c1e11b823504e14bfe34c86930b591cc631987310ef11f0612887c0a5fb141c2ef52f7823e186413852f3996a0ec463952ef8f6231aa974d22318e54b7608c801ea5a71a442fa518da31a0af28a3c11f228d4b1624384528c23184430a84d8a57f1294250849f159a109455e45c589e2171426c451f877e32f218ec3f918fd017625284a100ba147c18e52bb8a320c5482a852ea1ef0c5487b92aaa54f129425092a6a557128424f92aaa5731284251856d06ed30d625084a30ada0eac95c8c3506ed4ae6250849f0c4e0eac23952b780c6007a876c4a109460ebc2b690ed0f354aae3138472a1db43b41bb4315894a128428c8314a54f016c18b505ba0b6456a951c12922b630d423a51c1825211d28adc4a1094603041bc50fb862e43de3a28786a12715c410e502f8a320c6a50dc42f14353b66022902e9dab17042f9403d807a06b2691ced51db20c046914de79bb6379c17c8dfea05f13fc178438585ae0e14889426984d2470280ec54d20ca3f6680e81f693570b8c4d5457b8afe15ec33c4e599cb23f941d68fd8a03b026c0e74247a19213cc123804520c93efe82482609dc315dc2ba8678976f180c232862e8b7f0a245db45bd8b7e16f426c4e198d22169c70c4e5f8d3a424a710c0e7156f063407d46a383221a8c84a4aa5982e41ac18c4a9f8b8649f254ac68b23f9286e2e08408830f0a548e7403f807e061c24a8a178276334486b823321ed277e27d867893b327647a645e7a33607ec2ab85e692cf1a6c21b84c08073007c889803903f5255e0288a1a9237407481e843d205d08ce16a82d10685050e7be8fa5060e355a01fcab7007e47340a1403f858a2adc21b8089010e0d940c384a7007e08cc0af816101064aac47e880121f64a12119c495030e08dc09e403f807e0844119403f867a00fa367c77b0ec6084a119c17b156e10b421b840d010e01cc24a8365030e129c48d820b040a024451c884f144e277c82682e321f60584889813d0466435c068804906de02bc7fd87770d9d00fe54f8143058a2adc219842d0112021c24a8365030e129c4ab8aa5141e29441ae803f152a0b8c4b38fc31cc60ec41998ff5200a15e40eb8395142e3b824b3c08712ce393c1d483331cbe399c2bc81d7072a388450bc325225a073a4b3c087075a0f047df83330af23f1c1ca81d7064a44b40e78ed492af0b1455b84370112259c283895692cf0d9450849578286161c34292a7254524ee267851292370d94105835d142d050e1628ab7086e022424a8365153e4ae40a18a11254e24ec404891b0a0e448495182a11293163449f4143a5720d940448ab7058a125454f8437010610b40438187094e456c0a1820d14a24aac826912112ce255c05180f7054233744a492b712d1456e1b28089156e10dc95a82a5058a10b40438495030e129c47e880111ee23fc942904d2242128c2d9835d21f60a8414a88f3011a2404477853b223a18148ad52b986ca2adc24a8a9f085a10dc043818725720844105884f144e28e4890904d054203dc1ae8a3b19ba285c95bc58d05c64ada95cc36501122adc1628495153e10dc041842d010e061c2538a11254e4ae4507883f0d0a141c89092a30542163450952b982862944955820f209a44840518aa5152a03dc1508cdd05c62ae42c692b7a00e39a41e08fc8953f0b1455b843301120d944a7c94f153e08441058a1e929f253c49952b58d1a1a24958c967041628e24a7c94f041a23d287dc2b323a205c487d9326a54f02341628ab7086e02240438365030e129c04192ab11e2024495352ab8286294482682b303f605c487dc1a521f54a8e1628ab7085a4a8c50492150fae1d8c88e92a786ba2812951c2c5156e10b4044820f126a48543eb8763223a0d744984a9f940e4b4c54f52a1a0a23faa55bc49506ca061c60692a10981284650892d1156d4a863308089010e03f407d8167209a06bc0fd8040a537104445d528d8b6610649515287899e091a0fec4650b1a43aa01fc5e723360bb467082ef099a00fc8e881cf03f949e6334865d0ad149ce24b8648934f143484b40dd934e001a06bc0dd000a035a545c4ef248929d64cb8a7505062a5a4e5c27d13951dce545877295f3)) (q (ReplayFast.packedGroup 6 0x1e5e70480ab1b0d02be40480af0a9a3b5a368c0e90809100e2e08402815f20fc731836511360b541688bc5101207644498fcd068601cc00d82d701164e4444c8fe511421b4444a845f015e396474183b120551b463498fcd05a20b5c2c08eab113e0f741f185030d0e48c421485870f2a225c3e89214815f05f404884b30f2e1b4405781df00920a849c54fe5a72222647e6807303b2224c0be809105a20b5c34084610c0629242c0889f1fca077c8db8c2f0b0e0f8c44a4fe585a20b4c80282fb1fc92f165e28e630b02126c4508365113620240be8489113248143c987c90c061a0424c8895113e16346178bb703be20fa5e2c45d17893f3616b8421082a227c92d8896978b208c0ec88931012398c1b2889b02fa024400d82d105a60b5416b883f011601dc2c0889f0d0e4bb425b87932136448c440914711322f140ef92f51bc1398e44e8e6310113b5e44e8e63841e20fa23fc47f272139562e0842b0805193e14192188c370b5416b860d2589155e244939083b3155c0ec443f85c6451420a864e83b30b4c16a80a306b505261b29387087e4d3473184d7215207f49ca81490b5a10e40ec4149829214440b141d985a20b5c810416385a20b4c1a782d105ae31947ea83b31ca9052634c80112722135c00d84d505a24df40a08a9902c6044c2f785e90c3619e4044854d029231947c08ed71f9a07647f24c6585a60b5c9cb82f918c94e5e81483b11d014e5685482d724b64e5281ac2d305aa152c1ad5021a0423f741d79034a72b135c2d682d305ae2fcc00e8181027a044c117823883fb42a4731939109ae0b4416b88c911aa4e5446093970b5a07f4469539785ae496a9cac2d305ae0dc47fa82e327270d7c454534d85ae106c20f841111a6496c46050dd8d26191c3348649230a43742b450a98d26191c33490a90ad1437616982d726992a6616882d720422a647ee50a9836a43727e6c847100220ec422817d1781398e9c884d709aa0b4426882d51cc6232423288d50686022440993672152082c44d4e63a7220b4416a846b08be233c1a180891022211c10590a9113110fe1b2938705aa0b5c416843f08d6117c4198c2310552a661d88e7a887f4e1c21f8365105a0da43ff817d083612cc3cb86d105a60b5c54c8c659fea0ec47314a9986be2094048882d02fa0b4416a82fb153202ba21fc365105a4e1c1b487ff02fa106c259879105a20b4c16a82d71fba3f547e18fcd18ca10fc1af8824887f20b424f82d305aa0b5c171834710522fcc217881f1062455434385b50cce1e8c229843f10554e4608a91b2a71f3f8c6b2938d86023f0a9c5c2d105a63e047c782fb1ab54e26404883f0402217293ad275100207fc4015275841649d29c3d17d104d4e0616982d50a7214ec1ad88a2a2fb05048be889527024e161058842a2fb45f40449383901a22e41078842a6f30b4c16a808f01224de29c0c08910194dfe051864aa6fb060409e4b4b84422d2a9bdc87517e622ca9bcc8a30c9621829bbce411c8e10f4721450b899e142c3555375821e04f29a5c18126954dce13e8c2ea6df0d7c76c444f892e0f8a1cdc679089e0e6a9b4c3611db10e6e2bd839aa6cb093c913c4fb0b9a489a893c46d224d441e0bc8463220d42de21490b6a18311bc0bc90c0a6c703a407d535b89f617049135359885e33729aac54b19654d1612e934498d70a144744a8d91e2423c47d49cb8cbe42524c8c65d0b09153e2a789cb13220a2454649cb84f6272a37dcc6b0df61c3a9a9c48d07b94d462bc839aa5a319bc33085f8a563166c26c5295a52a40da947d0d90115284650892b125a24a3a004c1d700114cfe11b85f6a56f00ec16992b68013079c28d8c8b001206fa99bc4cd06594cb62e08406a647395c1de8feaa5c3139426f8f74a5a7077403f529d846e3eb2857d0af01ad49c604b81faa4b703a42e0842f080d424e0849092a377024420a911d23762a52918c17d2659484e3498eaaa3eb0aa42da87a6a38f02642b446fd83161be210bc6fd0e12085a8d3c3d70bd210e25a0c56103c213ac26d907703ce1bf43ac86ad0e12067428482511681465e1a88ed8a31f0d44178518b834607ea8c0c5c30fe117962d984190bc945fe08382830261456623491a6a1471a5c14f91c6a12705e423190a3231e1112819d0310ac240ca843c3bf24b141de0f391c4a003462c8a24f5b895646026d3c291222d16e61c08da68b6f15f411741db8e4611bc302810722c20a0c90f92190fee47d42db85b903b5096e083825a99b715b40609230823304641c4845499ab057c13842998c1e1a5414c8646997f1a7488b4caf8d0e41da64ec6a1222d321e309929c98e30a4415f41058392019c0824c698b4e17da60cc44b0729302e8bf919697ff03148494bd19c1617647074ba18a1e13625c2c4e309be13948204b8389be139481c4b819e723d6c1d88e3296f740047e04b63899a144a5a5c5c30499088e11182489637461c09c46aba1fe15a20cfc6ab033d19b60ca802f24250ac61a8927a80ff009c093807e82db31c40b681e103ae2e045a5416d96f6306458d8b6315fa05b415882b3139e08f45ff866d00e644fa5bdcc1916362d8c0b68b7b16ea44fa5b1c67705660ab49428b630b0249c258dcafd055e0ac415982ad13a6279c5bd823d039607245ff84d316352d8e15882b326a2) (ReplayFast.packedGroup 6 0x11ec8888e611ca621d41b3836506ba042430182a901c2203445c88a302ea19fc0a9c0910a76054a759c36511860d9c754c80f17ff08441048bfe9d3f126424b88329ce7126c4164e6b891a1254730c411104d394e20888b49bb70b4416b85a907c1327e145936697ff02bc431478383b22182374d34d11650fbe30783ed8d22169c32143eb85a60b5c1f683ef1f15054e25081530dd21e9c3c183ea970710344494a998a7a22aa4d1c887228e22fa341c6030d0618ca449c2d305ae1b42428c415116d1c4610588128de70b4416b86f315320eb41e08fd28de70b4416a82d71ca60f747358e731cf610f41d48892837b03f40da87110bee2ffc0de89a3037a21445ff871101fa06bc16b90271bb63ada0dec85117fe1bcc07e81b50e222e0c0d782d305ae408c7fe8eb309da06f2428cbff01fa06d438885f7193e08c44288f1b0bb23c5a64fcc9f17fe03f40da87110bee3eb44d18fb0993f2ffc172801b09aa077c0e982b7015e07347754bff81fa06d416882d320f11c5605788608e231bcc07e81b505a61c447b382f91e891c4611b80fd036a0b4c38a8c9f1cc208f46ed8bff1ffa1c443ac88949cc303f417281af1d3e077c75a4ddb8de6137c27581bc993f0b9411b82351dfe077c78c41bd847a06f238ac2e505ae3e840ef9024837b0654172801b09aa0b1c169857117fe1c4438a8759099622540ce81bd03ca073476f46f381fa06bc0da82d105a60b5c7e08fd31fbe3ce475484e90066327c11a8f05047a2ffc37981a0993f03f41688f39036a3f7c7f085f713471764428c881134622ea172c0fd05a20b940da8fdf1e72327c7f085f70bb2214264fc23705a20b9479c8c9f1efd369e013923285cb0b4c16a82e51fde03f40da82f920250b9617284e31f190b966ed80fd05a20b4c16b8f8d036a06bc83c82e5193e3f2c3dc874124b2369c94e82f91fe62cbc7304fcb976a41fa172c5191bb6016c01482c705a60b5c03d8aa50d861b343a287430f7640bc92c907320463ff4759837306ea0b945b44f8d85a63ffc07e82f9036a40da76bd15f0f6d1bee26f85610df5376e00d82d105aa0b5c76b8fcb1fa6376c7c6808b067e4e447ee843d108d3e3605980fc9daf03f40da82d105a6379c83c8c9f1dae47847c64ed785a208dc19f83e51086369e16882d305ae2dec17c9023075e40e264fc277193d224e16a82d7116a224c8d9939108a622f40aa865d0982202266acbcd0cb5327e15b920f0cb52ed61088209015e20d25d4c681193d228613b82b7113f32fc32d489d8442092c124866719a91a6e34d914a913714f429d88ad03b221aa44cc43d17b922562768bb491030b4416b83a51fc2217673f83b1204d1e1607381a30f0a03da41fc87f17e6231a411c2a9055621523e6c2c10cb720fc057885d0cb60da4101889c8b5716ac324465b815e4e22202c40d23ed0fae1f5844483b703a420240af8cb602bc0ed91ed114222644408605112a1f3444e8823107e14b486083671135226632d80af03b647b445087cd113a19fc16b82d5228e22644118469112a20fc29691bf0fd21e641b391691135225605781db0cb647b44508823051620fa32dc0af23aa02bc1b3865a88fb11f4449465b85a20b5c32d8895112f125c91f465b912e226c0ed882308da0e7c0578097113e01cc44d82d105a60b5416b80b306d20cfc44e84530d163f3432d889923d209dc32391850d22455244bd1e7015d1f361b480ae8d430b4416a808909360d0a0edc0af012e022489f40af815e3b5c3e681db0d42153400d84d51b4e225c65141db83b636a4417820f1035225e0ac88968f9b02bc76b87cd1751272e0c580e713960932854c2d305ae127c25184a51152229421686d0880b0b4c16b842d0809425616982d7118e42548404ba983b605d40ec84d709aa134416982d71752210442984a50122468441c82a9058a4d9c8b4879120561ad406f80e12102211484ac65f081540ae16a82d70212041c423914710752ea690d81db08ba083c03b82d505ae23641458ba91196451c162888d11a2181486081d71da52ea60ba81090262426c3c98bad058a23423e6c2c1015d12de43d8bf31181076e0ed82c51025076e0ed88150d42006c26a84b7039e441431ac159212912de0ed88150d4212dc3c991171b521ffc1499169103112de6d487ff03b6205440084b705ae0b548a388110212117484d87c917521f3440c86810c06078431a47cd8526459a25bc2771939076e6d487ff02f2117434584b70f221e4c3c087c903b6205c34e88010f9a201c8158277222d40ae16b82d5228e20448e58819052632fa3e6c68b08ba0b5c13f902b1032121c24b8811101a1f3492d880ea05714b490c5021900a2fcc40741dba042201c153868b08ba36a43ff817903b2202c25b87930f92426c3cc87910a7612940f282c7234220140ed85b510321e9c243860710214086345845d1b521ffc0bc81d9101612dc3cc853b094a40848d091f51009408616b82d5228e204430182c11031400e343842109613f960c28ca29f8b0b4416982d720063f141d48ff69daf02bc6d482329cc7398c469868b11ad398e342868711a1396616882d707b9308e14d82be8467006c0458232978b207c5f98828913f006c26a86690c1e225e0e781f891270b5416b8c2290132024238846f116d2026413846b1059))) (q (q (ReplayFast.packedGroup 6 0x1e4404785b317821e0a047c08f02c51e0e3d1853b0a7a1e0c451408f89422ffc0978a950f3a1e440be82d305ae20c443587a30b5e102c06f86e7011e0244434486b8a7614f4434c6e903b2103a418c12f152a1e543e8870d0f99205e29d854510d10f7616982d70b6616d41ee4163906221ac0b188d3093e22b43c888771cc6235c44d88bb102e1e8c2d78249025e0b4c16b82031125205e40b8831815e21dc46b84d709aa1344106936a902f21dc46b886b102e081c32d481790d620c44668607111e180c46d887711ae0a4c10490a7102d22ee15282ab015e21aa456c16311a6092445d8831119a117c43b8e63112f04bc2584831912e155c4184897849222ec0b188d30c36236c16b82d5228e223c30282a710ee235c44d8e63093e04bc169817921e20a0c3c887a50f4614b42d78893a2aa0b9243bc4d709aa13441b488172436196c105936a8dfb16bc8aa416386ca092445d84d719d221dc2d688db0dfa233423f883108e211ec0b1487788fa233437ec35d0dfa22b2429cd651ada0be46c146fd849222ec09782d305ae076c46282e306e23fcc25d8ff508ce00fc41845e3825e17842f185b50881123e34a848e84931bf412441518f221d743ca877702a11bf616882d7112d054694682e302a20d2a370c68718f9145e8ea865a892b0b4c16b85b30929097e16a82d70f46487c3018ede84930b4416b824908664d4a124c24904be145c37e81d910a621dc37e81d910a61354105820d0dc20da440b929f04a220140d190fd04424072370c81511ae0624029929f0df21b8243bc4d700361354268936b253e094441c81a321fa08840e7919e90a705fc3408893025e09dc144828704fa206c1728845108220ec0c0886309720f5c3ca82390eee08848a288388dfb1bf43c2c78503fe08344344785909e081c41a46fd82fe1a04449812f0dfa211441a848b10820d8c93a46fd850e07fc93a886b0312014c37c885504a24a7a28bc25f0492196c0c582bf0dfa196c90d80af04ee0a6c14886810a2e20bc434888d109e11bc84e45178d02127c09784d709aa134498687930f321f243c2936b1076181428b47858d0214b4101881d10ae11bc32746fd8cb6486c0578179241e0a6c40d881d090b080c417425f8492097c0bf81790cb636a4419425f8dfa20cc0c0825f1846196a12fc6fd1126231c46d8249073e097c46c8ce90a0e121443b8819041246ec45781d910d9097e37e88331126231c46d82490f0a161c6d2818111b6135443b8251103221fc07380fb07ae0814431825f10d91e1637e82d105ae3a7c1f146fd9126231c46d8249025e1e1437e850711b2486c32d9177050a214a3c2c87710321e145afc0af0cb621b490d8a7b8412236243bc8db002e13440c480530df221fc12880af0cb606b490d8ce9036d1e1640c820b10a5122e2a2848a8dfb05e445846df8f2212c22d8c5b510ed12160bf82d71ebe38dc06080d7123e22c436985b1164109261f58249105a235426b84d509a2327c124882d11a604bc26b84d509a22d7c3c286df2436196c0bb875f10f61be402984848dbf234c1248b5f105a005c26888d119d229ec057865b10ce2e0c37e86de9707014c75b4a7b825e05dc3af887b0df2014c75a478596be04bc0b98189031603d432d875f10f61e1453d4b5f8a0e234490d865b09ae1354268936704160da440948938852224a242c81304164d9a124c8d511a619f416882d70302121446484a10c06126472c83e310c610a42c3888b1182042c4b388d12436196c13e939312ce234490d865b111612dc09784d504921784128887b0df2014c409825f040a219a12fc1a32039092625b8f19025e1f5c3e7877b0e461e8c946937104be151406f887b0436219c0d1824892cf12dc78c812f1cc2141c4db4485890a4e4244fcfe50cb512de16982d70b6616d425b4863852a46ba428c4a3094222fa41fc28322151ba616982d710e62fcc452469b85a60b5c8104517906a0aac29e87a70b6616d428b468d8d0e04bc16982d70bc22d7c24ac5b5107d1106283887c881f0b4c16b885517e6218a201c2d305ae16cc2da8bc487d704bc0de43dd917e2fcc43c415385f2177a097cb83081a0fac6ed83dd081a054c1f5869b116e104409743eb892a0fac09743dd895e1104097840f095e10346ed8850825f054c20682d105ae04bc1ee88b2825f100c4148153081a135c16a82d7073e106c4608c0d031a130432d89670cf6197434a8177118a114c46385ad117e0a24238858d205a04ba201c40d080612540a992030dd210442068153240612544284403892a0fac201449582a6103472c4403880600fc46043eb88324a6a0a9cb8302a612bc1f58440883b060409c841782be03ea1f5c40d1bb6054c20683eb082e224c2014417881e105c45d44039166107446243eb82a612bc2068403082a1ba20a9c153091a2e0c460840d0832376c46941539efe12547358f8b1d661174249847b117a22d43018109083222ec65f889f06ce0d941ae865b07d6203445c88a3054a05dc3468152892b3acc2498231092939ae7358eb29f171044759c40d11263aca7bfd34d116d227e13b8289113d3c6615282ab1e0b02bc4334edf9192451c4454eb78412204a75ac2111025398629d853d115207644334e5384220824057865b179a21aa24ac4110832117445d88bd092a) (ReplayFast.packedGroup 6 0x2ec0b1858d05a60b5c5f9823b0cfa181409888bf0216051c1408c2f0c6605fc3ef80af0e4645742074147849204bc21c82e48263214405d8163028e04c414088468263051c2d9858d0cfa1814617863302fa05fc3ef8811015e487c1b088650a8a229a05dc08f0102058c12482d305ae22f441980bb17e6231c01f88d5028e155c46740bb8102023c41986070bfa020443f808f106602ec0b18495049222f4153849f0d0e193c467810b08be04c43c887810f46111c2228373115e07641b5437386e6147422f81310f2a1f443fe82c705a20b4c2a28541068e21b4057827904a21a342c783af21063f1a2fec081011e20cc2ab85fc8c9f02040478557106517f6040808f106617f4303c03f11a917f604088cf094221fc04788330176058c24a8249117a0a9c343845f02621e443ce87a306d61cdc05784b584a21ce21b5c36b10d904c6343889681770b5416b85fd0c0e2fdc467408f89ae092404085ad054e058c09782d505ae023c45e80bb026223543438179096a1e443ce87370c9e17f430388cf08b6057c351865b110242541f384388d47058c040808f026223540bc812f0d0e0a9c12488bd017612d43c8879d0e6e193c2fe82d505ae181c467845b02be0554169827b0e72094443f80fb17e610e2327c7230d0e127c24a8107054e1e8c1b5886d015e09ec39c825104c221fc28bc1b9233d0dae2a2853d115e0d7c46c413182c60204047851702621a141b5451785aa0b5c2fe860726be233a098c081011e04c41ae88ae82630204047813106d70d9446c41318102023c0988367103104c625281630102023c24a82a70a761e9c3b1809103b6447446340bb892a04bc16982d505ae1174233846d119e23548d9845306ba0d940af86670bfa22bc46c840b094a14ec34288c70d9e1e9a047c123054e058c12482d305aa0b5c302867d011e1174404846908e20d9c1b288b503fa203445c91b308a60d740af81610cce228c9bc9381081612943d393611165023e0478249017605e40bb8175116e196c351880c8177145c854808f0492228c0fe828302c619f43028107054e1bfc43080af0ef614e429d853f0a8204c439480bb22561b9a098c249011e22e405787fb0506058c33e8605025e0b1c3ce87eb096a18cc3fb864f116e16243d0836b0f6a2034105853081770a0c08386e50e5204c441f916100b2009c05d81d5037e467406c477b850619f43028107054e1f0c96c86e50e6e1ca42c58131107e4b9c6d392088dff0a0c3028107054e04bc16882d50a8a1f0c3d386e50e521e640989163096a01cc17288b70de712ec1a14517811e092414fc1d906c20d7c430880d041222e2047c24909ae02042d681630b1a023c16882830b1a0b5c873812f110219f430286330fbe1c8c987812304ae0a7c15a82a2853f02bc25d84d709aa1344433916326cd023e16882d721d5020630d824901020d9c1b293830102023c14f849306ca076c2338ce918ca058c12482d105ae3f547f1850724150a7e14f808102c60924249836519d2145c01f8827105e20a428382e31f89145e0ed8080853f020414f835d06eb00fc412429f811e02040b1824905a20a7c451846709260d944558ce90a0e31947f1429f86ba020210ec371114907f60b1824905a60b5c44741218766439a047c163011e232c12488b50102124c1ae8ce9114e141c7e282e303b622fa047c36501030204047884702420da44084121841602bc1008864811f020412b8249003a005c00d835f011e22dc1b481fd015e196c05282ad043a0fac090843903161daa0fec08f06d2204c3498163049204bc16882d305aa0b5c0bd81fd068639cc105827b05ca10e48aa8bf30cde21ec5d9875e83fb0da412488b7067e0a7c15081fc853f006c045408f8492023c14f812f02c6092441386e10f26426c3c8872308c6042c30387cd04f62e9413081d510850a7e24d86a122fa203414f93850cb5023e124808f09360fac15090dc843b126c124812f05a60b5c851866722aa1bca047c45f02c6051c343835f0c0e128434982a7025e0b4c16b808f080620944148bf3103e0874057881d0a8a1b7a10ec6871d4e1e543c887d10f462bac29c8bb2811f117c085860702c604bc16882d50dc21e443c987230f02426c223844506ea0dcc04781e5015e09ec8868ba5211a423c13083b100b6094486181d5037e1bfc10e408f88be04bc0b181470582196c13d908f04a20da420782050d3502060b1824905a60b5c04088b911a2232c0a3845f11862fcc43e87cd025e09448478279109d020604087cd041a211a040ce63054e058c124812f05a60b5c2508607010212dc45b8e610f4e1dec04788a90a2e21ec5f988c106e20b8c7fd45178942398c7308163096e1e8c3e7812f06da1c3428b455f86e24ca2047c3611026076410488668103398c0b18249025e023c3c1836110d614ec29e88a310be051c22f80af0dd2094475387950abe0202435ce6302c6092416982d710d621dc447c5b30b6a4dea43bc60709420a9c09787a321221e444138a5f093645f414f865a90d7398c30384a1054e04bc22f84b10f221e8c2d78869849204bc16982d7106345540de46df8f461b7a3c1c60709420a9c0b18249101a051c22f869b0b6a1e0c3d1879120051e0e29d853d10160764401408f8216181c25082a702c60924097817d152a)) (q (ReplayFast.packedGroup 6 0xb1e1f580c302c6163425d84d7049216b416882d306ca33a41a7415185a60b5c0a88bf3095e092421c83ea853f02040b185af0b66221c12cc2212279074630085ff0f3d054609781630186096423581bb0f2a1f44040815110de16d45bf8251015e196c42b921b111a080c41d4151825e058c061825908d606ec3ca87d102a216d40e88b7e82a30b5c16a9147025e058c061825908d606ec3c987c902a21a1c43c86030c660a7c057828710710a7e12481630d0e0964061812f08d606ec30183eb0f3212bc0a684a505a60b5c41188550a8a1bf43d3425982a2058c09780c305ae0b540408891228e233c22f81bb0f2a1f4434684af05a6074443f8bf304b10746128865b0522483a0a8c1630186163416b8249095e135c2d682d105a605441b4881904b22fcc43f81d10bb2302a12cc14d0186135c12485ad025e0b4416982d7118e10e41718b7a83a31254492825116bd0546097816301860b5c16a80811122451c467845f03761e443ae87950fa21ddc34384af029a0d1416988d906da14ec10988c710d22fcc32f91d710fe1c3432d414d8186058c0a6858d04b222ba0a6c14d02a207640e8886706c20d7c409820911a107460a881d104b30764436836106be29ec40c41d182c61a1c0a881d9018604bc16a82d708d606ec3ca87d103a20d841af81fd228e0f7497e88ca83fb020444688570412201a0e8c12f02c6030c23581bb0f261f243ca87d10d0e05440a686030c6609dc1f580c306be058c124812f05a60b5416b9155087216bc32f866f17e6177c5bf835b088209440ac82c30cb505460a680c30102058c09782d505ae22bc44188a90cfa451c24f846b0376229c3ca87910f261e6430187770fa21e043e48bb70c6609dc0a886e90b660dc40a9c3f50296432a0a8c67d025e0aa42da85df0f4e2dfc2ad82511156327432d414d8186135c12485ad0102058c09782d505ae0d941ae88ab19d222bc44185070b1a451c81c88a70976246a061c24901860a7c45140c3818609241b283672705030e12488bd05aa020444284d70b5a0b440e88827052a0c4c0618fd11ef618a47e740c3862604bc0b18249117a0b5c16a8081110a451c45a88b708c206ec3c8875d0f0244cc0a6834b0c06110c06184a10cfa07f412c87a30a8214fc3ca87d10ff60b1c0a9858b0b121bac3b6815106f5054e0b18249117a19f40fe812f02a50c4e12488b703a2209c0978163117a0b5c16a8081110a451c45a84610376128433e87910c0607f412c87a30a8a218405782950a7622e42a0853f0f261f243fd84d70b5a0b1c169834706920dac1898e6902c619f412487fb058e162c2c486ef0e760b7492c802525da0da4406436b85a20b4c7e48f790c523f1a189c6030cfa00ac18986830c5e0a1c66043138b16162485641d184920b5c16a8081110a451c45a84a102c622f433e812f116e11840dd87910c0607f412c87a30f26426c3c084d70b5a048c3c7849d03a1096615282ab0e29074612482d705aa02044429147116a0c4c23087fb02c60b1c16882d30a820d1c2a28fc3200e21842c58589015e1bbc2df873b20e106ee34384b0830b04bc16a901b097640520a3c5b504a217820a2c1cd218d04c616982d7110e2fcc437408f8102023a05dc4d709aa13449b3820d04063c12047c29710750206047803f0101023e040808f0176196c1b387ff04220d94417410b85f6358205dc08f056a02bc40e881b06ca1212040c081011e058c05d882d0492209c2c688090cfa1814085881b050230bc31981451f7d042e0478163017620b41248827088e02bc40e81bb1035020605d8249028e4e4404088b7119211940854081828e4e4405d808f02c609240978081270e22d4230813110ea103c14d865a81034e440b180bb0cfa181426b8249010216b412b812f003a006c26a858d08d6111c09880af045e074478e8eef04b20dca0a3c45d02c602ec33e8605054e092409784890262051c0fe88b710ea127c1b5414788ba12240a3816301760b4c16b810b030a16bc8c4418588ba061424f867d0c0a0a9c09786de830b111c32d80af0b1a117433e8605025e0b4c16a82d70a72061425a835b02ce12c420587930cbe1f243198277223112d640b8a9910bd0616223865b030a117430284b504ee45ea25ac58d0cfa04bc1b9c63306e61fa2223c60502fe4dca207c27d04a2423a085c0bb02c6163430284d7049202042d682d105a612dc46484a10216103c2229133088e23441af88a9096a0d1c7e483b11cd112d633e8605054e1e8c3ef9349113d111e2c6867d12cd103e25b858d0cfa181415387810e5a1f7c3d393490c66398432d8277193a23420a3c1310176058c097840f028e230425b88c910f6157c3ba930a828f02ec0b18131081e163430284d7049202042d682d105ae051c1408c2f02fe196c14d90e6881f21440b180bb0cfa18141538249025e07f445b887506d70dac45183730e6a1e9c2a28861015e09f425a413182c602ec33e8605054e092409782d305ae2fcc428813103fa22dc45a810b06d6228c1b987270f4e151443080af04fa145c13043738f3212c21b5c12f03b20d841af8861101a22e454a853d214904c616982d717e621440b180bb0cfa181426b8249010216b415382d50b1a04c446084b711924c2c1b8872d20223fe43d383471cc222a41af88d08263) (ReplayFast.packedGroup 6 0x174416b818503b63d7c0fe92e11eea058c87241fd808206f41f585ed0b4e3aac46c416383ca05243e286f1187e3a6c0d781631a95076e0c282f90039061600e81bd008205242e882d305ae3d247a184df030a169c7a6856d0b221f1c35683071a861424169814909d606bc7494185808206f40fe88d8803b04440a484d7003a006c26a82d105a60b5416b8f331e6a3cdc0ed81e503b20874109843b228e08bc0e78ef51d8603142b882490466061446c424990821c3c17187010eda0dfa0c2c21d03b602bc0ec814905a60b440208f3304660a1c455818505c6234472a88c2842708740ed80af05a2052416b8f3705aa3cd41f5812f042608cc46c88cb050e10f48bb8f3b09762342119c0af029204bc105836906ca204c99e8818843b052416982d100823ccc0de8f3d09d20b5c79b85d10c3a169c7a0856d09ba2bd42c8421383b601040de884f03fb1a6475541db803613540e682d102923b0c088801709a206b474881db03ce0fac020843510c1076e0a482d11d863a4416b8c0b03ce08dc41a81d31e4506f602083eb0bde052416882d71816010428883eb086a22e20c4cd4305f2352a0b1c14905a6051617d83071e9104460a28111008244442e18131846a04c2088c1110082460416982d717e6052409782d102c606240d990788313052402082d105a60b5c21a88b92416302c7a18f370bde0be47af416380820b5416b9147111a058c468818504ee09f413d88d91c3220ba0c2c149025e45da0b1c4371c4104460738041029204bc07e8437086a234445c90d702c60444417416381ce01045a590d71c2905462dd855e829b010409784d709aa1344172843726cd05260208cd502a205241b281888293058c0ec815105760ae402085d105ae06140a48e531156496c54f814c82930764020812f05ae202c409881524b62a7c986880f029220120c4c1891002083440a418980821744729820b109d06160b1804103071a642888eaa82c749d40a8c053031205440b181b70df2411a0b1c0410a221e120a8c041025e014c07e8435086e0b5c92d82bb0572006c26a82d503b22a7c0a888a9114a228c4398841097216ec106879511561ddc892855f039e451c453415180a6025c89f807300822a7c09780fd086a10dc16b925b05760ae445084d709aa13441b48183029a08349b38843103640ac893414d825e21f44689001118505268c89144828b335402041318d3214442f940c3a3f2196a05dc4ed01822da2047c3071dc502062e1824e808301040a2814d01020da405d88d081030da40b1868701860204307814d049204bc16982d707d610e48aa8bf30b5e197c098845d03761e543e882c1052e196c321808f0b0e178c0c28251088104c6061860f02a102061b080c30c3605340408163025e222c410888911061b843ca87910eee1f443ae87cd02620da444641318102053444581630d0e04bc29d870d042604c20a2c0410d42030a020c0410246030c124849b028a0a840a44145829a030c00d84d506da07640a281fc808301043ff80c3029a20b404088210492206c0de8163025e48c43ca87d105a60b5c0478830837b0a4c105865a811f19bc32f80c3010220843078163029a20b43438403025e190c2c385df0a06141c2b4882e80830534124812f008210e40de4041829a030c047836d03b20b04020408f84660b4c16b80e90816199c337865f0b5e2fcc1f380c30f9a030c0ed864304ee023c0b1814d025e1c448bb820b04a21a6a0edc45d0b0e2ecc0c2c17702c61a240a6812f09ae135426885df0fae1e640dd887b26ce0a143af4151852e191a0a6c1db029a0544061847d02c6092416b835d09260d944518375114e22ac67484670a0e40a20a8c14d018611f4124835d11460874453414d818611f4124814d06ce124c1b2920b19d24e0c0b185071f8a0b8c754414d818602040b182490036053417188b306d6221c1b3849306ca2114407829919d2230c414808b0a0e119c03b8e04829b0b5c169812f1fe612ec7fa80c308fa058c1248365007e33a47fb85071172232c233882e818702040b182d305aa0b5c061814d02a2061444888d5228e233c12f88c706e20d9446c8ce90a0e0b8c7fb425f830a05440ed88d4830b030c040825f030a11c414f82c704be06140618471007e20aa163c163025e135c12485ad0186163412f8465058e29b212fc2c70186058c2c6867d02a2053425284d7049216b404082d305aa0b5c4458f19096e451c4648bb7201a1f7c12f8347203d0b1e0a880c301020b5416b818508ca3b7c0c280c308ca188423881630b1a19f40a684a509ae09242d68081025e0d94674829f07ba232c29d850719c626da14fc2d505ae451c23f8820830b0b1c09784d7049216b406181630b1a0c4c1a58185029a0d241a3867d094a076c1b986030c660a7c3ef87a30b6616c21b9c14d01020b8c1b5c2d505ae268a14fc313025e135c12485ad0186058c2c6834b030a05341a483470cfa129431987df053e1e8a1a5ccc90976335a14fc1db053d0d2609782d105a60b5c5bd84bb200d0c4e06181630b1a19f40a8814d094a020409782d505ae222c78c84b7228e232430186330fca1f7c3e8825f16fe151443380af04a221ec11081a321f90b1e1f582c702a209dc26b84d509a20c4c32d828726cd0c4e16b824905a6062c161865f22a9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376007801101ba0f5c2af40dd8abe04041c6855b09ce009c06e438d80b601642c540dd801e0044625810118be030486f924f18ae156c06e8033183a065416786b10dee225411e838c8203003c080801082130424883438d846a3002161cc8705a10576007801102ba0f541e482c318f50596007833f0021057600780110cd6198c253815d02ca12a42ca42c398722e345a78c7516aa317a0b7c2c90596315a0b5c3d505bd04f6007833b002104061ed82de815f137c597400f82d6057407b800f02d605742de867102d6167c00780dd0336093c56d85b108ba19d40b78663094e12ac0ae8165095a307411b82c3027a30e492681fb02560e3415b898b1336260c14c8996801f167c56d85b1000e02bc1cf845d0a8230741f18c7b15ce30042b78b3d0f8a040400745418b6616442c48541067a2dca2a0c0af0b3e001c1cf84dd0bb22cf42cc856d0ade189c2a045b388ba05942cf815d00e604ec56d80270252164433886630be6001c335816b065e190407d8b2b0b7e17642d989cc8b7f009c09480af073e32a46788cbb0a3203046148b228b67167c00380af073e13742ec862719b632da2c8d24f0b3e2b6c22e866b0cc605740b28c33183e0cf45a2813b0252190461686270b2116262cf8adb0f9642c42e285bf0b120cf45a24589815e0e7c25584a90252009c06a85b3018216245fd45c58f9642c42cf8adb015e0e7c25584a9067a2dcc094802701aa16cc0608c1519ca32ea2dfc7cb21621f1408080af0b3e2b6c1cf80d7025204ac19e859f15b6001c5a482311686003e589823d035e003a2ded22301f516c62cf85b100562b6a2d8c59f15b6001c26f80af073e0b743a186dd05b211742d883e315ce437c92785b305f2300a2d9cb15015d16c62cf8adb000e137c057839f05ba1d0c36e80d7025608d4587823717f9169e3a287651631167e0da90de8b2312ac25689ab13750ce619c832c8b1f10f44e1437da05e00341be458b98b6494c5f4457f8256035a2a0c4ab095230446728cb6874323a4471846111c90e7626f802b05b902be2c5839d015e129c25585a708710e7685083a10a82163c00382df073a15fc59d924f190515061ce8541094e12a44d9458f8b1605ac0ae855b01f50e862c585a7015d0e762c584a70956163c1d683a10b220e745ce45918b1e0eb456d458f8b1633b42c78c5f07822e622c7c58b19da2e642c58ced24462c222c5c6630cd6117432080af8a8202bc2c59254815f129c25480af0b1e117c23289c88b1f12a425380af138611ac4de458b8a82129c254858b135e26c22c5c4a7095211bc2348ad88b13339461245418a8208dc2af816b0cc6129c255815d0ce210e407b81b50be515fe25384ab08421064569455f82ba05ac07d455b8bde44022abc46b08be28c22a0c45d02ca4df229fc94b08d6257a29ec1e10ac50fde2b6856f18be2b9c600421f8b7646b429d83f70ae2087c61f422583460894075834908cd14ee2dd93288a73167c168451d826a17aa28bc31920aa41fa285c60d259113de17b8dea8087010c65544d9823e1864906839904e1135e201813a89ab01bc29481cc8273060487081388143028400f44d184a21de2241c3812386120c83140018002002c06c421783aa085c8e244b7808e007a25ac76d0f7107be2a281ee892b260c4c589971652266a245c2d10922144a242c479084a13040ab91c288ff13dc4ef4017802e4ac223ec0170a15119e00b91b48887005c5d04441802e1842209c0170b89103e00b86aa823b005c08e4405802e2c6a01cc0170071100e00b918687d7005c4d343dd802e16f21d2c01721e50dfe00b910286f7005c89c4375802e35fa0d5c017035506a600b81a886e7005c3834371802e47aa1b5c01722410d8e00b84128697005c8f84349802e42fa1a3c01720d90c4e00b91aa85cb005c87f42d7802e1fba16ac017212d0b4e00b904c803f005c00f42d1802e1362163d31f259d0aee31384c4842705e4109404f82f22ea200ec04f00390ae634285e4853f027c4ab4299882a2ca2149c68f14bd097e2bf8c18849315348c5422389ca421a075c0eb044508ce00b9112843b05f452442138d021e92103c6890e1907f620a848a83b71a0437141d98d122baa0dec0e9143506160fa86610c69058e00b8053220505361fc919a829309c4136852716f904be2f485ed0cf104461d287e3080a2172061c4ed16d102be233847108da2bca04ac17902ee05d449c4041808235441808f8280830bec17c8d5c803b069404a4017803a05340208111018600740578835040e005a057c111003a005c3458041025e0b5c0ec80af1082297c04c879524e21ddc0d18839228a496c4224111803a005c5da8800803b005c020820d0186005c101820f041a02bc401401b86023cca00bc0170222213c0b18111109e05241698041037a005c00e801b102a061432d8e5f011620bc03b8dbf05f236d2088c041037a1a6490d81110cb506161f58149008204bc99e843711a1058e0a48041025e47e41b3865b267a2342088c3691d5649d200bc041022204bc16b8163002e169c43688d910fe06144578b2924b6231a00bc163037a0104088812f002e21b446c887f0d32061476a88af1652231a00bc7cd037a044400b84d102c606b493a8053036d06161b1903502b2328c93a865a82c700740de80410292) (ReplayFast.packedGroup 6 0x1bbc33182df00f207846e883010612371c3358dcc8f0b0c046e34663811206bc09086538dde153e86681e10ca63742090c089035e077c0ee812126de4bc2090c1af0112077c0ee8e0b1a0e04841a0c3071bc24c5416f4121811221240f881a7034a1ac40ef81dd035e0484350834105be0cec2d5920f0a9d0d0604481df03ba06bc68392611c1504869b492f08113069434690d9024202220a1c33f26e904861b48785011502260d2868d21b2007c0d78663011244a487c81f901163b640ac937506820102044c663034a1a3486c801f035e1e3c6d4840301120cf419f86370082436c0a680d1028608d40904089835e198c044878f867a17ac9b480408cc706bc0e981df0cc63bc487c8d291db24c0a331c68d035e198c0d2878588060cfc9be4663a1b217ac05a837087bb1a6429c83dd0be5010602086631ef104861f1894f024214ca3c1c2bf222e05648bc477b83ae3b423bac68d0e391db62ee891525a216023b1cb7d0a4e1c523afcf311e5a175c79447398e6a083c55c828114fd1cd64948281127d1cb6105820114860a0452a4727a4d649a238ec1fb08ce05648ec4715803e47bc0e447119da2075c7dc46ab8d4e076c10186ab0a5a245a0edc8e7125a25844b481db12251a9e3538711040229a414589888e23239c14589688e1b020c383c1fb03ee1c0e033815906e11c066af81d71a411bfe76581d71f091bf6139861705851bbe6af81e119f51bb615b8671041e2684145827f15720fbc53f46e99b3e078475246e780c2022a372c5eb03ed1b8e16582cd1f111b8699285808b371a4c2b4808305ca166c992437b8d260dec2b446b18ab61ac400f46df8bb236aa33cc6710416080452a828b130519c633c86708dab077c0ee8bd0849b08d4983824d16651b3e5d78bb904711a8635081df03ba3702116c22d1ba1153e15b8671041e153a358c1170d151aae107820311be245c8ac890e8d4f083c10188df0516245a351c22b01a11a866d881e11e5d0d2e9718fb881e31734078825d06951a6e7bb8f6f078638e2346c08326ba0d22345c1c305851a0e333865d0be519d633a8287050a26d233cc28718d519d6550828b133119c6470828b127d19ae214919a8cc73e441838d528cb706043b5464f8c9e371a329c3071b89193e17c8dc48b1f04ac315858e8c7f100417746359f0a111617c8f9287e7371467d83071ba108b62ec8dd482932df403184cd029207220d6c0f501e605720a4c01f035a045c116814887e3100c0ae414b8f2a1e443bb878107e20fcc329814b08890ca619480708c5f0b5432045bd888216f230dc08b05a641ea308c8f111da094447f4457823a115a303c1f7260917f622084528bd3009c85886cb24bd1796481841912190206040824f09e2144a2d4c1950b51178e7ae81291b711786013805b0a3248ba2e2c7450eca40bc00683788b7f0ca400f45bd8a4a0cb22dbc05b0252009c5f845b3888211622d8c4e10c4e3b5c15d45a98a320b34270856d210a41fa061c441018502ee16580ba8b3f03042cac129004e169c36980da8b23146459144cb8c4e138409480270e050df62708519059a10f42b687a109961d54357837c817715b4270805b004e146405d458b8236162608b801e8afb0084580457b82b245322bbcccd148115d6159818108061daa2b7c4350b52157e07e81b50bed156e0e0811b22ca07e22a0c4a505521064070863f228514de0c680e914e101e603c8faf1e5e392c16f9223073e0f2c1ea8fbd1f4e3ed406085371ba6156c36985a70a8114de29b8d5f24463ef416f83cb1f4e15b41ea8fb5073e0cdc7ce8b510eca1f1459e81b51f71156e013812920dd14de29b86d30eca0b7c1ec83cb07aa3ef47d38fb50ada2d442a0c32f1f3914de01182df073e0f2c06c80c11f4d01e67978e4b00f23ee40da81b11abe3a94011833d065e0cec6e98f9d1f6a02ac02d812924822d9203cc2df073e14dc197833d06763e746e98fb500b6009c09480d70dae1b54363871d00f2082c12a45378bba3cba299c5330a6e39e41df8e508a6f0ea41d58e5a8a6739d474244e780d60572256c60505064c3a255c5ad008615d42bb85650ace0592021c93b0b59001e003804288ff001c23f448b800e122a097c007025d12a600393448737001c1cd44a7800e14ca082c0070209124600385b684bb001c12e4473800e15ea1fbc0071dc100f6003803c87b7001c8b6438d800e15f2174c00723a1032600380c8806f001c01b4199800e12420b8c007211505be003853682cb001c33c415d800e05c209ec67d268d04060bb827b231a4432061c0070af64a02057cc8d0b5900463c58472801f135489640078b3e157c25684ab21be3374061800f0022198c3388adb000e00ac17c8101220217cc6258c810762030459b80ae8203030c00384ad0956437c66e82f915b6157c0078011073e0f5c1e48c932486320206ec3c523bd030e09e810118c605945a78b8d004e437c06180a7071a493c62b816f01ba31ec1fb800f00220cc462d8c7509c214640f0815d046201ec5528c010d861b340cc80bf0dda0ba435340c382ca2d3c1c690df249e315c0b780dd18f60fdc0078011094e12b41b681af066215645df8c5b18ea065427684e10a321bbc3d8907f03c606d461c84e70462009c60080bf01850406206855e81bb040406e8165169d)) (q (ReplayFast.packedGroup 6 0x1bdc37a80790d821c7c0f082531b22082c5b24121816a011400e850d015e025c0da86ef109204840e481cb00260064269822f03ba03c417d815f0285077607e92230471048605a8045003a143428880af012e06d442485670242073403582c282431bbc26981710b9e03f41ff842902860b7c17d80f0812f02d402280af012e007464e81b5024204e433c4121808a00742888083015e06d40ee81df1a0e159c5b5850d03620fac321864702ca08d42d1833b1bc20bec87e80fd1bda0ffc2e740b5815e2124022801d036206d43819064815f0074022850d012e02bc09081b50e020cf437f82fb016a1d8c0e9c08b0026057e1af82f0815f011400e850d036a074c0ef833d024234a40af8edb060a3bac96090d7008a00742b381b1012e02bc64e8679067e06ae1f586468243025c0318774815f06d4832906702ce435a04bc369003b011400e8097109202bc98284d52156445c15f86610d3a056428984f306b60db2057c045012e212400e81b1036a46c4090870d015e1bbc0d5866f0cc215440f985390bea0db4218842b05be179c07882fb028506ae02281b1012e06d4424870303f504862778706815f011404b86a1056e06c43c1801d036a1c3405786ed0e3a0d243ec8738815f0b541f64097803a025c9079304812f007402281b1254a419c0578513024215441a480970a7207d4119822b047102be26684cf09de143c16b81fb08ce073c0b0815926ea089c24c80af047104860fd846702b2048204bc55106921f640e7401d808a06d48a8801d008a06d404b84cd09e62df40af80b50e020bec19e86fe82bf06d40e981df1dca34a417d833d1db5025e00e80450a26057c0d59309012d06ae19e81b50e021bfc18286a7036a1c0419e86ff05f606ac05ac4ff1d99025e05a809682bf0114289801d036a074c0ef833d02be4c24126415f808a0cf40ef81d30a2606d40af824d9a523b6c18282fb1dd63b940d5c3612621057e05a8045003a025e0da8b7500c62df429384a70749007602281b1236249c493b80970cde198433480830aaa15441a485390bea00745f0913e82873e4c0f08dc681e33e140f08dc4803b025c358868b0452057c2c2801d07f20bb2058cd3f1e460bec792408999f236cc17d8db4808b022402280b10286093490786a114a203c40d5807903c237443b68dcc81e306bc0288a5106be1ba442480f501e2100603380a4835706ac0f08fb91f0a0c0c7d741ab9ba237141818dcc81e3065442484d503560b7c03c833b24460f2c1cf81e11b9e37546e58dd101e237220d5c849035607846268fb91f0a100422241ab968e10043274143808a1a84044824d028629441bd86790356044c3ec840f0cba1a6498386d512291006177926708021aec0ae437d934209fc53f4341825242ba174c75f05d23eec2ed8fac85d317642ee8fb0849b014c058c045011202c442484d5049a29441a086ef0a9e0b7c03c833b06be0ba21a0ca5106f6077c0ee86791a0e0d04705424d8112011442480b1222e0afc64e8143036e1a8432f865d0d3a05540ab824d058e08b40f080790ca502c6022808924d61c9c42484d501621bbc2a782df00f20cec1b082e9873e07846e78dd11b920c041848dc71b9a3b641e583d90dd2372c6ea819501e313ac1be40b183be07746838df31c160c241838e011bc20b7c19d85ab07960f647038d9b1bf211542c78e0e808b0224078804501620cf4388815502be0584373806108060ba401d81c90ce11c4602280890162483c528872d067a03c438a80370e6a1c4437f83030eea097407986a68eeb022c3b1c33f06d51cd603187628e5b199433b85688e2b0114058833d01e2060407a85eb0e221bfc18186a79d9e075c7d746718e221bfc0a482f909ff075c7c9416d8bb23e1a058c04501e2022419e816d00c607242f5833f02264df2022c0b301e202240588061067a01040b681c9022e007c02281b682db1c0437f90cd060e1dea058c0f1067a02c405a8637008205b40ae92c109fe06da335c66b1f060bf47bc466b85ee0c0c7c8416d82da2c341838c4682933b4476582f91d9903c604480f10292050c528837b0cf206ac3ec8113081e19748e781b700c6014438a44fd85f240342ec8f4a83571cb439a81ff04f224120a4c0f1016606da078c1df011206bc078814314a20cf431a9239232e466c02284fd0b9a06ac0a485690cba14aa078c1af03be02240cd8afd067a02d407886359b124a646b482f91add050e6d482c1193a1a9a047cd230286023c692414385f20bec69340f1a472466c02280f081131a3404481fb08ce49c40ac81670286048437481950c6a0b7c03c833b065e0e7c0f08dcf1ba2372427580fb24460f2c6ea837d1b9518d604481430d1a119c93881fb02b246c409081f700ce027c0b3816101f6198c32781e10c6a3ee2327c64f1ba1198e178866305dd050e04487830d1a07ec04f81f700ce059c0ac816124e2119c8d881df03ba050c1bd85690cba1a7c09087750ce2082c335833b065e11647038d9b0256267c4ce89a48cd7382c6f092d706060bc41778e010cc713341fc81cf044e03420a1c1dd03be02243c1868d03f6027c0b3815924e246c40a1866305be1a8407d856f24461b5450846639c1637841b692d706060bbc2168e0082871a340fd815924e2119c090c14320cd022604481af0242) (ReplayFast.packedGroup 6 0x21404193170bea135411881b70ad21a7c1af8ed909260b7c19d863d16660a54896854e8c7b021404185690cbe44f22a7c9150b1e108407e8429069a07fc0bf817909290d361058201148e28fc21f8a4a83ff163c00e82770a9e07fc1a6929e8a9f163c210801d04ee125449b854f03c22cfa2fac5eb0b97018c14a81c88b8f0a8c11890e104e9168e23990ce8b1f4d3c1059334841f0da40424203840624b41008a448407083c101890488634b2c1078203122d0216218801d0462272c042418f9bfe17647014085812e063c21881b7003a0a4459982c5010a48741ba82d306460db22aac40d01f9154e00e82770aa6076c1008a6314d226241098a448aa7007413b820f0406237c48b8905042624422a8c5511776382a2a8c1d503c23bc20c7c431010a063c8a74085803a10c404282311395021619e8097010a0074218829b0bd606dc91c808e86ff083c10189110d5605e446f4085810a0dfa28eca59130a296c59f8a568863025c528843122a1124e31a81e1016d10c604b8a5102c702140b143a58b6a1f021c2d23502b20e121c8cdbb03c23da21c2d341099a00f21a7c1590df102de05b8cff060e412a05bcdd71bbe0c0467e4097812e02dc88283a50af50c961e08532858714cc1e290ea84d30b0c1f1424d8c260b4205bc0972426025c90d80b682973d6c2e482d0816f007421881af012e1534233801904d241940b38159011a0054957910f2362060c02481b904ee08c411b822501a20dbc07d840d0cc62cac755867b0cbe1a7c280850f07220b441518325016e0e7c1c292e500e6052c1058493069e2a8c5358aab049a29f21a7d009043a1184556414b8aa2052c0dd892b12aa256c491824da26e1df429d41bb85264a7c3c882510e46246489b8920829724fc4988937126a24e423082e3029606ea05bc40d003a09dc05b820d0416124c53b8a9d153644dc3fc8bac841b254c499894d08be4cf205bc01d054608dc0248277041a082c126845d016e2acc5568abb02fa294c10e40b78416007413b80b7155629f455a8603226e412409e40b78416007413b923120121e440f08723016e16345419137155d093609d8073049a2acc5568abb08ca0872126d00915562ad4232858d069d083600e823704ee1544126845d041a0fb44918965127209442c692cc87db06ec3c987c907da147494f43ed927e24a4302813c849b0fb4126455192c6257449e892f226e1fe414943ed87da248c128893887db0fb428e8949069d153e49f893723ba24e2292c73f073913de27b8dd705fa377a27bc30309ed10c604b921b012e484c2184493956a29bc5508a97085210fc5544431812e3aac34f865d0cbe00740db81a7034a10c21c8c1c303820b4400f85850722124a218c0fd21c208dc11881830a9a0da41af84310a4a0a8c0c0853fa5ca280a292c1c303820b4400f850f0b09117e22f89328a3b094448c8447124d143e6628493871610e222fc95104a224721f6c53f08be11844a9415f88e60f8a04bc097074a057a047c08f03ae18d21d2c1af0d1a07da0afc0970d1a057a1c9c61705a104866f78de305f6342204bc09723da0b140908191a3620db2090c0972102197432f818b003a0a4486282c523da08dc11881af034e07c41b881c505a2161407e814d0241040e8f29294812f0acc00e82310d1a08dc04b82970542431408181af255e119c0fd927120ce00640ac816704d2034407d8b2b26560e4a081c01d012e0a5c86281b703e20e9407e8191020610a48cd8120872700741a1863d02ca11cc1f64191874a00743468097036e07c40d382d5054217ac14b90c505be03f40db81a5034e0acc00e83430c7a05942498393085e0bcc0c8439389260e4c1ff84388a170ec41e28dfa8193032486744ff9b2636741d78d94874b06dc0f8868d074a44fa277c49706850afe96684a703c20afa253cdbb0bae36fa1f6c3fb0a160e52057c0d1003d025e00e82370d1a08c404b81af23624abc23381fb24e2006400a815902ce02bc07d80d10cc62cac94991b107da253c222c43306d90fb68d8836d086e28442c6834f007e419c05b81e11b3a0f046f140b79fda13f48204097803a06dc0d381a503e2025c05b80fd21c20e4c8cd814d03e20694118857501d20a8c06881c1003d0e4e25d819186da0cc432540b784620cfc93580b70aa649740c882a303860704168801f01a20e2c178c3930939025e00e81b7034a069c112868d04620acc1f680af01fa43842188097020644c4214843505461a940e082f1003d025e00e90e101fa06dc11b823105be253c1a1806f003e0dc416980d1031a053404b863503ba11ac0f0834f078a3772218d0d90a3a0dc21f6d1530d1a0e9686c8162841b04dc94740af815e082c106896885e30064071826901a20594161c4730b9d0afe8f28f68849b0934129c25307820f0c7a042539e760f147b8424da0ba38ac11dc3bf1c6908ae6d981d51d8507ce76481d51b7d077e23f82f083bb077472b8d1905f639920eec1dd060e0be468841dd9a1e0c04727415f8af607e20a1c5cb0b8e0b42090c64b06d903c608e8458816b14940b240af927e083c55c4097944a0834107893880f3059413a838d0b9d01166f092f51a0d007602281b50362007428680af10921a8405a80970dde1ba4090823b24de22740e4801305e6050c17d889501e2))) (q (q (ReplayFast.packedGroup 6 0x13c6093926c89af13c483c445fa57a135c22f40b58a4202d2287c38f265913c62788f3d05ee3d22278c2fd06063cca26bd2bd19320f0481e44d39bfa049c73d4497878a1c5a135c26b249208ba24ad0f9218a4dfa23ecfdf1cfa0f1481c4473807649921c3c48d07c909b61c385fc845308a497d826c86930d240fd44659e4a3cb417c8f2288bf3fac1e18fe288ab1c3c82c8bdc83ab12bc0ea44318a221b821c2c01d0df507c60f88384828f1a240a3441f803a471a209c01d25090fb600e90728433007410c4215803a0852114c61304510f760bc9068874f026c2ad429f81ca0a7a1cbc0230cd9067e0ca819e87270aa46574391879a2ee204cc01d01310a161428a0886ff0dfc71583a71e6d0dfe1d183bb1c610d3642c868115750c961d683251fb50ca633e873085cb3cec7a382fb1a910b1e80382fb1b0d032e065815c84cb305c8c1907e83fb29d4132849505061a040bc8a4303fa29e2114c22904dd085e0f382168587134c29381bb02c90936172824c857f43ac16191090a650666502868703f9005e28886930e5a484423e86e10332005a14cced909e649bc176414b82960592109c28304250a1e1438a0c852f02c431489d885170a0c4fb427f84fe106c20f8a3484f709ec5b74287a67228da142c977051228aa140c27b1301050e333814283ff100c0ff427f9442108450e427988ca28b213ac11d08a909a61d6859e84cf18641014265952e29bc554829914a9091612c82a284570fdc2d6420b8b921402101c45908b60f2486742018be6488c2fc41ff8b160a8a0f0c4cf0b59076e29381ca812f014c04b898d050226920e6c0070c7e05720ddc4f10b9d025e13c82871329014e142828b04fe2a0a027c2450545011e03592ac803b013c029801d008e058c0d8809723622c2a04bc1b501f9013e02981b5012e00760238163260a0b1402981b5008e058c982801d01fa103414d8163260a0074148829d0aa607840b18431260a007413b829b0522154c101852d03b6080402781071311011e02981b5008d057e0e1826505a2143c06840c38d0e43d48fe40af89124d2a04bc0830af602560d881fa80f310a42e783f702bd011e0298047036215ec832404780a606d402980c30a22438407e8047030204ec25d818121c214fa023c365003a014c2bd80fd176243840d881630a22486c48a80830a1a099c1158165008e0b7c1ea83d9079610a4118908921fa0a8c2e7807909a60252023c01d00a62ec428880832436438407e8267045615ec0d8850d008e10e4041816502c6245400e8231046e43f42e784d308e60f8c04a8275092e0a8a04ac1630b1e007426a81cd0396116c009829705e60d6c1a681ff02fe02544704047803a014c5d885110106058c90d80c321c203f4133822b02ca16bc48a858f0d0e10342bd81b10a0603a4214876b07fe0fec937841302e6025c02384b90f2a1e443e887230bbe161c0dd8231015d06ee0b1858f0652058c48a801d04ee06e426a81c708b606ec1058201148644dc52641bb8d0e117c0dd8e17120e238449b892903da1d82133c56700a5030e02981b50185093629582d08187486c061422b8a1a199c1f581710545030e02981630a22020c00e8237036208c487e85f517620d94870857b0ace0cf428685110456199c1f58171054604d409b865b1406030c1f1422ba1c215ec0b28275045604d409b865b04d2280a115c33f21120a8a106d0d7068e280a027ca6314d2013c4c441f384ea184c1c9416382c6454a061c0c302c90756582846f08c226fa0c7c6130c2e110a0b8c2af02ca05c412641438a56104a088c6670285025e04481e1010b3cfc6a682fb1e95014e00e8097010a014c11581110e5a01440c7921b046e166c37080830ad2197430d8063010e075a0c7c0f301ea0d7c1ee411180a6166c029921b003a0444206933f0456014c04b891508420d942c741118456014c04b801d022208dc99f839101064c5c0c789148223014c396822b010a025c00e8277035e08dc37080830ad24c5c33d865f0cba1a7c48a858f00a203d43f881d502220d7c66e8429011e0a8c20184d70cb61174244808d03e60fb410641f3810a012404b801d04ee082c100817d043a29545298a4c83ab02141158053003a025c07a80f300a21cb40828267035a019c1af80a4822302141158053003a08dc3708083262e15a404b891500a219742a881110676023c26b82a2822307cc2ec81d480a7021404b811100a62f3498241d7811e0a8a088c085012e04440299305058e42041628697012e10c4982801d04ee0a6c14882370406075c15f810303c214b40ed82011312298c210846f10b5075e04b930503160ab4042840d01e6154c08281e103ae154436f8da2831f040c0f0818e8223025c0428053260a420434b865d0cf60b140c582ad003a04cc163807304ee0a6c148808b0032019402f81ad0ed608dc19f833d07ca11641cb837f0222076c56a82010a39050e29581428a9f2ebc1f145478c324b1a115c05301090756115854705f238340ea8ef28a8f3b740ea8de2845737bc0ea8ee683e708ac0f982f91b6a075476244938d2615a21eec1330951023e118858b04e90216042859b010a023c107c69908fa15a42a383dc811f083c00e808501064c5c0db85690cba0d7c76c808f067a0cbc2e3837521ad083e00e8097041e) (ReplayFast.packedGroup 6 0x28b4234897a831306244e389cd08c2270214bca13250628ea143c01d13c624041048a3a850b099c096812b1b1d06fe02c922b217606fa140c22d1b6104fe201813e83130624237846315ed09be00e896b041225f2133ce291e5604a46d84253842223720b6c16d1f05093604c8606845f23ec5198211141908a60d1926e8113197c04442219bd238141808d0283fb16647a841f59ee23d942eb8f6c83e71a142b141d38cd6478a0e6cf8f1f660be47c0410b85f234ba051cf8702163e5204fc5e7013e028c17741bb87a22ee20d5c129025a39220d4c23303e906262cf8afa82e305e425c414b9a2e02ac6cc4143a1a63e02090d0f91db20b5c94381f4814308cc0fc409d813a028208fc6610a01044638d8a730b762bb2077c42b05dd02d66ad8f81060e3eca058cccd148208a2044c6670cde19cc0a540858aee2eba03cd2a11fae39dc1d78e5680e335c48058fc906023faa001c003041e144400140558a1637646f1404b823e4bdc11382668007000c0db401381562a92001c00321ae03a40c480fc80070d9490d80710af641940448003046243f411b80fd1762438400e8012808b283451a825113dd004e28683690c2215942b3835f00260b5482b8165087217e41ff83fb1ac602ac09084ff078a3762009c5590546004c12b817103e6199c26a8343035210e41cf83c9008a012c67e8d0f004e154a025c0ab009604846c98c511b5901160228347005201546608d8d1a76314468d40559aee344c6288d30808b02ac02582fb008a33046f240038ace486c0388089176203f42b2838d0a1a0b4400e80032132063425d86f901ee06ac02a82c306e901565d8838d05a202d407e85f508520fec25582bf0bf1000e1b4921b00e2022400e85670a1a2ec42b2838d01fa1034870850300060b5430b81ab010a122c82b8587046a469c2d790fd07f618442fc80550c9a030c4c94055a1c606640558d0d0762355a001c0fd176202242b3921b00e215ec8328565071a03bc1af801d0a1a0b442ac80550222486c038857b20ca02241b485670a1a43842ac856517620e34168801d06be03f407780550dfa14543088079047212445d780b9000610e48aa85f902860cc415f4003881a0e7c2148003056e07f414340038162000c0cc8c531f7a037472541999aa202ac6e240798b7a08ac1a180790169015628a8bb1071a15ec87080fd09aa149c1a181650b7a08e40d481bb0872088437c839f079246940b9805501620adc1438285132606644e941a988520fec96a41118fe203ac0d485bf022103be1af850d0aca159c07783eb002503be0b283ff0ab643f411080ee811315ec83280fd081a2ec48708071243615942b383690ab20cfc944911506ca0d7c19990c9003a143404585eb00aa02240d5838d04de0b4412685150cce1fc4117823904560f341cf842901620adc0fe864c81630b3c0588c531abe0bec7c940b1805600946864089846e08c40f9862f0545021616a864280e3486c2b285030a1a00741b2807121fa1fc41108231046a16bc33380ef21d2021405882971326193448f8a1280e301c41188237243643842bd850d003a41940e98369243600745d890e101fa15942b3855906be073416a816520ae190421c833107fe0fec0448c0b04a623d20e6c27706d2007420685590546004c0f98171011213541a1845d039a10e41cf82531519073621483fb028a1272038d21b21c2143400e81d3176215942b3838d05a201c484c818d0b260b0c1ba80f680e315ec2868bb10aca159c1c682d12436438400e906503a603f41af828101ee1dac0e680e30b260b0c038428182e614345d885650ace0e34168921b21c2074c07e835f05021bf414c81ab066213e214cc15702e62ec407e8503002602c44c9864d24fe22c42d78285081610a4367401385da43241ff842900260a640b242818a06135429382c306860594214845d0b5e0ffc1fd80b108b6127432186170a99074e286856706d20cfc0e985eb06ca0ccc2d98281046e08c40f982a305aa4222140c08505ca143405881ab0dfa18b4544828114251866003815d00ce007a0c4c18106ca062421c4617a60e190a309c9d304a2273a2fcc9eb1442094450345f597620e342c945f385a6435a273c06709cd110604382d2868f11046794189868e03da0a2c54709aa451a00dc01b028a06222e7c3eb2111171e4318be08b7b0f5c1154571a6023ddc3158f6e888333dc67a8cfd1a0215c411e83b10db50a6622085bd256503be937829905e60d641a8801301de46940884253a52e02ac2e3423b84a638ac11d8e3a8b8f350467c92631a8916a627585a880373cf400d8d408b63146c629438d871a0fdc11c43978472031c00f42cf9efa38f46a88e9d059e03041cb44f985aa13e4126459f88d22bc22a6c587132627e43f9864c896f1534233407180e20dd425b42af875616c2137c2af02e2199c126838d04dd16667aa85d71eb1093e76c824e8b270b440dd80b48b1f150c1ee458987b60b42127d26f05da338427d824e83a70da40e9455b82ca11fc2e745539a1e34b46288d6a8aa300940158d0a8a9316642638592894f129c6e1453f88d2256a299cc9d06d9148613782710382162228ec3ad1ef90a2633a8a23140e0a244ba40cb823a116a063c0c701950df6827837d23310c962a48500857f0afc29983c30649)) (q (ReplayFast.packedGroup 6 0x386c2ac8099003a079475581fb03ee119c8d881831d161a7c17284db02be431480e8e71099a41fc93387b125f239a20afc1fb02ce05848d881f7044e08e4068815f0416027c08f451186624dfa24ac3071cb511a616f85be8887050400b41d583aa2be220ec46f0a7d0cde5338ade85af15c47988f2b0c4e3cba13cc55704f228da166c3c1055300ac5ac40fb830203ec220841c854b41fc02d922c8537060414d833f23a50a6e0c0886282db05b4791429585520a944f3424b8ada2e520ffc01d0a1e10849984197876e15fa09bd2270495011e91d804c806f08e401b8daf008e3c8477d8c13026e3c1c2df84951e3e06bc74780990b362d0498b8ec105f20c0c7868f1b00a20d7c9338cdd01e603d40ff820b0acd04de19d9053006e36bc78e801d065e0b7c787839f0b6d011e0b180371b5e011c0da8d3d015600840d88e8f01320074790813720a62d9435c86bd0af6417c36381fb20ee305c2214137803a3bec78182b7241e23c2023c01d1e423bec78f8561008e3c0c15b920f141d011e01b8daf1df63c8478f8561003a058c47e80ab1a7a06bc7478b41013243f44f88047260a283c8d881fb04a20db417284371471011e00e829b05220a74162801713fe28ec7698a32806f058c19b819704720a6c09a9305006e06bc04c90d906e100de19b819704720a6c9828037013207da01bc037032e08e409a806306e100de7478195032e08e409b8f1d026a0a6c1508295026609dc19b8f211df6304c0da80371e3e007404c930509b615842759327254a08940fb884d1476283c4ff89f102ce0b5c0dc80470c424cec120825106de1454394857318dd0a5e00e8296832f08e479083370bd6022c0328f0f059a3b040cb801d0132005c86c930505220a7416282870a22158478f81b1067e3a3c78e81e708d21152288c01d11fa27fc8b58a32866f08e419b85eb222a14440da92790132166c98b81d68a230cf424acd3d1e0e16fc28843378472389c2ac8f21026e0a5478e84951e1e0cdc8628f071d8200ac1e0851b003a314a24ac239026e3c747138559092a3c8401583c1003a3302288c3071e3d1406309850e892b0cf478344439e1e1354760406d80da06b21f5c3eb1b1635ac1818d8087d70fac182830720710fae7f583091fc10a0e302828321810a4e2f783d70b5a18ec31c83f70b11011e5f0804684871904121860b0c12110a023c047027509be1ae8ad684a7468c16e42438d061902115c14107be005a0b2c16507d608aa103cf9d0c4e3e7a0ecc0990b024c1200bc01712ea07644bd820706ca25f2103c01712ea07644bd8207058a25c200bc16311ba090c4b88017042225f200bc01712fe0d941294017802e14445e44243a5be090c954897a802f1034219801712f5094e4bd82438842005a103c16304a5076620d801782c62374103897d002e25ac90d820512e1005e103897d002e486c4b8401783b2058c46e817d002e26042ad879d0e6e1e543e88719040e25f44b6898102c623740be8099049225fc12881470ef2161c13b827d047225bc10d82270486066c2334249813216020ecc1d912e2058c46e820712fa16740d18249046703ac11941d9840e486c4be4017840e25f490d897105261e543e8869302c6237404c820512d6005c4bf8bb3243625c40ec822512d9081e0b188dd040e08441608970840f081c4b6816311ba156424a89770b9a49f41374495840e25b40b188dd041246ec4b5850112e50ae639d82dc840f17d44bf816311ba05f498687950fa21ddc103897722820b8415c825112e2058c46e8209237625ac4b9920f05221252103c0e9130217d44bf816311ba05f498687950fa2081c3038975085241f42f3460784ee058c46e817d0b1a30bc0a3860512e20a444b7420781d226043ca87d10c0e25d4214820720fa25c2303c58d028e483c4b845f5979a179e0b188dd042225c22e4c6870d0228f2260cec709aa3d42242c4f3231d11e623c8381090a1304333931a8b7f06c40da80028a6b18b429a44ab8bde12aa2dec9cf25b6279a2ddc0350149082e1fc820a8acf034430c454782c2159a269c07103ba0f141e1938e87fb197c4c843df87be365c26943df9c8a37340948faa801f003c2a342cba522283a145c3df06760f82064c3fd0191067e1458a1280670b2c0f38033033d068627581a086ff0dfc5c0447f88fe0bca22dc5f908b516ce00d804100e22fbc31a447188e211b423589808a3b0f0428e4471946e11c44bd403d83362bf437c90e1007916be93791810871167e1288a0489bb2e1426e8feb09c23fa226ec4db09ba3fb22ccc42926c5153e99b82ec88a3153c11c4339819a01b422883388b27337493385c9216d09ae90690c5039e185422940c782ba031c135429992f20a622bbc5b51211159e0b380d10139156e34084b887270e4c46e4553941608144ed454da65e23ea287c01d0c89142e04c918b260914060d191b089ff23fc00e928b14710b5e00f82d7011513e600e89d6872723b447c88fb11ee0e4c47f444791de23ec4788901088e23fa109c9e312d6274410989dc88b7281c8bb8a1c871b127c25184a5158d047e32f811e868f356c0558dce85cb05640b380fa85af100c068426b80d609aa076c0ed0a1d07c60b081f082bf045c0af421f81c2087a167c4dd16f10b0e34586fc818710840614299946e) (ReplayFast.packedGroup 6 0xf145cf406d99de129413581b5166a01b463c833d065e2dc46538021002501b6036826b036a2cd425282d9004a0c1466581b1000600741848ca7062a1d1439d879b00262dc419f85c319b1004e00e8012861313cc28984a5093e0d44176842b142909ae673826b067a31e400e85610c7a0bf628b831484d7339c2528b7104d62cd41848307199631e41978b2b05be329c65c839f0632416c017426b99ce136c03684a5035e30c45ef801d0ac22d045fc82fd18f20c0c665863f194e0d44198806f0a52337419683f904d518fe18c8517a0aa0a1217ec4a5065e145c653406d8942128c24f8c910c7e339c17c82fd18f2332c19782df067a05ac1e58ca7073e2dc40368cd88c7f324431f8b71067a31e417d81b5166918fe64884a10946127c0da8b3505f60bfc63c8ccb05be0cec19783cb073e3364653806d805e32e409485c50f0e11d2034c06900d918f61998ca68c6b1814532463180a20fc2317c35900760fc2315c0e920f518a600f838f08ad149e293812e8c4302640fc930484f7069c13d459789c2165a30dc0ab0fb9056e00b817702ea23c2036c15b00d9139e0ad84e68527056c149416582b60592255c15b095511fe0ad847e8193056c064439782b60e5a2d1c15b0b4506b60ad81ac83bf056c0ef461982b6196a003c15b000d122e0ad848a825f056c09744a982b612a21cdc15b073504160ad81048923056c248425d82b609721fbc15b07ed0f6e0ad83da808717bc1e680428c17470c1c091da8b870f04305434982ce275213dcfd9069104c65e685c3222204c430c4097812e09ea30cc163153e4c1230bc31f26fd09ee00b819f84f6067a1f8c15b03020fc20edc18d03b508ce11981fa8c2b42cc31842cd817e0b32309c3c91481159e1dc83bb005d155e05c80dc870b060420242c9818e38f41648e49036a343400e8e4b067a0cec6c8832f05be391c05580211c8214642ab8c17005e1b0c1e987451646390a16ac3d3005d0b260638e3d05920cf46c842c98592343472584db003a031c71e8021065e167472042c99c96158426d801d018e38f419781af067a0cec7208e131b22146483f805b09d61ec43d987450d5a0c6c284937719122cac2b3802e818f184c68681af018d057682f86f10011031e7258e13018e387c0f386151c920e1472082f91c7e0d4416a40c782b6184c6868e130c2a392417c8e3f007613ac7258561003a065427182c905aa46c41818e4501e603d41a8835926ca139c720815d018e007c28c8285019a38943d8923d1c850b563098d0d1c26185472482f91c7e38a42758e4b0ac2058c18192671966337472284cf085a082c214836d1c8615a416a92ff005d185630981b51a19184e16c816300920bec18283071c7e391472484f30362000c2898cbf260a46c404f842b06d9182e1df802e8567014407b42ad80a2162a0b4c12901ad056e15982ad02c64c140b486770cca056c91b85688c13014400f4607817e034a2fac3f924a117a66c280ab1c0d01fe0f1851900b61eac8c1807e8bcf058c2f545cd8f620fb22d0c7b507d916762b08589815609922bfc5e90f7115ce1a1835f15ad15c600e80168acf175c72245578a32305c36687bb0fa60cec723447985ca07ea238c4e104c90b561d7856d0bb20b3a142c4e320fd09b6267826c84331a5410c4267884a11e210fc21f23f5012e8c9804a83d3041c33f82ab0fea07a476942198c1a27820edc433062504fe0c0813e831f49e434986410b42103a0b7c28504ce36f40938e3482bf2f2416f406b802e11c4511846f143900be0358e7f005e396c182830302bd01ae0178e5b00d634740b785571c3505be0178e5b00d634741838e8903360b5410c8bab05f639a4279851309e602640b7818f03b62ac48d890c885ab388c2b38e1b005e396c0358d1d004a3a2c00e81e705f639a409082d51b3a01648e280ab10e10b56745806b1a3a00bc72d83071d12086470d82fb1cd213cc96080811c7600745d58099139e0b5411e833f20a6278c742862d1c99159e0358d1d005e396c2abc30703623a2216ac2d502dd15361a89266848f058c982404782c623aa017c247036a347419e8d9d00420cbc73881b11c3600bc00e80ab008e305a218c4330da20f3c90b4247848e01ac68e4247848e0cf46ce42479d123a2c2b084db0156008400e8246843315640358d1d1d1600742188d9d004202ac10c8e8909b60c1c72d8247865e099473842198b7e155c0358d1d086236740558021003a3a2c1b4855906760cbc1af83651d0a39c4123805b0a32305c36186c50d9a1d1438487bb0636086426284610a99155e0358d1d086236740558021003a3a2c73482ff05be39fc197833b073e2cac7388e851cf2305c552843d0d860b8c2e24495a476305a218c33d0b7e01ac68e8e89067a12520afcd1d036a3a22035c06b003a06d474481af1c76386c0b184310aae0b1490790810cbe1fc41b691b102be141c27f4557803a28449828507141e14fe128822513e110c60b185f7179a10dc0e4c1912609057e4f8823d20a501ae90d80511c760da40d78e1b036a3a245d5815f0392007c21881e71c4601ac03381ad1cfe17742af850e886338ec70d801d13a60adc7269053046208f487e89ce839306bc70d80eb003238ec1b4801d086214040f385bd1c4608f40e48227006d057e0da8e89035e)))) (q (q (q (ReplayFast.packedGroup 6 0x127c0da8b1d015601f4364878b05ea11d20f1c1e304ba0ee20f1c025094a0cec16f839f07a60ce4656915b0ed21d5418c8cd280db00745eb401383c631b4009805d07021e2c6338c7300da0c5c61b43818d7e1d2c3ab92a718b206c41c0438783662c421c0cbbd0c8e315424282b1005a2c4401080ab00990cd632e860a83c7004c633805d18e60c5c61b862d03c601b43c587b70ac2131218bc2370049097600e842a82d30eb48ad401398e60174252801316220cc462c83190a321d143d881b507da31b203fd2a720d62f5a036c4a1093e04b4316847680bb2ce45b6807f169a00ac036839f004a1e6c39d876522b62d6c1e68b5d06062d9c03f8b4d005601b41cf830505ee2bfc02e8b5280ff01b41cf802507a62d6c8ad87690eaa0cbc5ab831516d901b6012806d16c201fc0b48b67095618745b6825d0573128424f83c10056138c8de416982d22d4c16f82f9169909ae3a48755062905a60b48aff060e097616f8b4c82d301fc0368b610946127c16f8b4d07820e7439d876522b62d6c1fc8cdd06ba2b4a03fcb5d05be2d341c38b5d05be2d34015806d16c20edc03f805d05ee2d4a03fcb5d05be2d341828afe80bb0ac402e406d80da0cec5a6406d80da00941d883bb16b62d742bc84bb00fe2d9c25585ef0c7218ec21c83db07f6122a03fc4bb004a0c1c17c8aff16a611cc1fc825f025e10e2036c33b169a00ac198805d96ae08645b6402580fe009402e806d06762d82036c07f00ba2ce45b6802500da0f0c87b832f16ad017619e802580da05a4012805d0702319a129c31518b10176012816904d601b2012c169075e0974012831702c601b4250849f04a60ae418282fb0e8a1d9495c8333066a41c46528cd30e7e01743c58bf508ea048c2f542b9875e0974012806d09ca0ae2129c06d173e094c5d343af82d201fc0368b4d18e60efc633425d82d201fc036825d169a31cc63383af077f43dc1998c58875f09740b48c6700da0e061e18b8a84bb05a4036826b075e05a412e8b9f02d2334c0158219070109761d7806d077e00ac1298b3104ba06d466f425d80da00ac129830305f2331c647803b01e603d412e8557003d0efe03683bf07722e8c5cd8ba7255630d43c38b970e8a0be418a8b8f000e2e4a1dfc30317460ee60da8b02875f01b40b4807f16c20efc18b802b16710e1e1818b6687030ccc64d425389ca094a19ac06d09ca0b7439f878b04324aac6568c9b190a001c65e431780da139403f8b6d16c2094e12992aa8623308415b8c3c844700940158b0284330cd418a416980fe01b419f833116da2d345ab83150e8a1cec8388b3880ff01b411184e1062e01fc01490ed05ba0c2439f878b255605a464a8331195905a60368223062e01fc01484e105ba1cfc3c592ab0e761aa4184816919360864188416980da088c18b807f02d2138418482d9094a12841988381075e12ec1ae838715790ebe250849f15b20f2464b8303060a32840da8b1c8703127c23d848109120ef44d8835f06c212fc50e41698052138416e873f0f164aac39d86a902d208641988311997a0c0c66781b5060a2c9a10cc0070662321417d8647164e06bc5e741698052138416e873f0f164aac18484a1093e326c0b48c97079212ec56c848715c505a601484e105ba0c2439f87bd0a92176c610407f862e088c036807f04320cbc19d8c9b25561e3436e816900fe08641978b92843301fc036822318b20c4403f8c59062e088c03684a509460ebc633862725561e2c3db8ad117ce0ee41378219063e2b2c1c08ac287730ee418f83bd894a127c1c68381157d0ee603785290942128c24f911b15b22b945798a8123510ebe03f83bc8623317461a864080ff0c5c0368223094a0c643ab878b255601fc633831100e6128424f83af09de1264240848d15e626f4566835f06c212fc51643af894a12841d7847b06ba2af21d7c4a50942127c55f8ad906be121c56f8ae30a5a287219bd0f9066d01fe25283190eae1e2c95586af257201fc19d8b2b195901fe19d84a506321d5c3c592ab0f7a138465e8b9f00fe31141188c09184e176c910431780da0e7c1d783170772147c16f8c6687730c5c1dc806c877b0cc462c43b9877211241de833b1715112619d8c6087730f141dc8b9a862f01b411184e105ea112428b864b094a0cc418b8c588c97112428b806d0446138425283c506620c5c5c94647894a128c4c3451785ea0ebc28b806c88930bd41d7806d0892145e1358c668893112403644bf8a5a01dc4b04449889212ec2c684a1093e058c2178af1091242f451a444989760e7c251849f08720e340b1835f12aa2ba45e6821115450ebe1cf806d077e0f0c16f8b8a862f00745f54223844631cc17a83168673016c25284a121f6145a18bc22318e60cbc652805b044631cc25284a1062e1d5c3c58ba70a2e0cec669422380da13941118cc707720c0c1848cdf194a0bdc64782b1060a2cc2003c3f906a20bbc1c68339097e001a111c02900da13941118cb5075e2f9495c422380da13941118cd309760f2422483c5174d1126250849f06122b642248ca4844701b4250849f04460efc39f878b08ea04a45d346418662319a009c3310042316425280128c7b31b41808b108a3f0ee428f45178942127c8e0442b80b64a9c835857c86134a9c3a89258851f0adc147426b877e) (ReplayFast.packedGroup 6 0x2c0a008cb1d04322cc2002c1130022001402182f91985010e17b811280230014063801118c203bc3a987470c8e2ef417f83868023004c199800500221d243aa82f7198e0c5464b40118a06001417d864705ee010a002c113004a00141e680770956187400984a1093e0cfc093812d19a606cc5ec8ba70c8e0f04008874a824f004c19f811305f6009400283cd00ee12ac30e812709c604bc0a786470e921d5418a8c9b05722e4a0a7cbcf05722dda097c0250bde06cc27a8b1d0a26156495d411380ee031c07787530e8e191c0d88bbc80ef01dc063811280ef04bc09380c700ee31641358647035e2ef203bc12f024e0be465083150ea61d1c3238076825f04bc17c82fb165904be063863c825b031c63982fb1661044e19c8c72800b031c002801318ba0be417d8cb1163e06cc65a8bc70c8e1d243aa83150225049e199801282270ccc64a40ef80260ccc1298c7280c3017c03081ac800b004c19e8005171603bc002915b0ede1d9c36e87470c8e2ef425284a3036231b4274800105d503be0028013015e0eb4077410f867e004a077c33f18cd031e19e8012815f004c044c33d1715001617b800480bb0cfc65e4005800a0ea41d88013067e2e7a002c0050e761aa43b2915b0111001625084a300ba0de41bb8005098e0b7202ec7670e8e0174044c2f90c8e02240638ba281130bec581405d8ece1d1c32382fb05b2009417c804300ba2cb458385ef09ea01fe2df851280bb00ac17c87670e8e191c02e8077835e2f5202ec64703661e6c5ec4043964a2f2c0d98cc2802701dc19880430026303403f84a506ba0d9c1b2805d0112099c547894104222b02044c04306ca0d9c1ae8013181a1294251825e80bb010c1b2836706ba004c60684a509422a4c56782111289004e03f805d0026128424f808901de02bc09484750f0e1e2c3b2873f02d242d403b8c8f000e32d2057c043097a01dc0098025171e0d440578b03060e2e8c2f784f325ba144c21283ff0aca0592077c05d0026078c0778ba3174e42d4087873a81df01740098029094a1284251849f025211d43c3878d0f161aa436e873f24b2130c175800b01b5022603f801300ba02240578c8505f2333c08986a90e7642d466940af808612f403b802506a200ec9328cdd01de077c1fb8425257e18342d64089964e004c0448307199d02260128b2700260b642f785bf0a2613cc17d8c8480ff004c03f808907820ec465e8cad015e321419a801301120f0403f8cbd076232b40578c8505f606d4593411385f6191c59381b3179d022603f8013173e2e6c1d48b97015e2e3c0f18ba301121e1c087c6a905f6191c58180c783662dda057c00700ed02260128013173e01fc5cd839f05b2128424f84ab0c3a11dc0968237170d01fe00983bb076a2e7a03bc0af008611ec02184a50942128c1ae85371589010e250849f008602244de84a5159a01741b0895b00ee28b2021c05d004a161c32a84a5029e194424f81f308ba0cc424084870086451c03f80c7157e2b8c0978a8506c20d7c093894d0c661f7c391826103720cda063c04303e6121c24083310026017401280c7172e2e4c5d383a3254e14645cd874509561ec41f68ba2818f01fc021801300ba009409383b1046e310203fc04303e6121c2408331011201740098029094a128c24f89b9135226c44e4838106be2714296811300fe0ec464a404383e6121c24083310112004c01284a50946127c1b780c7137226a44d889c907020d7c4e281130776043c02181be818f00940f9848709020cc422e805d002600a42c386590caa194424f80c7077a2b8c1af8adf025e049c31987e70f7e082410c830909be158a104c025046e30f2097c05d002600a45c98219174d031e0f9844b089a00942bc848709020224009849f025e08dc98385ad018e32fc3b9412f804a07cc24384810662004c02e84a5093e0eec097838d0702058c4a3836d00ee156431f8c9709560fe465082f918fd04be00983bb00ba049c0f9844b004a15e42438481004a08dc2d68363025e310a0f9c1f3094a0d7c24f8089135201741b4894700ee28520f9c16303e504b602e8127025a2e7a0f9c0af063e0db2057c01305b20d0a044c0af06be048c00982d9004a1284251849f01120cc4244849b09322b945778af315b2044c1dd83b1021e12ac0df8cdf25e60be41fc8c8e837f017400980290a5a01fc6508c9503c60c72087c05d002600a4663810f192d044e02e801300522e4c5d3810f8a5a01fa044c0af00260b64668834306a20974190810f01121022087c4a1015e0d8424f831f12b60d7c577825d06a20d541a9814104ee3344091805d002600a401285870cb2195c32a814f0ca2103430c810f02262a1c1cd8af10a0e177c3e787d50e461efc13081f3041214f428d81be873717042f684270736102a1c0c01305b200945d392f307760e3c66385f50956323c19cc2f919bd0cd60f18cce815f128424f84a5015e2b3218bc16306d9099e133865f0669097e564894304222a4212ec4a10946127c1c6831f15c9078e17c801280fb097c23f401380ba004c03e802506760cbc0f182df19120e7c19c831704ba2e9a19cc4a1093e326c5c992a319290c5e953851905eb1d142e6425d99a60ce465241e3999e2e8c65082f5067101f6009832f002601740f18b930676326c094801d0942)) (q (ReplayFast.packedGroup 6 0xa416c800308ba0bec1828e2d1c6626b42798331248a38bc06390b50e761d0c3a286cd06320d1401a80a7003a305a004c3071c6d000e0048d8f1c6a00740018e39065e38bc02d8519004a06d416f8d0b0afa1b0c36687450f762c8c3e982d51c6100961978e2f1c72007471b812f09b6342c010859c800738ac00483431b1e052c71b814f1a1602ac6858e391c5638d417d83051c5a38cc279919706a2046c00192dd005e08ec28984270c4e00940b18952829f052c0da8e36829700246c78503060e02ce0a58d0a8013071c19e8e2b1c6a38e400e83331c5e002405985191c56138c83085350c4e4172059c7b90e8206d468585510f360bec2e181691c59002671b8307029e342c3d880b3035e417c3788e1105f200247168e1d0bd60574079803f0c5e0db20e3c33d1c5638cc0e38e37036a0c1468541c7867a38ac1818e32829f00742b0814e82d313cc08d415d8ab238e400e800106ca38dc2cd927906be052c6c7833f06660cf471a8e2f1c560a143d8905f0de20be471681af0076499c70880f1099a002414c8e1d0302171a0a7c285066638ba0a5c12f1c5600a471c8e37035e00742b0830305f238cc716803b08e6052c19883510a9a38d4177820b07ce38c41d48069216a314c00f873b099202e4590414b825e38ac71b8e39005215840d782f91c5a11cc01d83031c66007403984db1c5e0d0c31f8cc104ca12ec1a2839f014e0db493382ef0926160410581e1181504be71b8e3909b60cbc19d8e2f1c6a146416f81af1c2215841f684eb0f621ecc3a286ad164614247188c89079600bc2eb8e328237000492240c789e60e7c605823b07f212ec063811a80ff1c9403f412d82c623f2095c433156d046e91283f9002a168c2f88438806b0db476c803481df025c08d8c8705a2071c8b840db8ab61a0430a40d582aa105a05dc4e10c4e14243d787ad0f7a1ed44c7852e80f7007430d404d8a220db201ad27b000500c601a835a805b08dc1154001836a0002003c007082a10840778959040a2982000c00101f9001e00384191215001e0778955040a2972000c5bf06be03540da8559005a05ac19e832f000e2cac16f81b1073e0f64018801d000236640a58e6d005e00842384001803a008c00087971c123aec80d849516c9000601180011be2403c75680ab02b900062708023003a41fc3dc90b10d82000406c804d018204b2018cd171a0635cc6c38d791a3e02ec6b6402d867606d406a80db1b0a3a0c00e8023067a0cbc703901900b601ec36285fb009a00b401890c92009036e19d833d0bd1035619e80d508ba161c2e7850d065e0d9459585fd08ba010c00e829881ab0354095802e81ab11a406d814f08ba14341cf83d90796173c19785fd067a0d940d8801d0156383c6fd8df51b42001c6f780d502460a6206ac43d0182008c06a86d30dae1bc43a285c50f122254173843f08e9036e19e81b501b6346c683832f1aea2cac1348d7a81b704ac0da855902d2036c16f8b2b073e35f468a801d057604a42bf40db83be04bc06d41df805e007415d87b1065e1d142c88d12837f169c3618bd681b70304013812904d2036c85887cb037e189c2cb41bf865e35da0b4cd09003a2cac1578d00829f2cac22e850d05be0f642e7836506d2053a0b2c7f10c21053e22e833d065e17f40a78043074105760608b8916c9053e20e895f08c6259209bc01d06d20d9448088f908c24cc2097c3ab075a00ba096c0ab1bed04ae1ec8468824f102c1ac8348822710e430c849c821f17bc5458b6312760a4a077caa308422a9a066c63121ad031e1ab82ec800b00148ff4089800a1ad203fc0050f5101de00287a280c70a8424d836a80bb08dc1b540438302285a012c6910485004e0b188fa802300742be400789e60d7c9338ed9000e0cf4001400786be4b74003834308520b7a003c32f0562465c0014005804a004400284f3002602242f78513000e043c03b40138086004c031805d0086018c66380250086018c2718013003a0ccc64b83150a321d143d88535046e310a03bc011000a13cc00984a50942127c199836506be17f4566406385b20044002802509e617bc03f4005804a0014009833d18aa323c11b8c3b171e018c03b40af879a17d2003c10f004a15e41e683f90bea001c1ca8015019a447c0f082f28023009411b80110112031c61b8c1b015e043c633812b01de1d6c00e82b70e56491c974401180220c1c012823718922e8c0878ccf19be018e31682b88023004c008833317463284015833f19be333c1e082188023004c02180110666325c0978cc6802300140318113162e2c1c0a68b1f232e088c58183b10021044e03181af00262f64199812f1785018e0cd8025002608dc00e811300c608d40db8127025e04b486284d50a524bdc8d8832c824f00740cd8005191e30ac6278c0f026e0adc093412f803a158417e412d8336001463f8c210622301409b8127847a483c4f34113802600740898bf50666158417e8bec8227007400984a103ce044c19984551949044e00e84df02ba158497740c7a4460092044c04300260cf463040438aaa004c19981b5008602241dd802b0606328410c8cde811300940638089162203bc3ad8721046e06d461b8c6d18360adc2ee8254811301242aa40438026010c0444077867e3212021c043036a0c0c5d14043860a) (ReplayFast.packedGroup 6 0x18c51d4117895e0ad43528a390cc20ad494f827700c6413c09990d1022e046a099c2270237058c98283a70269045601f8a328207109c0df40b5822a046a043d1e5020600b202fc68f0699017602f8099010e0cfc099805d026a172c1b5405d802a02e405a8133013200042b4867b262e484419f805f010e0d94091801d04920cf41b4807306e604dc0db8181088201741f8804910c6137404681cf0a2a061c11d815e830f011410e8610816b04cc04c80010ad219ec02f833f06d20ccc93c9135262e4844043836500c6048c00e8249067a01cc13c80b5026a02e41b9813720ca06dc046815900ba0574024886309ba073c28a815f008a18440be92ea82bf000c06b82a90dae3cf42d08f3e826f017c04381af0be504d600f81a508cd04ce02f800124f2061c02f833f06d20d7c1b58133026a04dc22080e5095104de0008099066649e4295901d03f206bc2bd40b5803a0da40ea8137038e1184999405f803a092419e809900020da42f5808b0dce0cfc0af836500be07cc93c931703aa07fc193804f12f209cc04b8fab035a02d20f9c00124f21a4c2498a4f046e0cfc5ed41e382c6104a0cfc163028100c6039803080a7014c0cf40e581ca0aca0f0c43501f903260b380c88287001c28e814283bf0074280403389da00ca0eac01d2661071e00e85528193055c06441bf8b82120a0d5c18b1405062627b8de682bf02649474141803a13fa09fc32106b504660b18a108077007401d88ec81670074117403b93ce08444f8403188ba04a4221400785be001c16483cb07aa488c0da839f067a00c42ac8009003a00ec11680b30bb23ee47d282af1f6502ce013801d1f6e3ea409480c1037e0cbc7cf403b836a001c91182df07aa0cf401886e1003a0504164864907960e7c01d8fb71f5237540608027025227340df832f040d00ee16f8007036a00c493c92230dc215641ea833d028219241e5839f035e0cbc1b2845303123ecc7d181c71d4100c616f80070062058c222400785be06d45e482e502c6001c018926709f63b6465981fb00760bbc0da82df0b26483c29b862b268632241e7927305d206240ff8faa800f058c0188007215614ca003c33b065e0cf41648031036a0b7c00e80b3000e3eb47d783df1b9a3e5c26d8561004e0a92003c00706da10c42f2400786ca48448d48006816706bc04c81fa80630cec01880b3036a3eca059c031067a0cbc1a281b51f7237447cd8319003a1d6c36682c9035602ca018c33b0a060b7c2d58031086a057a018c1df065e00c490781af068a0cec19e81e1027e0d741af81d50d4a03c433387f103be0cbc018834506760cf40f0813f06ba0d7c16f81d5023244bc13a8491191208e20f0cfb51b9e3e6428c82f50631077e1a282df0cde19841ab83530a961b8c19e836306760d742b5826d0a4606d40d7820103be4c540ea8fb51b9e3e3c7cc8ea109b613a428c8319032a45d20efc56b0dc60b7c7dc8dd11f363e4475185190632065427686b30dd613842d28fba83ab07542838188838f15b427582ce837717b431d8390806300ec018419786da0c8c1ad415d84fe16649ab404b87f233949b68baf05da08c4195804a829f13cc960402d829e351c0d7814f1a8e026400e8e97036a3d9c7b4874f09b6065c79c81c71b7600a401680a724e2085c13284c0805b053c6a38099036a3da43a781971e72071c6dd8479003a057419884d51eca00b47638b911ed505760018f69029e351c0da874f032e3ce40e38dbb0052026400e8f51068633040ae837f078a124c10781bb1ed5071e00e833300063d440158cc107820cfc7b24197829e00246a3415d9ece053c6a3856105f218fc7a2834506da14dc66e414f809203f20a5c61706d904be266806c823703a4214916e818f0e649378bae81770054867407b804e008c67d406d8002144a01ac1b308f1009621a842f219d0026001802500120cec91182df19120cf41cf832f036a01ec013806d003a00d2036c1b5000601b47a98f55003a04a42b0857f098a18b411b8f2680db000c01381b5191214640368f6d003a0fb43dc86cb17ae08dc0b7406d8a32009c094806d04d20fb47af406d8f721b2c036407b9b7a36dc6e08db91b7636fc28c843d07da1ec43a285c505ce0f9c1f4834519ba36d201acdc11eae3d847b780c1006900962c3801d065e0cf4004800300f637047ab8027067600947b7869b02522f5c36487bd036a2cac7b98f690bae2f4c77c823105ae152203dc33b00120cf4001802509c201ec7a98519036a2cac7b681f50ac20fb43d986ad035e4c6474c407b80f606d459581af1eaa07f474a856109d602ea03dc6270786138483087b90f6e1b2c3de807b025202ce0138bd680f7189c0da8b2b094e1522012c003004a36e47b08f5d0bc63d3c00e85e0804b000c06083b3004a3dbc6e085951ead00d609481be804b000c00e81b5004a3db47a98561035e16a474c402589c215b431384cb1b6e418425a8b50801300246a7800306763dc47bb833d036a0cbc6e18f751eb2009c0948519003a2f5c36687bb07d9002619d8f7100060cf46e1807b06760cf416f832f1eb2000c7b88dc31eee14641cf80230d861b243a286d916463d8c1e58f6b01b2065c05f8f31046200da001c00300120cec71540099c72000c004833f1b1d002601280b30012009600081b51a16))) (q (q (ReplayFast.packedGroup 6 0x486c012820f081a00741b2804908520f8c16c800906be011405384b30f2a1d3418682e3141228a412889ec804b083c02e840d035e00741b28237046a488c64e90fd00a2009493c837b0196005c04b83910592035c22d842907ae05bc22b8045068625e403481cd06a2153a06bc39f00fe050a067d35b06be4d6463b40cd831a0c4a065c58b260d03260008eaa818f214c1858307271900de2ec8036818b058c57040c388fa159c99140819ace07746c585b3092e08c404040bd81321c1a058c227003d01fe24e8331019501b624e83d107ae101a033c12f039501960c281f680c705ec0bf88fa80af0194045405582c64c72025c0cf014500960c080e508090036033806f06b5002e01586dd01a602e4005800d01ae0ec41e286070d9a1adc025805700da009401b806320a206bc75884eb20ea3ba400e83b1078a0b6403f8ff9256e45cc02a407f878a0be48284063873e160c06481af018e08c405180b0804b01b402b804b00561b7406980bd0172002c06b83b10c0e1cac35b81af046a01fc01280630ae100962bc8025072101fe7898c071d1a3bdc27581a1191641d412081ed046e3bf478a801d056e0a3c14686230c4a01fc13140a381ea139c304406d80561b7406b83b107760f14303872b0e4201b41cf80a3046a3c42051c01d005a15e411a82371dfe0adc14782550c3a17442d6406d806e007411880fb002d015e025802b0dba035c1dd83c50c0e0b6402b83eb00da0c1c062406d846a3c5a02bc6dd01ae00ac30380d30096015c05c83b1046a01b405780818102042c69c408185f60c1c785406d9a660c1c789405787620f141cf803700ae41441838d7c80af0b641cc83f900e1012e0da802b0dba181c06180d7078a034c000800d0e561b3439082d901fa06c406682fb07620f1416c80db006e08c402b804b01464b4c19f8dee8097053c279808100da012c2e88fa924523d8a02bc39f05b20b1c15f858300ad036e0b4810f046a3c22066c0cd021e08d469b40cd873e00dc6b18d4f018e08c400e82571ac20adc14640c5846a34d2061c3c101ad02ee00e85f8816b058c4a740ad81e603d402881050b1610040d640a793d2167c50c40a1835e06a202cc01d01364c141608da905220b14143801704264c74141819280af0fe405d9224806701640138032805f06d405085f7058a00bc0d780a7207200749ab80e924de058c0c58057241d029e2b0801d0135028690781af036a00bc0b180f301ea2f34840865f0fe2015e162801d013615847ba8ebd06da46c40a0931d00ae079c77980898522041202bc8eb139e0904061402f835e06d4820801d02c600bc1628bcd24360c5c8d8809b0a0e0502017c0a1005e06d40d7804902c60074820840d00ae026c982850723622c2c508405781323ddc0b1801d20823afc67585590b020d9402e92110ad2166c70787f10cf6009c0228611015202b48fe87950fa2015c0f284b70172022415b8fbd046200dc053823d13e5029e27581950a0a051c41b819d13ea1d640e880da8113007410a89e70e1608fc858800501a5015e00e861123fa1e543e88791015a02a427581950a1e077c2de85d50a0a051c0f6823f00ee20f45098089000a17fc30186010c0a02f402b810c814340ec00e81b520820c0c7f6833d065e0cec707901f207e0b7c1cf85b7005d026e0538a3301420b1404c81630a164c1404d834f034603ac01c40a193e2029c5198099058a283c0b1818d260a02841288a39086e11e417281a70c4203f418981b3038a14e42fb40a1816a005c0538a33058a058c98280a1143e14dc5138411018902860538a33058a283c04c81db091e006451d80a125ce06e40e0872f239227fa062c0a714660b14507816311fa081498280b5002e27c40168433085a10dc50f8a27013e28e408892b5053e0e9451d8695018a4c1413b837d0c1e190c11a8520818b03840bb82bd17c61ccc3bb871907ea03141d583b3020102d608a80a78132033405380171b5202d451c816302064c1205ac0a7002e36a450780b50132061c12889f1034608ca053c12d019a026405380ed260a03e451c8103886a078401a8bc881f34c14507853f016903b6076920f21021a5c51d884d1096163c99040ed8266057a066c103179a287c0818099109a212c5078163026223f498289f1083648043ca87910eee1e0408b80e9037a10bc2e0925b02420b9423c80f906de069451d80cd002e150c7f389ff145e0704076801e822f106c2578a27013e05440a58a2e8207287c51c8103030e283c0b1920f210223f413b869702fa28ec08b8c2e8207287c51c811b02c623f40be87e10f261f240818a0f241e420413b8697147604f408bc6052641040e0b18a39095e0ad405a825113e2142c114843905c902d625782b5022e046c50f80b5002e118c2378a2f1476061c0b181370b72040c1be929f1471061e15a8246816b046c50f845d00c628ec2308a2f048e12bc0b180b5026f027c0a5411b88da11ac08d8016822f045c09b815f884228e209bc117026715bc20d8a1e822f0ad484782770266045c4f8889d0346091a08bd08f1d4e1e543e8802d0266095c38c877704ee05fc15a816311fa081409b8a39028e161c0628a27022e10a450f92c31476183c32140c5a35a14ec062821e826f09dc14d83ef059504ce15a837d13fe018c13e8a3a8237) (ReplayFast.packedGroup 6 0x3540b18365243649e4832818f08b200740ff850f05324112011c163035e007411890fd046e0b940da802906ca486c832802703fe017428784d7004616f40618d05047a00da011c023005306d400e8231046e06bc0b18099013611e42098141058a062c017850702ba3f7c78b84971cf9008e17281b5003a06bc11890fd046e058c00c836524364844832802703fe143c0ea859b002e056c27c818909ae46e498988590b7a0f941f08129097216d4128836f0f2a1e442408a1314121ddc3c08153141500566af80230016158400e84db002a35440158cfb06760cbc6aa907f0f721b2c16490ef00f62f5a00ac01d005633ec16480311ab6010c07e84bb002a35841e2813902c623d40158cfb0062356c011800b002e01d4198839d1abe01146aa401581fa010c164801d005200ac67d80311ab6008c16c83b11aae06ec02080af07f2005403e40458a321cec39e87450f6a0c6c92b843b15b900a6164802b19f600a4011800b046a34ac05f80d90db21492021c02b19f6007416480311ab6008c16c804307ae18da021c39f005633ec00e82c90062356c69f80230016137c6b085d91abe42d439f87bd0496355c1e483031ab100ae011800b1abe00742b0805d0135008e01181630362483c05e841280470074000809a8023039c00c90d6801700ac00880231f76002c31b402b85923ee40118f83005600447d683bb0f361d0c36e80d9017e08d4780401180463e0c7dc82c90056010c6e880111f660f041a0879a8023010c6e88fb90592008c7c1802b06623e6c02d80110f361cec3a187450dba40bc21d80d9018202fc7d286131e01004600e80231f06010c6e883311f3612ec7dc80450d9a0b240118f83078a3eec1d88fa5037615e40218dd106623e6c02d8163081e445c0088d5d035e012e94991b126090116271875b0f760312021c33f1f663ee40118f83059200ac1e0879b0e761d141998f9b00e6138c0b180431f7601140258ed111322f747d2843b079a4a249a840239f72020c0038d5d0592488c5958fbb00463e92041c00701f9018e379836c80bf465c020400b8592001c7c190710e86017c7d980430252002a02fc2c91f7200740038f8320e21cf43da873f0efe1d0c366873b0e8a125c780805f1f4a0f1402180290b0e058c1988f9b0a320c6402d8cc117ae495c18d83450ab2187c21d9293212633947d682e907ce108a02fc05f1aba001c031405f80be018e06080dd1f05017e7dc858700460dbc14582de8047008c1d980c10ada036485887cb0fb605ac7d9404b8bd601160918235059a3c02021cdd105921394838873d0f6a007419f83331f663e6c9258fb8804f009c1af824e804f0d7c0138ed90002033c9aa921b06ca0da4001802d08f207fa013c35f06ca0004067801d24363b64022836924ce13ec0b2801902b633749aa82e1092649e402f800308f2009c22e806b0c160a62013c0a70122427c2a281de8033007400c81af1fca0d940218181004e012c022404386d2007400c80431fca06bc1b28181004e1844025c0e701d6465431886090b5e058403092e48087007400c81af1fca0da401380430106009423c86450b7a18ac1288a09087e0d7c0534043830200948ca402786ca00640c0801d02ba00b4012c001000500667f2836903060762001c1af24221fc490d9279004a083c02e80f501e6103400e836506d20144001839f08720b7c00c8c0b057e4554041841f0b36011422e82e10cf601fc25883850c62474c31787910462049c053875d0b0a133413d914903bd0066001839f035e48443f8802501e6006411c804b01090066107836500060e7c21c9279004a00641988365003a083c90d802524f2000c1cf843900320b7c26e8051035e48443f880f3004e048c2cd81d7093a0e3c051402784ee017407a80170542474c02480f3002e18c4046921b06d2111c22e804302fa10342e484b10f3a1cdc3c987c9073e10e41fc836f035e122403180270172028c050864503be1de44e94063888e07941028645142618d409e402786d2009c28a901d0c8a077c94f89d2808728d45068045146e27f4031858d0c0a0ca2013c559096208743ca8771004e0f1c16d8043054a397417c8e6e80873a1c17c8e66804f156401380d30da61b5c37886c70f6a2f5c2988eaf187e3fc200cc39f05be014490d805d008642241a181d700d218a42b9400380a206bc90887f1243649e4012820f00ba03cc00e836500322cac056801700060f240c780bb03ae028c1c48572817703cc11c8451055a09cc11380a28007103421c80bb08b60fe42788002815b10341c2804304ee0f2422d401980a206bc90887f12436083c02e840d003a0d9400c8385080609dc972845a8033035c0b5845d00a206bc908921b24f20094107805d01ea03cc00e836506d2156406d8429089e0d7c2408593064a02b400c84e70142075c32280ef050205b41648149004e16c427e8fb8815b083c1b2921b035e48443f8801d002e0da40ad9279004a03cc20680490c1202b4064904320ca19ec0dc808d02c20e4c068821b0462089c04b82c908ca011405384b3043a1e44092872304b628044fd854113c902b602880f5015a16ec0eb839681b7166c03f40d780a206bc90887f1243649e4012820f00ba103400e836506d2010c22b908902b60a6406b828908b5035e0d792110fe2)) (q (ReplayFast.packedGroup 6 0x8c415180d103860e2c168400f86760f241eb80d1046216ca006c1810419002e0028099000615ec0fc806f03820004031800900ba484c90d809705460054005830126de0b2403d800b002a156400e834b1b8e3e2426d85888013001404c800903f2000c2bd400980060014004842d013e10cc0c6803f01320dc416f85e7001a01bc0284009803a026c00380050002089403181a7034a07c4004919b029a4b042148575002e000c90e82df023200ec02580b50a0e16d43f680788013000c0028001044a018c0f881a5000e007400484290aea06ac16f8017009602d42368043018d00260008005044a018c0f881a521c2069c003809908720c5c0248057003e0b4c1c586a2800f00140008099179a160403181a7000e002421a842f00b202d48cd800f062e4dfc021832f0006134a007c5270a71002604c8581000a2f3400080070096018c0d281a7003a026c2fb90b905ca31a45e4853903f2011405a81c508d6106c81980fd0626010c9ad803902ae06048cd807f071e01b2003c063034e10dc2fb82e50a7207e40e280cc800b0014162801d2436026c02a82c1004e420433d8009005a103400940058002091c002801921c2002402e813b036e004486b91d316660cc41ba4005803a01040008247242249e404c84930b020d94004802d000606dc0078277048a0a8c118923901ca00f407b90e1011e0dc426780e301d213540068203000a00a40238093000d003e000802d000606dc123921124f2026424983650012003c04b82592472006c91180348037000c00085b301ca032a007c01d002e000c00a8001001606dc123805d0132160401581e3001200b400e8505060e003c19d92230df205bc0308024801f005400e83f321aa017c0cc8f7b00420992004c02d081a05cc0c6818b0062000404c8247092600dc015885909721e4438280f5036e066c9089279030205640aa801d001209140279239037213541ad800f008e07bc003400f800200b407a81b7031a02640c58247092648440c08009048a48e411b8231054609dc02e8037005605cc002842905be02dc00d8071015617640404005806e00ac42c801d002e00c42068005038e003c0a283c90871001600e829509721e7439b8b3f021202ac0548005006613440708a08801300b407a8001081a05cc0c6818b006202641238493006e00ac42c84b90f2201749089279003a060400b81b702ae0554026913d047209c491c839100a6102c0058015001202ac3c24009803a011c0048023005e016a026c02d081a05cc0c6818b0062000404c8247092600dc015885909721e44391805d003a060400b821b046a013402982c900c20a040928009240e008a026c18b048e000401680f5031a48440c08259006b06dc91c824700ba0264249801d002e00dc2d9833b227643bc0b78299004a02ac110402d800603f2000c01d0002026c03482c5241e062c84082c1179a19ec0328035033e01540138421005a36a4638804d002e01cc2ae8171054e181425687910ba601da01ac06500d2062c04c8067006a03fa033c0650132059c0fd81b301f90196034809900ce01d403281f9036615ea03ac40d00d2420433d82c103160b1400e80010136015401380139b5231c400b801308de0f743c9909b00e645fc03a80df0006487203ac107054e11bc00e81e90fea02a40234073803a0e0c004406780d2062c6388069179a026400181b10af607ec033406980d206d42bd40698002091c04c8094802705e40ba801280c7000c0db4061850202ac001801480b71814155872300ee07ac8b04059a1f210dc18b405785a20d8c09f405182c6018a026c16300b1012e0b180b28077058c01d404982c6065a022c163052d010e0b1804c8083058c0ad403782c60762019c1630b7900c60b181d4805f058c2bb402b82c6143a014c1630725009e0b18286804b058c308402382c62402004c16311dd001e0b188f2800706bc0b180070012000c011804a8007002400381af02c6000c8e680230391000e0da80070006009400e8009036a001c07981af02c64c1404d824d23620db41a18537025610dc13790c5129e284426c8507046e117a012c023000e058c0308009035e4c1404591b1007e0db2011c025000d00260048331000e00246d4801d002e486c0b182c50136483c11b823121021a5c330865d0cf603d48f981b501e610340d78049004602240a0931d0a0e05e4187852b05c2047c168836d07fa0d6c1e482f10139008e0d78163032100266d4801d002e486c0b182c5241e08c400380f518e2420434b86610cf647cc02881b501e610340d78023004e00a40fd80090dca0d0a014c01d0136058c024808902824c7428381791dda3ae480b8713061d009e0038051058a420434b8da901ea31c4011801d002e486c0b1809b0cf647cc0da840d035e012402b8069218a007c03280b902824c7428381791c0a3a047768eb900660c3a011c01d0cba058c0358299023a0c9c8ab80f1035a0c7c0524009858a486c00381631656151c1b64007836a002490780d5035e058c04c805108f24c1400c927924220dec0138325000e025c07780b104e1001e00381d28013002411b855e801303540d78163046e00740118009036a0b7c197833d06764b940148099013611e42098141053a0b140c5802f010e141c143815d0c4e40c2014c1af05ca) (ReplayFast.packedGroup 2 0x301fa0024000806326de026400280010006001c004836500c6069c02e857b03f20034005813505a6438490880c92426486c00e800f08720b7c8aa806b071e044c063400f803a005c112800f00220b0c0b7809722ae009414c83468023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29990 : (runProg 6 (evenMask 217) (s29990,get4 s29990 0) p29990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h84 h88 h90 h100 h102 h104 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3988 u86 86),Z7790,(R u1 Z3 1)⟩,⟨(R u24 Z1185 24),(R Z5361 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,⟨(R u63 Z3126 63),(R Z7029 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4472,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1509,Z5661,Z1509,Z1509⟩,⟨(R u102 Z2379 102),Z6580,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3267 63),(R Z7167 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z4798 u86 86),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u36 Z1828 36),(R Z5958 u74 74),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2645,Z6725,Z2645,Z2645⟩,⟨Z3524,Z7585,Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5087 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2110,(R (R Z6122 u74 74) u92 92),Z2110,Z2110⟩,⟨(R u113 Z2956 113),Z6877,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3733,Z7693,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4144,Z7833,(R u1 Z36 1)⟩,⟨(R u90 Z1262 90),(R Z5401 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2259 36),(R Z6463 u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3185,(R Z7073 u74 74),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z344 79),Z4552,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1545 90),Z5737,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6619,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),Z7349,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z669,Z4833,Z669,Z669⟩,⟨(R u102 Z1900 102),Z6008,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),Z6782,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3587,(R Z7632 u118 118),Z3587,Z3587⟩⟩,⟨⟨(R Z941 u20 20),Z5145,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2137,(R Z6156 u74 74),Z2137,Z2137⟩,⟨Z2997,Z6931,Z2997,Z2997⟩,⟨Z3767,Z7718,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4284 u86 86),(R Z7852 u118 118),(R u65 Z128 65)⟩,⟨Z1350,Z5440,Z1350,Z1350⟩,⟨Z2315,Z6511,Z2315,Z2315⟩,⟨(R Z3224 u118 118),(R Z7120 u74 74),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4680,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1655 u92 92),Z5820,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2503,Z6678,Z2503,Z2503⟩,⟨Z3357,Z7422,Z3357,Z3357⟩⟩,⟨⟨(R Z722 u74 74),Z4876,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u102 Z1968 102),Z6042,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2823 63),(R Z6819 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3639,(R Z7651 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z1063,Z5185,Z1063,Z1063⟩,⟨Z2154,Z6260,Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R (R Z6980 u92 92) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3830,Z7736,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4344,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1471,Z5497,Z1471,Z1471⟩,⟨Z2351,Z6551,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z7140 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4757,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6704 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7457,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),Z4898,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6087,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u24 Z2872 24),Z6838,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3684,(R (R Z7676 u92 92) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u24 Z1092 24),(R Z5325 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2186 u74 74),Z6292,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3094,(R Z6999 u118 118),Z3094,Z3094⟩,⟨Z3874,Z7762,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4008,(R Z7794 u118 118),(R u1 Z8 1)⟩,⟨(R u24 Z1192 24),(R Z5367 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2240,Z6435,Z2240,Z2240⟩,⟨(R u127 Z3151 127),Z7033,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4496,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1516,Z5701,Z1516,Z1516⟩,⟨(R u102 Z2383 102),Z6590,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3271 63),(R Z7171 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4805,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1838 36),Z5968,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2669 u20 20),Z6730,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3546,Z7601,Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5099,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2116,(R Z6128 u74 74),Z2116,Z2116⟩,⟨Z2966,(R Z6881 u118 118),Z2966,Z2966⟩,⟨Z3745,Z7697,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,Z7837,(R u1 Z42 1)⟩,⟨(R u90 Z1268 90),(R Z5406 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u76 Z2272 76),(R (R Z6486 u92 92) u118 118),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3195,(R (R Z7107 u74 74) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z356 24),Z4636,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5742,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,Z7357,Z3318,Z3318⟩⟩,⟨⟨Z689,Z4838,Z689,Z689⟩,⟨(R u102 Z1907 102),Z6016,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2745 113),(R Z6791 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,(R Z7638 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z951 84),Z5168,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2141,(R (R Z6164 u74 74) u118 118),Z2141,Z2141⟩,⟨(R u90 Z3007 90),(R Z6944 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨Z3774,Z7722,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,(R Z4300 u86 86),Z141,Z141⟩,⟨(R Z1388 u92 92),Z5457,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2326,Z6523,Z2326,Z2326⟩,⟨(R Z3228 u118 118),(R Z7125 u74 74),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5825,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6685,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,(R Z7431 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z728 15),Z4880,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1993,Z6060,Z1993,Z1993⟩,⟨(R u127 Z2837 127),(R Z6825 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,(R Z7657 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5189,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2163,Z6272,Z2163,Z2163⟩,⟨(R u127 Z3061 127),Z6984,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3847,Z7740,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4360,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1482,Z5507,Z1482,Z1482⟩,⟨Z2358,Z6556,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7144 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4767,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1784,Z5857,Z1784,Z1784⟩,⟨(R u49 Z2597 49),Z6708,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z7478,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),Z4902,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6092,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6846 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3701,(R (R Z7680 u92 92) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u24 Z1132 24),(R Z5344 u86 86),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2191,Z6312,Z2191,Z2191⟩,⟨Z3100,Z7005,Z3100,Z3100⟩,⟨Z3878,(R Z7766 u118 118),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4032,Z7807,(R u1 Z18 1)⟩,⟨(R u24 Z1202 24),(R Z5371 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u36 Z2244 36),(R Z6444 u118 118),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3162 127),(R (R Z7056 u74 74) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4512,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1527 90),Z5726,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2387,Z6599,Z2387,Z2387⟩,⟨(R u127 Z3291 127),(R Z7333 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4809,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨(R u84 Z2691 84),(R Z6739 u74 74),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3555,Z7618,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z793 79),Z5135,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2125,(R Z6136 u74 74),Z2125,Z2125⟩,⟨(R Z2987 u26 26),(R Z6890 u74 74),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3758,Z7702,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,Z7843,(R u1 Z92 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5411 u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2280,(R Z6491 u92 92),Z2280,Z2280⟩,⟨Z3199,(R (R Z7112 u74 74) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u104 Z383 104),Z4651,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5747,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2475 u40 40),Z6663,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,Z7387,Z3325,Z3325⟩⟩,⟨⟨Z695,Z4851,Z695,Z695⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6023 u118 118),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2776 u38 38),Z6810,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3615,(R Z7642 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z5174,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2145,Z6242,Z2145,Z2145⟩,⟨(R u63 Z3019 63),(R Z6971 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3810,Z7726,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4308 u86 86),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨Z2339,Z6530,Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z7131 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4712,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6692,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7441,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z735 15),Z4887,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2004 104),Z6066,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),Z6829,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,(R Z7662 u92 92),Z3661,Z3661⟩⟩,⟨⟨(R Z1075 u81 81),(R Z5315 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2168,Z6280,Z2168,Z2168⟩,⟨Z3071,Z6989,Z3071,Z3071⟩,⟨Z3860,Z7747,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z244,Z4428,Z244,Z244⟩,⟨Z1496,Z5640,Z1496,Z1496⟩,⟨Z2367,(R Z6562 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z7151 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4788 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1814 u100 100),Z5864,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6712 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R Z7486 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),(R Z5077 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2084,Z6099,Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6855,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3710,(R Z7684 u92 92),Z3710,Z3710⟩⟩,⟨⟨Z1167,(R Z5349 u86 86),Z1167,Z1167⟩,⟨Z2210,Z6340,Z2210,Z2210⟩,⟨Z3114,Z7012,Z3114,Z3114⟩,⟨Z3882,(R Z7774 u118 118),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R Z7813 u118 118),(R u65 Z28 65)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z5395 u86 86),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R u36 Z2250 36),(R Z6454 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3166 127),(R Z7063 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4536,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1536,Z5732,Z1536,Z1536⟩,⟨(R u102 Z2392 102),Z6612,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3295 127),(R Z7339 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4826,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1894 u38 38),Z5996,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6745 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7625 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5141,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2133,(R Z6148 u74 74),Z2133,Z2133⟩,⟨(R Z2991 u26 26),(R Z6897 u74 74),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3762,Z7708,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4264 u86 86),Z7847,(R u65 Z117 65)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),(R Z5415 u86 86),(R (R u90 (R Z1337 u74 74) 90) u92 92),(R (R u90 (R Z1337 u74 74) 90) u92 92)⟩,⟨(R Z2289 u100 100),Z6496,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3209,(R (R (R Z7116 u74 74) u92 92) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z406,Z4664,Z406,Z406⟩,⟨(R u24 Z1623 24),Z5751,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2479 u40 40),Z6671,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3351,Z7392,Z3351,Z3351⟩⟩,⟨⟨(R Z718 u74 74),Z4855,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u102 Z1959 102),(R Z6031 u74 74),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,Z6815,Z2806,Z2806⟩,⟨Z3620,(R Z7647 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z1023,Z5179,Z1023,Z1023⟩,⟨Z2150,Z6250,Z2150,Z2150⟩,⟨(R u63 Z3036 63),(R Z6976 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3816,(R Z7730 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4325,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1452,Z5490,Z1452,Z1452⟩,⟨Z2345,Z6539,Z2345,Z2345⟩,⟨(R u63 Z3244 63),(R (R Z7135 u74 74) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4728,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1712,Z5843,Z1712,Z1712⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6699,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3417,Z7450,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),Z4892,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2010 104),Z6078,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z6834,Z2859,Z2859⟩,⟨Z3668,(R Z7666 u92 92),Z3668,Z3668⟩⟩,⟨⟨Z1085,(R Z5321 u86 86),Z1085,Z1085⟩,⟨Z2176,(R Z6287 u118 118),Z2176,Z2176⟩,⟨Z3086,Z6995,Z3086,Z3086⟩,⟨Z3864,(R Z7757 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4452,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1502,Z5657,Z1502,Z1502⟩,⟨Z2375,Z6567,Z2375,Z2375⟩,⟨(R u127 Z3263 127),(R Z7162 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4794 u86 86),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u36 Z1821 36),Z5870,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2633 113),(R Z6719 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R (R Z7576 u92 92) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z762 15),(R Z5083 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2105,(R Z6108 u74 74),Z2105,Z2105⟩,⟨(R u113 Z2946 113),Z6870,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3721,Z7688,Z3721,Z3721⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5356 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2217,Z6347,Z2217,Z2217⟩,⟨(R Z3122 u92 92),(R Z7025 u118 118),(R Z3122 u92 92),(R Z3122 u92 92)⟩,⟨Z3886,Z7786,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3992,Z7791,(R u1 Z4 1)⟩,⟨(R u24 Z1186 24),(R Z5362 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2236,Z6416,Z2236,Z2236⟩,⟨(R u63 Z3127 63),Z7030,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z275,Z4484,Z275,Z275⟩,⟨Z1510,Z5662,Z1510,Z1510⟩,⟨Z2380,Z6584,Z2380,Z2380⟩,⟨(R u63 Z3268 63),(R (R Z7168 u74 74) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4800,Z618,Z618⟩,⟨(R u36 Z1832 36),(R Z5959 u74 74),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2647,Z6727,Z2647,Z2647⟩,⟨Z3525,Z7587,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z786 79),Z5091,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2112,(R (R Z6124 u74 74) u92 92),Z2112,Z2112⟩,⟨(R u113 Z2958 113),Z6878,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3735,Z7694,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4148,Z7834,(R u1 Z37 1)⟩,⟨(R u90 Z1264 90),(R Z5402 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2265 u12 12),(R Z6470 u92 92),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3186,(R Z7081 u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z346 79),Z4624,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1550 u86 86),Z5739,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6620,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),Z7350,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z671,Z4834,Z671,Z671⟩,⟨(R u102 Z1901 102),Z6010,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),Z6783,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R Z7633 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u84 Z948 84),Z5146,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2138,(R Z6159 u74 74),Z2138,Z2138⟩,⟨(R u90 Z2998 90),(R Z6934 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3769,Z7719,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4288 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1363,Z5443,Z1363,Z1363⟩,⟨Z2316,Z6515,Z2316,Z2316⟩,⟨(R Z3225 u118 118),(R Z7122 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u1 Z424 1),Z4684,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1656 u88 88),Z5822,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2509 49),Z6679,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,(R Z7424 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z723 u74 74),Z4877,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6052,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2824 63),(R Z6820 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,(R Z7654 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z1064,Z5186,Z1064,Z1064⟩,⟨Z2155,Z6263,Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z6981 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3841,Z7737,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4348,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1473,Z5503,Z1473,Z1473⟩,⟨Z2352,Z6552,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z7141 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4763,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u36 Z1770 36),Z5849,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2547 49),Z6705,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7458,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),Z4899,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2066 104),Z6088,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2880 u40 40),Z6842,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3686,(R Z7677 u92 92),Z3686,Z3686⟩⟩,⟨⟨Z1096,(R Z5326 u86 86),Z1096,Z1096⟩,⟨(R Z2187 u74 74),Z6306,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3095,Z7000,Z3095,Z3095⟩,⟨Z3875,Z7763,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4020,Z7795,(R u1 Z9 1)⟩,⟨(R u24 Z1196 24),(R Z5368 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2241,Z6436,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7034 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4500,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1520,Z5704,Z1520,Z1520⟩,⟨Z2384,Z6592,Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R (R Z7172 u74 74) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4806,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z5982 u92 92),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2678,(R (R Z6736 u74 74) u92 92),Z2678,Z2678⟩,⟨Z3550,Z7602,Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5116,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2119,(R Z6131 u74 74),Z2119,Z2119⟩,⟨Z2976,Z6882,Z2976,Z2976⟩,⟨Z3746,Z7699,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R Z7838 u118 118),(R u1 Z44 1)⟩,⟨(R u90 Z1271 90),(R Z5407 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2274,(R (R Z6487 u92 92) u118 118),Z2274,Z2274⟩,⟨Z3196,(R (R Z7108 u74 74) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u24 Z365 24),Z4640,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5743,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6656,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,Z7361,Z3319,Z3319⟩⟩,⟨⟨Z690,Z4845,Z690,Z690⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨(R Z2750 u118 118),Z6807,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3604,(R Z7639 u92 92),Z3604,Z3604⟩⟩,⟨⟨(R u84 Z952 84),Z5171,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2142,(R Z6166 u74 74),Z2142,Z2142⟩,⟨(R u90 Z3010 90),Z6945,(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3794,Z7723,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4301 u86 86),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1389 u92 92),Z5458,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2327,Z6524,Z2327,Z2327⟩,⟨(R Z3229 u118 118),(R (R Z7126 u74 74) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4700,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5827,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6687,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z7434,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),Z4884,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1999 u40 40),Z6062,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6826 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,(R (R Z7658 u92 92) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5191,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2164,Z6275,Z2164,Z2164⟩,⟨(R u127 Z3062 127),Z6986,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3848,Z7743,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4364,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,Z5604,Z1490,Z1490⟩,⟨Z2360,Z6558,Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R Z7147 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4784 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1791,Z5859,Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6709 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z7481 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z753 79),(R Z5073 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2076 104),(R Z6094 u118 118),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2912,Z6847,Z2912,Z2912⟩,⟨Z3703,(R Z7681 u92 92),Z3703,Z3703⟩⟩,⟨⟨(R u24 Z1133 24),(R Z5345 u86 86),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2192,Z6314,Z2192,Z2192⟩,⟨Z3105,Z7006,Z3105,Z3105⟩,⟨Z3879,Z7767,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4036,Z7809,(R u65 Z24 65)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5372 u86 86),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2245,Z6446,Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z7057 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4524,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1530,Z5727,Z1530,Z1530⟩,⟨(R u102 Z2388 102),Z6600,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3292 127),(R Z7334 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4810,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1885,Z5992,Z1885,Z1885⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6740 u74 74),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3557,Z7620,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z794 79),Z5136,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2128,(R Z6139 u74 74),Z2128,Z2128⟩,⟨(R Z2988 u26 26),(R Z6891 u74 74),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3759,(R Z7703 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R Z7844 u118 118),(R u1 Z104 1)⟩,⟨(R u90 Z1321 90),(R Z5412 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u76 Z2281 76),(R Z6492 u92 92),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3200,(R (R Z7113 u74 74) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u104 Z392 104),Z4652,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5748,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2476 u40 40),Z6664,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3326,Z7389,Z3326,Z3326⟩⟩,⟨⟨Z705,Z4852,Z705,Z705⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6026,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2777 u38 38),Z6812,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3616,(R Z7643 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u84 Z1006 84),Z5176,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2146,Z6244,Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z6972 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3811,Z7727,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4312 u86 86),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),Z5462,(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2342,Z6534,Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z7132 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4716,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5839,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6695 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7442 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z741 15),Z4888,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2006 104),Z6067,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),Z6830,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,(R Z7663 u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u24 Z1078 24),(R Z5316 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2170,Z6282,Z2170,Z2170⟩,⟨Z3075,(R Z6990 u118 118),Z3075,Z3075⟩,⟨Z3861,Z7754,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,Z4440,Z247,Z247⟩,⟨Z1497,Z5650,Z1497,Z1497⟩,⟨(R Z2369 u38 38),(R Z6563 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),(R Z7158 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4791 u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1815 u100 100),Z5865,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6713 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,Z7487,Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z5080 u86 86),Z758,Z758⟩,⟨Z2089,Z6100,Z2089,Z2089⟩,⟨Z2935,Z6859,Z2935,Z2935⟩,⟨Z3716,(R (R Z7685 u92 92) u118 118),Z3716,Z3716⟩⟩,⟨⟨Z1171,(R Z5350 u86 86),Z1171,Z1171⟩,⟨Z2211,(R Z6342 u118 118),Z2211,Z2211⟩,⟨(R Z3119 u92 92),(R Z7014 u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩,⟨Z3883,Z7782,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4128 u86 86),Z7814,(R u65 Z30 65)⟩,⟨Z1235,(R Z5397 u86 86),Z1235,Z1235⟩,⟨(R u36 Z2253 36),(R Z6455 u92 92),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3175,(R Z7067 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),Z4540,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1538 90),Z5733,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u102 Z2394 102),Z6615,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3296 127),(R Z7340 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4827,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u38 38),Z5998,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z6746 u74 74) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,Z7626,Z3579,Z3579⟩⟩,⟨⟨Z917,Z5142,Z917,Z917⟩,⟨Z2134,(R Z6151 u74 74),Z2134,Z2134⟩,⟨Z2992,(R (R Z6899 u74 74) u118 118),Z2992,Z2992⟩,⟨Z3763,Z7709,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4268 u86 86),(R Z7848 u118 118),(R u65 Z118 65)⟩,⟨Z1341,(R Z5416 u86 86),Z1341,Z1341⟩,⟨Z2295,Z6499,Z2295,Z2295⟩,⟨Z3215,(R (R Z7117 u74 74) u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z408 1),Z4668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1624 24),Z5752,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u104 Z2491 104),Z6672,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3352,Z7394,Z3352,Z3352⟩⟩,⟨⟨(R Z719 u74 74),Z4856,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6032 u74 74),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2814 63),(R Z6816 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R Z7648 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z1025,Z5182,Z1025,Z1025⟩,⟨Z2151,Z6254,Z2151,Z2151⟩,⟨(R u63 Z3037 63),(R Z6977 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3817,Z7731,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4327,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1468,Z5492,Z1468,Z1468⟩,⟨Z2347,Z6540,Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7136 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4732,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 Z1727 36),Z5845,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2542 49),Z6700,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z7451 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),Z4894,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2029,Z6079,Z2029,Z2029⟩,⟨Z2860,Z6835,Z2860,Z2860⟩,⟨Z3670,(R Z7673 u92 92),Z3670,Z3670⟩⟩,⟨⟨Z1086,(R Z5322 u86 86),Z1086,Z1086⟩,⟨Z2179,(R Z6288 u118 118),Z2179,Z2179⟩,⟨Z3087,Z6996,Z3087,Z3087⟩,⟨Z3866,Z7758,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4456,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1503,Z5658,Z1503,Z1503⟩,⟨(R u102 Z2376 102),Z6568,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3264,(R Z7163 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R Z4795 u86 86),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u36 Z1822 36),Z5871,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2634 113),Z6720,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7577 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),(R Z5084 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2107,(R Z6110 u74 74),Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z6872 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3722,Z7689,Z3722,Z3722⟩⟩,⟨⟨(R Z1180 u88 88),(R Z5357 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2218,(R Z6404 u92 92),Z2218,Z2218⟩,⟨(R Z3123 u92 92),Z7026,(R Z3123 u92 92),(R Z3123 u92 92)⟩,⟨Z3946,Z7787,Z3946,Z3946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R Z7792 u118 118),(R u1 Z5 1)⟩,⟨(R u24 Z1190 24),(R Z5365 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2237,Z6419,Z2237,Z2237⟩,⟨(R u63 Z3128 63),Z7031,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4488,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1514,Z5689,Z1514,Z1514⟩,⟨Z2381,Z6587,Z2381,Z2381⟩,⟨(R u63 Z3269 63),(R Z7169 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4801,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u36 Z1833 36),(R Z5960 u74 74),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2661 36),Z6728,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3536,Z7592,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z787 79),Z5095,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2113,(R Z6126 u74 74),Z2113,Z2113⟩,⟨Z2961,(R Z6879 u118 118),Z2961,Z2961⟩,⟨Z3739,(R Z7695 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R Z7835 u118 118),(R u1 Z39 1)⟩,⟨(R u90 Z1265 90),(R Z5404 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2269,(R Z6472 u92 92),Z2269,Z2269⟩,⟨Z3192,(R Z7096 u74 74),Z3192,Z3192⟩⟩,⟨⟨Z349,Z4628,Z349,Z349⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5740,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3316,(R Z7351 u118 118),Z3316,Z3316⟩⟩,⟨⟨Z676,Z4835,Z676,Z676⟩,⟨(R u102 Z1905 102),Z6011,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),Z6784,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R Z7634 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z949 84),Z5147,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2139,(R Z6160 u74 74),Z2139,Z2139⟩,⟨(R u90 Z3001 90),Z6935,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3771,Z7720,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4292 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,Z5451,Z1364,Z1364⟩,⟨Z2318,Z6519,Z2318,Z2318⟩,⟨Z3226,(R Z7123 u74 74),Z3226,Z3226⟩⟩,⟨⟨(R u1 Z426 1),Z4688,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5823,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2510 49),Z6680,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3373,(R Z7425 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z726 15),Z4878,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,(R Z6056 u92 92),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6821 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,(R Z7655 u92 92),Z3642,Z3642⟩⟩,⟨⟨Z1065,Z5187,Z1065,Z1065⟩,⟨Z2156,Z6264,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6982,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3842,Z7738,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4352,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1478,Z5504,Z1478,Z1478⟩,⟨Z2354,Z6553,Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z7142 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4764,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u36 Z1771 36),Z5853,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2549 49),Z6706,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7459 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),Z4900,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6090,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2891 104),Z6844,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3697,(R Z7678 u92 92),Z3697,Z3697⟩⟩,⟨⟨Z1129,(R Z5340 u86 86),Z1129,Z1129⟩,⟨(R Z2188 u74 74),Z6310,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3096,Z7001,Z3096,Z3096⟩,⟨Z3876,(R Z7764 u118 118),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4024,(R Z7796 u118 118),(R u1 Z12 1)⟩,⟨(R u24 Z1197 24),(R Z5369 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨(R u127 Z3153 127),Z7035,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,Z4504,Z300,Z300⟩,⟨(R Z1521 u26 26),Z5706,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u102 Z2385 102),(R Z6594 u118 118),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3273 63),Z7326,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z643,Z4807,Z643,Z643⟩,⟨(R (R u36 Z1840 36) u40 40),Z5986,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u84 Z2680 84),(R Z6737 u74 74),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3551,Z7604,Z3551,Z3551⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5127,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2121,(R Z6132 u74 74),Z2121,Z2121⟩,⟨Z2977,(R Z6883 u118 118),Z2977,Z2977⟩,⟨Z3749,Z7700,Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z88,Z4176,Z7839,Z88⟩,⟨Z1273,(R Z5408 u86 86),Z1273,Z1273⟩,⟨(R u76 Z2275 76),(R (R Z6488 u92 92) u118 118),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3197,(R (R Z7109 u74 74) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u24 Z367 24),Z4644,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5745,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6659,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7373,Z3320,Z3320⟩⟩,⟨⟨Z691,Z4846,Z691,Z691⟩,⟨Z1923,Z6019,Z1923,Z1923⟩,⟨Z2768,Z6808,Z2768,Z2768⟩,⟨Z3613,(R Z7640 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R Z969 u81 81),Z5172,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2143,(R Z6168 u74 74),Z2143,Z2143⟩,⟨(R Z3012 u114 114),Z6961,(R Z3012 u114 114),(R Z3012 u114 114)⟩,⟨Z3795,Z7724,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4303 u86 86),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1390 u92 92),Z5459,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2328,(R Z6526 u118 118),Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R Z7127 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4704,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5828,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6690,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7435,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4885,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2001 u40 40),Z6063,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6827 u92 92) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3654,(R Z7659 u92 92),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5192,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2165,Z6276,Z2165,Z2165⟩,⟨(R u127 Z3063 127),Z6987,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3854,Z7744,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4368,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1494,Z5605,Z1494,Z1494⟩,⟨Z2361,Z6559,Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R Z7148 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4786 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),Z5860,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6710 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7483,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R Z5075 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6095 u118 118),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2920 49),Z6852,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3704,(R Z7682 u92 92),Z3704,Z3704⟩⟩,⟨⟨(R u24 Z1136 24),(R Z5346 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2193,Z6319,Z2193,Z2193⟩,⟨Z3109,(R Z7007 u118 118),Z3109,Z3109⟩,⟨Z3880,(R Z7768 u118 118),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,Z7811,(R u65 Z25 65)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z5393 u86 86),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R u36 Z2247 36),Z6448,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3164 127),(R Z7058 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4528,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1532 90),Z5729,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 Z2389 102),Z6607,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3293 127),(R Z7335 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4811,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1892 u38 38),Z5994,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,(R Z6742 u74 74),Z2700,Z2700⟩,⟨Z3559,(R Z7621 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5137,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2130,(R Z6140 u74 74),Z2130,Z2130⟩,⟨(R Z2989 u26 26),(R Z6895 u74 74),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3760,Z7704,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4256 u86 86),Z7845,(R u65 Z115 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5413 u86 86),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u76 Z2284 76),Z6494,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3201,(R (R Z7114 u74 74) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u104 Z394 104),Z4656,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1606,Z5749,Z1606,Z1606⟩,⟨Z2477,(R Z6667 u118 118),Z2477,Z2477⟩,⟨Z3327,(R Z7390 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z711,Z4853,Z711,Z711⟩,⟨(R u102 Z1955 102),Z6027,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2778 u38 38),Z6813,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3618,(R Z7644 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),Z5177,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2147,(R Z6246 u92 92),Z2147,Z2147⟩,⟨(R u63 Z3025 63),(R Z6973 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3813,(R Z7728 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z194,Z4320,Z194,Z194⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),Z5463,(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨Z2343,Z6535,Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7133 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4720,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5840,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6696 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,Z7444,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z742 79),Z4890,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2007 104),Z6070,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),Z6831,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,(R Z7664 u92 92),Z3665,Z3665⟩⟩,⟨⟨(R u24 Z1079 24),(R Z5319 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2173,Z6283,Z2173,Z2173⟩,⟨Z3080,Z6991,Z3080,Z3080⟩,⟨Z3862,Z7755,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z249,Z4444,Z249,Z249⟩,⟨Z1499,Z5655,Z1499,Z1499⟩,⟨(R Z2370 u38 38),(R Z6564 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3260 127),(R Z7159 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4792 u86 86),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1817,Z5867,Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6715,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3503,(R Z7568 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z760 15),(R Z5081 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2090,(R Z6106 u74 74),Z2090,Z2090⟩,⟨(R u113 Z2940 113),(R Z6861 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3718,(R Z7686 u92 92),Z3718,Z3718⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5351 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2212,(R Z6343 u118 118),Z2212,Z2212⟩,⟨(R Z3120 u92 92),Z7015,(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨Z3884,Z7783,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,Z7816,(R u65 Z32 65)⟩,⟨(R Z1259 u26 26),(R Z5399 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2254,(R Z6456 u92 92),Z2254,Z2254⟩,⟨Z3177,(R (R Z7070 u74 74) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),Z4544,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1539 90),Z5734,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2397,Z6616,Z2397,Z2397⟩,⟨(R u127 Z3297 127),Z7343,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4831,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,Z5999,Z1897,Z1897⟩,⟨(R u49 Z2712 49),(R Z6747 u74 74),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3582,Z7629,Z3582,Z3582⟩⟩,⟨⟨(R Z939 u20 20),Z5143,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2135,(R Z6152 u74 74),Z2135,Z2135⟩,⟨Z2994,(R Z6900 u74 74),Z2994,Z2994⟩,⟨Z3764,(R Z7710 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4271 u86 86),Z7850,(R u65 Z126 65)⟩,⟨Z1343,(R Z5417 u86 86),Z1343,Z1343⟩,⟨Z2300,Z6503,Z2300,Z2300⟩,⟨Z3219,(R Z7118 u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z411 1),Z4672,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1629,Z5818,Z1629,Z1629⟩,⟨(R u104 Z2497 104),Z6675,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3353,Z7396,Z3353,Z3353⟩⟩,⟨⟨(R Z720 u74 74),Z4857,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6038,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3635,(R Z7649 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z1027,Z5183,Z1027,Z1027⟩,⟨Z2152,Z6255,Z2152,Z2152⟩,⟨(R u127 Z3045 127),(R Z6978 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3823,(R Z7732 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4328,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1469,Z5495,Z1469,Z1469⟩,⟨Z2348,Z6547,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7137 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4752 u86 86),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1737 u38 38),Z5846,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),(R Z6702 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7452,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),Z4896,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6083,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u24 Z2863 24),Z6836,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3680,(R Z7674 u92 92),Z3680,Z3680⟩⟩,⟨⟨(R u24 Z1090 24),(R Z5323 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2184 u74 74),Z6290,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3091,Z6997,Z3091,Z3091⟩,⟨Z3868,Z7759,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4460,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1504,Z5659,Z1504,Z1504⟩,⟨Z2377,Z6570,Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z7164 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R Z4796 u86 86),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u36 Z1826 36),Z5954,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2635 113),Z6721,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,Z7582,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z767 15),(R Z5085 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2108,(R Z6112 u74 74),Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6873,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3724,Z7691,Z3724,Z3724⟩⟩,⟨⟨Z1181,(R Z5359 u86 86),Z1181,Z1181⟩,⟨Z2219,Z6408,Z2219,Z2219⟩,⟨Z3124,Z7027,Z3124,Z3124⟩,⟨Z3970,Z7788,Z3970,Z3970⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4004,Z7793,(R u1 Z7 1)⟩,⟨(R u24 Z1191 24),(R Z5366 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2238,Z6425,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R Z7032 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4492,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1515,Z5698,Z1515,Z1515⟩,⟨(R u102 Z2382 102),Z6588,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3270 63),(R (R Z7170 u74 74) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4802,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1834 36),Z5967,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2664 36),(R Z6729 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3540,Z7596,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z788 79),Z5098,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2115,(R Z6127 u74 74),Z2115,Z2115⟩,⟨Z2965,Z6880,Z2965,Z2965⟩,⟨Z3742,Z7696,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4164,Z7836,(R u1 Z40 1)⟩,⟨(R u90 Z1267 90),(R Z5405 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2271,(R Z6479 u92 92),Z2271,Z2271⟩,⟨Z3194,(R Z7106 u74 74),Z3194,Z3194⟩⟩,⟨⟨Z353,Z4632,Z353,Z353⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5741,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6627,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,Z7356,Z3317,Z3317⟩⟩,⟨⟨Z688,Z4837,Z688,Z688⟩,⟨(R u102 Z1906 102),Z6015,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2744 113),Z6790,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R Z7635 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z950 84),Z5167,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2140,(R (R Z6163 u74 74) u118 118),Z2140,Z2140⟩,⟨(R u90 Z3004 90),Z6943,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3773,(R Z7721 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,(R Z4296 u86 86),Z139,Z139⟩,⟨Z1366,Z5456,Z1366,Z1366⟩,⟨Z2319,Z6522,Z2319,Z2319⟩,⟨(R Z3227 u118 118),(R Z7124 u74 74),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,Z5824,Z1659,Z1659⟩,⟨(R u49 Z2511 49),(R Z6683 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R Z7429 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),Z4879,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1989,Z6058,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6824 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,(R Z7656 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z1069,Z5188,Z1069,Z1069⟩,⟨Z2158,Z6271,Z2158,Z2158⟩,⟨(R u127 Z3057 127),Z6983,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3843,(R Z7739 u118 118),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4356,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1481,Z5506,Z1481,Z1481⟩,⟨Z2355,Z6555,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R (R Z7143 u74 74) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4765,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1782,Z5856,Z1782,Z1782⟩,⟨Z2594,Z6707,Z2594,Z2594⟩,⟨Z3460,Z7460,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),Z4901,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6091,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u104 Z2902 104),Z6845,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3699,(R Z7679 u92 92),Z3699,Z3699⟩⟩,⟨⟨(R u24 Z1130 24),(R Z5341 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2189,Z6311,Z2189,Z2189⟩,⟨Z3097,Z7004,Z3097,Z3097⟩,⟨Z3877,Z7765,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4028,Z7804,(R u1 Z15 1)⟩,⟨(R u24 Z1198 24),(R Z5370 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2243,(R Z6443 u118 118),Z2243,Z2243⟩,⟨(R u127 Z3154 127),(R Z7036 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4508,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1526 u26 26),Z5725,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2386,(R Z6595 u118 118),Z2386,Z2386⟩,⟨(R u63 Z3274 63),Z7331,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4808,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5990,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u84 Z2682 84),(R Z6738 u74 74),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3553,Z7611,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z792 79),Z5134,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2122,(R Z6135 u74 74),Z2122,Z2122⟩,⟨Z2979,(R (R Z6889 u74 74) u92 92),Z2979,Z2979⟩,⟨Z3756,Z7701,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4180,Z7841,(R u1 Z91 1)⟩,⟨(R Z1287 u81 81),(R Z5409 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u76 Z2278 76),(R Z6490 u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3198,(R (R Z7110 u74 74) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R Z375 u40 40),Z4648,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5746,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,Z6660,Z2454,Z2454⟩,⟨Z3324,(R Z7375 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z694,Z4847,Z694,Z694⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6022 u118 118),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2774 u38 38),Z6809,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3614,(R (R Z7641 u92 92) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5173,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2144,Z6234,Z2144,Z2144⟩,⟨Z3018,Z6970,Z3018,Z3018⟩,⟨Z3797,(R Z7725 u118 118),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4304 u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1392 u92 92),Z5460,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2338,(R Z6527 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7128 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4708,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5829,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6691,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,Z7439,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z734 15),Z4886,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2002 u40 40),Z6064,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6828 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3656,(R Z7661 u92 92),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5314 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2167,Z6279,Z2167,Z2167⟩,⟨Z3068,Z6988,Z3068,Z3068⟩,⟨Z3858,(R Z7746 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4424,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1495,Z5607,Z1495,Z1495⟩,⟨Z2364,Z6560,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z7149 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4787 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),Z5863,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6711 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z7485,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R Z5076 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6854 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3706,(R (R Z7683 u92 92) u118 118),Z3706,Z3706⟩⟩,⟨⟨Z1155,(R Z5348 u86 86),Z1155,Z1155⟩,⟨Z2198,Z6326,Z2198,Z2198⟩,⟨Z3111,Z7008,Z3111,Z3111⟩,⟨Z3881,Z7771,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,Z7812,(R u65 Z27 65)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z5394 u86 86),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2248,(R Z6450 u92 92),Z2248,Z2248⟩,⟨(R u127 Z3165 127),(R Z7062 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4532,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1533 90),Z5731,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u102 Z2391 102),Z6611,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3294 127),(R Z7338 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4812,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1893 u38 38),Z5995,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6744 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3560,Z7624,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5140,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2131,(R Z6147 u74 74),Z2131,Z2131⟩,⟨(R Z2990 u26 26),(R Z6896 u74 74),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3761,Z7707,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4263 u86 86),(R Z7846 u118 118),(R u65 Z116 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5414 u86 86),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u76 Z2287 76),Z6495,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3203,(R (R Z7115 u74 74) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R Z400 u88 88),Z4660,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 Z1617 24),Z5750,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2478 u40 40),(R Z6668 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,Z7391,Z3328,Z3328⟩⟩,⟨⟨Z717,Z4854,Z717,Z717⟩,⟨(R u102 Z1957 102),(R Z6030 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2779 u38 38),Z6814,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3619,(R Z7646 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5178,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2149,(R Z6248 u92 92),Z2149,Z2149⟩,⟨(R u63 Z3031 63),(R Z6974 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3814,Z7729,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4324,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1447,Z5489,Z1447,Z1447⟩,⟨Z2344,Z6536,Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R Z7134 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4724,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5842,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6697,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,Z7449,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z743 79),Z4891,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2009 104),Z6071,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6833,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3666,(R (R Z7665 u92 92) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u24 Z1080 24),(R Z5320 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2174,(R Z6286 u118 118),Z2174,Z2174⟩,⟨Z3085,Z6992,Z3085,Z3085⟩,⟨Z3863,Z7756,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z261,Z4448,Z261,Z261⟩,⟨Z1500,Z5656,Z1500,Z1500⟩,⟨(R Z2372 u38 38),Z6566,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3261 127),(R Z7160 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R Z4793 u86 86),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u36 Z1820 36),Z5868,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2632 113),Z6718,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R Z7572 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),(R Z5082 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2104,(R Z6107 u74 74),Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6862,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3719,(R (R Z7687 u92 92) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5352 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2214,Z6346,Z2214,Z2214⟩,⟨(R Z3121 u92 92),Z7023,(R Z3121 u92 92),(R Z3121 u92 92)⟩,⟨Z3885,Z7784,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4140,(R Z7817 u118 118),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1260 u26 26),(R Z5400 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2256 36),(R Z6460 u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3182,(R Z7071 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z343 79),Z4548,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1542,Z5735,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6618,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),Z7348,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4832,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1899 102),Z6007,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6775,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,Z7631,Z3585,Z3585⟩⟩,⟨⟨(R Z940 u20 20),Z5144,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2136,(R Z6155 u74 74),Z2136,Z2136⟩,⟨(R u90 Z2995 90),Z6921,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3765,Z7711,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4272 u86 86),(R Z7851 u118 118),(R u65 Z127 65)⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨Z2312,Z6510,Z2312,Z2312⟩,⟨Z3222,(R Z7119 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5819,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u104 Z2498 104),Z6676,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3355,(R Z7397 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z721,Z4858,Z721,Z721⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6040,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2820 63),(R Z6818 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3637,(R (R Z7650 u92 92) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z1046,Z5184,Z1046,Z1046⟩,⟨Z2153,Z6256,Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R Z6979 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3829,Z7735,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4340,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1470,Z5496,Z1470,Z1470⟩,⟨Z2349,Z6548,Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z7139 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,Z4753,Z512,Z512⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5847,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u49 Z2544 49),(R Z6703 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3449,Z7456,Z3449,Z3449⟩⟩,⟨⟨(R u79 Z747 79),Z4897,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6084,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u24 Z2866 24),(R Z6837 u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3683,(R Z7675 u92 92),Z3683,Z3683⟩⟩,⟨⟨(R u24 Z1091 24),(R Z5324 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2185 u74 74),Z6291,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3092,Z6998,Z3092,Z3092⟩,⟨Z3873,Z7760,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4468,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1508,Z5660,Z1508,Z1508⟩,⟨Z2378,Z6571,Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R Z7166 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4797 u86 86),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u36 Z1827 36),Z5955,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2636 113),Z6722,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7583,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z768 15),(R Z5086 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2109,(R Z6120 u74 74),Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6874,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3729,Z7692,Z3729,Z3729⟩⟩,⟨⟨(R u24 Z1184 24),(R Z5360 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2223,Z6410,Z2223,Z2223⟩,⟨(R u63 Z3125 63),Z7028,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3980,(R Z7789 u118 118),Z3980,Z3980⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29990 ok29990)
