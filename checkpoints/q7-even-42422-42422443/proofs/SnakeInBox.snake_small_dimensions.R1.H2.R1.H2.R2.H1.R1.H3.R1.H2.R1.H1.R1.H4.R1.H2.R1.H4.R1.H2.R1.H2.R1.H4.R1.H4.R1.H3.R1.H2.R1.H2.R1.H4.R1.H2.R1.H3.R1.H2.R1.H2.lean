import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s24232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859855032410) (lf 57349) (lf 57349)) (node (lf 6509830161) (lf 1008901985317683246) (lf 6509830161) (lf 6509830161)) (node (lf 1810573) (lf 1004410480989077554) (lf 1810573) (lf 1810573)) (node (lf 14020102025499227619388) (lf 1098971775352045610) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10268844169) (lf 1117012567442522202) (lf 10268844169) (lf 10268844169)) (node (lf 3154468879) (lf 7896134305132256542774) (lf 3154468879) (lf 3154468879)) (node (lf 1108007568553951382) (lf 127558314950736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3359007) (lf 107758045757508) (lf 3359007) (lf 3359007))) (node (node (lf 1204243) (lf 864770300809052176) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 119855089844314) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 7231952416195958210572) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178833)) (node (node (lf 10537361547) (lf 8043708241229526974488) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 828743701672427540) (lf 1581247) (lf 1581247)) (node (lf 16443662515) (lf 846777889042399268) (lf 16443662515) (lf 16443662515)) (lf 878301992559493136))) (node (node (node (lf 1204363) (lf 1116999921649516590) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 981890283158061120) (lf 417827) (lf 417827)) (node (lf 53331750412305) (lf 891820484734795844) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056431) (lf 882806687403638840) (lf 2056431) (lf 2056431))) (node (node (lf 9887580933094851559428) (lf 6715299469142098378768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 167130062766096) (lf 981886980865081402) (lf 167130062766096) (lf 167130062766096)) (node (lf 51133398212635) (lf 127558314950744) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309867) (lf 1098987168514834502) (lf 3309867) (lf 3309867))) (node (node (lf 86321931657363) (lf 1008885488885170192) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297241) (lf 909832137216704520) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852597349) (lf 8560280119092047478796) (lf 7852597349) (lf 7852597349)) (lf 3490139)) (node (node (lf 85837127663781805736280084) (lf 783718704608559132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 122605479329812) (lf 614467) (lf 614467)) (node (lf 7986667575) (lf 1044942872669356068) (lf 7986667575) (lf 7986667575)) (lf 734172511369134104))) (node (node (node (lf 10000343173) (lf 102265521045562) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 1117015864165466208) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970752647314) (lf 1044942872669577284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8658034753) (lf 1044936275599753272) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286285) (lf 702640715028725776) (lf 1286285) (lf 1286285)) (node (lf 133603213598867) (lf 8265123235300205346880) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555816989) (lf 8559919828922833928200) (lf 53332555816989) (lf 53332555816989)) (lf 3326265)) (node (node (lf 12282159251) (lf 819747501359153176) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 105012755988492) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040911015) (lf 7231970434992514236436) (lf 16040911015) (lf 16040911015)) (lf 3375473)) (node (node (lf 8117414157133615890572) (lf 819740901605031964) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 122609103093796) (lf 13893165191) (lf 13893165191)) (node (lf 70926621024345) (lf 8117333095634495160358) (lf 70926621024345) (lf 70926621024345)) (lf 107212585173016))) (node (node (node (lf 13355901063) (lf 1008919579315667022) (lf 13355901063) (lf 13355901063)) (node (lf 127555698237576) (lf 8265105211006091182126) (lf 127555698237576) (lf 127555698237576)) (node (lf 5973254165) (lf 1004418179181199434) (lf 5973254165) (lf 5973254165)) (node (lf 3227913) (lf 1044938474622943292) (lf 3227913) (lf 3227913))) (node (node (lf 1140973581) (lf 783705507516235792) (lf 1140973581) (lf 1140973581)) (node (lf 134153036513428) (lf 981897976786665550) (lf 134153036513428) (lf 134153036513428)) (node (lf 778327) (lf 1044909887320621064) (lf 778327) (lf 778327)) (lf 3293509)) (node (node (lf 84628054252200188107210760) (lf 7600878297068635340824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 945832893937762316) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584211023) (lf 9002956945263654748180) (lf 7584211023) (lf 7584211023)) (lf 3506557)) (node (node (lf 1826971) (lf 8043744272225569259548) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 909832139229970470) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153058410315284664) (lf 6936777505910978658346) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008895937198424092)))) (node (node (node (node (lf 548869) (lf 13087604848) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 864791195288076342) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139599) (lf 1004410481391730744) (lf 44535523139599) (lf 44535523139599)) (node (lf 14020102025498824769596) (lf 9003001993354556440618) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1138699) (lf 123158389456992) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 1008906379606097974) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901719) (lf 122609640079442) (lf 8120901719) (lf 8120901719)) (node (lf 3178789) (lf 945863679793578052) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 8043708236831480463376) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 136347764326512) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 7231970430594467725324) (lf 942181) (lf 942181)) (lf 3342673)) (node (node (lf 14698111123) (lf 8043744270026546003992) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 882786897200971796) (lf 1581121) (lf 1581121)) (node (lf 16846315699) (lf 990893079265738788) (lf 16846315699) (lf 16846315699)) (lf 878307490117713936))) (node (node (node (lf 7158066364012550996100) (lf 927848737836482614) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 160531180961796) (lf 105564391571520) (lf 160531180961796) (lf 160531180961796)) (node (lf 1513262256791076880) (lf 1004413780731969604) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023647) (lf 8560172056890246201400) (lf 2023647) (lf 2023647))) (node (node (lf 1206980094170578948) (lf 8264825971336519286800) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466419) (lf 102262903799866) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1044956066809110620) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309873) (lf 115454627168336) (lf 3309873) (lf 3309873))) (node (node (lf 10537345173) (lf 79173159616528) (lf 10537345173) (lf 10537345173)) (node (lf 12416524441) (lf 1004418174752014344) (lf 12416524441) (lf 12416524441)) (node (lf 7852564517) (lf 81369766330388) (lf 7852564517) (lf 7852564517)) (lf 3440993)) (node (node (lf 86322065875085) (lf 927833892684677148) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 1098959680724262932) (lf 1663171) (lf 1663171)) (node (lf 16712130743) (lf 115454224498724) (lf 16712130743) (lf 16712130743)) (lf 783715955561054232))) (node (node (node (lf 882786900221427845) (lf 963877535526600768) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486285992611741450374) (lf 136350717149304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852466259) (lf 1099000917779185732) (lf 7852466259) (lf 7852466259)) (node (lf 17249018081) (lf 7453367414664683094076) (lf 17249018081) (lf 17249018081))) (node (node (lf 5301985295) (lf 864783497096069136) (lf 5301985295) (lf 5301985295)) (node (lf 16443187379) (lf 1008911877969543232) (lf 16443187379) (lf 16443187379)) (node (lf 8389402717) (lf 74772696563720) (lf 8389402717) (lf 8389402717)) (lf 3522875)) (node (node (lf 14429905047) (lf 1008898685709058072) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 860280996711710732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 882786896194338836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619)) (node (node (lf 221207) (lf 8264979100320919928860) (lf 221207) (lf 221207)) (node (lf 15637995717) (lf 122609640030244) (lf 15637995717) (lf 15637995717)) (node (lf 113643749955258445950943288) (lf 7231952430489609371686) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107212585271320))) (node (node (node (lf 9739988966106397196292) (lf 113260637421646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 9150593962542034059310) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852498965) (lf 990902975072010314) (lf 7852498965) (lf 7852498965)) (node (lf 3244301) (lf 8560235109484052758588) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 8264961079325340647440) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796951) (lf 113258020077646) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827031) (lf 9003056017858387312648) (lf 1827031) (lf 1827031)) (lf 3227975)) (node (node (lf 101715631349897) (lf 7084387477402337886232) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187741) (lf 122604942458892) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911023) (lf 8560280123490093989908) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 1564815) (lf 981870488190664732) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 1004423674323501094) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056315) (lf 828755795293700138) (lf 2056315) (lf 2056315)) (lf 1116982328255512604)))) (node (node (node (node (lf 1106053) (lf 837765199141748782) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 1116992774421282870) (lf 15100813465) (lf 15100813465)) (node (lf 113813078204559) (lf 122607895248952) (lf 113813078204559) (lf 113813078204559)) (node (lf 974943) (lf 882803389405626418) (lf 974943) (lf 974943))) (node (node (lf 11476770955) (lf 136352529055856) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 7600923351756606799930) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882073) (lf 1098993770618060882) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309861) (lf 990899676335767620) (lf 3309861) (lf 3309861))) (node (node (lf 14161207443) (lf 927820696397660176) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732695606) (lf 122604673597448) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942187) (lf 882782498684698636) (lf 942187) (lf 942187)) (lf 3359063)) (node (node (lf 8043618171440365453450) (lf 963853891463200792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 869299194305118368) (lf 1004411578487455764) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389566579) (lf 891816085010481188) (lf 8389566579) (lf 8389566579)) (lf 981891930814890000))) (node (node (node (lf 4630585349) (lf 1116999922186387510) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 113260972867662) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 945863680263340100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445859000902036996286) (lf 909828285704781880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537246859) (lf 756690508969115664) (lf 10537246859) (lf 10537246859)) (node (lf 11289920815357025861650) (lf 8265069192104676802624) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675210) (lf 1099005860212703327) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227955) (lf 1044956066809086032) (lf 3227955) (lf 3227955))) (node (node (lf 1237015) (lf 6715317487938654404632) (lf 1237015) (lf 1237015)) (node (lf 136902151184553) (lf 990866691188293640) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047274567) (lf 7231871355800711905300) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 121506840682645) (lf 1116985077034582044) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613957) (lf 122606955348004) (lf 1613957) (lf 1613957)) (node (lf 16577781943) (lf 134148203872292) (lf 16577781943) (lf 16577781943)) (lf 864780748853870616))) (node (node (node (lf 4765048839) (lf 1008913531800387648) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 7084387489496965791790) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241804309) (lf 122608834773062) (lf 6241804309) (lf 6241804309)) (node (lf 3162371) (lf 8117450201319434911804) (lf 3162371) (lf 3162371))) (node (node (lf 13892722831) (lf 92368641327120) (lf 13892722831) (lf 13892722831)) (node (lf 12685090965) (lf 8043744299713359953998) (lf 12685090965) (lf 12685090965)) (node (lf 15101305051) (lf 828737103596027912) (lf 15101305051) (lf 15101305051)) (lf 3408193)) (node (node (lf 48932092846103) (lf 6715398552731947221016) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150620029098) (lf 882782499154460684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1621361843598311524) (lf 8560172037099036901396) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506553)) (node (node (lf 1319067) (lf 7896071240443822080028) (lf 1319067) (lf 1319067)) (node (lf 15570878660) (lf 14965997604) (lf 15570878660) (lf 15570878660)) (node (lf 136905775554793) (lf 7748479278952925855782) (lf 136905775554793) (lf 136905775554793)) (lf 878301993364799516))) (node (node (node (lf 9731907719) (lf 1008923977362178134) (lf 9731907719) (lf 9731907719)) (node (lf 837765199679471754) (lf 837769593765707830) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 65426915254343) (lf 1099000918181838922) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293461) (lf 1098981670956761148) (lf 3293461) (lf 3293461))) (node (node (lf 79724190736521) (lf 8264979093723850162192) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 981902374833176662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537232) (lf 8559955859918876213260) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3195211)) (node (node (lf 828746454143238280) (lf 7600923333064909127704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 1044957718492545036) (lf 1581245) (lf 1581245)) (node (lf 8657969233) (lf 1044926379994693668) (lf 8657969233) (lf 8657969233)) (lf 878285499884830736)) (node (node (lf 2214830105) (lf 1116978477548830748) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 860290894329774122) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255135803) (lf 7231970447087142141994) (lf 8255135803) (lf 8255135803)) (lf 95668787241006)))) (node (node (node (node (lf 1597573) (lf 1008913530592428078) (lf 1597573) (lf 1597573)) (node (lf 8265006124671490523280) (lf 102265856589882) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1071978770998050958) (lf 105015977574460) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2105583) (lf 7748479288848530505784) (lf 2105583) (lf 2105583))) (node (node (lf 13624369291) (lf 136352529088632) (lf 13624369291) (lf 13624369291)) (node (lf 4362461201) (lf 8265069188806141919290) (lf 4362461201) (lf 4362461201)) (node (lf 66526963769369) (lf 120952655151192) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 9003002007648207601732) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 963849493416689680) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 882810539452432392) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 990868890010124300) (lf 1892515) (lf 1892515)) (lf 3539287)) (node (node (lf 51129237020685) (lf 9150593950447406153752) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 122605479264276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16645005554) (lf 1044938474622779428) (lf 16645005554) (lf 16645005554)) (lf 107212048302096))) (node (node (node (lf 2483200005) (lf 878307492936286266) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 117659019378774) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361344659) (lf 122608700555332) (lf 133605361344659) (lf 133605361344659)) (node (lf 8658067553) (lf 945857082723811384) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537279629) (lf 7600761199080276983824) (lf 10537279629) (lf 10537279629)) (node (lf 12550824083) (lf 8043744292016778559552) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 6789032397843495747592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424567) (lf 1098993765584666706) (lf 3424567) (lf 3424567))) (node (node (lf 10268893331) (lf 702645112269930520) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1098953083654496264) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 8560054943508725055508) (lf 16577798375) (lf 16577798375)) (lf 3211625)) (node (node (lf 8117288054694580748428) (lf 783712104586002460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 107764957872164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528440295481) (lf 127550328864804) (lf 66528440295481) (lf 66528440295481)) (lf 963877532842246168))) (node (node (node (lf 13355786375) (lf 105564056027200) (lf 13355786375) (lf 13355786375)) (node (lf 127555698237606) (lf 864786793483468846) (lf 127555698237606) (lf 127555698237606)) (node (lf 6241853509) (lf 1098987168514957382) (lf 6241853509) (lf 6241853509)) (node (lf 3293443) (lf 909830484728037436) (lf 3293443) (lf 3293443))) (node (node (lf 13892706439) (lf 6862972500923845558288) (lf 13892706439) (lf 13892706439)) (node (lf 103366442500244) (lf 963883578277150798) (lf 103366442500244) (lf 103366442500244)) (node (lf 123160135155868) (lf 882780299661443080) (lf 123160135155868) (lf 123160135155868)) (lf 3547567)) (node (node (lf 48932092846089) (lf 783709905562746904) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 909832137485139980) (lf 1548349) (lf 1548349)) (node (lf 16712016041) (lf 1044916484390387732) (lf 16712016041) (lf 16712016041)) (lf 3375485)) (node (node (lf 1826977) (lf 7896134290838605381660) (lf 1826977) (lf 1826977)) (node (lf 15570878600) (lf 134148203995172) (lf 15570878600) (lf 15570878600)) (node (lf 141303956283577) (lf 8560172046994641551398) (lf 141303956283577) (lf 141303956283577)) (lf 927831143905607708))) (node (node (node (lf 9731907717) (lf 117660831416406) (lf 9731907717) (lf 9731907717)) (node (lf 1548429) (lf 8265006136212335362102) (lf 1548429) (lf 1548429)) (node (lf 135804116164807) (lf 14965997648) (lf 135804116164807) (lf 135804116164807)) (node (lf 3375389) (lf 909834882237677636) (lf 3375389) (lf 3375389))) (node (node (lf 79724123619464) (lf 7600923328666862616592) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 1117010363386036310) (lf 135801968418983) (lf 135801968418983)) (node (lf 141302345474209) (lf 1044912086343516172) (lf 141302345474209) (lf 141302345474209)) (lf 3342667)) (node (node (lf 3959660571) (lf 864774698855563288) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 122605478903828) (lf 532543) (lf 532543)) (node (lf 7718199347) (lf 990885382684229668) (lf 7718199347) (lf 7718199347)) (lf 107213659176976)) (node (node (lf 2214797329) (lf 837765199477293102) (lf 2214797329) (lf 2214797329)) (node (lf 1663117) (lf 105014769680426) (lf 1663117) (lf 1663117)) (node (lf 138004951417018) (lf 882798991359115306) (lf 138004951417018) (lf 138004951417018)) (lf 105564391891008))))) (node (node (node (node (node (lf 90117) (lf 123156577935456) (lf 90117) (lf 90117)) (node (lf 6510092321) (lf 95668786823214) (lf 6510092321) (lf 6510092321)) (node (lf 120959836651660) (lf 105015306551346) (lf 120959836651660) (lf 120959836651660)) (node (lf 114852675792889672658288700) (lf 990885382684606506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11342585993) (lf 119857707188314) (lf 11342585993) (lf 11342585993)) (node (lf 3154436111) (lf 8265069186607118663734) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553853078) (lf 134155384815696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3440927) (lf 990899676335702084) (lf 3440927) (lf 3440927))) (node (node (lf 3422724115) (lf 9150449830861283524624) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1117012562677792858) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668512) (lf 828739302619283468) (lf 140752589668512) (lf 140752589668512)) (lf 3211601)) (node (node (lf 12550643867) (lf 8265069170114444247064) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 1004403881905946644) (lf 1564859) (lf 1564859)) (node (lf 16577880275) (lf 882806686598234148) (lf 16577880275) (lf 16577880275)) (lf 837759150552727568))) (node (node (node (lf 1597579) (lf 95668451377198) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 1008911880922333248) (lf 1368227) (lf 1368227)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056415) (lf 7748515317645549535288) (lf 2056415) (lf 2056415))) (node (node (lf 9887580933094851559428) (lf 7084234350616960499728) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 167133284139054) (lf 1008908578629353530) (lf 167133284139054) (lf 167133284139054)) (node (lf 50033349713947) (lf 134153237332056) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 8117513257211776352326) (lf 3178801) (lf 3178801))) (node (node (lf 10268876947) (lf 9150593946049359642640) (lf 10268876947) (lf 10268876947)) (node (lf 12953526441) (lf 105012487913480) (lf 12953526441) (lf 12953526441)) (node (lf 7047258181) (lf 9003001976861882023948) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 819747501627588636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 1004423673115541524) (lf 680003) (lf 680003)) (node (lf 16712130803) (lf 108857557303332) (lf 16712130803) (lf 16712130803)) (lf 878287699444989976))) (node (node (node (lf 13221568645) (lf 102265521143866) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 123156577615968) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 1044957722250641476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8657969249) (lf 1098979471933505592) (lf 8657969249) (lf 8657969249))) (node (node (lf 1171471) (lf 783718703803252752) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 981890279399964736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369947) (lf 666607514057605128) (lf 8389369947) (lf 8389369947)) (lf 3359035)) (node (node (lf 14429642899) (lf 864783497632940056) (lf 14429642899) (lf 14429642899)) (node (lf 67624059232299) (lf 122604942032908) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781959) (lf 846758099175309332) (lf 16577781959) (lf 16577781959)) (lf 3441009)) (node (node (lf 270363) (lf 9150404801462079504412) (lf 270363) (lf 270363)) (node (lf 15503909063) (lf 12818448420) (lf 15503909063) (lf 15503909063)) (node (lf 70926621024313) (lf 6936777503711955402790) (lf 70926621024313) (lf 70926621024313)) (lf 1116982327987077144))) (node (node (node (lf 13356032135) (lf 113260637323342) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 963865985285799982) (lf 1400875) (lf 1400875)) (node (lf 7852466197) (lf 111063492919370) (lf 7852466197) (lf 7852466197)) (node (lf 3293449) (lf 1098981670956695612) (lf 3293449) (lf 3293449))) (node (node (lf 5435957263) (lf 9150368766067990708240) (lf 5435957263) (lf 5435957263)) (node (lf 134153036562580) (lf 9150593980134220103758) (lf 134153036562580) (lf 134153036562580)) (node (lf 778319) (lf 1098953083654373384) (lf 778319) (lf 778319)) (lf 3342661)) (node (node (lf 84628054252200188107194376) (lf 8043600154838469885976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1423205656064114716) (lf 1004418175020449804) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7584210991) (lf 990873288056700948) (lf 7584210991) (lf 7584210991)) (lf 3539325)) (node (node (lf 1237135) (lf 8265105201110486532124) (lf 1237135) (lf 1237135)) (node (lf 58829174300683) (lf 105014501179430) (lf 58829174300683) (lf 58829174300683)) (node (lf 1121531563521933496) (lf 8117369126630537445418) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1008913529384468508)))) (node (node (node (node (lf 155655) (lf 136350717468792) (lf 155655) (lf 155655)) (node (lf 15100813469) (lf 927841590071377974) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929465358) (lf 105015709139000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1056863) (lf 7231952437086679138354) (lf 1056863) (lf 1056863))) (node (node (lf 2885787659) (lf 1117015863829921888) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 9150593966940080570422) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973401625) (lf 1004423677276291154) (lf 5973401625) (lf 5973401625)) (node (lf 3195173) (lf 8117513256112264724548) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 8265069165716397735952) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 860264503768612872) (lf 66524279136281) (lf 66524279136281)) (node (lf 827459) (lf 846753701128798220) (lf 827459) (lf 827459)) (lf 3162451)) (node (node (lf 12550627467) (lf 8265105198911463276568) (lf 12550627467) (lf 12550627467)) (node (lf 4362575929) (lf 1004410478975811604) (lf 4362575929) (lf 4362575929)) (node (lf 16309182643) (lf 1044936275599491108) (lf 16309182643) (lf 16309182643)) (lf 927831143100301328))) (node (node (node (lf 872488965) (lf 1008913531129298998) (lf 872488965) (lf 872488965)) (node (lf 160535408844834) (lf 963883581229940814) (lf 160535408844834) (lf 160535408844834)) (node (lf 1513271052884099088) (lf 107764957970500) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023615) (lf 9002893914660080746552) (lf 2023615) (lf 2023615))) (node (node (lf 1206980094371930116) (lf 684626315713904656) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11289668611578869858322) (lf 1116994970491748410) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139091) (lf 1044957723861254236) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326257) (lf 120952453791824) (lf 3326257) (lf 3326257))) (node (node (lf 10268876933) (lf 1116971880747565072) (lf 10268876933) (lf 10268876933)) (node (lf 16711622825) (lf 105012487979016) (lf 16711622825) (lf 16711622825)) (node (lf 6778560549) (lf 990873288056274964) (lf 6778560549) (lf 6778560549)) (lf 3473761)) (node (node (lf 121506572230805) (lf 981877088213221404) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 1099000914557960212) (lf 1728707) (lf 1728707)) (node (lf 16577880279) (lf 5906235428) (lf 16577880279) (lf 16577880279)) (lf 819744752580083736))) (node (node (node (lf 1105927) (lf 981890282822516800) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 6863008546213539004462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973368853) (lf 108864469598278) (lf 5973368853) (lf 5973368853)) (node (lf 17249018049) (lf 882808886426894396) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731956875) (lf 927833891879370768) (lf 9731956875) (lf 9731956875)) (node (lf 12685041813) (lf 1116998268758130752) (lf 12685041813) (lf 12685041813)) (node (lf 6510321693) (lf 1044909887320260616) (lf 6510321693) (lf 6510321693)) (lf 3277117)) (node (node (lf 7896026202252887867526) (lf 92369178198040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 860290892316508172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 7748515297854340235284) (lf 1908841) (lf 1908841)) (lf 3375481)) (node (node (lf 778267) (lf 837755300114546716) (lf 778267) (lf 778267)) (node (lf 13356277897) (lf 5906096164) (lf 13356277897) (lf 13356277897)) (node (lf 113643749955258445950812216) (lf 828753596807315494) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107213659275292))) (node (node (node (lf 1188959098322862084) (lf 113262784905294) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550791339) (lf 1116988373153480750) (lf 12550791339) (lf 12550791339)) (node (lf 7852302357) (lf 1004423676739420234) (lf 7852302357) (lf 7852302357)) (node (lf 3293453) (lf 9002956967253887303740) (lf 3293453) (lf 3293453))) (node (node (lf 5435957257) (lf 819734304535265296) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508531) (lf 8265123247394833252438) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827023) (lf 666609713080860684) (lf 1827023) (lf 1827023)) (lf 3293511)) (node (node (lf 6789122479188201341064) (lf 7896044216647034552344) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548475) (lf 990868890211549196) (lf 1548475) (lf 1548475)) (node (lf 16040714415) (lf 846767993437601828) (lf 16040714415) (lf 16040714415)) (lf 3441023)) (node (node (lf 1826959) (lf 981870488995971100) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 1044957720237375526) (lf 14698537163) (lf 14698537163)) (node (lf 8389615731) (lf 828755795830571050) (lf 8389615731) (lf 8389615731)) (lf 1116999920441557020)))) (node (node (node (node (lf 1138821) (lf 864786796906020910) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 100066833432630) (lf 12953329809) (lf 12953329809)) (node (lf 131405532684431) (lf 882810542942093372) (lf 131405532684431) (lf 131405532684431)) (node (lf 115457138689183988937637950) (lf 8560172053591711318066) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624254603) (lf 10939760752) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 8265006138411358617658) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967257) (lf 1098993765584724050) (lf 8120967257) (lf 8120967257)) (node (lf 3326245) (lf 1044942872669519940) (lf 3326245) (lf 3326245))) (node (node (lf 14161240211) (lf 8265105194513416765456) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 860280996443275272) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 8560172032700990390284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408215)) (node (node (lf 1286173) (lf 8265123213309972791320) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 909808494965243924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389599349) (lf 909830483788398628) (lf 8389599349) (lf 8389599349)) (lf 1008895936393117712))) (node (node (node (lf 1409392645) (lf 100066497888310) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1117005968560816206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605361377491) (lf 1004418178778546244) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105473) (lf 101160975990840) (lf 2105473) (lf 2105473))) (node (node (lf 1155211) (lf 6420169578360718196752) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 927847083871420480) (lf 12550856883) (lf 12550856883)) (node (lf 8191345281055680184474) (lf 1099005867393450088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277107) (lf 1098999263142838352) (lf 3277107) (lf 3277107))) (node (node (lf 3691192343) (lf 6862891440528599253016) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 1004423672310235144) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047274535) (lf 747678907372978196) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 121506572181645) (lf 92369446731804) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 105015306240036) (lf 1630279) (lf 1630279)) (node (lf 16577650871) (lf 115454627168292) (lf 16577650871) (lf 16577650871)) (lf 878307490654584856))) (node (node (node (lf 9597689991) (lf 105564055928896) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 7600923345159537033262) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852417093) (lf 990900776048754758) (lf 7852417093) (lf 7852417093)) (node (lf 3187075) (lf 8560172059089269456956) (lf 3187075) (lf 3187075))) (node (node (lf 11745222795) (lf 1116985076229275664) (lf 11745222795) (lf 11745222795)) (node (lf 16443220153) (lf 8265105228598277226574) (lf 16443220153) (lf 16443220153)) (node (lf 123709890977949) (lf 828737104132898824) (lf 123709890977949) (lf 123709890977949)) (lf 3440961)) (node (node (lf 31337759285257) (lf 7084333434206809341976) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 1004410478438940684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1621361844068098150) (lf 9002893894868871446548) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3539321)) (node (node (lf 1319063) (lf 8265006121918684200988) (lf 1319063) (lf 1319063)) (node (lf 13289160840) (lf 122610311200804) (lf 13289160840) (lf 13289160840)) (node (lf 136905775554745) (lf 846767995316830246) (lf 136905775554745) (lf 136905775554745)) (lf 837759151358033948))) (node (node (node (lf 92919001325703) (lf 117658683834454) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684976269) (lf 837769594571014198) (lf 12684976269) (lf 12684976269)) (node (lf 65426781003847) (lf 115461539381328) (lf 65426781003847) (lf 65426781003847)) (node (lf 3375385) (lf 8560280145480326545468) (lf 3375385) (lf 3375385))) (node (node (lf 88520417976457) (lf 837748703044780048) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 1008923971792142422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095537184) (lf 846753699786424332) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244363)) (node (node (lf 828750302635278472) (lf 7896071238244798824472) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559197) (lf 1098955282677751820) (lf 12953559197) (lf 12953559197)) (node (lf 13577380161132323209296) (lf 846770192460890148) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 734172510832263184)) (node (node (lf 2214830097) (lf 85770229383196) (lf 2214830097) (lf 2214830097)) (node (lf 14832722117) (lf 882810541734133802) (lf 14832722117) (lf 14832722117)) (node (lf 16846315739) (lf 7305757423382114566186) (lf 16846315739) (lf 16846315739)) (lf 107214062026798)))) (node (node (node (node (lf 1138823) (lf 95668451278894) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 102265856688186) (lf 303139) (lf 303139)) (node (lf 1071978770998018190) (lf 103360469008444) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2105567) (lf 846777890921480248) (lf 2105567) (lf 2105567))) (node (node (lf 13624500363) (lf 5756068777307456864272) (lf 13624500363) (lf 13624500363)) (node (lf 7583834159) (lf 927843786141843514) (lf 7583834159) (lf 7583834159)) (node (lf 12691900407449987498008) (lf 122610311200856) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162411) (lf 9003056050843736145988) (lf 3162411) (lf 3162411))) (node (node (lf 15944596496403) (lf 8265123208911926280208) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719529) (lf 882780300131205128) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990851) (lf 1098955282677628940) (lf 1990851) (lf 1990851)) (lf 3277145)) (node (node (lf 51131384569877) (lf 1116976278525575192) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 945837291984273428) (lf 1597507) (lf 1597507)) (node (lf 2023543) (lf 1098981670956531748) (lf 2023543) (lf 2023543)) (lf 1116999919636250640))) (node (node (node (lf 4630683653) (lf 927848738104918074) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 1117010366607327318) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970954113218) (lf 990899676537126980) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8658067521) (lf 8117513249515194957880) (lf 8658067521) (lf 8658067521))) (node (node (lf 1187981) (lf 8264843985735028801552) (lf 1187981) (lf 1187981)) (node (lf 16308986035) (lf 8265105220901695832128) (lf 16308986035) (lf 16308986035)) (node (lf 1810525) (lf 6936606350433440595976) (lf 1810525) (lf 1810525)) (node (lf 3506487) (lf 9003002015344788996178) (lf 3506487) (lf 3506487))) (node (node (lf 10268893319) (lf 9150287705672744402968) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 1099000913752653832) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 7231952420594004721684) (lf 15638257863) (lf 15638257863)) (lf 3309929)) (node (node (lf 8117414157133615939732) (lf 783712105391308828) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 122608700391460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528306077785) (lf 134148203937828) (lf 66528306077785) (lf 66528306077785)) (lf 1008895936929988632))) (node (node (node (lf 11208351879) (lf 107215269625920) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580040) (lf 9150449847353957941294) (lf 127554691580040) (lf 127554691580040)) (node (lf 7852499033) (lf 1099000917913403462) (lf 7852499033) (lf 7852499033)) (node (lf 3318163) (lf 945859281344397372) (lf 3318163) (lf 3318163))) (node (node (lf 13892968591) (lf 7084333429808762830864) (lf 13892968591) (lf 13892968591)) (node (lf 134153036562610) (lf 8265123242996786741326) (lf 134153036562610) (lf 134153036562610)) (node (lf 1826911) (lf 8560199052099731406856) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 84628054144109948558278664) (lf 9150368770466037219352) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222026781) (lf 1004413776973873164) (lf 35738222026781) (lf 35738222026781)) (node (lf 136355080093864) (lf 1098959680724140052) (lf 136355080093864) (lf 136355080093864)) (lf 3391869)) (node (node (lf 1269911) (lf 8043708243428550230044) (lf 1269911) (lf 1269911)) (node (lf 15570862216) (lf 134155384815652) (lf 15570862216) (lf 15570862216)) (node (lf 136905641238713) (lf 8117477210822571278374) (lf 136905641238713) (lf 136905641238713)) (lf 927848736091652124))) (node (node (node (lf 10268778629) (lf 1008926174237950042) (lf 10268778629) (lf 10268778629)) (node (lf 12617859212) (lf 864791191529979958) (lf 12617859212) (lf 12617859212)) (node (lf 118211661586583) (lf 120959097602128) (lf 118211661586583) (lf 118211661586583)) (node (lf 3391773) (lf 909834882774548548) (lf 3391773) (lf 3391773))) (node (node (lf 87970662170764) (lf 7896071233846752313360) (lf 87970662170764) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 1008926170815397978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668572) (lf 1098955282677268492) (lf 140752589668572) (lf 140752589668572)) (lf 3359055)) (node (node (lf 6107144219) (lf 9150449835259330035736) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 1004393986301149204) (lf 516155) (lf 516155)) (node (lf 16577896691) (lf 97861903990820) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312)) (node (node (lf 4362346521) (lf 864786797241565230) (lf 4362346521) (lf 4362346521)) (node (lf 1810629) (lf 1004423674591936554) (lf 1810629) (lf 1810629)) (node (lf 68727732084829) (lf 8560172049193664806954) (lf 68727732084829) (lf 68727732084829)) (lf 107215269986368))))) (node (node (node (node (node (lf 155653) (lf 123158389915744) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 1116988376374771758) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 1004423675128807474) (lf 1695823) (lf 1695823)) (node (lf 14020102025499227422780) (lf 1098971775352111146) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11342651529) (lf 119859854671962) (lf 11342651529) (lf 11342651529)) (node (lf 7449468967) (lf 9150512902146787754038) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 115461539430482) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490079) (lf 1044942872669454404) (lf 3490079) (lf 3490079))) (node (node (lf 5570207763) (lf 864770301614358544) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1117015860944175200) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 828739303156154380) (lf 843877) (lf 843877)) (lf 3244369)) (node (node (lf 14698127515) (lf 9150512885654113337368) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 1004406080929234964) (lf 1564855) (lf 1564855)) (node (lf 16577880243) (lf 101160438923300) (lf 16577880243) (lf 16577880243)) (lf 878304191582781456))) (node (node (node (lf 1335443) (lf 878304194132918326) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 105564391473216) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 909834889686761540) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056383) (lf 882806687940509752) (lf 2056383) (lf 2056383))) (node (node (lf 1206973497100812292) (lf 7600743184681767469072) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 167133283991568) (lf 1008908579434659898) (lf 167133283991568) (lf 167133283991568)) (node (lf 104576584825608357357961242) (lf 134148203995224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211569) (lf 111056580640842) (lf 3211569) (lf 3211569))) (node (node (lf 10537312403) (lf 1008885489690476560) (lf 10537312403) (lf 10537312403)) (node (lf 12953526425) (lf 945860934235734024) (lf 12953526425) (lf 12953526425)) (node (lf 7047258149) (lf 846758097832935444) (lf 7047258149) (lf 7047258149)) (lf 3375457)) (node (node (lf 85837127663780156267462668) (lf 837761900137103388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 1044916484390510612) (lf 1614019) (lf 1614019)) (node (lf 16712130791) (lf 111056043720740) (lf 16712130791) (lf 16712130791)) (lf 92369916723224))) (node (node (node (lf 10000375941) (lf 107214866972730) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 136350717116528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241853523) (lf 1098986074036666436) (lf 6241853523) (lf 6241853523)) (node (lf 8657969217) (lf 9003002001051137835064) (lf 8657969217) (lf 8657969217))) (node (node (lf 3154255887) (lf 819747500822282256) (lf 3154255887) (lf 3154255887)) (node (lf 12685090995) (lf 1008911877164236864) (lf 12685090995) (lf 12685090995)) (node (lf 6241869853) (lf 846751500763168776) (lf 6241869853) (lf 6241869853)) (lf 3391803)) (node (node (lf 12282159239) (lf 927833892416241688) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 860278797688422412) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 846758099712180244) (lf 16577781927) (lf 16577781927)) (lf 3457393)) (node (node (lf 270359) (lf 819740902410338332) (lf 270359) (lf 270359)) (node (lf 14430036103) (lf 14965932068) (lf 14430036103) (lf 14430036103)) (node (lf 66527500640313) (lf 8117369124431514189862) (lf 66527500640313) (lf 66527500640313)) (lf 1116999920173121560))) (node (node (node (lf 7305658333200028598407) (lf 113262784806990) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994520702000933650442) (lf 9150548926545760272430) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7852499013) (lf 111057050468426) (lf 7852499013) (lf 7852499013)) (node (lf 3178765) (lf 945859281747066940) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 783705508321542160) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1008919574550937678) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 990866690986934280) (lf 1843423) (lf 1843423)) (lf 3162439)) (node (node (lf 101715094462601) (lf 8264961083723387158552) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559227) (lf 105012756414476) (lf 12953559227) (lf 12953559227)) (node (lf 7449731119) (lf 1044916484390453268) (lf 7449731119) (lf 7449731119)) (lf 3359103)) (node (node (lf 1564823) (lf 963856090486456348) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 1004418176765280294) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153058410315186360) (lf 6936804527508742930474) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 89620667564060)))) (node (node (node (node (lf 155659) (lf 136352529449080) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 1008906383364194358) (lf 10805780625) (lf 10805780625)) (node (lf 100949364644900102929432590) (lf 1004418177973239864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1007735) (lf 846774591849726002) (lf 1007735) (lf 1007735))) (node (node (lf 5033271307) (lf 1117015865977405536) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 1116992771199991862) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 1044950569250971730) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 8560235113882099269700) (lf 3227941) (lf 3227941))) (node (node (lf 12013707411) (lf 927820695592353808) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 860268901815189512) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 846753701665669132) (lf 876647) (lf 876647)) (lf 3227987)) (node (node (lf 14698111115) (lf 963853890657894424) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 891817739512496148) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224480056519836713138) (lf 1098979471933243428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927848735286345744))) (node (node (node (lf 1409359877) (lf 100066497790006) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 981897979739455566) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 122608700489796) (lf 1728595) (lf 1728595)) (node (lf 1958111) (lf 891813886658396216) (lf 1958111) (lf 1958111))) (node (node (lf 86321394720907) (lf 9150269686876188377104) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357227327522) (lf 7896134310629814681664) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733439131) (lf 1098999263142862940) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162419) (lf 127550328864848) (lf 3162419) (lf 3162419))) (node (node (lf 10537312389) (lf 756690509505986584) (lf 10537312389) (lf 10537312389)) (node (lf 16711622809) (lf 74773166751752) (lf 16711622809) (lf 16711622809)) (node (lf 1892455) (lf 1044916484390027284) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 88521223348365) (lf 1008898685977493532) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 105014500835364) (lf 1613893) (lf 1613893)) (node (lf 16577880247) (lf 120952453726244) (lf 16577880247) (lf 16577880247)) (lf 878301993096364056))) (node (node (node (lf 2617319431) (lf 981891934036115520) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 7084369475098456277038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241804357) (lf 1004418178912763974) (lf 6241804357) (lf 6241804357)) (node (lf 17248821441) (lf 7748515319844572790844) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731956871) (lf 963862688898400272) (lf 9731956871) (lf 9731956871)) (node (lf 16443220147) (lf 105561438683200) (lf 16443220147) (lf 16443220147)) (node (lf 68725987057693) (lf 8560054936911655288840) (lf 68725987057693) (lf 68725987057693)) (lf 3350935)) (node (node (lf 1253401) (lf 1116985076766146584) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 846753702135431180) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 882786896731209748) (lf 66528037642341) (lf 66528037642341)) (lf 3424633)) (node (node (lf 778263) (lf 9150422815860589019164) (lf 778263) (lf 778263)) (node (lf 15637995657) (lf 12818513956) (lf 15637995657) (lf 15637995657)) (node (lf 113643749955258445145505848) (lf 7231970444888118886438) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 783715955829489692))) (node (node (node (lf 1188963496369373188) (lf 981902379597906006) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745452171) (lf 95665834033198) (lf 11745452171) (lf 11745452171)) (node (lf 12544308438262711091220) (lf 1044957722653294666) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 3326221) (lf 990895278289256508) (lf 3326221) (lf 3326221))) (node (node (lf 5436088337) (lf 9150404794865009737744) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 981902374027870294) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 666609716033650700) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 720660063086346376) (lf 9150422813661565763608) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685107357) (lf 1004423672578670604) (lf 12685107357) (lf 12685107357)) (node (lf 131407076245678) (lf 91265370996772) (lf 131407076245678) (lf 131407076245678)) (lf 3506559)) (node (node (lf 8191210140627507527822) (lf 1008892085954936860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197963) (lf 1099000915765919782) (lf 13893197963) (lf 13893197963)) (node (lf 8389615707) (lf 8117396148228301717546) (lf 8389615707) (lf 8389615707)) (lf 89620667662364)))) (node (node (node (node (lf 1204357) (lf 878307492130979886) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 864793394311331898) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998051014) (lf 1004410481660166204) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105595) (lf 7231970454783723536440) (lf 2105595) (lf 2105595))) (node (node (lf 11476787339) (lf 13087244400) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 864793390553235514) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288921) (lf 1099000918718709842) (lf 6510288921) (lf 6510288921)) (node (lf 3162407) (lf 1098986069003272260) (lf 3162407) (lf 3162407))) (node (node (lf 14161436819) (lf 963849492611383312) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 860285394489851912) (lf 12416639145) (lf 12416639145)) (node (lf 1990887) (lf 9002893890470824935436) (lf 1990887) (lf 1990887)) (lf 3424599)) (node (node (lf 51131384569883) (lf 9150566928849641881624) (lf 51131384569883) (lf 51131384569883)) (node (lf 9445602264933595545760) (lf 1004413777510744084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389566565) (lf 103359462211620) (lf 8389566565) (lf 8389566565)) (lf 1008913528579162128))) (node (node (node (lf 2483134469) (lf 107214598537270) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 113260972965966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410953375891) (lf 107764958036036) (lf 120410953375891) (lf 120410953375891)) (node (lf 8658067577) (lf 1044936275599687736) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731940485) (lf 6862891436130552741904) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 9150512907644345892928) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 5460866824533992112136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309875) (lf 1099005860212703312) (lf 3309875) (lf 3309875))) (node (node (lf 5838675991) (lf 7084252369413516525592) (lf 5838675991) (lf 5838675991)) (node (lf 136901614182553) (lf 1044957718224109576) (lf 136901614182553) (lf 136901614182553)) (node (lf 6912794663) (lf 747678907909849108) (lf 6912794663) (lf 6912794663)) (lf 3195235)) (node (node (lf 121508719730837) (lf 6862972507520915324956) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504854511682) (lf 105015708942372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2039929) (lf 1044950569250865188) (lf 2039929) (lf 2039929)) (lf 927848735823216664))) (node (node (node (lf 10134560903) (lf 107215269527616) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 7896071250339426730030) (lf 128105521160329) (lf 128105521160329)) (node (lf 5570600981) (lf 1004423676470984774) (lf 5570600981) (lf 5570600981)) (node (lf 3219847) (lf 9002893916859104002108) (lf 3219847) (lf 3219847))) (node (node (lf 13892706443) (lf 92368641425424) (lf 13892706443) (lf 13892706443)) (node (lf 16443187349) (lf 963883577471844430) (lf 16443187349) (lf 16443187349)) (node (lf 14832853149) (lf 7231970428395444469768) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 48929945329673) (lf 7895990173451506008088) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 891817738975625228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712016103) (lf 81369766690836) (lf 16712016103) (lf 16712016103)) (lf 3187075)) (node (node (lf 1319055) (lf 864776897878818844) (lf 1319055) (lf 1319055)) (node (lf 127556637982856) (lf 127556167467044) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905775456441) (lf 882796791798988838) (lf 136905775456441) (lf 136905775456441)) (lf 864780749122306076))) (node (node (node (lf 10268778631) (lf 1117010366271782998) (lf 10268778631) (lf 10268778631)) (node (lf 1548459) (lf 7600923349557583544374) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151126) (lf 122609640030288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424537) (lf 9003002003250161090620) (lf 3424537) (lf 3424537))) (node (node (lf 720655664502898824) (lf 9150422809263519252496) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 9150593984532266614870) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095471648) (lf 76971182948364) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3260747)) (node (node (lf 828750302635262088) (lf 8043645190834743672856) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559197) (lf 1099000914021089292) (lf 12953559197) (lf 12953559197)) (node (lf 1990771) (lf 93463857414180) (lf 1990771) (lf 1990771)) (lf 878287698908119056)) (node (node (lf 4362346525) (lf 1116978477817331740) (lf 4362346525) (lf 4362346525)) (node (lf 1663173) (lf 891817740988891178) (lf 1663173) (lf 1663173)) (node (lf 16846315707) (lf 846770193803214890) (lf 16846315707) (lf 16846315707)) (lf 107214598897718)))) (node (node (node (node (lf 1204359) (lf 107214061568046) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 927847087629516864) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 105015977639996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105535) (lf 8117414170323392626744) (lf 2105535) (lf 2105535))) (node (node (lf 7453250302387237781643) (lf 756688309945827344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583686673) (lf 8043744288718243676218) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278219) (lf 127556167467096) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195179) (lf 108857557385286) (lf 3195179) (lf 3195179))) (node (node (lf 1946361877) (lf 981863891120898064) (lf 1946361877) (lf 1946361877)) (node (lf 136902151184567) (lf 1004410478170505224) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 1044912086343942156) (lf 1990819) (lf 1990819)) (lf 3359067)) (node (node (lf 51131384569869) (lf 83571206127640) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 1004418175557320724) (lf 565315) (lf 565315)) (node (lf 8121147479) (lf 945863679390810148) (lf 8121147479) (lf 8121147479)) (lf 89619862355984))) (node (node (node (lf 4630814725) (lf 981891933633462330) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 1008926174573494362) (lf 100616656707719) (lf 100616656707719)) (node (lf 981902380672499858) (lf 1004423676336767044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8658034801) (lf 9002956965054864048184) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537246853) (lf 702640714223419408) (lf 10537246853) (lf 10537246853)) (node (lf 16308920467) (lf 963875880890449984) (lf 16308920467) (lf 16308920467)) (node (lf 6510321755) (lf 7231754255613330292744) (lf 6510321755) (lf 6510321755)) (node (lf 3211577) (lf 1044956066809086040) (lf 3211577) (lf 3211577))) (node (node (lf 12282175639) (lf 702645113075236888) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487963) (lf 860268902083624972) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638257831) (lf 7748461254658811691028) (lf 15638257831) (lf 15638257831)) (lf 3342697)) (node (node (lf 8117414157133615939724) (lf 7084369465202851627036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430101703) (lf 108864469516324) (lf 14430101703) (lf 14430101703)) (node (lf 66528306077753) (lf 1098999263142838308) (lf 66528306077753) (lf 66528306077753)) (lf 1008913529116033048))) (node (node (node (lf 13355835527) (lf 963883583041880142) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 864786794288775214) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241853461) (lf 111063492853834) (lf 6241853461) (lf 6241853461)) (node (lf 3350935) (lf 103359999246396) (lf 3350935) (lf 3350935))) (node (node (lf 7600842263877932630150) (lf 7895990169053459496976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520901268) (lf 981897975981359182) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 794719) (lf 74772696924168) (lf 794719) (lf 794719)) (lf 3195205)) (node (node (lf 84628054252200188107210772) (lf 6863008534118911098904) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 105012756348940) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 945837291514511380) (lf 7181262891) (lf 7181262891)) (lf 3416479)) (node (node (lf 1269903) (lf 8265069172313467502620) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 882810541465698342) (lf 1663051) (lf 1663051)) (node (lf 141303956185273) (lf 91265371340838) (lf 141303956185273) (lf 141303956185273)) (lf 963877533110681628))) (node (node (node (lf 11342520453) (lf 1008926176385433690) (lf 11342520453) (lf 11342520453)) (node (lf 1433647) (lf 9150449851752004452406) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 122610311200848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3490077) (lf 8560199085085080240196) (lf 3490077) (lf 3490077))) (node (node (lf 87970662170760) (lf 8043645186436697161744) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095008) (lf 747674509863337996) (lf 123709958095008) (lf 123709958095008)) (lf 3457359)) (node (node (lf 6107389979) (lf 864774699660869656) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 1004396185324437524) (lf 516151) (lf 516151)) (node (lf 16846332147) (lf 97862440861732) (lf 16846332147) (lf 16846332147)) (lf 878297594512916496)) (node (node (lf 6509830169) (lf 927837192024866862) (lf 6509830169) (lf 6509830169)) (node (lf 14832672909) (lf 1044940128319766570) (lf 14832672909) (lf 14832672909)) (node (lf 68727329235005) (lf 93464394596394) (lf 68727329235005) (lf 68727329235005)) (lf 113262785265742))))) (node (node (node (node (node (lf 286725) (lf 11275624560) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 95668786921518) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 882810542673657912) (lf 44535523139655) (lf 44535523139655)) (node (lf 14020088513050675216444) (lf 8560280135584721895466) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6198790635083801870468) (lf 123156241973344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218744414351) (lf 8043744286519220420662) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510288983) (lf 115455096979538) (lf 6510288983) (lf 6510288983)) (node (lf 3522847) (lf 1098986069003206724) (lf 3522847) (lf 3522847))) (node (node (lf 5570453523) (lf 7896134284241535614992) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 123153624727648) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 9002839847275296391180) (lf 876645) (lf 876645)) (lf 3293521)) (node (node (lf 12550627475) (lf 927825094444171288) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 882810540257738772) (lf 1564847) (lf 1564847)) (node (lf 16846315731) (lf 101160975794212) (lf 16846315731) (lf 16846315731)) (lf 864780748316999696))) (node (node (node (lf 1597587) (lf 864791194952532022) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 1116998271979421760) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756686) (lf 909834883244310596) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023663) (lf 8117450199120411656248) (lf 2023663) (lf 2023663))) (node (node (lf 1206980094371930122) (lf 7895891089861657165840) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 167133284139024) (lf 1116994970223247418) (lf 167133284139024) (lf 167133284139024)) (node (lf 104576584825608357357895706) (lf 134155384815704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244337) (lf 990902974870650954) (lf 3244337) (lf 3244337))) (node (node (lf 86321931657349) (lf 1116971880479064080) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711688377) (lf 945830694914506760) (lf 16711688377) (lf 16711688377)) (node (lf 7852564549) (lf 81369229459476) (lf 7852564549) (lf 7852564549)) (lf 3408225)) (node (node (lf 85837127663781805736230924) (lf 864783497901375516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 1044957719029415956) (lf 1630403) (lf 1630403)) (node (lf 16712130775) (lf 111056580591652) (lf 16712130775) (lf 16712130775)) (lf 107213659242520))) (node (node (node (lf 13221666949) (lf 927848738507571264) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 11275305072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5973368901) (lf 1098986069003329604) (lf 5973368901) (lf 5973368901)) (node (lf 8657838145) (lf 7305793462074738245692) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301739535) (lf 837761899331797008) (lf 5301739535) (lf 5301739535)) (node (lf 12416606357) (lf 9150593972437638709312) (lf 12416606357) (lf 12416606357)) (node (lf 68725718605853) (lf 74772159692808) (lf 68725718605853) (lf 68725718605853)) (lf 3506491)) (node (node (lf 14429642887) (lf 963862689435271192) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 1004393985764278284) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 9002857866071852417044) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 778273) (lf 7896044218846057807900) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 115461539381284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 113643749955258445950943320) (lf 6936804525309719674918) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 89620399226904))) (node (node (node (lf 1122313) (lf 1117005970372755534) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1008901981559586862) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241689621) (lf 122609103208522) (lf 6241689621) (lf 6241689621)) (node (lf 3195149) (lf 8117513251714218213436) (lf 3195149) (lf 3195149))) (node (node (lf 44531361882121) (lf 7084369458605781860368) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 1117005965339525198) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 9003001974662858768392) (lf 1827035) (lf 1827035)) (lf 3211591)) (node (node (lf 101715094446217) (lf 819738702581776408) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559227) (lf 76972190007308) (lf 12953559227) (lf 12953559227)) (node (lf 16040911055) (lf 1098959680724205588) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 1826967) (lf 8265123215508996046876) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 122606687289382) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153058410180968632) (lf 7231952432688632627242) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 107212853608476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 100066833334326) (lf 12953329817) (lf 12953329817)) (node (lf 131405532717255) (lf 105015709204536) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007711) (lf 882803388868755506) (lf 1007711) (lf 1007711))) (node (node (lf 5033517067) (lf 123158389555296) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 100063880544310) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348761) (lf 1044957723190165586) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260709) (lf 9002956971651933814852) (lf 3260709) (lf 3260709))) (node (node (lf 14161191059) (lf 9150512881256066826256) (lf 14161191059) (lf 14161191059)) (node (lf 1405158271937331224) (lf 1004384089891045384) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942183) (lf 882782498147827724) (lf 942183) (lf 942183)) (lf 3391829)) (node (node (lf 14698373275) (lf 9150548914451132366872) (lf 14698373275) (lf 14698373275)) (node (lf 141300197695649) (lf 891794096455729172) (lf 141300197695649) (lf 141300197695649)) (node (lf 2007157) (lf 882808885621522468) (lf 2007157) (lf 2007157)) (lf 963877532305375248))) (node (node (node (lf 2483101701) (lf 1116992774085738550) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069256880132) (lf 1008919577503727694) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107619411) (lf 945863686705791044) (lf 6107619411) (lf 6107619411)) (node (lf 1958079) (lf 891813887195267128) (lf 1958079) (lf 1958079))) (node (node (lf 9731940491) (lf 684626316519211024) (lf 9731940491) (lf 9731940491)) (node (lf 11289920813158002606098) (lf 8043708263219759530048) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855819) (lf 1099000919389798492) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195187) (lf 134148203937872) (lf 3195187) (lf 3195187))) (node (node (lf 702645114753925252) (lf 6420169582758764707864) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288604825) (lf 122604674023432) (lf 106115288604825) (lf 106115288604825)) (node (lf 7449944167) (lf 1098959680723779604) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 103914654638229) (lf 92369446633500) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459221259480481796) (lf 105014769303588) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781975) (lf 127550328799268) (lf 16577781975) (lf 16577781975)) (lf 878304192119652376))) (node (node (node (lf 4764803079) (lf 1008911880586788928) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 819750797209681966) (lf 101716168335497) (lf 101716168335497)) (node (lf 7852499027) (lf 108858027212870) (lf 7852499027) (lf 7852499027)) (node (lf 141303889002688) (lf 882808886963765308) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 11745239183) (lf 1008898685172187152) (lf 11745239183) (lf 11745239183)) (node (lf 16443138197) (lf 1116998269026631744) (lf 16443138197) (lf 16443138197)) (node (lf 8389369885) (lf 6936804508817045258248) (lf 8389369885) (lf 8389369885)) (lf 3375425)) (node (node (lf 31337759301653) (lf 92369178296344) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 882810539720867852) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1621357445551800420) (lf 8117450179329202356244) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3449251)) (node (node (lf 86441664369572614215221262) (lf 7600923335263932383260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637979273) (lf 6376063012) (lf 15637979273) (lf 15637979273)) (node (lf 113643749955257345633878072) (lf 846767994779959334) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819744752848519196))) (node (node (node (lf 1188963496839159812) (lf 1008923975214694486) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12550758539) (lf 7084387493895012302902) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 1098989367538212938) (lf 48934106587207) (lf 48934106587207)) (node (lf 3457297) (lf 1044938474623008828) (lf 3457297) (lf 3457297))) (node (node (lf 82209907356971112272592904) (lf 7084387473004291375120) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 9150566962934502342742) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555800657) (lf 666609716570521612) (lf 53332555800657) (lf 53332555800657)) (lf 3162443)) (node (node (lf 828750302635278484) (lf 837753101896597528) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685107357) (lf 1044940126306500620) (lf 12685107357) (lf 12685107357)) (node (lf 7584161873) (lf 990883183660941348) (lf 7584161873) (lf 7584161873)) (lf 107215269134371)) (node (node (lf 1318945) (lf 1008892086760243228) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 860288695306485802) (lf 14698504331) (lf 14698504331)) (node (lf 8389615675) (lf 9002839863767970807850) (lf 8389615675) (lf 8389615675)) (lf 107212853706780)))) (node (node (node (node (lf 1335429) (lf 1008901984982138926) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 927843789094633530) (lf 15101075617) (lf 15101075617)) (node (lf 999912930287337614) (lf 909832140706365500) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2105591) (lf 846777890384609336) (lf 2105591) (lf 2105591))) (node (node (lf 11476885643) (lf 136350381604984) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9150449853951027707962) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901657) (lf 120959097602136) (lf 8120901657) (lf 8120901657)) (node (lf 3211559) (lf 8560280149878373056580) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 9150548910053085855760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 860288693024784392) (lf 12416639129) (lf 12416639129)) (node (lf 1892547) (lf 76971720179724) (lf 1892547) (lf 1892547)) (lf 3490135)) (node (node (lf 33537050976269) (lf 1008889886931681304) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 105013293219860) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712114419) (lf 103359999082532) (lf 16712114419) (lf 16712114419)) (lf 89619862257680))) (node (node (node (lf 4630618117) (lf 864793393975787578) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 1008923975550238806) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605092909203) (lf 107758515585092) (lf 133605092909203) (lf 133605092909203)) (node (lf 8658067569) (lf 1098979471933440056) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537279629) (lf 7084252365015470014480) (lf 10537279629) (lf 10537279629)) (node (lf 16308953267) (lf 927847084676726848) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 630578717038575624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359031) (lf 990907372917162066) (lf 3359031) (lf 3359031))) (node (node (lf 5838921751) (lf 8264843990133075312664) (lf 5838921751) (lf 5838921751)) (node (lf 9150449853405433495704) (lf 1098983321566609416) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 16040927463) (lf 765693305882492948) (lf 16040927463) (lf 16040927463)) (lf 3178857)) (node (node (lf 6936696433977169445004) (lf 7084333436405832597532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 105015977410596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528440393785) (lf 120952453791780) (lf 66528440393785) (lf 66528440393785)) (lf 963859940656201752))) (node (node (node (lf 11208302727) (lf 1116998271643877440) (lf 11208302727) (lf 11208302727)) (node (lf 101166412513416) (lf 8265006131814288850990) (lf 101166412513416) (lf 101166412513416)) (node (lf 7852417045) (lf 1044957722384859206) (lf 7852417045) (lf 7852417045)) (node (lf 3285391) (lf 891816086218522684) (lf 3285391) (lf 3285391))) (node (node (lf 11745222791) (lf 6715398548333900709904) (lf 11745222791) (lf 11745222791)) (node (lf 16443220117) (lf 9150548944137946316878) (lf 16443220117) (lf 16443220117)) (node (lf 15101304989) (lf 846751502105542664) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 48932092846101) (lf 8264925054926368129048) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 1004411577950584844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257833) (lf 990873288056635412) (lf 15638257833) (lf 15638257833)) (lf 3219847)) (node (node (lf 1564833) (lf 9150449837458353291292) (lf 1564833) (lf 1564833)) (node (lf 127556637982856) (lf 134153237332004) (lf 127556637982856) (lf 127556637982856)) (node (lf 141303956283625) (lf 882796792335859750) (lf 141303956283625) (lf 141303956283625)) (lf 878307490923020316))) (node (node (node (lf 11342520455) (lf 1117010368419266646) (lf 11342520455) (lf 11342520455)) (node (lf 1400973) (lf 8043645207327418089526) (lf 1400973) (lf 1400973)) (node (lf 103367511432038939215052822) (lf 12818514000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490073) (lf 891820484265033796) (lf 3490073) (lf 3490073))) (node (node (lf 720655664502898824) (lf 837748703850086416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1008923972597448790) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471083827036192) (lf 76971719819276) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3293515)) (node (node (lf 1269787) (lf 8265006119719660945432) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 105013292859412) (lf 1548445) (lf 1548445)) (node (lf 7852679219) (lf 93464394285092) (lf 7852679219) (lf 7852679219)) (lf 92369916657680)) (node (node (lf 6509830173) (lf 819750800967778350) (lf 6509830173) (lf 6509830173)) (node (lf 1810635) (lf 105014769614890) (lf 1810635) (lf 1810635)) (node (lf 16846119099) (lf 882798990822244394) (lf 16846119099) (lf 16846119099)) (lf 107214867333178)))) (node (node (node (node (lf 1597575) (lf 1116988376039227438) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 963875884648546368) (lf 352291) (lf 352291)) (node (lf 62128917192783) (lf 891820491177246788) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056439) (lf 8560136028093227171896) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 6420151563962208682000) (lf 1155085) (lf 1155085)) (node (lf 7583834129) (lf 8265105217603160948794) (lf 7583834129) (lf 7583834129)) (node (lf 67626206978123) (lf 127550328922200) (lf 67626206978123) (lf 67626206978123)) (node (lf 3244331) (lf 990900775847329862) (lf 3244331) (lf 3244331))) (node (node (lf 10182728842672787832836) (lf 981863891926204432) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107875993) (lf 891817738707189768) (lf 101717107875993) (lf 101717107875993)) (node (lf 133056343589026) (lf 1098955282677694476) (lf 133056343589026) (lf 133056343589026)) (lf 3391835)) (node (node (lf 85837127537679366701088780) (lf 1116976278794076184) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 105013293285396) (lf 581699) (lf 581699)) (node (lf 8121147447) (lf 107758045659172) (lf 8121147447) (lf 8121147447)) (lf 107212048400400))) (node (node (node (lf 9463472261) (lf 1008913531397734458) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 123156577517664) (lf 127005875314855) (lf 127005875314855)) (node (lf 1089988771729391762) (lf 1044942878508122180) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8658034785) (lf 990893079266000952) (lf 8658034785) (lf 8658034785))) (node (node (lf 1155205) (lf 9150287701274697891856) (lf 1155205) (lf 1155205)) (node (lf 133602945163411) (lf 9150548936441364922432) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 630578720528236552) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277113) (lf 1098999263142838360) (lf 3277113) (lf 3277113))) (node (node (lf 14429659287) (lf 783718704340123672) (lf 14429659287) (lf 14429659287)) (node (lf 67624059232307) (lf 1004384090159480844) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911047) (lf 9002839851673342902292) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 7896026204447548293148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 111063492804644) (lf 15503843527) (lf 15503843527)) (node (lf 66528305946681) (lf 1099005860212703268) (lf 66528305946681) (lf 66528305946681)) (lf 89620399128600))) (node (node (node (lf 11208417415) (lf 1008919577168183374) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 927837188266770478) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852466245) (lf 945866978798223434) (lf 7852466245) (lf 7852466245)) (node (lf 3211529) (lf 990895278289190972) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 8264925050528321617936) (lf 1187857) (lf 1187857)) (node (lf 134152768077972) (lf 9150566958536455831630) (lf 134152768077972) (lf 134152768077972)) (node (lf 778331) (lf 990866690986868744) (lf 778331) (lf 778331)) (lf 3227973)) (node (node (lf 84628054252196339615170568) (lf 7084369463003828371480) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570860061) (lf 122604942393356) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 8117513229723985657876) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 1564827) (lf 927827292662120476) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 1004410480183771174) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153058410315284712) (lf 990883183661285414) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 981891931620196380))) (node (node (node (lf 92919001391241) (lf 119857707090010) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154468903) (lf 864791192335286326) (lf 3154468903) (lf 3154468903)) (node (lf 999917328870719638) (lf 127556167467088) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522845) (lf 945863679390908484) (lf 3522845) (lf 3522845))) (node (node (lf 87970662154376) (lf 8265006115321614434320) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651925142) (lf 1008926171620704346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564941984) (lf 6936804511016068513804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490127)) (node (node (lf 10537361555) (lf 7896134288639582126104) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 860288693830090772) (lf 516143) (lf 516143)) (node (lf 16443662547) (lf 1044932977064558628) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816)) (node (node (lf 4362346513) (lf 963865989043896366) (lf 4362346513) (lf 4362346513)) (node (lf 1613965) (lf 882810542271004722) (lf 1613965) (lf 1613965)) (node (lf 14020102025499227619420) (lf 990885382684540970) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 117660831776854))))))
set_option maxRecDepth 524288 in
private def p24232 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0a35ec7570d791a963ab86a48d0b1d5434246518eaa1942385c7550e15184e3b486128e6b1db430947338ed6184a343c7650c25144e39a85128d0b1ccc28941cf8d0a073a341c687039d1a0634181ce8cb31a040e7400f8cb2003a328c651001d0d261bd834886970dec1a544a589be129223ac4e108e911de2708476881b138c20643e587420f921f4c3a107d113ce26e84f289e313742784cc388c2330a6aec2031ab90e6610b839889ff139427f4f3584463cd278cc4e91e313d961128f3e9e7b0eac79e4f0784023c1a78bc55d1e2d3c2e1098f0a8887162c22143bb873e0eea148c38705210a5e1c38296883b13ac20e44b189ce12c21f8c3a907e1105e2758416882b13ac20a441b89d6106a17ec38505f90c061c2830086070e14181443b875610ea1abc38306ad0d461c18350869f0e0c1a7424b8446092a126c223049910f61d5843c848b088c122448589d21212241c4e909051206274848085f70e1417d42ff870a0bfa765c0d31d950b0e11382c284e3089413843c7874e0f1a220c3ab088111f6274847c88ff13a423f439387020e4a1cac38107290e461c083908973139c25c44b589ce12d2259c4e7096512de27384b689fb139427e44fb89ca13ea280c4e50a013d861d38f6486430c847b04f3387563cca771c4e91dc53b9e1c28ee69da7088c7694f7182ba3dbe39486758e9e19d2149c245049615041494f6d851e035c06780868e2f1cbc38b46b98e9e1ae27b5c26b069d3da610483969ecf08440b945e780ae179a146c631051a07b27b2c0630a8e0f1a7b1c0d701a600a27b0c3850b5204f417f4d5d89ba191c2794d359a6a1124231845f1a9534d669a845708a6353269acd5d08d63a2221fc3ab087d34c66988dd708d634d2698c46308be34c27afc13f1e853d760fa835b02f206827adc63f09c23d5c217871d0e3e1d9c3ae87250e263c4c0e284749eb307dc39881a10cff1b6433f4f5782fa17c421784a489ef137427b4f558926122451b4ebd892e124c244898a9acb3a4c6b284671d793d4e1c2813d05f53d4626e863f1e26171c7a7c7290e9b1d3c3a64f4d89ba07dc26584f292833d344a1830912813d36186830b14113d2e50f842f14413d2629e855a9e8f015c02080869e8b354c74a844b1d1d10fe2c5843e942328444a640b1830202c40db4f4389d216bc1e184829e8308440b7443f822a10fa79fc3a90a3d0d4e1c1835289ff084427f4a11944e0c1c5084afd931e2bf42178af49e7b043c2204f3b8032007c0434f39808204bc79bc01d010d36766ce844d088a367a6cecdb308b2367279ac05704953cce27384e9087515162a285410c613cc61358350855f08841574f2f840a05aa796c29d14b53cae1d5810f087d3ca61d5843e8cc71c8c3314247844614f4123435587060d52793c18303793c9610380b701f50a561c382949e470e0410483909e430a4478fc5690a3d0e663268398997303a40758cb89e3b187c30a85e49e3718dc3014f19827e120278bc21f011e09a2370c7230dc13c560e881db02e519c639186709da3151c7684f13892613ca788c3810c9a085c1ca4f0f8c9a1402786c64d042e0e5a785c0cf01f53c2631d838c9e0f1374321842509e93c1610983969e071a6c34446ad874e13ac27483c682eb19340ba4503811e099a07fc7550d5903e607f81d501f105d627282170a0505c60b881d302e9110e08a844285e30df41784f0180620eba77fc3a700ba036c1e34efd8052050415f82fe9df7137427a819f1df31c9c33dc75d0cf5092611182489da3088c7684ef787020e6220cc4eb01b6106277ac6d50e5b1cbc3964ef3808a1ce401441c189ce0e0c2fb8630837f06fc0e881c0877714d402883ba9de3025c28c851704e2061c0144eef845a3bb60358eeb8d16197e3ab865e8bcf018c1eb45e38bce185c2f14ee98e221d9c339422b843608aa117c21b045d3b9e2d9814905fd1bbe37787550db5334e0728cd2845f00d41174ee58a5208ba771c5b3029212022ebc1f7039e13cc34087670e4917462e885d70c613b860cc80aa9dbf04d42ce8edd82c2173476dc6770e5e1d4276cc1d503a60a5431383009daf0df4099859f05e6173435b87670e953b5627285029da714f412882f700be092a39cc10b021207b220cc56b08311c361c3856b05291bde1c382928dd713ac20c46e58e461baa360c7550ddd194e32986e4800f001c000853304651a6e3aa869a8d671b9c378465d8cba1b02004c009000214c41dc46558caa1ce232bc6570d651b9e32a86e68d631bcc3a4870c8cb7196c35046978eae1a5a147c387051d196e32d86f68d3b1a5c3ab869c8d2b1d5434a469f8d621d2434f466f8e561d1c33741478286051c0144141828a0504014413b827604e4014439787020e5a768c06304953b3e27383eb08313b3636187670eb13b2e30e861904da0a4a4c7c4950926121c4c74ec983a6076c0de4ec78446007c28b824c903b07540ee81bc845b086c11648158c3a18540c183528efb1df442a8789053a20523bec77d103a0a643cc4ec585360a7c46c477d85360a7c3be4ceb80b6017c0f648e385360a7c4714afd95fa124c2448aea95fb2bf42438aee9987111c22c8d5e996b3b1465a802b005e33aa65acec5198600d465a4ec5805a00cc01c8cb69d87147428d807700fa00a2760c2030719) (q (ReplayFast.packedGroup 6 0x14947d782aa97c7138c06481ce9143228418488a297c318bc0f4841b16de2d545ac84070ade24325eec385070e2eb62a3806304992d168398bdd175a2f8401a83ff16892f865f1907317ba0ffc1fa8b4517c2023483186910cd641d607480a4a0e72eb4838c52b20b300f482c506f82b201b21dac531076941b62ba82b0a0d71a4433580a8a0d315fc2cc506787060e14832c1150b160b0a831c2291759416e114905b01494186001800504d21a7c158505f95960c2c53d505d811602a282dc6690d19416611690578d22415637083aea0a7187431585e4a0a302140b9504f8afe3cf2826c385070e091602b8244a0471244811504b86f617bc3434ff783aa07747fb50498d6e1b3a823c22504460a42822c43709093ec62c48fb0a08717bc3025041857a045c2bf82de9fb300a47b18fd8a07f00e4114503d852a08ec28f503b8c323b5281cc1d50dd502e605c8207037940de1078390a06b01b4775822ca06719242f040cd81960334014502b8c9240aa818c1790bde0d22397c2170e5d40be2d88302a05b18e425f83e6a057082c2805029842a3b52813c375072d0bce2d0813705e54076198901ca04b13340d15023826a167423a50218552163c170501f864e40763258ef69fbf0d7c7ef501b828200a415a82fea0330dc41cb501785720d4a80ac0bb1e153bce04882251de52b9e1858ae6a0270c2c099859f05e528460fb84cb0b262842808c1490909403e2f68f7ca01b07f40b0500b8b3a172a573c13315cd4026089811103d93e6e7c4813d059605ba573c63f03fa12647cd49238bde17b4550490f921e2c14493842115cd243e487842508462b8a487c923083e243a803c56b01b6106a7bac0d51ee902f605e812d037d40161e583c904b5400e1e583c904c1400636286d081af035c12082949dfb137424781351dfa13da7f6c56b1fd93ffe14781e306053ff62f78f129ff717b43024ff982c219dc35d4fe19fc2068237ec6fd0e553fde06081b69e1f13240fe8f0e9feb05242414ff3827e120a787c49509e63c3c3014f7d8c723df27f8cf6305293fbe1d583a909653fb606d82949fd70fbc0c684b69fd30fac30a8619096e3f9e0ee86ea9fcb0c6c77b8fcd8c2e18647e64fe38cfe068a7f0c67d0d8d3f7e0bc85ef1f06068a7eec523075d3f6e33f86029fb309b437b4fd7827e3b627eac37b0d8619641a4813105520bfa7e9c17b09493f460ee84b68a2719542894fcf846e0a4414786271f3d3f3611b82951f3f078c180436786ce3e7a798c0db1e613f2e052866d0dc53f2637183ae84bf019c118854b04bd3f1e0df881d037a03dc020807102fd3f161de841a9f670e0c7d94fc3877a10527e0ce711a8a11ac7274fbf82ce0104772cee5010d3ef678784f29edf07dc24a811d1ede3d327ddced107b13ee638f87269f6f19f436a4f9f9f4209ac1cb81d103aa3e7a1a5c7110e4a13da090c121036d06060bc834a82ff05fc0c0802886970d7c1a54f6f9ede058a7dac5ab0c613ece2fa83531f6316143184faf8aa23eb632a868a9f57186414a4fa98daa3e9e39684f69f4b05e41ad81a29f1b0d7c7c64fa3899a18e41f34fa184d6185430c835503ba3e127cfcf850c420d521a5c5ef06953e7639f86d09eef06147bb4f9b89ee3dbc0b04f138c863c4c7834f9980ce08c412d4f51871a3d440b04f9782820c027cac0c908193e4e2fb84b89f23083c1978ef6816b02d405780289f1f04dc23b4f8d8bde133431c8f129f1701fc10680f49f1304f417f4f87819e3e1613586f69f07181433fc67f0ec53e060678f249eff07540f1816c9efb3c4c1f34f7b830a12da7bcc56108153dde1f584b69eeb0fb404e4f0184163c027b9c11d03413dae1de841b0c4e120a7adc0cf0ded3d5e77a83e69ea319dc36a4f4582f617b421784a49e6315ac37b4f2183c605ca789c6051e1f1cfc393439987020e62784c2111da93c0626b85009dfb19643924efb84123bda772c05300aa07b2770c1cf0e693b7e00d80869db30ef42414ed78d921cc2146c38705193b061c28efc8baf13742eb429384460a4a57ec59d1eb528462498f5092833af457e476d870e3c823b5c1f71df51da60178eee8ecf124476f47659a6a3d123aec63f1e251d6e0198ee08eaf0c2c76b475587063daa3a7c4df1ead1d261c38f308e8f2504508472f89ca3c3a391c3791e110e761ce8f008a071574281472183ae3b6236cc0391dc913d6294822c85571494116422184420aaa114c21b045109a610f826884cf087c13343e789ba13d21dac39f07690bce1be82f2846b087411a4233843a08ca1d0c3a107cd099610f82648563088415842ad84420ab2218c3791d810e361bc838c875f0e741d743b7873e0eda1dcc39f07710e8e1d18430894f137c253440b89c6102a341c6d90d051b5e36c86d68d931b6436441cf8e5e073a33ec72f0cf91bfe39786fe8d9b1cbc39046778e5e19da355c6cd0d551a4e36686928cdb1b34336400f8e46003a383c7230e0d19ae391866a8e8b1d1c3a246fd8e8e1bf238ac74f0e291cfe3ae875a8e3f1d7438f470f8eba1c3a362c75d0d891a1e3b386868cb31d9c32c471d8ece1c72388c7670e211bee3b386fa8d871d9c36146b78ece1ada38dc73f0e351b2e39f86ca8d7f1cfc35f47058e921c12379c7490de51a9e3a486a68cd31d2433447038eae) (ReplayFast.packedGroup 6 0x55c13f8950961b01cc13c8b3d08c22d92537c02104e10876295803d045901ce0398a6f182608745a54ab384fe140a333cbe30e69087601e852b045a1a243338bf10d36002410e827f0a060fe460b4a6f80e629bc8388b4e94df01cc3499071170e2ffc16c82e10cce2fcc19d810300120e0c1c3827f207e27e4344832b01fe41b42cc431183360c424a9c00d0561189636b875280e71a4c5dc8073176a42645bb82d516190c4613f89b4836709fc0044073968201cc55982d7161901ce5378bb300120b9c1828383070a0e045db82d905b60c445e383ab021e15fc220807312a62eba039c045060a0024118862503be0e141c0822520fa024425b802903660e2c0978a0900e6095a188c00905ce15e408382af0d5e1af41c58310961b2f5c22f8bcc956742645bb4a6f8b6a29bc8468b7694df0c145d98a6f04f20b6a537c667175e00241738383070a0e0416b8bb712a70cec1c58a6e8d27419c3498bb9178e2acc5eb82cf12a52ace3498bb920ce114c5e34a5f8d2a08ca4a9c45516ed1a4e83386930a5614a46178c45059e2e1c2258c348d27416434946ed86be29ba349c6ed169e2e1c349866717e51a4e0048039045a1a2434d86928ddb1bb45a7822b0d121a6c3338bf300121a4e10e827f0a061a4a376c2cf20ce1bb2486c27f05451bb63768c91088e328a376c45f08a63212349c3f91849199e1c183872105154e586873c8013254c1ff800880df1a4c116400992a6199c0378b4517ba18bc0f481d7070e0e041fa841b01f600245aa8b5d16b22f842b7840715660a6452f400983d2075c4a980fb07ea0fec37680090cce14945a28bdd070a0e1c763822303be24340338057210e010c83f822d0d121a4434586c10cd61954589809d0052154c045908120ba03a46258c5d20c6157408783e918e60e822a9c66717ee2fbc074856f0aa52c4e4a983fb0dda0e0c1c3827504e2022405280a901d22c82486c95303d2075c07d83f50dda00243338525168a2f741c18387121a039411686910cd642040528b13011209c2590cc7b033a3062589c6ed0012199c2928b4517ba2d245fa8b1317ee013c0738eee963f029458bc0e91855254e37680090cce14945a28bdd12a6307c298822d0d1619546158b158ade153a4a9c6ed0012199c292822d0012199c29290568ddb0024333852512a61bb4586c6930455254e5a28667001200bc83f8035007a00045ee8b0d183e2d3c1fc8c2512a630aa586cb450cce0024017907f006a00045ee83ff07ea2d545ae8b5912a7101c1dc46678cce0024037803d006a30fc1ff8b6e8ccf01bc00482290d222c343708b6f12a60ffc3334b0d80de2c545fe808b001200d45864b15870e01bc004838304e209dc0448b6f006a08a4586c6910cd602940748c7e92a701bc1ff90948ccf0ebc61f450b86764182004c50b00de2d145ee8bd5177a14c44a9866707f2148c5df8bc3080e00242b786530e6e153a4a9c50b168a2f745de806f17aa18bc0f481d7168200dc4a98bb896172c2c018802b169d2c2e58c80371615142e2858b0d0ccf0ffc5dc465f8cce197c0354553870a0e042a98901061223aa486c1e90c5e106c58f8b23164215bc074840712192c36285806f168a2f7431781e903ae2f545de8bb91682254e1fa841b17862efc20380fb0ade03a448646b38d660e82285c3ad00de2d1484a8bd5075e1b7432a908e81fb0a7414f895280df2d145ee81e503ae0e141c3824704a60944850816b00de079431781e90c3a075c315855909062f3420d8bc301fa3b5475e890e80df42845a28385070e14f4126804b048e09441298b2504521a440378663161a2dfc8378b9e80df2d148508385070e091c0378529162e14ac2858253164a086c29e824d003a012c344869116562c5458c865107fe0fd4585808d16412cae3319084962f0e141c3824704a2094c58b8b8d1dd640fa037c385168a0e1c123825321422c94037822c964b00e47d38b0c80df31dc8508b45070a0e1c29e824d003a091c1298bdd03ca18ac0378b0d166e120c595844b164a2e5e2bf8f28962b040c082909b162901be5a290a10d22198c5c68385070e3e9c29e824d00962f7481a806f01d62e5a5c6c385070e091c7d3853d049a012c1288b8d00d531de5a28385070e14f4126804b048e0944851802f045a1a44331806b00da2e340ac80eb18ed428e1c28b45070e091c1298b2b04a22c5c2df861d0c56163c2f08bdd0c5e07a430e81d7083603f476a890f164542861c28b45070e091c12881e503ae094c29e824d002205cc00e90a1018204ba850c385168a0e1c123825303ae09440f2853d049a00440b9801d0036427c1bb812ea13f0e0c1c38c0aa13b15fc28f509b87060e1483382c30b02324284cc4611799425e045808d17e641f46124c0b84e209ea5c6c0eb181501be035806f009e054c5c65095a12a14942918bb8a12b30fc2958bd4a127043416150919db60572847cbdd177a14c42a7856f1785423622a846b178e41a45eb508b809e01b281ac03902a640d2844c57f1e55421e127904ca10b054c0365083812209c2840c08b014941fe5ee8385070e14b4298824d00ae2c7a83ec383070e41ee04d8270a0f300bc15545138a26154283bcfad0a9d41ce2ae83a09f4f00bc0168b768d773e9c35d4c73880e31ec24e8c72a0c731ec0cc8b969f5f))) (q (ReplayFast.packedGroup 6 0x2fa422289168df3118c22586f8965714945958b148cc314c42998661122d1be637c8b5915651986298853316861be45ac86611566111c59a4b438a6214cc2a5844908c62acc5ae8b7a8cc314c4299854b16b22acc2258445005619841fe891c956713a42758be51ec2313248ec4e909d62d1a34bc24f1e69195e10f8ab2893b2dec0158b5d093a2f245a183ff08022eec2268bd2893b2e6424e8b7b16ba00ac4a0865707f60ffc5b68b63088a2da232bc52516ba2cd46198bdf05aa30241678c010af2041c17382af0d5e195c34b868f046a0004116449d96f62d740158b99093a2d8c1ff8c32893b13ac2748f6117322dec01584e503b207842738b9d123a2d5c5a98b6d07ea2d7c5ad82d7080e12740de8adb09962eca5cec3ff07a12e665bb894096f700ac4a08b3f16f62de429283ff171600f41d786dd0caa2e6458ac52516292dde2929058960308841e8491d96ee0fec5a940a3923a27ca015c02b177e028c1fa8b9d16022ec25cec03717752c065e283f512822eec5808fdc972b06740544b018dc619b407490808ed301343b4491d960213045834669a0ee08b2051c0351282149401584e709d608bc348866b0dc20fd41f883af011241d4616402b8056028c33483fb006a25042928b5d045e1a4437083af123a30ca334c02b0cd200dc5c8491d813e07ac0ec8c2d01f615bc07484e909ce24721dcc407077119a6015866917230fec5dd4b8581fe0ab2334c9410a460cd4334491d923a10bc48a41b5836a2f52334c4e509ce13640c980a9011a2f022a8c2e717bd028e015866900562e540468941006e148c1d786dd0caa1b8c33684eb09d22dec27284e70aa2153c26c819301462e64212842315a612245d04b7d85a61792334c3fb171500ae015866916fa2e8a5bdc4e909d614cc2988b7b1ec22e425becbab08b62e82334c02b0cd22d745be844508b632525becca7089e32225b8c6730e2211da59ac4e909d614cc29884a197be3d84611449f8942127c770491789d213ac5f38f6118a11be627484eb17da3d8462d4669805632bc5ae8c8b0892326a330c4e909d614cc298806f97d23d8462a402b928201bc0158bf0866b19b47e4402b96b2139427484eb16e200ac64d8c8b18fa0cd433083cb18aa11bc2038ad28cc331f404f81eb09ca13a40ec84e701ee2ccc073891b085e244a19acc7d1936027c0f581e709d2076424a84870926198462a83cb01ee2ccc07388cd114e245c19a81728cc3186c274862909d60ecc20383d912fe2b5c0b385e480572d6437c8c8918ea13bc63a808d013e07ac27481d909d62df42038c4d1ec20f2c5f280f71652013401580e700d62cd433084c50cd2028a5bec4e509ce13ac56d84c315c91be627284e709d612742228c790df2039c59783cb18a2101c56d84c915c11be663c808d013e07ac27281d909ce13ac59a80f7079631445e88407006a2b6c1f284cb0df219b40514b7198c2319c2228c6a966b1394273891b123f132448f406f96b2027c0ec81e117462e540dc8b9d093a2cd40ce8b8516f214940374b3589ca139c592c9e7099227aa037c03504ea01bc5be422f8a4a08ba4a0cc8119422e9c5ac8c8f128211146554941928232845d38bc718862d6464784e909d60ff45b883f318da2f540c98bc318ae3d841e58beb166a013401580e70cbe2c925e1c46f080e2f0a5eac4e509ce13625e1c4e509d213ac24a8ad28773014429a83b89767139c2758407093a276a5d7c4e909ce10f4799801d0a2a1ab24a0cba7128232ac5ac8bae92832f5c5e1894109ca139c5d94ba799662f546558ba716ba323c1fd845318852e9e6598ba708d62f5e1fd8c4297ab32cc5eb8bd497e3027c2014bd797ae32ca5f7c66b0d2208b25dfc4e709d6026c1f84b8d85a605ba4a0c9411941264e0738407114925064a08bbf171a10bc27284e7090e264a4a0c61b0c522fbc2ef8ba712822d74647494189ca13a4273894119412fbe659846319412f867ce860097af2d742278c8e969713a42738b4a97ab11a45d34bb785fe0c0415b8bb5847e147a5d7cc8f088a32825c6cbaf17192ece09484d8975f320427284e909d62b545d78ad315e6108c05d891295ab13a42758bb5176e2b545d9842112292f1e5e38bc397862e9a5e3cb5d1942111c6474bc388d611546598bbf96b2323a5d9c1eb03b22eca5dec29f143d2ede0f584e903b213ac20f84251766241a5dac1eb09ca13a40ec84eb15a62bcc21189131767020407b4baf99022ebc2008caa975f13bc6504b8d89d613a44bf84e51316263420f8c8096ff108c5694b7796d22ddc2238b5d16c52dde59f846116d12dbe82a873a96bb13a42738b5496b315fc7994b55821e10f25a5c3ab08852d1e5ab8f61168d182631c8608969317dc0c78354968b0d841af89689683269c78689ac967b083c1998ef6966f088c12c475d89ba13242c9875d1e9e172a1f4c051046501be2ae808b07d201bc37c4b2b9f5a08b2592c0e701552c8e04680a49643061425c4b0d8a62013c1dc49518b664042110c3c700b20f6a006c2210a1208ac344869b01fe0032110c2ad20c2195c3478228801b0ab41108511001a09a2039c073161a254461a4b138a5215dc11682af01fe1a224a8cb4f0d2625445ff41b383662fca4a8c27317e62e1c00481e503ae0e141c38463188a0b4c603816f05ce) (q (ReplayFast.packedGroup 6 0x429630c8f00a147074c0e886210c4e1634850c2d5022d305e1b682bb182d01ae0358fc8a1371e0418587709fff089411182271ffd426615b8144a12b0c5c7b8508f88661632846c5150ad9421e26884b4839304740fd8361099e1c8c36986d50cea19f40e450358266167c8134f4f83a612020a2c2ff05fa0514124466383c603ea12fc1fd09ee3d3c12f45eb9e9e13da12fc4990c7e097a178c4cf2069046e2ce904a80d712640fe84dd0b3e04cc1be863d099a13cc39487250cea1ae4825868702ba0bc480985eb023600b4158804d00d6198c35a508583060db41598352a107088c11382fc9deb052477a41c98392057277acf431de92f0e2708bc30bda1c7c30950818a6e156a83fc4cf1fc32eec1af81791fc141f62b3851e998f331c0a98d26a0ef0aec1a950758c5e18b439c812e842f085c80e4edb9db61ee2179c2f30e9541b6022812e9fcb0eac1d3847c8e43089c1d5858b0a3d0c6e18d8fe5046e1c82831c3231ded097e35d8ae704be30a282ec2b705fd41661848c289ee30adc7c44f4d892a07f408e8f711e991c46388874b0b99415e11282230e8941560a38482a0930aa42c65045865202141304fa389063e8c23e503d8bda05ec81ac603206319fc0d04c7d826a31f27decfbd20852f5e1b08c908c1b07f43ae85930c1a2f5a813d0910b9513de24c863f09ed40960a483028c133ef43044475826e11d2808c6190c4e177a807cf9915cd3d667ac83e69feb07f40fc88ce9df33be42794fe9891e28ea7f1c2c305bd3f7639f86089fb3016420b46998d320fa27e4c1330c7a2b9c806856f0cee1d446144fc78c7213242794fa989a213ea7d3c1d109692a36186830715193ba677481609f4b13341b08c2e8e8718f43a14fa3828611027cdc31504b13dde0ed83029eaf04cc1784f51896e12c40c48f289e8b191c7ab84309e67167423b46bb83fa1aea789c11905520b8235dd01309321aea787c5311f5d0d361a681ec9dfb190c39584f69deb2e8c777c3bd0ad93b1e76d81609d83107c5734ebd893218fc6aec1611db6172a52fc149060119be52f868881df19bc07743e98a6a0fa265fc1d31da932ce352868b0459173e0fa81c586c21c8a0e1c03517de42020d3c20701f506960bd8fe31ff5058e0d281c3034d057e2e787510cee058c0e2815e839307240d04cab9ec23bfc147400180020eba650cb0513362be62478af885e71adc1794c918c8231f2647c8d11196320620f88ce98ff017c1254c7d83f63d4263dc94b148a124451c4c799296125451f4c6d98da266c24a8b0498ef25ec24a8ac698eb018c1244c438c8207ec6214c7383f618961c686250b9931b624b8493132d319e2cf875c98c3125c4574c5d81d233da62bc63518a3167c0998ee0989b015c02a8302989718fc0fe849909ed1a7676883d284671a7411946998d321b941dd4c2b840630aa621d01320920e32617cd5d1dea10c2615c6471f5210c2614c59f0b9902ae0ce80a78156000c0534c19858e06da60bc18306a51d0e2b985cd0e9a1d0a3a2c0cf051d1cae39587450ae52ff6144856c97ef081c0db40078a66153c39b873b0d2a1b8400383ae97eb14cc2a74bf1a08e3f625f6cf1f20792fae0fe8efc97d3146c7604bb38b562eca5f3c037075d1d7631a875c97cb12fc8074be383ee40925ebc6391e1d2f5618b8f9a95fb123457e4bc78a6e147a4c7cebd131d241e2608906869712341a54bc586fe2f8a5e1c4c51e8908f60a2823c978316ac8224bbb86be40c2421c1f71f45140e26a8f76843f087c28144318c8e10c23f6c1d103ba03ea3e9cbbb0fa6210c1ad87ec8fa70d741b087d2977720dc42c835f0fa92ece28e851b028e00a41e284829763081c7e34ba787da035420b4ba38b663fd25d0c4cd1e252e7610490268ebb124c3ae42f18b3e0bc25a4c26b16912e661f386fd08192dd60c284b496d3082c27e4b6383b6074c0dc405d80ba07b211ec23d06012d7e5af80eb01d232fa5afccdd01ca345a5adc5330465222e27580d103d91ee60fd815c8f6f1edc3dc851e90eb21d4247888a96af080c0fd8998968f13742708af4968712542658d62931f263c4cc898f09162bd259fc4d107d63fa428081d103aa12dc31086ea967b031c211856108192cd62c085989627192c59e4b0d842a03ea559c32d02dd2476225846308c231245ac8c32922f2cfc225846316c62d645ba490782f61b6237cc907083e245236cc1f703451a5e0fa8fa48d0b0c2418389988ca315dc157434b8c7e07f41a59022893b152c3288119093919462a5810116f5110e388874a87c7086c36c8f030a0504060808b5907c6118422a8c8887c704045ac89171866112c61c4101923a00e448b81190df2198427484e709d62acc5ef8c4908ae30cc1d58443087a3ccc6008101004214542ba83f118520f8c58e82df0d2e0b9458943e38a4a086c1cf804f045a1a2432986510d0a0f8c586491d922e24745598c4908c630e2559c46b08c2329a48ec91d122e2d6461984611911247648b84551775245e1fd891716b22474657846319352476234845d194d245e48b845d08a2322248bcc8b0896326a37cc91d0df2245a250c4e909d6128248ec54b16f613a42758b5d15662cd47b0891d1686308a48ec54b00560ffc48e4b358a962dec5ae8ab30056247459a8bdf1687111c48b4b3587fa) (ReplayFast.packedGroup 6 0x29ec47d47b98d0201ac78680fd1146125c34088bd00d63c3448080fd1d7a228c531889f02660c2c310862506b623cc08e87b9206a19cc33b858f0d6e1d447ab901320b20aa4118854b12f118962cf830b0c4a152c47347438d0201ac78680fd1146125c340806b1e1a228c531889f0b3e03f4185855f0e86152c53d86811e1a3af4099830b0c42236c45988e706b6236408e87b9206a19cc2c786b71eae404c154823112f30b841a9825b0082042c09748e782660c2c5448c90832b3d0c28f406b8c3217ac0358a57060a1a042af88a311be03f4861889f0c7e126435d87110ade065446f849912f101ae34086190abe152c2f588a311be03f4861863f0932227c185813318521d44396867709ee4034075806a913f227c47348b586ba0d8445a471182661d5c61482310ea21c4412d4ebd83f607c445b4a6d94ba0a64536492f853e297485389d4847b18642f58681047a24bc46f4e379c6a16ec71b4dcb9c663abc2de8eac95133e646214a7b8536299a527c36b06a923ae09782d8847b1a04527823d14f618647c888ea94f70ca4527495992b22412527c6190bd6293c340823d11d7189c4758a5784c2096402b8b04949f0304527489f913e0a7c52b4a4f8abe1a0411e8a4f01fa29ec18a8195860a12642768a890d7603ac21281949513227c14f8a8894f70c5407e8499060a25e403588e70ade1aea4bcc90112f2238235dc63f201e1aea527c6190bd61a0445140ef81de0f9a526c29b1165284608a8440913f293453d423d8c3208f42f5c371215508f644f85eb010a095c11e8f67027a431211ec89f0bd6021412b86810efa14dc2a5862711be08f411888a30c4e093486280631fe6235c471848d03ff228c31f82f304021d9c0ff89d50b3a297426684f30e521d342c985c685e718fc46e859d05e6241450888b691af04a479742f391ae0c24179905891db0dac7f141ff853e0a640ff8a4f14da23b44dc4ca186ee04a417149d593aa0a744db4acb8c42189c1b58ac5856642e41a945eb925e17aa52ecacd053a2972476c3610b3e0c2431247118cee42a22f5c89f0d02189c3be823d0e221a0407e88a3113e17ac186830b149a2a322f5c0fd11be12642a585eb0ece361c47690711c4923b631383cf0792095c86284828e231a04451877d113e189c11e80fd11be14dc2a582770ada240c24c86270e2223746f58ed9077a43147178dcb04fe1a62475c77d047b420c05980bf0479239e47388d791ae23aa450c8ed1142240e186830b11cd23b648188ad060e23b2526c29d149929ae31c8b9894cf239c48290a7116d298e320863d120101ae07e88fb12f2240445b88e700d6241252bc299149d235e14d88d694ab18d4566497992b20a6c7d288bc913f030444f495991ca0a6c494489f913e24be30c840109f5249e24b80fc91f7236c47088b311ae2394497859f06c2189244fc3230a6e15b434086271146237c44f848d093203f47eb88e38ece237647d88dc913f09541828927113d237e47188de924f14dc2b6854b0abe189c0fe863f124e17ac3b383bd090604c4490895905323d344ea49599e9a26e2490c4251df91d9e490829d05322af22f5c63f03fa1d9c2ce80eb0bd61732493c5370ada152c493871111f60ef41ff83d28e2318fc0fe859d026a1c442e687510e5a19dc279845102b9249e46d88b31f4a2392471c8e3053e25e2490ca55053e298a46fc8df124123ee47d829b1229238e562829914cd228e45188e315960a6453548e391c63cb2451cca1124d227e19480fd92b203f4451829b113d25e614e8a5692b325e4455829912b1296e75e829f053a295c24c8a5a9d7b328424c88df91be0a6c47f4ca191c6240a60cc377024a06da5ebc0af0cc524c649a8309126125764b4830912b920be42b8307105d1a060418de4832b408c5448133032a2b144f68bd7160d0656099859f06fa13740fe900d1d7a19cc33a86b70d0e1ca480984f30bf62b344f98a6d19220a0c0ca868095f313347de4a9b830630641a94a938c8a0e3204bc09704e129a60fe8ebc94cb19041c649d393a62a4c1af8ac894c30d6c54d495b821e04ba4abcca112ae29944cb495789321244579495592aa256c530895714cb12344c6495b92aa29a457c895a92ab29945308957091a25cc14d895494c312642488a6094cb29a44ad848f14c9433629f83c6951329ec54789c11f4a2a22865c0d1082d408e31f864115891c462ce8711204543262958768a18f2b344ea90a714f518963208624925f0a6c0fd81f5125d417e546895b12cf259c1848978951b2a3482f4c738c8231ca851c2bd21453bb60178eed0451431602f8b04a187080c0fb81fd126908f611e901a8237138408d495b92b6266a860cacd13aa0d7c54a495b92f60a6c4ad4957932e25dc14d8956a17f08f45f450559fca415215fc2270a3e0afc05a50bd92ee07c44e94a6594ca0a6c55f4a61a17a29826f2c0bb01f1371e6e3827f1bc942ee0648b98960b18bc310862d0c3242ea534cb05158e0a6c53450bd95e60a6c55d40dd8022004c06e50bb8a8a093285cc1db05fd42de0a48721060542d6010812ea16707741ab50b18616429a331c1d30cc542b618690aca15f3b3482150ad892e0722855c323072542a603381609df3133477c8be284bf0c8c12f5091a1221732853c63503e2125c08e85932069)))) (q (q (ReplayFast.packedGroup 6 0x269c514835f1429274e1ae89f291db23b44e94eef8512293a76bc6430c722b32763ca3d1486131c4d649ab899626aa762ca050536289a0c5c26f03153af60fc8ebc9ac318f48114d5f8b5a4172668c30b1ead32462b28f9498ef19248144c758b5a425260bc5f5182d297e2d98a5e9783151c63a487582862f0224fc4df093d14fe29f851e8f8718fc27947bb8f7621d43e147bb98ee1eec248886e98ef126424687b6895b12b40c84c6787e6432a5fed0b71dc52ede72790711b2d2ed65208a37092225225a1c7651a6a11842238d6095fb116c22c8e869597010483a4a4f80ae09220c5c18b149d2b0e7b789429557033c07a4a9b890e26324eac9d514452a2e4a58943053624fa544ca0913ee0a6c5074a7b94f62534246894694f712647f44a75891628da395c6430e560f9a2a0c54117f929b60268eec94cf023c83947698a521da252ec44b08ba3aea52dc46308b611246af49c9802e27224d5c4bd13552966775822894af0c6434e4a4d85c6248c16d42f585c60bd417042498a82092223dc47b0971284616a816c93eb28641ad89ae93ab28fc14d8a00939b20243f9829b0ff527260128227025e0b824e1c337058a40924dcc13b02e525e62c58a109263022c82d48ef91de24c24b2c30b14e923761859034916f22dc46e493798ee24be24b892e9263430c85e48b7861a24c2342c685116e0c344b2492f892625da491c10d025d248608e8b42905f20bc3e147ab861a0c243d5490392b6163247dc31521062eda309c315210605243098a5e87af0e9c1d283d691e70e9c1d283d291df430c0fd81f5126d23b6476835d06c22722476caa506b627ba473c26b03060dbc1aa48e18bde05e4302d0310c0923764e183071275236e05d8b0c91af210c76b8180916f1a1454547679f6e1a5a29bc53706ba0d844e6453793ea0d6c55541ff91da0b8a035c61900d63c24340861900d63e440ff8627063e420c3be8f71178e4112179c53f1ddd07fe340861900d63e4417988df0d0218640358f911146189c19488db0a96021412b8231160a431403188d70ece3fcc0ff42f38d0218640358f9111be1a0430c806b1f22228c313832911b6152c29b856d010a22dc12b8231160a431403188d71fe60bca3b3c48d1fe61d9a46dc32914ad22de2468fd711b922d63a189049093076c0f1809d027518be317862d04e2025c04a81ec8f7329b414f8a5c8da7121442446bb9a060394668460d844a09ea27bc051046908f67ea87248237152c614406b80d6429408d41a1826a3b1c805411b8c3201ac5ce811b0d0208f445180fd11be0684536849903f218842af837704f613dc04b907b0c1a0c3454a86bb097612fc25b8ac28d7717bc31f84dd09e61c94393904b0e7e16dc2ff460d80d608f41bb827b0d0218645ce88df114603f408d81a1044a29b40fc877d0c4e319c44f83150c1a3b245db4613a0ba2ed2306c6810c3201ac5ce88a301fa046c0fc88df0932068453684f70c7e12ec27987270e7e135449185930bfd13de0358377047a09ec11286810c322e7407e88a30932046c0fc877d0c42060c60b908506a62f1c44f905f055204cc35d8f5701d63fe20d0c619173a0a7c52e81f9084a13dc392829d053e126431f84dd0c322e74310855f1242152c35d889f210a2944825859d1dea1d9a08dc06b047a1a0430c8b9d01fa228c08d88df0342082c11e837704f61884842860c83431864340806b173a228c07e823d0236237c1bb820b04f608943be81a10c1b025c26b81bc8343188454d8c17178e295a08dc619173a2564310811b210a068448088f3061a0d7430641a18c4218645ce83770236421418a849912b21ee40d0830d06ba386a0d0c619173a18841bb811b210a1ee418a827b044a189c0d082b720ba3b9c76484d511c612ec57e88fc83431df45e38bb51f35046e0fe8959113e240c633406b8c3217ac34080fd0c2601ac0fc868111460c54565811b14da18d40d090c113aa296454a817911f51b162678f7283430a6485689b882370c5456581f90d02228c2af829f0c7a0a7452e89d514a2133c08e817906be3f840d082a90cf23b9c08d88e28c271a0407e806b12b21a0475e88a314c60c5456587430c26240445e88e111e60c34391900111cd184e340831515961d0c75e88a314c6157c3dc88b702f222d4369830d11b6239c36386c30d8a19f43ac861311f22f140a788ee8c2722dc30984c7125d184e2f7837b1e3616dc30984df125f2cfc47e48b7949a22da369c681062a2b2c3dc87431d7a228c531862702f21b4c46d88fb823a239c363867d11df133c0d048e782f217bc1bd855f0c4e2eec0c082a905023b9c17f88e3026213842ce8ee08da71ee42f787431d7a298c39186d30d9e1b4433a86c30e7e2eec15486011dce0bfc2c788e302620b7c248811902b922d646f8a5b15f11ee676288ee8e8722d445b835f11dd01ae30c85eb0d02228c07e84970d0201ac1ac88a301fa227c3a181f906161894863868111461d0c07e87b9113d1d0e34080fd1146125c3a148b3a15e06023a1c68100d60d6407e8ebd1146227c185862514cd01ae340806b1e1a03f4451849700d61a0478688a301fa227c3a188b303f20c2c53688e70532431a473ca5913720d8431248b39e1a1ee6185892e8e871a040358f0d01fa228c3dc87430ade125c07e889f0616) (q (ReplayFast.packedGroup 6 0x13845698111084e0edc3298c9f07b211241e18b891919194e27184dd10c2217c2708ad30222194c219851f09ba138c2ab8a2e8ca7194c1e484e309ba218442f84e1147a2b4a329c111076e194c5d4cba908be116c2248c3b095230c25d4cc3708a6119464384a91931194e27184dd10c210d41e983db0a76217c2708ad30222194c5c4c4330a3d2c6e517855915c5194e27184dd076e044421a83db07a614ec2708ad310be218459c84b903b612042d38ae30b262b9221ac3b7084e044432984e309ba218442f84e115a616541e68435147b1bc423e4595947a327a21ac4dd09c610d403e8a2e886b0edc08884e309ba109c32983d109c22b4c5d18a830866218442f8ba9027e260c21a8b1b0a3e1554571849b86161c6a21ac4e109ba138c5698ba9027e0edc21381110ca60f445d1843509522b942c9859515c615542ac8c7f09aa138c26e8983076e13844ee812f023a34c45c48b93171e126c1dd4ba9876e109c088865307a2138426e84e315a6218442f86f10905194e27184dd09c22b4c1e583cf0086327c22d8463089232a45d28c8d09aa256c572813f1f36164c571441183ba104425c411189c6137c27084dd0222194c5758adb17522cc623f847d03c6189c20d465389be13843298af116622bbc3248b9a9663138426f865315e2164c1db46538222109c1db8b3118820ef43294c419dea169c7a74a2d9f6e0e3238dc4970e35044626f84e1145a2bc42708a2d09be0edc0888b9b0c92164c5774b9b82ea138426f8ab90c1e182c27d8f01097627841b08f8309be138478489890396071c3624a2d8222109c1db84e309be2cc41de84790ca619242ef855914592b7614f8adc966305d427184df1736074c0ea82110416120c7cd862708362abc56f898113b6047424b8b3097373bd476a86170c32120c7ea8652947b117c620411189ba137c2718adb17521384575887b07562e9c3738111028e11041d883d31d8628f2373d00b0dce3b6222bc457186211ac5cd445788a6115a62cc1e30909314e20a84170c42077425c445788ae2e22627c11d20fd311e20a84170c423f42610c4b1096618847f34bd9831e3e4a5b5cb3f15b1194e27184df0ca52ce62f9851e96630c3438d4b1b88d611a461d471b8c22071c0e6860b21211c1630881c7039a182c76e4703802e009409746f5802642d2378c5390dcf16ac28f465395be164c570449b89c6137c329442796620edc213849b07ee2f643828c368937148427084dd08062ce42dd845f16a2309c38486f50de21c6c373870309360ed45b58463089205346108b1b171230c4020895b09aa135c5d4442788020fe42138bd988be116c61d4427986e109c6324b39986e2d9c3778c6496632cc41ff83f516ce319438486f10dce1c0c5b58b2d07962ce25b5c4e309ba2f62598c3ff07f60fd41db84e309ba116c5b58c690e121bc43738703076a10a462980e707962cc25ecc0e70851109e29084e309ba3d1427184df09ba000c1f284270de11bbe01b87090dde0eba5d4c4e309be138426e8aeb077a2b6a5b9c27d1759069e05681a696730ed4627475b803a04ba329c6e90ca61bcc36d83e500060eba384c4e309be33aa382c4651931024e04980288e03024401443b797b2311c6498ba909c6137c62c8b39076e1c0438486c10cda0ffc5b980e70e0a33ac637470587e61d6c65643b7876e3c0c65843b798b22ce427184dd076e1ba438280eb08510ede62c8b3917b2311c27184e1076d31665ec8c471f4e4034380865317b2311c1da83cb18b10ed627184e1076940365ec8c471e063e9e1e78cb09e8b0ebc36e84278e06109a675c08d07c9324e5ec8c47192631bc675870109c6137421483ff01d22dca1dbc3c9076d3c0e27184dd084f15bc2134ceb89c6137c36083e5011a0ffc5b94c9397b2311c1f98c92994b043c0144c93995a2f646238047074a138c27084dd19d60fbc1f58f0310be2b4c0a38ca5088a324c2198195874a0652781cbd9188e011c27d8ccd16d213f430a895b1f4d33ae6568bd9188e011c6758ca5199a2da44ad8445192533ae6568bd9188e138c26f84e109ba2bac56d83ed008e32942228c93021e2ecc79e43b798b2013c1db4bd9a0e22f62633c579055d2e161e48c6689ff192427f45118c860f9a006c2e70452003434485111709336e1018f44999b084427e4ccb99d60932660cccb19b633046668529006a087c781822ca01716bc24150018b0e160c3184d2b88ca11ac6954cb399660a8a766c6350bde060476686028dbf1c1436f4ff98afa15ec3184c11824a04b47b14c0f9822303c0f645a38b4a168c28f4ff38ab20cac1304efb8c960c9c77d4e399c72390c2298e249fd3167424885cc9fc70ef476c8fd583c6106a799c13509223cca7dec3bd200d3e6e2d384829f3310e425c4f958c9213ea461c8c31406234414c8a2491873e5414f829b11853e564fd829d11913e4682380291ec6015c14a4a27944e234c14f8a44852f088c14b4f7386ee04a40df4f718a36147482080289eaf135c5b44f4d83aa077405b8bf7183204b40664f2f864e0e4a796c0c1037d127624e89409e37084477ac6491da901a60728a5900d12a465488645053e2354463874320852a4651489f3142a18dc82149a1934226bc14d89a6934b27cc1ae89a48a7f0e9c29f49cf939e2a441af8ab693e7) (ReplayFast.packedGroup 6 0xf0c430885f0a3d02e627184dd01a22b8c2708ad301722774073836d15ca16642bd8ee31e320444541436d89c61374068886110be138456981b90786427407341cd831a194a049c03f012506e626e80d109c6138456980e7037215fc2bd847c8373137406884e30172138456980e70372073409f8f9b0b31073627184dd09c22b4c5d18a8313ba163c30881c7039a182c4c183b506da2b8c08e8497204d0ed626e84e309c22b4c5d18a8313060db44ee885f09be2b6c2d38f9b028604741df8b8f1702176c1ec8ba500860ed482a86e901120fbc37983e517250efe023812e86db0c14185830706da2b8c55885a70c9617920dcc4dd01a2138c05c89dd09c22b4c1e883d303720efc09f80851f36156a1dfc0d109c6137c26e8adb10c2217c05c89dd07a206e459c83d300ce13845698ba31506152c073898306da0efc2d38ae3092e1c121dfc4e309ba260c2a589dd09c22b4c26d848303a6078c0f2811d0e362b8c2ed85d115962e021b6c30b163506e627184dd09c22b4c5d18a830a963d7c2aa898315c6047424d40b981a2138c26f84dd15b6135406080e701a2138c26f84dd15b602e454c81b906da06fa0dcc5f7030a0b5c16783528173138426e84e301a22b4c42f80e709be2b6c21388610a3e16bc0c2860f0396071c30581b905ae06f405c820912162ac4572835d01d22d320dcc58f037206fc5b1820504120d644c18ab115ca18043ac87630d861b5c1a4838d05520c1418382ff15050446858898281a3034422b859508f6044406886190c2a039c2c7860f0396071c30584e109ba0fac28186eb077e278c2cc8af703aa078c844864b0bb205bc55d84131315165659f847a8aeb084c1c8447b88f616d4088859901cd11ee068847b09be138426e8aeb0c922bba23dc45701a1104610a84fc876f0edc186830912c50ede4ba830b14ed0446068847b0c9a192420880e70b02185c2c7860f09be071c30584e1076e2bc455c8aef0222333425d85750a9a0c141848f89150d15d626f84e106b20d841ae89e1102a2a722a6c6031f3a2992088c4e109be2bb45778ab915e2039c2c78611038e182c4c481110a9a152c2e487530dae1c8c1b0835d13c2305c54e454d892e15bc64f43b781a2039c2bf86190c2e0eda23dc41101ce15fc06886190c2e137c27084dd15d60ede1de83b68823039c2bf80d10c3218541f583bf882a104437543b798b2106a088c4df09c22ae4186898881a311ec06885b50222039c1db83be884f15f42bf8b74877f138426e84df15d60fac8348c20876f044427084dd15ee137c57580d10b6a039c2c786110c1e071c30584bb0b3217fc2ba857f0ebe1d643a686c3077e278c1f583fb08022f6454f835f1fbe23845dd8af3076e118422a85c718be153437743bf8afa137c26e84e1084d0cce0c785f706a50706199867c81a311ec270811109ba0efc4f181c113162d1c1968af7099e16540688361157619f6107839481a3044423d8b4709ba13841df89e301ce2bdc26788710b2e21bc83e84df15d6163c30781cb038e182c30187610cfa0fac0d186eb01a203a4489459589c213740738af70b1e183c0e581c70c160d6430187610cfa068c04f84e109ba03a44898a3701a23e2a1dfc47b09ba04442708b4710de21c426f8aeb077e039a213c50315d50706088847b168e039c27084dd0382278c437887109be2bac1dfc59720fa21bc43883eb0a0610541df8b388383138426e886f10e2137c575858f0c1e072c0e3860b0b2e2bdc83e842706be070454f447b8222137c2708b3f17362bc20e0c5a30381104e1b084268223104c08881e309be137423d887d10f60ef4373447b8222075476a441388260fac7e144138222078c3138413090510d628e8598884f133c7ed86c4876f137c2708c2718622d4408383a30d621c22088c0e702223f141db857f077a2cc21dbc627077a3e8a088cecf0c4204440ed83eb08f6105a088c6271db1039e08880e71f5210d40738111084e0edc30b86151fca16546668b6909fa07440e984b7096a3d0c2418ba917120f243818b2c8b2b044426880e688af186430b8fe2886b039c08884e309c210d422b8649167e2b5a22bc0e71f52044221ac3b70b26039c08884e309c22daa073c427076e138426e843501ce165422b83bd164e2bd42c98af6964f0ef427084dd147b156451b445788ae0eac21a83b70222039c5d484e109ba0f4c20a84170c4e078c06a8ed910de41f421c8ec3146d115e1db811101ce2ea421a8c53076e04440738ba9086a308425d84570232138426e83a7077a0efc4378b3908222c844f18af709c2137443781c717b21bac54f862720fa41247f040e7884e0edc59380e7079e28f2593c3b7022210d41f58c37084e2c9c59683c9082a105c31381e301aa036476c8435074a044427084dd10de41f421c83b100512cb664f846317492c9e1f583a509c21374023810f164e311c1de83c110de00a459c8fea964f043c02384e109ba13544ad8b271e522bdc2c18593168e0cb42f185e10792186420a4b27877a3f5c313841481cf0edc088843507d6109c27084dd18420ff45b08b2d089232340738b26965b10d421384e109ba327c59680e787922e140738b3112252d865b0844916cd30de21a8111077e159c1f58414947b327c2248c8c8ca706240144435886a138c26e886110be))) (q (q (ReplayFast.packedGroup 6 0xf2c34486910d361c1c2148405074e09e413b8e531bf6087c78b865704fa0cec6ec8bc1175a384c7b0814905f223ea349c40107ee344c73e80e9006a023482d467d8ca616fc2b783cd0b6a111c33e90711b7d19f683890691b6919be01b808b014a1994336869b0dc6099c334c507075d197e5e08ed11e623b9c7b0465387960f3430ec61d0ca336ac2b78db88c3b1874326c56f20e23a4a30ed0711d0114a6189820f17aa40da288c491026a3ba479944f5819e0a521c1c5a709010d8e0fb84c107cd0cbe2c98e42863f16cc812415982b2422a188c04d20dd04060808f6083cb092c123805b0ded04f6108813d063e41420efc32f206d068e0bc835f0345069626381a48383192c0e041bb83ee13042888fb90949014646a829f1451003606081bc8017002c6019067190a003464b81bb173e0b3c02841bb8016300c8338c85001a114464b4051889e328a005cbcd0016003632683fb00a1002e005800d03ca00d45b2400b992e075c0058c1d0a522fe419d80090706077c1c38b9f03760c420f2c64d07fe0142006cc9703ae1874280800b183a14a45fc833b001207941c181e903be003460782d5194613d42fe868f154a1b2c26583628a5314a401a827716c914a61c3838320f6318c0058c1d0c9a014413b8b6504521a44335852907f6325a294c08d1729002e5e6800903ae077c0f281e90ca60b4460782e705ae328c294864d00a2011c1bb822b0d121a5407f86510016041c11a8c850a66256c64e83cf02e5194e5e68b9f00721934028800904ea2fe413f82290d121a6c10f83f518c519368388bcc8c2307c462b460f893a3fe2305c4e91f691746189824a8b8f182c4bd85c7115a0a7c4cd45c78b8e3e0449d45c7933e182c4bd83610ba2266426685c7019e1bdc13186391f0e22cc4b6460b8c164054456460b933e17444cc863906ce25b430787270e7e182c301893a8c1f17444cc860f1276182e1ba860a8c1f267c2668f071335182e7918323129917462e488ad13360a7c30545c78b8e26642e8860b82ea25ea2e8c99b0ba2171c2e489988ba30a7c45645c9819e236a2e3c99f133618642e388ad053e25ec2f5894c8b8f25344cd856b130a107c2e4893b0ba21d1442187310dae1c9c39f867b099a07dc32182370c0625b41b3897b06c21c8c2e3860986d609ea301c4cd06be410a2e8c26304d6235c4b645c9933615ac4c2841f09da188430c8b9d11ce25ec4b68b570b920d742f78f7c8b932664264899e8b8f25ec04f80b7116e1a5c483896d132a0dac5a44595951a266a2bbc041194915361be81330d0514ae46a84cf1161140e54887630dae2a4c51488c9142a3ff451144f389e611a422e8dba89e736f42318db688db13cc236870f0e4d136e2d682b70605134e325833109370dc41c9447b8842210a22bc5f520ed0f961898390873f041c633439d87e2100a19ac43505b50a864bc904f05b50a5e29585251c51029e19a80a684cb395c72e84071cb108ce28b855a843714642ad41b3844a0a5a080cee31da103d62d482fe8163190409a8edb1fd102a60bf81b6814302140b840738066065c054405180a206cc13b8b4f177200d411486910cd60e0c1c381b320f630940468b1e80a32ee40288383070e0e040398bf320f609dc6128271169e023401a80b101ea301c1c580a114a102c61ac838303ae0e1c1c08b870162065c4db89b506ba26ea07ac2c717fe2d3c01a82290d121a5407f810101ea0b542bb8c44820300d4050c229162e1a3435386910cd60a841ad80a081eb2d3c004838303d2075c1c389f90562002c5ad8c3f04aa2c6407a80e511b101ce0048bb906b20e0c1c2838704c609ec04f869300e62ffc19d8a4b05ce301c16a8c450a5215dc11586890d3603fc4a9826480a30024609827517e606cc0288b19009a09e45a78b0b07ca2ee2028cc13020209d40048279169e2ee484b803500a1040660980090462040412c82d105a62e1c622846318690406609810104f22d3a080c09f03d2075c1c3838101f6230a028c10100a20f3460f410197e600240d9823280df2f4c8388c3d07fe0e7461e806f07ea31aa037c06f16660e7461e81010a4a126a080cb6d011a01bc599839d187a0f2c62a839f006a086c116869108f6115c00780510202126e1e7894088f70f3c015439d873a32bc5ac8c8b088e326a1cec45f1935070e7e5839c80df2db401a80e5038631ac04680a500de197a0e1cbbf17f6070c29583f5187901be27484eb009a013c0374457820a040c6028b4b1915104e31c860887cb022c119c3e50a0e1414119826687cb08b41f286890a1a1a6c13343e58cde08b21dfc0390cd10db6261874e85e313147e941cb83a63bda0e3c5a708f9044638f871281cf0b5c5c640d19e9a3c9205cc0b902ea0344073858f0c1e138c26f81cb038e182c270811115a22abc1b684bb15c20efc77a8adf09ae276c1b0841305e215344c08119060a04fc7a043bf84222604105841313b50db627180d109be02e40ba8aaf09fa085456e89088373125c6ae411181720ed40ba80d101ce183c27181cb038e182c270811103722ab41b689d8876b134c5b4436d95b2163c267841306c225fc78d8ad718ea15341848a808373039c2bd857f0afa02e424081db210d044607380b90b3219247d440b98172039c2cb84e309ba03442708ad30372) (ReplayFast.packedGroup 6 0xc1418c8c771512275409981fd091e16845b88160850328e44ff829b143d09a653d8bb484cf02ac461423593fe0a74466422f940a0a7446941578926121c51d414f9c4203a468041439c46112471541399aa6116c6a741358002291208fc5430b4e0f1a081cb151f5a08ba071c1571d5902ae192811e81130e9c1488f31051e189c86680a71ec500e60ea8294800302ac01c80010112038c03d8081010a016408188c3023f0dc481b4103820618642498f09147d040e1d38bf1024604e47a0816f147e0754246829514723b4415a8ee681c70f3407140ed86e63c8a044c089000200e405583cd0b6a31b4071ce4116ee361a053c3a70786050c24084370a3d022600080390112024e8388d868113000401c80ab011102468388d88811316d424b8489088e118422c845f131a022459a85990af615fc69e84811c76010416b814309ae23aa044cd3f1c7a391402084d712b5000601c9071000101ce2bf8f3e8077232418488c4800b3ab45fa8ddc800705d451f40018156047c2e285bd007601cc1c580010a6635b4001800509de2f02002c003023e171400085331ada088c28785bd1b7600ec69482cf1afa01045e58bcf1b5601cc1c58359015601641d983a701060a8c13e8bad05ca3b9c8448db3020e0abc35786bd061e0014014901b0216049430b861f07260d4c55e8901152a3af479980e3067a1c6409a8682800b047c2e285bd1b7600ec69482cf1afa00042998d6d0b6a02ac039838b00060a8c13e8bad05ca143c77390891b66041c15786b50dc23d8403582230072148c02c83a7004203541d786eb006e024c67b4003823e171400085331ada14bc287850d0b7a36ec01d8d29059e35f403985c30b7200e429186a30d5203fc3708005055e0ba417280031759001608f80390a4600141d740038d461c2c07f822317962f3c6d583cb00b20ecc1d382b1067e0cf419d87330e6a35dc38a86cd050e3e3c0018da7013615dc6d983a31b3a129a001c6a90dc21a8c3608bcb17a22f3c00583af000600dc1d08cf708123bcc0f781ce8003047c2e285bd1b7600ec69482cf00e60e2c01c85230156153c39b873d01fe1aac000808905ca194a044cd7d07160a8c13e8bad1dce42241cf8db28003047c05580390a46153c39d86e10e6e1a542e285bd1b7600ec69482cf1afa35b41738001046901ce6dd8d9705ae34a201dc11f0b7a171401c80ab00e636ec6cb82cd1afa040c2e2803b0a460ebc36d86e30dba03fc35586550a9e143c29982af0cae35b2039c3590072047c2e28073007604642918dab05b2022467b80e9032e029a044c22700b20e9c01f8029022a11546d94073871600e401d811f0b8616e42e28523015602241d786db0dc61b7434d865d0cda1aac32a80730a9e1434299852f19ee024414080b9179635dc6b682690cae0a9c1a0830f01da053c1334281823e17146d5411f879a36e408f83cd0b7e0a041678dbe85030f3469684610071047e1e68d7f00720f3408f82811b72118469642819b7216fc6df82d71b31047e1ac811f05b5055e0748d1c823f047c020838b06b200e405583cd0b6a36e40ab8297010a0a04827895b1e460ed44974297879a36e47688ee721120a062238db482af0e2c12c8d7105ce055c52f8f5318f5055e1ac865b1411047e1ac82d880730f2c1e680391b420f3401c83cb1d2638a42df8e9b023e394c16b8d510b7e3a6c2da844b0501047e1e583cd007238a474985bf1d363a1405585b5023e384c0ab8281a0d23a320abc38b0af2041c0ab82a701d2344c140868901fe0abc17386571bb10a06114822b0a0e142a0abc1070af21a8c35280ff0d160ac4114833b006a37ec13b8d12823f0e2c1e683cb1d2616fc74d8e8500b20e9c11382cf1aa2055c81f868f0d1a1afc353844b061e0a9c746865701d204546ec8d13121a00fc3808dfa80730f2c2148e250b7638ac08f82cf1b0634ec1e58e2100722cac2968581044e0e9c28f42678686099c1408ee0823f154c11883cb0852382c71285bb1c56388405583cd1b060a5c156835905ae34ec01c810305562cac344850f01fe0abc15882e5175a09f401c82ab0d1a1a9c34886710206170465982a5188603b4074811f071a11743b342ad88520f2c6c183cd052e154c7058e251c4202ac70a822b0d121a34345869b01fe1a9c32a8b150a1a143c3358de704ee340407482a7054a09f45e08bad010a020c1728c6106ba0ab2335c33b12a609a22a9c3cb085238841e68dc90a66360c14b8553162902a602c83a702fe2fdc0548205010d10a61e585c50852367a32dc39307223c8c30a81d113820d4c538835f151d10a605584288caf0b941848653975a13be13e82a2885314941e585c50b7a3a542da8599166a15fc7088e89020e08ac344868d01fe1a9c63382e506120b9c1518b731bad02ae1e583cd0ca602ac2148e850b8a3882214c0ab0ca610a42e290711b0910a605583cd20e236ba055c3cb079a15bc0558d8b20e238a2055c56f0ca60f2c1e685bf0cfa368474d86931d2e13bc1e6856f079602ac21180e9053a344c1fc8e7d04ee37ec533865b043d02ae1e583cd0ade1a4c74b84291cfa0fe46898035126208a46fd869104ea19ac0558e5288530f341e5856f0d260f742018429045240fc1158d510a0e142416b82cf1ca6384c285c50b04ee37ea214c3cd0ade)) (q (ReplayFast.packedGroup 6 0x8d4524880b140a25342b181fd01761fb433180fb1116030c519841f14d612ec2668bb1136108d605480dd0426083c0408381046a253c05d893f0f4a0ecc1d387ed0cc603ec4458945083e324437d872510863d34496423581520374109820f0aea0c1403c806709323f2405d87ed0cc603ec06182130702222c0fe857507660e9c30680cd062627dc5098a0b1832158c20f8a6b099a268a107c371015105262b78e9281bb02a41b88281045e02a40ba8381041e0e5c1c8861b060a02ac039805900ce0ecc0438013007e09ec60582f11fea08d41de80dd071e14ac18f814906990e3e14e89fd1402108c59e86fd18950bc649f829d1139083e140822f0152016403381ef03a2076410780870026005c01f8c0b0a860bc41c7800085e30ecc1d383931f660c1411a83c30a3d08d617882348a870ecc30c82f3072608d418282f18a220bc414e893e854715fc1704281815201cc02c828106260a8a295c8cb118a233c760889c85030a041e180a900e601641d383670156021c00b804106e214a429584810c2e189c01c83968a57419484e82e08a53074c0f18fab072d0ebe13a861905210a060398fed015205d41e583cd00b2433414a829103aa09d41c8832504d21872054c07300b20a0405482a3062e01cc14085290b8202a41d7827500b20a8c1828a271fda019c1d980870686010417c90cd052a3fdc2a143af80b20a8c7f683a7051e0a440698627219a10ac014807b007e270c13d40a98a520a041d7833702ce01ec028852b00e617041e58059011209ac13b8275015217ec8388d491a1e170c72545fb9a4e365467a85c3832e2692295c0730b820f2c1e680590ade0224135827704ea02a42e190711b3214ac67c45c39a26394c295c0e90e850ebe1d7852980e6154c140c07300ce0ecc1d388c31d8a020454585c300020c14295851105020f0c18f82270a51170e46180811d8a0cdc00045c18ff20a7c3bb45539fda01641d3807920ae1d14067826d052a00a431380a72199150e75e85c105e114ae0fe81f113aa3d5c4d04321874e14642a1830117ae3e5a15fc2fd06020afc33142f9878616cc5fe42a39fda297c86683c7052a150c7cf40738aa63b441118059074e01cc03d831706420be480d40739da201cc2a383a71e8e0a8c1b8831304460b64294c2b70a3d10b662e8daa85e3227428888cc854701640398087007e3d1c2948ed11782151c5ee823104460f2c1e6806707660e9c2168eef04ea0bd428f860f0afe165c15b864f02023b8c51382d9167e106418283f716d213f40f782a300a214ac17887431cce39b42238e5085e30a7c4f98f4b05e10a8e4a58511092e245428382a28a570d0c29585c18a222ef2216c07300b2021c01f85290aa63b445e083cb079a3cc413d8f61085a00047738a27059a178a216cbc11e6204047b0827b06ee0d64768854704460c1418c8a27085a0e9c2e0851f08660e7425d82f186862a4475e87610ec61b3436b8a93144228544d385f105e117064a585b9948e289485689ae8a533b445e0807300b20acc1908087007e09ac30443219da201cc18b852906420eba2a9c0590a8e3b440398223074e004c0438c750a3d14a618b8529041e185c77b44a986ee06fa151cd0d01d239720d3cd5501d233ba039c0590a8e1ab45ee822307960f341d380df010201e40418bc11da2033c05680bb0fda03ec10a82a300522fc4136856b013a04040d384a900e614be51f894b124226ba039c1010446151c0398101178209f4254852f0aa616e475584631d6516e62b78e071a4219bc74b4553820212a42a9856f08ba35922a9c4671d02118c743452f8a5e33b46a4866f1a6d14be2b78cf11a7219bc6a8440585a209ea151c083178202ec33187ed0446151c7688553020210641518f3f0b5a160485082fe8547020c2a98101080a3b447718bc10a5e3d6c13a80cf017603ec10a808101be0f2c1e685b9054617042e18ed085473b8c15189570b870c642f145b981063b442a98ee3178214bc7ad827500f2033c7c280bb01f6085433187ed1e160e9c02c822317ba151c35680ad01020f2c1e685b9021a0b6c18c85070b83263c328864d1d523abc2298e808b730ad408b455381062f042978f5b04ea00841d380590446151c2bb81150aa6106403982e08aa7088c0418ed11ec216cc053452f81062f0411186270ad6029c7b0450f9d5e35547528dab07c637f2056c17f040e07b407d80ad028113ce2798d28895312a426c450d9586269a285c4190201069e01481a7025d141e860850713960d84554450786b6274a1dfc3bf1d0a3ab42308d58877f08b46ea8d490a660efa116c03d045a1a2c32a80050a9e11842998d3289df28c42108a3e82c313744a58a0f02660df418284990c7e167c0b08d5d0ce619d452386870e5217ec3e144a7824a0ddc170442b863e0454771442992960c145228511056a0c7c51c400383f607f40018a24881313f427d83b583aa186437b43af8002289a1d1cd9f1b661154694438d892a2bca1a1c89d12860a7c4a543418c4e18642f2433f8c2e17aa19ec1fd0b3e0c2c3ae430f86e215d2184c92711450abe2d48f9682df07540b742ad9da20a52155cfc10556350422f8d46855711842318e54854f0a5438686271e324332152c38701a602640f642a39a1a39747278e6f0856148c36f8be6852f) (ReplayFast.packedGroup 6 0x97c153c0ab0f45097e185825e845b0ea41d58fef0962077431086f683770ea41d58fef096207440cfc615072d05f62608884826b20f40bb8fee820b3e3442140ef87520eac2f586150962028605084c7099a21f2050c7e3097e1f7a027c4cf09921f8a016cd2301ca339a007c3a5075202842018789045a157c31080a102fa1f5c007885103e60eac1d484b1109a215404f885b0c6e131c09a827904ee3f7c0e883551071003e1d583a9096221340f98855040e211c21180c70c8613045cc811f013e03bc027885b10aa190c26081f3040e211c21180c701de05ec1f387270cf6067c01687250df63de41f0876f04fa0e6c2f681bb034620e4082826b001e1a44350903f043e35e20bec3ab075208b431080a10962213442a8789040e211c211855f0c4e031c06088e71072216c1bd85f102fa18dc157885104020a9a157d0a504590a9e27183a7075640b425f8a6b17ca1c941ac871d0d0e3b2425284730da5028611688550f121fec3108627040e211c06384e3074e0eac25d80a110a2080478387250e621c7415387d709aa239c426883906f605f43a782bf0d050a9e42d8789097621543fd80a110a23c1c393873f0c86100415382af1ff62132050c40101410a062d38fe4845b1e243fd822d05010c867348e73089a394a116c22d10aa216c31b80a1013e1004060827704f21f5c37b81dd03aa3fbc280884d1f42131c7ef88388143215442d8637045a0e941d484030976134426b884d0fae05ec2f682a70c0a046408e87b306520282140c8550f12081c4238423074a2144100864305021f5c42d84cd10861c9c39f8321054e0abc5f2884c8643100418ece8320e236b215fc1310da50abe1d483ab17b2180c41c42a786b20d7c41c829784d609ea140c207108e215406086430402158421180c70ede0e6c1d283a9080612ec26a885b07ce2e64395884d0e4a1c9c29885ed0df61cfc2ff8f790b22164c29083df0a25099e1d383ab046b04fc23f422d83e63d5c3eb42078ad60e9c1d480db083907163bc82990fe5058675b8e9108a63afa0adc1851fdd04d630c8500824320547b440f5856603d208fc3a50752100a089c31d0725038e2c98497206903767688fec815b26ac76340738c6212bc039408986be22ca039d001088101460038a3e802f13340fb8f7c800b201c3f8829b0ff1000603980ad01ba154c0008051148d000603980ad01ba154c00b8059000a0d0c03d80010111005e2e08806800301cc00080dd0aa602b4002834300f601641e683a7044a09b409d802901c6048c00b40e3870e01641538295022618b41a0816903d9005e0ea8ab2800b0164000807301ba3fb408f80ad0aa60f2c1e68067029a021c00a8017007e01040908291052a09d40ee81d5036e3af40ea8ef504d609d40a6827d000a038c2f18305026a0aac1b089a4826b289451189a713e6133428140e383c609ac13a85d900060c0477f851505860b62002c5df0bca163c182800514463b5c286400581c60a7c63c800481c7233c07188b08243189c30c85df0b2e14fa06ec0ad118601e402c83a701ba081c05b8f250fda032c60c83770c1a00a206ec0ad000201cc4618c7713aa037431c8081151607f403c83cd00ce0ecc1d389a1099a048451289fb0ac604d414b8a1f077a287420f90ba826b1fe44618c7713aa268406e84cd03fa178c78e858f092a04747e384130e5227cc33a818b02b60abc0998a88824301cc4618081151601e4000805900ce0e9c0908305060e2a242d48321057d04864618c7713aa18e47b740e3899a07141b08fdd0da103765038a47053628a2056c0010153192c1b88f2e800f233c14e8a0080070e9c1e1909d07050006039805900ce0ecc1d380a901ba001c04080790fda198c403894b148a000c0568381042603ec44580cd000210ac51c83c70a220c1419040018152001c056838101ba198c3f68213111628c47858a030aca05d451f80811296000c522806702c20002056c073000e0204054894b00062914403807900b2019c1d983a7144a0c342888a3909d2038c19b83850852033405685b881c702a409a400781ba02a403983cb079a048403d804104590016071842d0a4a00140748d11000e33f2116c94b148a234411688c302ea28fc24c80e3085a14941df80e920e23442116cfed146208b451f823503a207747d58ed4845b126421080e31d0210b4291822c846b05d45128641046a26bc13381d5052a0a3c30c826304d613ec50c89f5097622cc523426782ea289427e8ed5097618641488a4704c609ac1b088b3143108d6780820b075e06da090c0dd015201cc02c83a7010e201c5228235147e05d46668211144a230c25d8ed50c82186414a8ff10522291c0ee826304d609d450c835d116604844d7423580e602a406e83cb079a08d44688a45092600160718d171d02148c01b8b6f000908d603980a911a20164043842114623fb4133420f9f4a22c206ec073015202ec02c803f010e09e413b80dd11860c9481b40dd900e0222054c07301520374107874504ee3c2a107c0a901ba084c03c808102ea0e24039805900ce0ecc1d3820f0aea0c1411a8a4114862524401834d016a02dc1408b40869b200c4a48a41060a019c1d983a701f603341408f4d16810a060f88511146e10ac8588a0c846b02a406e8213041e02041c083b3074e))))) (q (q (q (ReplayFast.packedGroup 6 0x156a11ac51b0a2e12543db88f3010a1ffa116ce6b088e395210fc4891119085e243848b0f79083626b87ea83e7122c3e241c5874a0e9c1d58e4d08de391a0d1c20d01022aaa0c1c3a5074e0f4c1e885591e750606133849709ae1e8a0becfe50c2e0e9c1d58cbf08fd041e00785cf14ca0d6c7c28844814b0e9c1d58267050225443d68497106100e62d482fc806f041c19d82b10d3e3c5a011c183069d007e00f9071074e368c1d48da71b56101c00f802301be02ec67b8037011a0294332866d0d821b8c33483a080470e9c6d183a91b4e36ac20380230f1a0e9c6d183a91b4e36ac2038865069a21840ba829f002d008e1d383a9040e105420b861903aa40643be401f91e6019c011801f06e202ac0ba8f3b042615d480f8305062620343fa87a7100a3f24404401f874a0ea473d83a71cee007c1038038803f005c1d283a91cf60e9c73b81c5003e00e63fe84071d01008e1d28d9f074e39dc47980231c4a093c12a83231bae3a4c00b85350a4a08ac344868b0d2a19541f4829b0a9d008e1d28d9f075239ec4798083010a008c00b877d071609f472780391a2200d411486890d36087c13a8df880730e9400b838b04f2393a011c305074a0ea41d383ab071217ac1cc8371001e185c30a86190c960e4479181d103aa12e420e80391d2210041828023074a34446058ac51d0203a484d890e826b192c1c941318ac6158443382071041048630f86150bc1044e29a84f681df359c22a8eb8803f0e9c1d490ca802f005c00786811399005e3be800f801e007c80a885b022620e42f787d701de215410388470b92214420f80168227003c00f901501de216c42a87d7040e211c1d583a917b221342e4885103ee107c5f240ef801e007c80a885b0fae0d641af883904d6028605d827a807302840be87ee803f3e04007c00f01de00e400f8130820b0da4090401f820a044c00f87e70f96081c3ed842306460e643f1825f057d007e08284bb06e63bec09981f906fa0b94103801f0a2e0e9c1d483ab1e1a3c8c7b481bb0646185c30a861904962c842948295090a030c40284dd069a0f9c39286fb0cb220243fe87ff100220347bc84a30695044e153837302263c8c19187a6826300e4007813106360c4c07687ca82631f441b98f2306461fd2089c373064a3c8a01cc00f01de0414089803906ce081c1d383ab02ea04c44358845106a223c063837b02f225442108879112a190c5f54131840e04c4414831b0ff904c60988175026a20ac18d8804826b0d7c2f78421002d04c61b3882506361fda01cc11306ce04140f984bb040e007c28b83a907560b941be813306e205d40988135107620fc27180c70842210c392865902ee05ec41e84b90c2a18842f58397049600e209ac13306fa07cc25d820702f20d7c09a88610c7206042eb80e11df1060624c848f10ce0a0442e413582f204cc1be81f309c6031c32c81cf0cf21b1c0d18181013e098c13d413183e621ac422888f09c6031c0bc854d0e623c1c44a4113820a081c08980c701561ed2089c20702620d9c08281f30976044c05587c90f5a1ebc2f7835f02f20dc40ba831307261ef43e08617047a3c1a089c20702620d9c089817901561eba098c3a70756138427187b5046a2172089c20702261cc405587b50f9205d423d87bc82270df4172836703e6146c00f8517074e0eac3648683026204dc089824b026a02ac3d787b7030212141318627052104d63e4826710f1044e28d8517074e0eac05587b7067e1212082c10502ea1e52082c799020a1dd40fb82070f1a12ec2b08643083e0f9c39682170f36192c103878d09c60e9c1d583670f0a0dec09a87350b360dc408983970f02074c2d084850f1d085e32184bb020a1dd40fb82070f1a107c1f3872d0ac2138c1d383ab06ce1e141bd81350e6a167c2ce878112a21e3a09ac5ef0f3d0416103878d09c612ec1d483ab020a1e041be8efb0f3618fc2cf87990ac2107c09a87250d0e17a4590822c826b18fc62584f10ee21234133878e820b082409a40ef801e03bc3bc81050c961e64103878d203a0cc4589821703de074410483930ee21e547f7877506b2190c20f879102f6130408e8f58820b081c3c687990ac2138c3cd863d020a152c119831b0f0209cc1be859f0d0e1cbc3a08795083e15ca082c79b0f32081c3c6877906361e0439783d7020a1e52139c3a9075617a4258822d8f2217b43cf410580ce0214760877081df003c08280ee837706ec4468643112106ee31e863f111104d61b983e4823f0824191837307210416104837507220c8c0608b9d0c3208241ba8391003e145c40e85d1052903be007811f020a1cbc15780ef037604d20bec17d111d06ee40084c1100904d6007872f040e0d541d2831c820b06ec139822c81df05d418d81f306ce027c103835501de041441d8825018e211426e88430e4e1cc433d813506b2077c0dd87af107a05ec2a6413597c6241c09a4105840e0d54082838f09820dc40dd8884871f05e41b380270a360c6c161839b06b20e3c3b5811906460b621cdc17903e61b6433d872707ce0e3e31985ea81df0c6c0f98367013e081c430883f1056138c063837b02f2223c07781a30cf2196409980ab0f790d561a68889084621821a6c421084a2192157c2070fb61f2c0ba87e308420c6c3e887e3055e0afe26987ea855f) (q (ReplayFast.packedGroup 6 0x1ec405c81f903e21e1c05b87d48173028430681c10266028442c80c3018a085c0cf80c306fe1f540bc81cf0172306a10bc6350bde1d842c98600841b028430682030142216410080c306fe089c112833901920d441a7818f00460fe442585e902ee209c3ea84df098e1004106828504fe0a0c6f182e71bda0ca419587b10c22215a106c227044608946ed8d6f1b82157478b869b0d1208ac114850920c23712101c19f0fa5080605081cb818609f400241c181761e1a06dc82706c21f3a050c0a101b5063e1138223044a0d441a7861f1eed036e0c7822705b6036c21a418f8646030c3bb829d100d046e21a89c881b73bec113832703821c0c16c40c78a3a089c1118519063e031c18b83190f75031e1138223063e147428c8f5300721eea061c18f0396030c82b820d01b610843cb40c38396063c06382270446089482b9047051e1ddc313855f0c3218843cb80c303ba07547ff835720c6190c3c382030f061dfc26e811b04021e7410b83770ee5085e2f7820306fa13740bc8843099a1c9466d86c30cb20ba41a4420186fa089c11182251c1a37d410f8dce82370d640cf8216818f031c0c78223044a411c147861903aa046c80c87f88237063c06390470c4e3ffc1128223051e075430c811b20c6209a08dc18f0396031c10088530c86046c1118257166e021403387b115ce156442b411b84460c14194832b0f62046c42b4201a08e0894111828f03aa1864831411b89322b9c62580670e52096c3a6811a818f072c0c78233053e036c40380c706ba224a063c0c70402088c1129047051e189c2af862103ba078c7ff882d046a0c141838257010a1efa11ac64706f210c466d86d509761bfc206840b07660f7424184b710e621fc2d08137093d08ce0c7829f044e088c1129047051e1884859884081b7036c43141cb8396063c40188870446089482b9047051e1e4c30c81d5053e418c427421f868a0d1c17682ef1dc108360e5818f01b6087c1068792843f072c0c780db084a108c42f42178f0e1e0c1ad8772841b107c3c5420796fa177a0f9ccc119d106ce26b881c81b7036c2b581b2822304443a741cb831e411c1118225051e075481d40278b42009a0d2c22504f6027c0d2419f818218320c7c18f1026206c14f87f10d021dea011c227044a0dbc011418f904607cc10387cd06ea206c31b819f031e20442f786010ebe02ac3d480a10ef607e410681cb101e3bec40f84970375081e1b88206841b072c40780ab0f520c2c40f84d30fe1081e0c788110bde07cc0508f0d0ef6205c5d0881a83970c4c113822305fa0bec30b81ca83e707cc1ac818f1022089c16d882306be1f3477d843481430894050419f833e208a0f9c3230fe1067e2c7822703e60c9c0cf41f38b26207a0cfc37105b5063e113822506ca0d3c0e8819f06a103260c780c8838b18fc61440d1801e03420ddc59f026619d435c874d02ba33442e581192041068e29e82531e69060e7f484431e6505ee2d2854881df34d43b28b4301dd056e22f84491d1504c622d8459088a3a3a090c4c5099e132c57f41079a16397c0cc8d428193089c11285f706ad02967c281dd0ea9007e2d0801e809f192c24d4027803e04441b6401f885e11d200cc5650ccd005e06084a8801f007c00b800f04ce0a040bd4017874e0eac007847f03a602947f286170a02099c14087bd092e2232007c0a5002e041c27f80270032223c02788890262032431b81d1001e3fbc43e40c9814a005c08384ff004e04c400c87e3046a0ea41d5804f019218dc196800f10fa3fbc25881db0242039c0e284471ccd003e01380a5002e041c27f800f00321f8c11a83a7075610bc5e184711d45041e00b80a5199a009c10f8234804f121c11a4019802e02941d283ab02b60064815802710da21c425e810702fb330c6a7844b1d15041e0948016804f04a4052902b02b60e941d58487198621f42178d4b08ba3a2a00cc0170252146c1d283ab0b322d0a00bc0a50a36145c08380170f6e21c400c902b02f9006608380170fba145c28d87b7014a009c1d28019075604bc08e8cc31a9e06062228d4a802f029400b8f95042d005e0c180a50e5e005c0d184910302224414f879a83470294397801703021f0414f877083071ef4248888c83030e941d383d107a6020c11940a5880202920bec49710ed050e0a1845f088e38f201bc579006d05ee24a825e820f13b428d8517042e12543db40a5874a0e9c052810707a103261ac83610382005a007c37906fe003c40c40a5819202942438888820f0324083817b103205f407c8083100905f614e879482f7032408380a5001e05ec0d1829f0f2905ee3de8491111a156440241318ac2158c43082071031041e24380a48193029411e8489030607ca052c2350502099c05280c903020832064c0c9092e124c3de40c9911a12543e240a5874e3f9431383a9075611fc0f1841d03b6187c25c80a506fa166c1338281097605f413981bb0192223444088671132224409884dd0bda107c39a872d06c503260f883a7075210741be8499061621f44308889111e137c0bd85610bda314434380c90d9e041c40c4273874a0e9c3de87b503ee0f442a587c1083e1584395425f89261f1211ac23510e2146c28b825f0f6e125c43b818398ee060a12fc23510e208f61d28517074e3c6c1e983d1010a) (ReplayFast.packedGroup 6 0x52a1bac11701850dce0728cf686df0c2c4bb436d9dfa141a1b4c39107260d9e0ea8faa86cb342c07480e519ad0d8e0ee81d504e606da160c2c103ed0d5e18a8bac843f423410f4355821a00a21a8c0531fb107a60eb81e901f5066614284b08067345c7558ea51b5600cc0cc808d045341ac114434f951a259c2ca434d956a0c1c542434981d200d45f783488697051c23f4349806a2c8a1a3c2fd13210cfe14284b686730fbc2594331824604ac061405b80be016c037431b883e22a202ec28904e10036006805c8623003477242ed801a0bb2152c00d054901ce0068072851b003480041ed801a3fe20f5c00d1995079e0068fb083c3003480441d9801a3efa0dac00d051905ae006854482b3003439c409f801a18c2037c00d03d901b60fa835b145a3d72015c02b092a29d2015c947090e2522006c02b20e20032015c02b001a0d542238bd080570034230846b08aa329c5ac8c88801b003403783fb005500f62128a2e805730e41a8834900562d4c006806f09ca139c1a5402b813e2d641a48c33007a079c27284e90c5230e40368b8b00560f346118159131e0b3c0b3833f05fe1ad40d186e506722f7a0acc349187200340378b59186600f41e68c2308de06d460a815915aa30b20acc61b03b2003403781b50bb60e5431184e903c205644b982cf06a626441ae896a82b313942748495147901b61a4891d187100f6036834700da2cbc01e830503ce07640b9861b09ca13a4314831b00da2cbc5ac8447165101b6006806f07f601b48388c3900da00f40179071069229641888159094101b6006806f17a201b41aa8447172101b65e8803d060a079c0ec8173069e112c5e4403d807a01b41a48c3880db41c45e8403d82d601b40f58b3b06622c442da85db128219847d7803d068f0d2458e433183ce139427481d91422263a0f5c1eb08c62c3a0f5cb5d08922ca2036c16b00da1394274898f06520d1a07bc3d30a76156a036c34d00da2f6c5ac85db05aa2f242258b7a80db0034037806d05aa0fec1a8406d865a0034037861b0c520d5c0aa844b123a0ff448b80f700da177a07bc00d00de0ff41f981eb03b213ac2ed833118e2320c07b899286af2dec2ed8baa869b003403783fb06990d565e48b5d16f10d4648e834d18922eac2238b5d19290d3648e845f08922e2c5ae8c3282d707640f3834d023205ac0f581e703b20784607834f089630321a7c61b09ca13a43148b5906350d360f581e703b207845c1834d181d01b64a0849d00da41e21a6cb5d181a0d242238c088697030426c4349801a0fec037406d9dd600bc026806c868f139427481579eaa055c52043458bce092a19fcc0903ce18a417f8c01034615441cf433b8a760f1a19cc46f07750cd62ab81f6801b003427284e702420cd425e84c313dd0cd627384e502422c92198cc95175e316a18dc5e1131d00361bb84bb03b2078400641fb83f6189217ecb4512660d7449a42ef8406003a176c03f1dc90ba62cb81f681a30ddc06842e785ce124c24a894c85cf252424b8a4085cb2f045d1402380320dc401142bf8c82124463e405d80c20172158c55503ed0abe06c8028854f108c64041118222007a14dc0851fe5003e0078ff08533003c2bb4285801e2ce2141c00f0de1073600781cc8503003c7c8417f801e05fa13fc00f0b4509ce0078c1084cf003c7cb425f801e26e211ec00f109108d600788fa8467003c309422b801e41f210fc00f178d08760078bf0819b003c0664217801e2fb2106c00f2035080e0078f1e816b003c05a4201801e1db20a0c00f028104ee007813a828f003c0a34029801e00a20fbc00f0a3d07c63f6809c838312d41ce418f83ee063a08dc30b0235056e22d815a8377002430740c98a3a0322062c51d018903d618c80f4831306247cc41a58c8e3b5a061c00f04fa030c7b1419f86161c420c7c63915f1058e263903c823712647e44113806a24c207fc389116d036e1868c72819316b485f40c58b5a2fa205cc46314b902de320905881433cc4655407f8932312c18581bb0e51008e01180c305320a6c3cb402381861e1c14e8852803302e41008223016e095c03f8085016e032411182570c1a0284062819f0fa600641b080db0fd21e841138225069e07741a8862107f2019c20086eb0fca008c76087d8819302840c7820280ff070410080b9016e046c0648b370c1a088c12b83ff0142030c28e8227004a0a6c14c81131b9a087434480ff00fe058c172831f073e3ca46e8407f80fe1e5a0b1c7ab018a20ba089c0c3044a0b9c13f8df1043a1a2434a8113079a37ca064c0c304460894064411b8186088c1128dc6819335cc13f8d6a816f0ca4195811a8033030c41987c7112e07ec09986410b3e006405b82990f39006605080c306fe089c11287d301920d441a783f9110617a4310817703ba137c00c86eb10d1008e113822506a20d3c011861503a214043f0411b833e046a05cc2010142216410680b9106e0324011884b0faa058c194832b0f62215c0f886350349058e05088590c1a02e441b80c91096085c01187d5044e08941a885e9013e089c16c82db0232163c0b1867f0c0d085e26380c10fa902e605c822704460284413831500720cd205cc0b9065603120e0c0c3044e088c1128de104fe370a062c559166d02e6050822710ae0cd4050860d0652))) (q (ReplayFast.packedGroup 6 0x36da08dc073020a405412283711e0a185c30c85490032084c3f680fb0196046c605410580e604141b880ed1e7208ba153c42508462a62117c2e3166a0b6208dc45703ed001e178800702362314115c29d13ed088e5d98f4303ed07664ef88bd084227b2082c07300020dc400a8381020a156c84083cf0a2a088c20d841503ba07541f581d9088216640774223879e3c3401e82e7036b3a048388daa832308bc522403d991e00f4277410580e600040098371002a0f44021808700ae06441638f39173a041430c800f1815064600083d10086021c029805700aa0fd41a883fb00e63c3400a80130046005c11181f703222ecc170898f172e14bc0da803d991e0a9c01e42238046145480580df131e3ca429781b5191e0a9c14e89fc83230aa41fd80170086021c1fa8351002a004c0118073070207dc3908bb30b120aec258898f03220c4429781ef09420a9c0dacd551d561144754418d8456106a06fc203052901ce039818d079e037c3a381b52102156c29e84f50cc60efc28a809312aa10442cc84d10876050a0dac0df0e8e06341e7807301260d0c24b8a2681bf06342ad853d0a724204039830103c6198c06f418d80e606d423d818d0e8e0fec20883cb05ce0afa0c6c47b036a0fec208866300e6357c0c682fb0602089c2d881f6831b0fec6af83cb1746010c111805703ee16c432783f3041a05ac159843f031a17e215fce411c5e14c424d4265a09a015c12280cf052506d623d804300e609943a383f507f606d41738d871c66126c7188d050a0a0d22134c00f11850996021808700ae004c011837d04cd085615b81f680e70cdc039855b079e14f417c82150cc640bc16482c70861085603983370ab614f417c8539079e420419c88c307d240bc164843080e701cc19b8265042a2c3476a84fd00a6033c30b83fb00f20f445e0846284cb01cc23d804307f606d604384fb00ae014c30c80df852a230a00ac0151e6d01ce19b838500e6006406f82c904f60df4626864f036a198c1818eef085d07267388d4508d239b206fc1c900e6006419b837d01be0c14033827b00022e8c23d866301a20fd447790cb04d20b1c1818eef04ca3e1c4ea81a513423dbc235894e84cb11e413282be84d30bd4170841d055211e413284a0839301cc00c833706fa004c19c826905ea0acc15b8c0b03ee15a4000854881bf0cdc214847a80e70cdc182806706b209d4162837705a201cc134847b07962e8c1fa90cb07f6037c15f81c90a5e194420f8dfd0226345a134c02306fa31340dac087008611ea063c4f320e204e2039c36b06ee0b141698337018e01cc2148337018e0df413a84af0cc60f441d381019782151c0504073866e0df4626864f002608640438429002a01cc08089c304d10406310837d05ee05ac52781b503ee06442c68433131d01ce19b837d131e270c1be838517463b8c1728fbd00e6040420144af866e00045d14429879610a219ccf47067112961b883368673004c020808704ce0b1c62641b783a606da051c4ed014507c606581f080d318d4034400fa08e003a058c30d016108ce2d98232842f081c10b4201840e08020c6c18d067106262f98188840f415c01141c380fa01dc0418023005105ae118816a8007000c7cd40318062070a071c207003101a618580e2805f00bc03442f985f22e8a058c49101610ee61af8ecc841b420c106437f894a41c41dc401380263b7a160c029030f061c1604139895e0dfc09c44af9d223a542348d4c894b37e473d8dd71cee023c74044a3894634ec2258e22877335dc1dc8daa82df0cc40b744a3888e118469e44a1928a285c4d48c4f1469127e17f908302810fce1f9822305f5040e6cb8d0d1cde040c72e449d805203340f8449b9c66390468281031b0d099e8418266890b0edc581436f8d0a0dba160c019058111ee00083d088f311ec23c43a18742253a23dc9f306c20d6c50d4479934a26ca0e4ca431292288c0e489ac88eb1bd460544738c762f8439142c185820d4a238d07b08ae3d92053c1470901009601280a688df4194170446b92863e944964093812638921cec39d013d063e1af818e88cf35ec6d48da51aea00dc6ca44638cc603ec18180cb044e0ad4014431f998a41c466a416b801205aa172c2e5063d04062a38f61020207dc21984d8878b0f0c1e2837888ab076c04e8140886b0b84218c43f01dd0086010806e860f25245118307141910be0f68598873316bc1cc42bf928a287451982bf145510b62ef82d3068110ae25e89ea827f018409f83c688532e8c4c744078a2a16621dccd6d1b46369c047c55d011e101c35983b8883b0acc181440d85fa24f2205c1ed03ce0b821fec58905b50fce1be82fe87db0df47c4416f83c605ba1f4c1e31da60a521f3c2d702e10f9623c809e87c32ecc053887487bf17d415843dd8c7a1732051c0a3099a12fc4f443d78c4e18642f043bf8a76402a1ddc27f0bbd0ebe24a88ce8043006c01043ab87da1baa0f5c16b03d50ea61be809e874f0c041628302874b227418388c487430c1c509424b9abe092a1cfc46708d636f21cdc49507350e7630585af03ed0e6e245891287330f0c2a4439589862b021b7ca7906de2b1a1c7c4bd123d0e2e26c8389850a423a0f0c1e11e510dfe230846308ba3a621bec5b10b5a07da1bcc2850297073425b40218042) (q (ReplayFast.packedGroup 6 0x366c8388e5482b70a3479540438086056a098c7431231010e098804308ca0c2a021c13100863a521c2c27f056215541c443838706116422d8e54870739c42328e4e82c30cdc771898e82b705840ad8e99088e3aea1c0ce6d1cea117c728411192be25a44ba811112e50dfe47888e91236044448943658986246c14f8afa86c30614259435f872a2b221aec9ef0986279a1a8c28d03ed0046008875a806f36cc6bb8da7006e35f21a4d08d08150d1e6fb8e0f1cf200dc73f4339865a001218dcdbb20e23a52188c1d91176108c4ee430f8c3e189c315839c8617113c74442a392f20a8c22042fd884a121c24a88a685530b941544285850a12e217dcccf01ca33fa17cccd501ca342217bc36501d203ac65d42f199a63412176ccfb20e23452172c8d511920d7446342df874a2322132c3fd04c90afe66c80e51a210ace46288d511a62274467863503fb07f403f40f381e623fa0c7c8cf116223540c788c68553232461588ce841f2324467820f11a903fe07f89bd126a0c2c4eb428183c61152048c0911c4d099e01481db03ba01920a1c1431c71099616d909305c509160f18382843738548388d8084270bf4206897d06b625ba00ac537002908362008f9483ff0b5c2f141e583aa3c8201dc03b11a507866dd8db7089e36ca0dbccb90d7506b61be8300803b2274469830d1191006e29e81e4801b006c00e84ad001906a610f83d8831b3b4463f8f9a83030484264842a802b005454b835f159d05f6661817d08ba060209cc40d002a060c4e389e506ba274208dc0870a6e122424b834681e724941ae88f081e323b428384250e8503362fe80b5842602d4492842315c902d620f84251221023e22e845b1ab5021e0438489091625ea043cabf092e25ca039c97905c101c603890711c8e39246e6808f1be101c66c88d731ad6023c6c94057939e14dc02b840d0922276202bc36114c1015622f84491c99014e7088e891cf600dc6fc403f9a4a11846c740158a6e275a009c56b2199001e0ed81b6800b001c00280bb070e0e044614007800a001c05d8022800f001405d8015000a00fc00380a90b2e0332003c005007e021c0298057041a0f34027818d01be03340338005007e004c043805700e603c40034015800a02ec00280b5041a0f3400a8005007e021c02a8f9b079e09e421a4015800a01c40798015035a3ce2078c31304350056002807101e60054106804f079e03c479480ee81e3001401f80f3002a07540e9820d00260f340338ba320aa3dac313811b0502001e0ba8006815f186427d4071800a03c4057815900e202d60d48f38815f001405d8005007e0054078820d009e0f341e7813903c203ba009c0af002501c603880b482732e8c0ff8139094a0e5c17086170c2a0b0c0c5905481e3077407882ec843f142c5e0420d841a0ffc002421b84ce185c1c9421392522c1c2108ae8841b001405d820c800f001c0c8420d800a00fc043805907a106a601f81a9035a0c420f8c2f1129507a6211897083973a1c8388db0834722ac18d88a4832f105c20a900703aa078c3174139866e07fa082c6270c3210b207ac385075101e672f8d19032e355a003c03d000e01e206ec0dd200d038e1d08a2881a3034454d899681a3122c1c640cf8c3e18542ef4079941e28fc573894a80e70dc4461404f8a2a156a021c44d1d7100160398005009e00040e58079079e010c1a085e30236165c1fa81f718ee01c413f817b019e09d400086631f360d0402781cb0bc6165c0fb817b0a5a034407182451f0e04e2071c52d01ea04e2067c26503e2083203cc073000a013c0e5800107a21554174807300020f442aa8005009e072c1eb80cf18ee01c403c866305623e6c6af81a309ea27540e580d10056268407182751499038e08284cb045d033e011811b03ee010416f858b01dd00160398319064e000400285d90ba6176c2cb82d305920b5407181f70a5a0f4402183fb09f6005c06687ed0cc63e6c0678245005605ec081862106a611e2067c52d04f609ac09c40cd9186080c08d400580e60c9c06683cf0086404408d8c77000201cc066832700860f3c808811b0cc63e6c3f68319060a019c0f48005048a0fec068817b005607dc067845708f211d40e441e98002010c1e790110236198c7cd8f8109ea3d6c1358f3504ea14b409cc02b08f2040a05cc0b914b6351a08dc013002a0a0446140cf93aa06941ac89a109963dbc6178942819b033408d807305a200640208001063207a43f683d101a2068c158845708ea04bc4ad80cf09ea428c0ac411b819a0b4400c82c70082000403983270026005446180871e8e0a047f680550c4e186431082031f36163479c843d1e021354015822f023600f4740411ba0e211946dd40cd819a01e4038800100e607a41e885dd0236006413d82e105620af4205802904da2e9c10f411b80e60c6400083d10346198c7cd807900e231dc193827506ee3db44ea800505620414015822f09962682082c4d907ee062424e40fb827241c4695839f1a5d0336039800106320f442aa81a3019a0b8439080ee819b0c9c1e885dd118609d414781d503c63b547cd802b06fe0fdc06340cb844a0454832826f005101ce0398105061e01cc0828213202a046c10d80790fda03ec1b88f05019a032c30a90171815046e03983130002046a117ce9120e2) (ReplayFast.packedGroup 6 0x1d5c5368d5c807f001c1ed80310bb603dc2ab82510592008c18281f70afe15f43a4832905aa00fc13b80bf06e900fe1e983b3004607dc7f68f0d0a9609ec136804901f210ac8668619009613ec25d806d05ee2edc18f8eed007d01b603680150a0e084c08e863d027100c6011800707b600c42ac8073016e05d446140b784ea09e41ed8555000e07dc1e98ef51f2a0b4405081d103aa0fdc024809d01f101ce0188007041a0f6c00380311e1a156446183db000e00c40398f0d0ab20c1477a8f9503aa12ec147826b08f20bdc1558119018d01ce2ac8a568063008c00383db0a960c1407b82510aae00c413b82791e1a100405980bf03ee33341e984fb01a603e41d9863300e5015e1098507002a015c2488423026101a661483dd016e2952018c00702ea0f6c003806904ea0f4c07b855704a2008c168804902da034c45180fd092e2d7c0188d9f1bf2044c68840d3852207c40508627004901ce07e88a30306238a034c3db000e03dc2ab825104f601a420184fb09fa18640e881d5052a11c2034c00707b603dc2ab802303ee09442a5830509760fdc26881370c661864034807301dd01a613d80d304d60ca408c8305051a0c540bb81dd0dd6228c07e889f092e3af4034813318522d7c4888751178a2392069c3050652034a09bc4bb01ee3c2476a81d103aa075c2ab802303ee0924146813701dd0a3622b80d2849309ec011826d04d60a54313833b01a7046403682f706162edc18f845f1b1e1da46e6406d8a0e00541b2863d16be01b2063c8b111a2231c12488c8817707542804007800e02ec1ed80c70152034a063c00704f2006413b83db016602fc06385d50656155415881c511850a0e84081fd8522230a063c007017e02cc13c801904ee0f6c2a5830507a614ec0fb855b062a03e405080c681f30a0c1f040eb81d603a465b90711979034e19180f680a300f402882b2800f001c19383db01ee0c8c00340bda0e20e22003c1fd065a001a030c3df06a5001e07c828d07b607f42ea800700c209d416880490046230c10080d307a501861ed800703fa0a342ed82bf00460ac460b827b0baa230c1368363052a01841c080bd07c200ac11682e4857f09ec15f826b11850afe0118479176e176c155838100560b1c1c284d8851b07f418c80070d3907f600381a581ee0f6a006c29506623dfa003c00705a637941ed8559001904de011806b0aae0d42063c8df1146227c47183d3076604da006c00704ea0f6c128832906ee0b44162800d0046155c0fb864f03fa01ac14680ee801b0124100837503e210dc21c898f09b2031a003cde507b61564003800d01e7193c0fe806f80d610ba003c329001a0f6c13d80190aae07dc2bd857f00de09447f6826b0a960c1416a800709020f4c4c783b3045a2edc0da80f30346243c0d281830df101be19483db04f609b41288fed04d60e1c006864f0032152c2ab81f703da157c2bd88ef00320b5402483e1131e08b41998bb70e8602d2006c3db04f60944006832900de00642ab81f7182e302c04a907b00d6051e0a386eb016a243c02680cd8b260c6a037c27b00323fb41b1826d052a085c313806f017a0f844c7822d06362edc11780cd057d01be313801900c30d8c1c383d300de004c03083fd086901be012806f00922eca006c00d06520f6c00c855703ee0db41b9856d0806103c1e943738c9e237c45180fd0932002c146804286db0f6c13d800d065209441358fed06da02d4078838086db0e0c0da4333845a2edc1b680f2801b0f6c19482190c9e00642ab83d303ee003403583330016237c451849901f90cce32781e7081611d419984d8801b155c13d801904a20e1c1358fed04da0dcc3138621001a0cee02482e107c210c2006c2c70b1a00341c5833a86e70e1c146842b07d20e320cdc19b033a33b2160c01920f6026c16042bf9bba36ac66e90c91d0107161e983e10141051e18a81c480df04b40a3806e83fb013400541c591be228c07e889f1ac207f209bc59f091a04dc23b84430389034e147810101a60f82026c8df0926228a017ccdf1a32377c6d6804d005d08b615f907106e63322115c20110ea07c6061828e832308e4014407f924a130c48d4051832208ac0f88ff500fe0142115c22b141d084668c80e519bd05b6108816d07ee13f202ac055045910b6451848911c5056e146815a88573bfc14a442996122b3c14f892a88431244471441f8416135c20e43bb8c920eea20ec1bd1e4e025a1f9c27705120fca036c8b50e86230403688f6882329cc53f835b13890fce1f981be85f30c7c17c80e520e233ca206c28906ad0ff6037801087e70494096821c86af0d5c5e043eb9c96111c72d42498c8a01b206cc417082a036412443e59e562d5428a833e82030404100851501410ea63dc890486eb0a3c0ee81e306e90e96457897d053e2672016c02d1c12348c3378e988743030c37b439f883e109447c439d899a131c57d8ac1053e246a157c0f1016905ae0d189830846265a051c425014503560b5809e80a703541574037976e00dc838805282db08f40b64397883e22e21cad02f066d0e361878480871336cc2298dba80df06c40d5806e82d705ac2b6415b9e7a12ac1f2815a811702740a34031a0e20c6c6648cf71aee149c045803087070d941c0c38307010d96109849700290d7e1b2835e8617)))) (q (q (ReplayFast.packedGroup 6 0x8ac14881890c3213ec4c7816480ff01cc07e814d114501a680283b104b6019c03f8305062a005c02a827d040207c411582910312186427d898f0272143c03280a3016a0e74188400f80020ffc13d800707f63cb402c900507620fd401180c70a96155c0fb8305062a0b8415e87210b0a0aec23e819700d2003c30c84fb01a501a62168068818f401403f825b00ee019c13d8023060a0c5417080550196031c136813106960af408780de80b3093c128805907b102de6718d1b1c0236c40728112816308c4004840d0815016600083fb0a8e008c1fa83b100c60de40fb8251049e0ffc00380b704ea016427d80b10c2e028476583e080b3094412780b100b209f420c8165126e31b414f856f034601940f981551ad105965af806502710166128824f016209f4287893718da023c14f8058816f018c2a382310012008c13d80b702ca193c205416580460de427d84fd0c2e074c0ea86eb078e00941518480829b0ffc2c984971c0a36ec5af81131a3d04e675f8db71ac6380c1f18ea6820f066c0834137952e2a9c14f88f4825f012c24b893511360a7c49c40cf8852125c1d2404b917e275c14f89f0800f033c0258007065a3d248408167001b003446140cf80020fec02583ff1ee6033a078c41d04f5033e000804b07ea0ffc00383fb065a059c023802f87b233340a68023060a0c5c768806102ae0ef41e2803d015a00ba030cb5f041d012e00083f507fe011c00383fb0046033c1e480611eae03c415882d1009502f6015803d0179012e2ea80231d923e6c06b8361000a0b1c092858d0c42230c097804b043904be0158b5f03c201947768ce481e300041fd840504ea0b1c76480f080c3000402380cf0792001c00283ff07f6008c09782d112b6248c084810b08fe03c40308f9508f200ac08dc2f7031d03c62ad8f490729033e16880ce81af2d540c283e4819f00041fd83ff000e0fd4067827b008e035c00283d920220494078826881af00041fd800707fe0fd40678023080a0cdc13a82c706fa2074764830301e2105c2a088c304ea035c1f940f184ea2f0403183f2819f011c011812f05a2256c491810901e209fc4ad812f021612cc491811b019e0eec1a980ad005611e473640f1800a008c19b837d03520c0a052c495099211b203fd00702721052032c38f00fd001e00382510002011c12a854b05a20ca418a832b07f6008c2ab83c907ea0ffc0fb806512b6160c2c38ec909063dec5aa406585a2008c0cc8065014a3d5c764847f131d0296097813710ea10b44c780f105290196168827b058e04640118305014a129c40e8ec900ca11fc014826d003d029616382d1060a04bc09b806910ea029420a8295021f034c078c1d509f9001e1688329062a0cac000804707f6008c182800700ce0f2c12783ff04f60594098826d01e2043c1a5416581fa227c451805500e60cf420f88de81e304c47f6826b024a043c06984fb06ce13f2069c98f017a243c05a80f10b2639c205eceab1d5e113c754400787b2096c16883290002011c1fd80230162151c03183f507fe07dc20c827b1ec20fcc05e4001800e000412a800502ce0524192808100f63d2484081650592034c46141658002001c12a814921023d240028081064a059413a81fc82cb001c0008255000a05940a4855b077e059c21a400180020f420afc2130a0e00540ae8ebd0ae215bc0af819f023a26fa0aec2130a0e005475e863d03410526195833880a7014c20d4133818e29bc1614055914603f403985930c6a125c02a406b9146108407e40599a3236b40898dfe80ab228c07e889f1d7a167c0998d5c8003001c00080550c4e001c002824f00b20bcc012813080b3015400380590026001c002832b00d5051e0e682848273404403541378c42189c1638902826301f40e1826d03e10156003808100a9046e37a895b014d03ee01480530755015602a8007000302140004055800e0014195805481ef003c012842a80ab001c0028323062a093c182805505920b5403e806701a6163c07e88a3113e01cc099859f0c6a29a446f8f571d7a06e2069c295001e07740f19069022d0156003805900aa100405980fb00460a640214055800e00141918315049e0154069835904ea0a4407e88a3113e125c0fd80cd0751034e03e805904f60b8406580ee818f09bc15c81c280ab001c002807d0646093c033830505a209ec02a80c7024a107c0e180950136051a063c023076603f44518ebd0a22238c1cc81f7017b16ac37a83e080ab09ec0118fed052a003c135827303aa078c08780c71daa185c01280d3017a046c02a40bd976e02f40a4850681a706d408d83ea818f008c327838d131e06d41578bb6803315ac00c86210ace020e13d82c1082e065c0c380528103020c0408004816f189c035853f04da0f840094069914603f444f859f1d7a04cc03487510e9619dc35b815d1e263342058c35704b501ce3dc895880db0d8c19183130559012622b818b030e099a01fcab708462b3200fc8a301fa227c471859f026601a405887510e2e19dc00f815d03f223f2018c4d70182082c13d81b3042e1072003c0311eae001a018cde500620b4c1ed80070062176c07b85570592163c011854b060a3c3401f81f70afe0ca418a82d5009209dc20083f902fa00da024c8a301fa227c75e84970b3e04cc11683a314c6) (q (ReplayFast.packedGroup 6 0x40d2807b00ea010c17190370046048c014809b84da230a021c02f001e004c0d2807b000240dc04d804305b9026e017800f0026069403a807b0046048c022c029016609ea009c02f001e077c00380850046098412b83350462002400983ff07ea0f241fd827b03ca333420b864f0a82034a009c02f001e077c003808504c2155c12b83d30026333409e8f6707ee2eb420c813e802700bc007808503be001c12b83d300c6008c022827702e2098432780130806026c16d812b0235004e04283d31e2a05c42ab83351942018c118800909b2049c219843f02b60fb40098b04808b09842ab833504ae09ec05f80b307a6032407c80a0805f00bc0548006805f00bc17140438046230c06180ee805f0f5c0be813505b60434017804504ee051a017c2db025a3e542f1855507ae008c0be813504f603c439082bb00860fd41e48415038e02f407a8479007a00ba0c0c03d01c60b7c15440e3800a08440db80e309920c1a096c5e307f60fdc09641478742230a096c0230aaa156413f9033026a0b6c390812d000a01ec03a8ca1028e1362096c3d707a6087c461842b048a0a52029c4d7024a04b4764820b084e100c02982a507e105ce32485e48073090c01c4153998e3ebc6ac815319c1049e1fb828509b103d610281271d9203d403a817282ff022c23f4033806635520b5ce6d1cca11446a240cd9d923d5c06640d1828600dc06882fd02d6122c5bf839a82fb15642f14169898a133c2424015802a141c109863d1d7a23740b4841102ba133c4df4169802a084c31e88dd061a05a453f416d89920d7a0b4c0ff061a1bb20a1c46701ee41c41a3413982d20d3208fc4ed0301037e10380de810302046f2411b844e0d52078c22503ed034e0f382da80db06041ae400f801e001403683ff034901b6007800501a601b4078817502360c4c080c2e716be2354458889d11a642c446240f180da034c003811a80db003c00280fb00463d5c40e801d1e462e74104861901e20a540368f4907b1007600382e716be007446a832f11a503ee1fd81a481af13ec27e861903aa1bdc46140d3801e00140d240cd8902263a007c0cd001e040408d400f823e03341ff800f037e3b245b4819307ea008c003864f01760b6c069898f01ae0d8404681071a0a38fc0748064811b3a946d5808d1a2d034e0ca858b071903360668001018202fc52640cd801e100c000827b01360b8c16d810d038605b4390804280a715ac02980fa811b023409c405b86fa034a007c00f02ea0fec1fb800101da0e4c1c8861503a2074c16d805b09b2263c25c8f430e41016e00783fb00020fdc0aa8175036a0c6c020c90f0063164c05a400f88020fec011800f05c60b6c02d8f5709a2293401882a1008205b40fb82bb0286228402ecb5f06ca0be202dc05d0c9e003c17182db021a10041fd802309aa06c40d5812d054203344c7805b061e11f412b83cd04b10336007802302fa02bc45180cd00e505f60da8107012505de14081ac82db155c1ea854704b5028e10584d7018203c2018c2db056e028c018807d1499009e0b388a1069e0edc211816912ba25844bf8027130d05a6186896482cf22841a78423069a2612029c3c100a5028e051821482cb0e4c1da839082ab0e4c1c8861920710536687907119e9046e1d88a4c822b11e408d408b83b6078c04540c3822a162c06141459e920a0a0a0c1d9062210940ec83970621017601180070c9e017209cc0350451043e6ef86991d3d041e1b788a1084a0d3a080c323000d016e11982310012016c014827b017209bc13281ea81ef392c8388d9481eb05fc0de4079820e01e2072cd8520e2388206ec28105fd036628a85ad0289030e06182030ded034e1408234819736348388e2a818f372c71b85bf0b8a3ad2057c0af1f9a187c31380f4814302845d640bb86fa08d205cc26d0321017616d82e3021a293437a906d0082427c13d825704c2155c0fb82bb00ba079a057cfcf046e09b412b830100fa0502051c557047e0972034c8b50e8623dc1ad88c0805f397c731844f1cb500ae20a84170c3202ea003c06900020fec0068f95000e005c1ff814906320cb4195802f04ea0dac04788c30aaa0ec41e480a30055023e5af818e805f003419588c300020fec003801707fe0c6414b8479011e00bc13d40a3831a08aa047c0b9039101a600680072022016600083fb07fe052418c832b1186016413a8fbb0521016618c832b11863e54011827f002e0524196829708f20bdc0c783b107b200ac76883c301ed003600083fb000e016418b800d02d213f403483cf07fe0fd44618a2704fa03740578275007a143c04780a2815f289c4618017052e11e401e8e5d1cc216ec731400d80b2001c7bf800d04ea01a418b88c3051e3d247dd402f84d611ba006c05900d200bc7a49081001900be02c800107f6001c79683ff07ea01a41d8802e81473acc2dd8eb080d30ca402cc02300020fd41ff800f066e0df4034827500b20e9c1d8828080b3003c0028007000201a413a833707620fd47a4802306fa0fec1ff88c3144e0d0c1208243092e0de41ec827d02020594012805880d300040078007076201a203fc41917820362034c33700460bd417082b7056a0bbc4614059815e0872007c05900020ec41fd83ff07ea001c0119005001e09d403482550aae07dc03f827d03e2) (ReplayFast.packedGroup 6 0xdc41b58015059a0f641ed865f002e04140fe401780120d6413c80070b1e005c1fa827500461d1c1d88176802f06dc45888d5118e23240fa85ef08e500560048371000e09e413a85e301f6035c00e400780120b4c0048371000d004e12b8bad07a5003e03980fd11be238c2478412801716a406e40098016003c0118017001200440fb858105b2004c0958123010a095c11c80b90089004e005800f0046005c004801103ee160416c81190afa1d242bd857f05d202bc2c7801f002a0fd41fd83ff0762066420c827b04c609b41f080371eae13f427d81ef0c66004c1e7802106ca0bdc4508e1d088a3862010c021004e00ba009c03906ca04bc0678163099e02240098aa0807309840338021004e057c70d4037870e193c01b809e802b002c0078023002e002400881f70b020b642bd857f007200542008277017e0304059906d1e6204242408b01038a13f412981d5051d005601c801f001e008c0058017001200440fb857d0b021d2416c857b0afe0ba4057827b00a609b400a803b00ba01f412981c3014e3fb408581c109a201241b2808704360a7c1a740498126009c0da403b914201a410d4015823215ec2bf83870b1e008c130825900ce01f40e180a705120a1c0f6815909f200541b2821b064203dc2b7834e802b2edc00a822e8073007c005800f0046005c004801103ee160416c857d0af615fc17480af070e193c04f856b006e09ec20080c107f206640a18107028204840484037870e0a241458257026205640928218803f002c0078023002e002400881f70b020b6408c857d0e9215ec2bf82e9015e163c07683931e220e440b286330c3207bc0e881d303aa098c13b8127096a12044c7801f075a0fd437580210282243c05a812108da0ee41bf82a7154500860468d171cba0674755401f931e08bc090806c8023155c11d82588013005c005800f00720044042829b04ae1664203823118ea0024126805f1ece193c03740118072005c005800f004600840fb857b0afa160416c803707ea0fec1ff801f01461bd400880511815007e13d80230afe06641d8858105b204642be857b05d2193c01d854b0792012423e8193182e3b2406681970176007c013808c807715f4130825900ee0f2c1188083211a06ea01bc00b001e008c01081f70b020b642be857b0afe0ba401c80170076013c05186f5002201446058271080202fc1fc81430192093412b83cd014e00dc015805700e101460c38ac50386093412b404f801e008401c801700460ba407940498dea004484f8c0b085e061c56281c3160a095a01dc00b001e008c01081f70b020b641748039002e098412c807700fa093406480b30dea09ec20f80f2804300e400b800b001e163c0118515080e155c13f8ff304b205cc03b807d0462151c11f800900760eb41fa83fb07fe179413d8f1d0c6604cc778814b06a60b647d18119004207bc021c07301fa029446f403b802e002c0118515003100e600b800b001e008c26980ed07263c4481b83910b3241a459a861703a20b6422b86f5181609c41ff80bf07f2029c0aa80d0802f002c00780230092010c00b83f507f60ffc20c827b04d600ec01c8f73199a013c0fb82e90afe15ec23c8f19007a055c72e404f9ee600ec13d826b083214542038f5f1e3a3d4423c80ad007a397a01cc00f0016010c01d801707fe09ec136826b07ea10641d883fb00460124002803903ee0ba42bd8581093e1d1c0db82e511a2387c2b78e168073001401d827b04d6008c29684070b6a09fc0b9803d0686013c167803901c60ebc0c0404f996a12a403c815308f20bec458403b815216642038b35009e0b6200bc0430046003c024800b0076165c174805102de005c06f403b8086008c0078049001616642038b350afa0b643a4804f00a231d4095812302520cc41a2828f08f209dc136821b005200ec03a82f880a3003c0118049000a0f6a027c0ed206e0e441b4801103a6092a024c0490b2e0ac2024c4070ab5010e02180a91185010e005800f0b322cd406c82d9118603b41c98f11206e0e4437a863303a2115c60583f902aa014200cc33504b2005e2a383d08027397c2b78e72801700041fa8305001e008c16a82c907fe09ec1fd83b1002e004c18a832906560c8c2cc840720d215ec2be800b09fa13ec0e881d303aa186424081170032401414a842d0086019c02a4043809205aa00cc0b90129002e011832b080e41a40cc85990afa15ec191832904f60b2416a83050b1e193c021900508fa263c005816b085e0124033807700320d2413e874911da01a4283815d053e0e7c08f810e8093008c0248b5f00d1010e12780b10085004e007800107fe0b541fd83f50046004c2ed8149064e165c1ec853f00b1004e16a80170b3241a402780970026333427e8005066e074c0d484da80270b5400b90690b32013c04b857d0af609ec164864f00fe018478c88c30e9211e40ab801280c30c14002816100c101fe118807f0a8206ea04bc313064a05d40028100812b093c1ab804384a20f62017ce1b05e201a2010c271012e02540104013820639bc2998dd2801f010c1ff802f001e02ac00383b1002609ec16d82e3017a01d404d811a817b00bc00780ab00860fec666800705c60b6c08683ff04f63dcc1d880130046230c135826d022a04ec050c22302ad010e009802f001e))) (q (q (ReplayFast.packedGroup 5 0x44200dc98f081201aa00cc01d1c65005600a8013001a0014004827904ea008c1b882d720d2006400d83091e6202bc0b3834f1142125c14f81e880370e8c8388df90036344200cc4a301250056009800905ae06d4834801520e235242258e7e802b349c2258da880270024002800d0026400c1fa827904ea008c00a808502e23c540f2837104ae09841fd8047082e02742ab8ccd047a097c19f81af02460064014890f0282048411c8031009a3afa00cc005010a05c4023800904ae008c13a8371200609e40918029044608e4216801e802b0024002800d0026400c1fa827904ea008c1b88019002a0fec1d8805b069e2284083829f053a108c204802b14a500560048005001a004c801827904ea007c00a8d1b1b6202dc7508035079e031c7878eb4802b00640048371000a0034009827500460054057834f11420fec14f8409126d007e68b8dfd1b563a74089803516be0f3c0638f0f1d5900660048005001a004c801827904ea006400f8def1b1a006c683401f801209d413c8005001a004c801801906e2005479883fb0812010200ecd051b0e37ac00dc0e9022500666f48d851a0638b40898035036e0f3c0638f0f1c69005e00c81f680270034002800904f209d40118017010a05c478a81e504ae0f4c16581230256018c014809d07ee0fbc1f68f75199a004c13e801b01d6243c05a80650b2600b200dc1b515fa0c7200bc00906e2003400282790046006c00b80cb06360bb407488a1015e08cc0354017803600241b8800d000a09d41ac8023003a005479880af02ce16fc00b401d801a002413c82750126117c6c18d01029e044c6f3401b80120ddc1b58371001a001413c8275004606d4072814d039616fc21488a31e6202bc2e3804b026e0d3c45081391d7a05441bd81790bde0a7c31b80e109c615840e78a7d1dc21b1c1758bba802f16f42c985b7074a036c01f8904802b01cc2c988a2801b00241b882d30019001600280170aaa001c0048275004607dc2aa802306e2005417483d703f9005617483d70029005e002800904ea0dc40a24015802a16b400d4015802a006c37b81e31abd005684c8246800b008c003801700120054002807b00ea09e413a847b07960fd41a090530bc60ba40bd823d059a039c00581d50525005e00a8005002e33341fd847a802f00241b88015000a01ec03a800704f209d4011801707ea08f400e88c3144e3cc401e80c6803b0b5c2cc80e703a2075404e8f70802f11ec00ac015000e002400b81ff02e1005e00a8007001209e413a802306d60ddc0b88f1503ca0f6c095812307f60fd411e8ccd013a0284047401580120ddc003800904ea) (ReplayFast.packedGroup 3 0x9e413a835904fe000c06a86330c960ddc00588ef016a05b4007400b8b1e0d641bb82d711de00cc007845d0085000e0458002800300140068559001209d4011800104fe098403e800b00223cc41a083d1160200941d0400b800a002400685590002098403e807704b209e413a80230016005c2f183d10a2a15fc5d68ee3018a088404c8f7480170014004800d0ab20004130807d04b209e413a8023002e178c1e8858100162eb2006c00d000a002400a808507ce004a00ac009000a003400a900307ea004c13c827500460dc41b5837705ae0fec1d8840720d2016c0bf81990036006407f834f114205a40d3829f023a)) (q (ReplayFast.packedGroup 1 0x342ac80070bc6000400882e8800300240028001000e400c006855906820fd420a80230bc6098403e83fb1e3a01dc0a58f950b1e414c0428259075a) (ReplayFast.packedGroup 0 0x4080050046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24232 : (runProg 6 (evenMask 217) (s24232,get4 s24232 0) p24232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h86 h88 h90 h100 h102 h104 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4236 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z5218 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6412,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R Z3199 u54 54),(R Z7473 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u100 Z185 100),Z4704,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1132 24),Z5626,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2238 u108 108),(R Z6644 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3460,(R (R Z7749 u104 104) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z406,(R Z4856 u120 120),Z406,Z406⟩,⟨Z1392,(R (R Z5867 u120 120) u126 126),Z1392,Z1392⟩,⟨(R Z2504 u104 104),Z6972,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3689⟩,⟨⟨(R u79 Z646 79),Z5031,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6123,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2947 113),(R Z7227 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5263 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2039,Z6535,Z2039,Z2039⟩,⟨(R u127 Z3254 127),(R Z7645 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4738,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R Z5699 u120 120),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2304,(R Z6680 u108 108),Z2304,Z2304⟩,⟨Z3524,(R Z7781 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z486,(R Z4898 u120 120),Z486,Z486⟩,⟨Z1430,Z5998,Z1430,Z1430⟩,⟨(R u49 Z2543 49),Z7031,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3739⟩,⟨⟨Z694,(R Z5058 u20 20),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6152 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z3037 63),(R Z7254 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4502 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,(R Z5308 u20 20),Z960,Z960⟩,⟨(R Z2134 u106 106),Z6559,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3271 63),(R Z7679 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4767 u126 126),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1280,Z5743,Z1280,Z1280⟩,⟨Z2352,Z6728,Z2352,Z2352⟩,Z3587⟩,⟨⟨(R u79 Z550 79),(R Z4924 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1455,(R Z6034 u82 82),Z1455,Z1455⟩,⟨(R u113 Z2633 113),Z7118,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3826⟩,⟨⟨Z723,(R Z5124 u120 120),Z723,Z723⟩,⟨(R u100 Z1798 100),(R Z6204 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z3088,Z7303,Z3088,Z3088⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4636,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5495,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u42 Z2151 42),Z6608,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3353,(R Z7715 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u24 Z356 24),(R Z4810 u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5831 u126 126),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6866 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3639⟩,⟨⟨Z590,Z4983,Z590,Z590⟩,⟨Z1516,Z6079,Z1516,Z1516⟩,⟨(R u63 Z2814 63),Z7162,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3878⟩,⟨⟨(R u79 Z750 79),Z5178,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z6262,Z1886,Z1886⟩,⟨(R Z3120 u108 108),Z7412,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4244 u20 20) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),(R Z5236 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1981,Z6456,Z1981,Z1981⟩,⟨(R Z3203 u54 54),Z7485,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z194,(R Z4712 u120 120),Z194,Z194⟩,⟨Z1168,(R Z5647 u120 120),Z1168,Z1168⟩,⟨(R u42 Z2245 42),(R Z6656 u108 108),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3488,(R Z7754 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z434 65),Z4878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5872 u120 120) u126 126),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6982,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3696⟩,⟨⟨(R u79 Z657 79),Z5042,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6131,Z1606,Z1606⟩,⟨(R u113 Z2956 113),(R Z7234 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4440,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5267 u20 20) u126 126),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6540,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3258 127),Z7649,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4747,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1235,(R (R Z5706 u120 120) u126 126),Z1235,Z1235⟩,⟨Z2326,Z6691,Z2326,Z2326⟩,⟨Z3550,(R (R Z7818 u104 104) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4902 u120 120) u126 126),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1434 90),Z6008,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2550 49),(R (R Z7048 u82 82) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3760⟩,⟨⟨Z702,(R Z5065 u20 20),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6167,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3051 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4062⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4532,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z966,(R (R Z5312 u20 20) u126 126),Z966,Z966⟩,⟨(R u42 Z2139 42),Z6568,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3296 127),Z7689,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4773 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1318 90),(R Z5749 u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u42 Z2360 42),(R (R Z6759 u82 82) u108 108),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3596⟩,⟨⟨(R u79 Z557 79),(R Z4933 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z6042,Z1470,Z1470⟩,⟨Z2645,(R Z7130 u104 104),Z2645,Z2645⟩,Z3854⟩,⟨⟨(R u15 Z731 15),Z5134,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1847 100),(R Z6212 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z3093,Z7333,Z3093,Z3093⟩,(R Z4120 u126 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4646 u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1048 u22 22),Z5504,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2155 42),Z6615,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3375,Z7720,Z3375,Z3375⟩⟩,⟨⟨(R u24 Z369 24),Z4834,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1344,(R (R Z5836 u120 120) u126 126),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6882,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3645⟩,⟨⟨Z608,Z4991,Z608,Z608⟩,⟨Z1529,(R Z6084 u108 108),Z1529,Z1529⟩,⟨(R u127 Z2850 127),Z7167,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3882⟩,⟨⟨(R u79 Z754 79),(R Z5184 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z6280,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3124,(R Z7427 u104 104),Z3124,Z3124⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R Z5245 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2016,(R Z6476 u108 108),Z2016,Z2016⟩,⟨(R u63 Z3242 63),(R Z7592 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4724 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),Z5655,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2252,Z6670,Z2252,Z2252⟩,⟨Z3495,(R Z7759 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z447 65),(R Z4882 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5964 u82 82),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6996 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3716⟩,⟨⟨Z669,(R Z5046 u126 126),Z669,Z669⟩,⟨(R Z1653 u88 88),Z6136,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u42 Z2971 42),(R Z7239 u82 82),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5289 u20 20) u120 120),Z917,Z917⟩,⟨Z2109,Z6547,Z2109,Z2109⟩,⟨(R u127 Z3263 127),(R Z7662 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4751 u20 20),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1260 u26 26),Z5728,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2342,Z6707,Z2342,Z2342⟩,⟨Z3557,(R Z7827 u104 104),Z3557,Z3557⟩⟩,⟨⟨Z512,Z4908,Z512,Z512⟩,⟨Z1438,Z6015,Z1438,Z1438⟩,⟨(R u49 Z2597 49),Z7058,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3764⟩,⟨⟨Z710,(R Z5071 u20 20),Z710,Z710⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6176 u82 82),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u127 Z3062 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4540,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,Z5443,Z1005,Z1005⟩,⟨(R u42 Z2143 42),(R Z6584 u108 108),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4781 u20 20) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1326 90),Z5823,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u102 Z2376 102),(R Z6822 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3615⟩,⟨⟨Z575,Z4953,Z575,Z575⟩,⟨Z1495,Z6063,Z1495,Z1495⟩,⟨(R (R Z2671 u20 20) u36 36),Z7134,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3863⟩,⟨⟨(R u79 Z742 79),Z5142,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z6216 u82 82) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z3099,Z7347,Z3099,Z3099⟩,Z4140⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4680,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1075 u117 117),(R Z5595 u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2197,Z6628,Z2197,Z2197⟩,⟨Z3418,(R Z7726 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z380,Z4845,Z380,Z380⟩,⟨Z1364,(R Z5856 u126 126),Z1364,Z1364⟩,⟨Z2475,Z6898,Z2475,Z2475⟩,Z3663⟩,⟨⟨(R Z615 u108 108),Z5004,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6092,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u24 Z2879 24),(R Z7185 u82 82),(R u24 Z2879 24),(R u24 Z2879 24)⟩,Z3976⟩,⟨⟨(R u15 Z759 15),(R Z5190 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1923 u117 117),Z6306,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z3140 63),Z7434,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4194 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4356,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z810,(R (R Z5255 u20 20) u120 120),Z810,Z810⟩,⟨(R Z2027 u104 104),(R Z6506 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3250 127),Z7637,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4732 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1190 24),Z5683,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2261,(R Z6675 u108 108),Z2261,Z2261⟩,⟨Z3505,Z7765,Z3505,Z3505⟩⟩,⟨⟨Z459,(R Z4893 u126 126),Z459,Z459⟩,⟨(R u90 Z1424 90),Z5990,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2533 113),(R Z7018 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3724⟩,⟨⟨Z689,Z5052,Z689,Z689⟩,⟨(R Z1657 u88 88),(R Z6144 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z3012 u106 106) u114 114) u126 126),(R Z7245 u82 82),(R (R (R Z3012 u106 106) u114 114) u126 126),(R (R (R Z3012 u106 106) u114 114) u126 126)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4472,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z949,(R (R Z5300 u20 20) u120 120),Z949,Z949⟩,⟨Z2128,(R Z6552 u108 108),Z2128,Z2128⟩,⟨(R u63 Z3267 63),(R Z7673 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4760,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1267 90),Z5738,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,⟨Z3575,(R Z7836 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z539 79),(R Z4918 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,Z6027,Z1447,Z1447⟩,⟨(R u113 Z2622 113),Z7079,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3794⟩,⟨⟨Z719,(R Z5099 u120 120),Z719,Z719⟩,⟨(R Z1788 u36 36),(R Z6194 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3080,(R (R Z7284 u82 82) u108 108),Z3080,Z3080⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4550 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5461 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u42 Z2147 42),Z6599,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3325,(R Z7707 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z344 79),Z4801,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5827 u126 126),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6843 u108 108),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3620⟩,⟨⟨Z585,(R Z4963 u120 120),Z585,Z585⟩,⟨Z1500,Z6070,Z1500,Z1500⟩,⟨(R u100 Z2693 100),(R Z7155 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3873⟩,⟨⟨(R u79 Z746 79),Z5166,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6231 u82 82),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z3110,Z7359,Z3110,Z3110⟩,Z4158⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4692 u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5604,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2229,(R (R Z6636 u104 104) u108 108),Z2229,Z2229⟩,⟨Z3451,(R Z7741 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4851,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,(R Z5860 u120 120),Z1382,Z1382⟩,⟨Z2496,(R Z6914 u82 82),Z2496,Z2496⟩,Z3670⟩,⟨⟨(R u15 Z621 15),(R Z5009 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2932 49),(R Z7198 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3984 u20 20)⟩,⟨⟨(R u15 Z763 15),(R Z5210 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6330 u108 108),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z3175 u117 117) u126 126),(R Z7448 u108 108),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩,(R Z4210 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4238 u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R (R Z5219 u20 20) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6430 u108 108),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z3200,(R Z7479 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u100 Z186 100),(R Z4706 u126 126),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1135 24),Z5628,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2240 u108 108),(R Z6652 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3463,(R Z7750 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z414 1),Z4857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R Z5868 u126 126),Z1393,Z1393⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6975 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3690⟩,⟨⟨(R u79 Z647 79),Z5032,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6124,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2952 113),(R Z7228 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4366 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5264 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,⟨(R u127 Z3255 127),Z7646,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4740,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R Z5702 u120 120),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨Z2313,(R Z6686 u108 108),Z2313,Z2313⟩,⟨Z3545,Z7783,Z3545,Z3545⟩⟩,⟨⟨(R u90 Z488 90),Z4899,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1431 90),(R Z6002 u104 104),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2544 49),Z7033,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3756⟩,⟨⟨Z695,(R Z5060 u20 20),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3045 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4510 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R (R Z5309 u20 20) u126 126),Z961,Z961⟩,⟨Z2135,Z6560,Z2135,Z2135⟩,⟨(R u63 Z3272 63),(R Z7681 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z300,(R Z4769 u20 20),Z300,Z300⟩,⟨Z1287,(R Z5744 u120 120),Z1287,Z1287⟩,⟨(R u42 Z2354 42),(R Z6731 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3589⟩,⟨⟨(R u79 Z551 79),(R Z4926 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1456,(R Z6036 u82 82),Z1456,Z1456⟩,⟨(R u113 Z2634 113),(R Z7121 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3828⟩,⟨⟨(R u15 Z726 15),Z5125,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),(R (R Z6206 u82 82) u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3089,Z7321,Z3089,Z3089⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4638 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R Z5496 u120 120),Z1023,Z1023⟩,⟨(R u42 Z2152 42),(R Z6610 u108 108),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3357,(R Z7717 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u24 Z363 24),Z4811,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5833,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6868 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3641⟩,⟨⟨Z591,Z4986,Z591,Z591⟩,⟨(R (R Z1525 u22 22) u26 26),Z6080,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 Z2815 63),(R Z7163 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3879⟩,⟨⟨(R u79 Z751 79),Z5179,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1887,(R Z6266 u104 104),Z1887,Z1887⟩,⟨(R Z3121 u108 108),Z7419,(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4246 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R Z5239 u20 20),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2001,(R Z6466 u104 104),Z2001,Z2001⟩,⟨(R u63 Z3235 63),Z7568,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4714,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z5648,Z1171,Z1171⟩,⟨(R u42 Z2246 42),Z6660,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3489,Z7755,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z437 65),Z4879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,Z5954,Z1404,Z1404⟩,⟨(R u49 Z2512 49),(R Z6985 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3697⟩,⟨⟨(R u79 Z658 79),Z5043,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u24 Z1617 24),Z6132,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2958 113),(R Z7235 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5286 u20 20),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6542 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3259 127),Z7651,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4748 u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1256 u26 26),(R Z5707 u126 126),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2327,Z6692,Z2327,Z2327⟩,⟨Z3551,(R (R Z7823 u104 104) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u90 Z499 90),(R Z4903 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1435 90),(R Z6010 u108 108),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2551 49),(R Z7049 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3761⟩,⟨⟨Z704,(R Z5068 u20 20),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3056 127),(R (R (R Z7273 u82 82) u104 104) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4070⟩⟩,⟨⟨⟨Z88,Z4534,Z88,Z88⟩,⟨Z967,Z5431,Z967,Z967⟩,⟨(R u42 Z2140 42),(R Z6574 u104 104),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3297 127),(R Z7690 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4776 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),(R Z5750 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u42 Z2361 42),(R Z6761 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3602⟩,⟨⟨Z562,(R (R Z4934 u20 20) u120 120),Z562,Z562⟩,⟨Z1471,Z6058,Z1471,Z1471⟩,⟨Z2647,Z7131,Z2647,Z2647⟩,Z3858⟩,⟨⟨(R u15 Z734 15),(R Z5135 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1848 100),(R (R Z6213 u82 82) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z3094,(R Z7338 u108 108),Z3094,Z3094⟩,(R Z4124 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4648 u126 126),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1051 86),(R Z5506 u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2156 42),Z6616,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3378,Z7722,Z3378,Z3378⟩⟩,⟨⟨(R u24 Z372 24),(R Z4835 u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1345,Z5853,Z1345,Z1345⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6884 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3649⟩,⟨⟨Z612,Z4996,Z612,Z612⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6087,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 Z2852 127),(R Z7177 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3883⟩,⟨⟨(R u79 Z755 79),(R Z5186 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),Z6284,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3125 63),(R Z7429 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R (R Z5246 u20 20) u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2022,Z6494,Z2022,Z2022⟩,⟨(R u63 Z3247 63),Z7594,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4726 u120 120) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z5659,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2254 42),Z6671,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3496,(R Z7760 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z450 65),Z4890,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1421 90),Z5970,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2524 49),Z6998,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3718⟩,⟨⟨Z671,Z5047,Z671,Z671⟩,⟨(R Z1654 u88 88),Z6139,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u42 Z2977 42),(R Z7240 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4466 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z5290 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2121,Z6548,Z2121,Z2121⟩,⟨Z3264,(R (R Z7668 u104 104) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4753,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u90 Z1262 90),(R Z5729 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2343,Z6708,Z2343,Z2343⟩,⟨Z3559,(R Z7829 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z518 15),Z4909,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1439,Z6016,Z1439,Z1439⟩,⟨(R u49 Z2598 49),(R Z7061 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3765⟩,⟨⟨Z715,(R (R Z5072 u20 20) u126 126),Z715,Z715⟩,⟨Z1765,(R Z6182 u82 82),Z1765,Z1765⟩,⟨(R u127 Z3063 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4542 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,Z5456,Z1006,Z1006⟩,⟨(R u42 Z2144 42),Z6587,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z340 79),(R Z4782 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1327 90),Z5824,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2378,(R Z6824 u108 108),Z2378,Z2378⟩,Z3616⟩,⟨⟨Z579,Z4955,Z579,Z579⟩,⟨Z1496,Z6064,Z1496,Z1496⟩,⟨(R (R Z2672 u20 20) u36 36),Z7136,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3864⟩,⟨⟨(R u79 Z743 79),Z5144,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6220 u82 82),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z3101,(R Z7348 u108 108),Z3101,Z3101⟩,Z4142⟩⟩,⟨⟨⟨Z175,(R Z4682 u120 120),Z175,Z175⟩,⟨(R u86 Z1110 86),(R Z5597 u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2203,(R Z6630 u104 104),Z2203,Z2203⟩,⟨Z3432,Z7727,Z3432,Z3432⟩⟩,⟨⟨Z390,(R Z4846 u120 120),Z390,Z390⟩,⟨Z1366,(R Z5857 u120 120),Z1366,Z1366⟩,⟨Z2477,(R Z6906 u82 82),Z2477,Z2477⟩,Z3665⟩,⟨⟨(R Z616 u108 108),Z5006,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1538 90),Z6099,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2880 u54 54),(R Z7191 u82 82),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3978⟩,⟨⟨(R u15 Z760 15),(R (R Z5191 u120 120) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1955 102),Z6310,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3162 127),Z7435,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4196 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4358 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5257 u20 20) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2028 u104 104),(R Z6507 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3251 127),(R Z7638 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4733,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1191 24),(R Z5686 u126 126),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2267 u36 36),(R Z6676 u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3517,Z7767,Z3517,Z3517⟩⟩,⟨⟨Z460,Z4894,Z460,Z460⟩,⟨Z1425,Z5991,Z1425,Z1425⟩,⟨(R u113 Z2537 113),(R Z7021 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3729⟩,⟨⟨Z690,(R Z5054 u120 120),Z690,Z690⟩,⟨Z1659,Z6147,Z1659,Z1659⟩,⟨Z3018,(R Z7247 u82 82),Z3018,Z3018⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z950,(R Z5301 u20 20),Z950,Z950⟩,⟨(R Z2130 u106 106),Z6555,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3268 63),Z7674,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4764,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u90 Z1268 90),Z5739,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2348,Z6720,Z2348,Z2348⟩,⟨Z3578,Z7839,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z543 79),Z4919,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,Z6028,Z1452,Z1452⟩,⟨(R u113 Z2623 113),Z7108,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3799⟩,⟨⟨Z720,(R Z5101 u126 126),Z720,Z720⟩,⟨(R Z1789 u36 36),(R Z6196 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3085,(R (R Z7286 u82 82) u108 108),Z3085,Z3085⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4552 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5462,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2148 42),Z6600,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3326,(R Z7712 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z346 79),Z4802,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5828,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2401,Z6860,Z2401,Z2401⟩,Z3632⟩,⟨⟨Z587,Z4964,Z587,Z587⟩,⟨Z1503,Z6072,Z1503,Z1503⟩,⟨(R (R Z2695 u114 114) u120 120),(R Z7157 u104 104),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,Z3874⟩,⟨⟨(R u79 Z747 79),Z5167,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6232 u82 82),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z3112,Z7373,Z3112,Z3112⟩,Z4160⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4694,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5605 u120 120),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2230,(R Z6638 u104 104),Z2230,Z2230⟩,⟨Z3452,(R Z7743 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4853,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1388,(R Z5863 u120 120),Z1388,Z1388⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6916 u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3680⟩,⟨⟨(R u15 Z622 15),Z5010,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6108,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2940 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3990⟩,⟨⟨(R u15 Z764 15),(R Z5211 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6336,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z3183,Z7450,Z3183,Z3183⟩,(R Z4212 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),(R Z5220 u20 20),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,Z6436,Z1977,Z1977⟩,⟨(R Z3201 u54 54),(R Z7482 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4708 u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u24 Z1136 24),Z5630,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2241,(R Z6654 u108 108),Z2241,Z2241⟩,⟨Z3465,(R Z7751 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z415 1),(R Z4858 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5869 u120 120),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z6977 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3691⟩,⟨⟨(R u79 Z648 79),Z5034,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6128,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2953 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5265 u20 20) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2050,Z6538,Z2050,Z2050⟩,⟨(R u127 Z3256 127),(R Z7647 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4743,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z5704 u126 126),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2318,(R Z6687 u108 108),Z2318,Z2318⟩,⟨Z3546,(R (R Z7798 u104 104) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u90 Z491 90),(R Z4900 u126 126),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1432 90),Z6006,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2545 49),(R Z7042 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3758⟩,⟨⟨Z696,(R Z5061 u20 20),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z3049 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4054 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4512 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z964,(R (R Z5310 u20 20) u120 120),Z964,Z964⟩,⟨(R u42 Z2137 42),Z6566,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3273 63),Z7684,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4771 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1315 90),(R Z5747 u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u42 Z2355 42),(R Z6753 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3591⟩,⟨⟨(R u79 Z555 79),(R Z4929 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z6038,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z7123 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3829⟩,⟨⟨(R u15 Z727 15),(R Z5126 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1800 100),(R (R Z6208 u82 82) u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z3091,Z7328,Z3091,Z3091⟩,Z4116⟩⟩,⟨⟨⟨Z139,(R Z4640 u120 120),Z139,Z139⟩,⟨(R Z1044 u22 22),Z5497,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2153 42),(R Z6611 u108 108),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3372,(R Z7718 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u24 Z365 24),(R Z4812 u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1341,(R Z5834 u126 126),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6874 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3642⟩,⟨⟨Z599,Z4987,Z599,Z599⟩,⟨(R u90 Z1527 90),(R Z6082 u108 108),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 Z2826 63),(R Z7164 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3880⟩,⟨⟨(R u79 Z752 79),(R Z5182 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z6272,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3122 u108 108),Z7423,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4178 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4248 u20 20),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R Z5243 u20 20),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2002,Z6472,Z2002,Z2002⟩,⟨(R u63 Z3237 63),(R Z7581 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4716,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,(R Z5650 u120 120),Z1174,Z1174⟩,⟨Z2248,Z6663,Z2248,Z2248⟩,⟨Z3491,Z7756,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z440 65),(R Z4880 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z5958,Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R Z6987 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3701⟩,⟨⟨(R u79 Z659 79),(R Z5044 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,Z6134,Z1629,Z1629⟩,⟨Z2961,(R Z7237 u82 82),Z2961,Z2961⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4458 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5287 u20 20),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2083,(R Z6544 u104 104),Z2083,Z2083⟩,⟨(R u127 Z3260 127),(R Z7653 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z275,Z4749,Z275,Z275⟩,⟨(R Z1257 u26 26),Z5726,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2328,Z6699,Z2328,Z2328⟩,⟨Z3553,(R (R Z7824 u104 104) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u90 Z502 90),(R Z4904 u20 20),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1436 90),(R Z6011 u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2594,(R Z7050 u82 82),Z2594,Z2594⟩,Z3762⟩,⟨⟨Z708,(R Z5069 u20 20),Z708,Z708⟩,⟨Z1712,(R Z6170 u82 82),Z1712,Z1712⟩,⟨(R u127 Z3057 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,Z5432,Z969,Z969⟩,⟨(R u42 Z2141 42),Z6580,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3300 127),Z7691,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4778 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),(R (R Z5751 u120 120) u126 126),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2364,Z6790,Z2364,Z2364⟩,Z3613⟩,⟨⟨Z565,(R Z4935 u20 20),Z565,Z565⟩,⟨Z1490,Z6059,Z1490,Z1490⟩,⟨Z2658,(R Z7132 u108 108),Z2658,Z2658⟩,Z3860⟩,⟨⟨(R u15 Z737 15),Z5136,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1854 100),(R (R Z6214 u82 82) u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3096,Z7343,Z3096,Z3096⟩,Z4130⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4676,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1052 86),(R (R Z5507 u120 120) u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2162 42),Z6620,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3380,(R Z7723 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u24 Z373 24),Z4836,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1355,(R Z5854 u120 120),Z1355,Z1355⟩,⟨Z2454,(R Z6894 u104 104),Z2454,Z2454⟩,Z3651⟩,⟨⟨(R Z613 u108 108),Z5000,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1532 90),Z6088,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2855 u117 117) u120 120),(R (R Z7183 u82 82) u108 108),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z3885⟩,⟨⟨(R u79 Z757 79),(R Z5187 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1901 102),Z6292,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3127 63),Z7430,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4186 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z5247 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2024 u104 104),Z6496,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3248 127),Z7633,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4728 u120 120) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z5660 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2255 42),Z6672,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3498,(R Z7762 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z452 65),(R Z4891 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1422 90),Z5978,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2531 113),Z7000,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3719⟩,⟨⟨Z681,Z5049,Z681,Z681⟩,⟨Z1655,Z6140,Z1655,Z1655⟩,⟨(R u42 Z2982 42),(R (R Z7241 u82 82) u104 104),(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4468 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R Z5291 u20 20) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2122,(R Z6550 u108 108),Z2122,Z2122⟩,⟨(R u63 Z3265 63),(R Z7670 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4756,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1264 90),Z5730,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,⟨Z3560,(R Z7831 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z519 15),Z4910,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1440,Z6020,Z1440,Z1440⟩,⟨(R u49 Z2610 49),(R Z7063 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3767⟩,⟨⟨Z716,Z5090,Z716,Z716⟩,⟨(R Z1786 u36 36),(R Z6186 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3071,(R Z7280 u82 82),Z3071,Z3071⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4544 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,Z5458,Z1016,Z1016⟩,⟨(R u42 Z2145 42),Z6588,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3320,Z7696,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4783 u20 20) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1330 90),(R Z5825 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u102 Z2383 102),Z6829,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3618⟩,⟨⟨Z580,Z4960,Z580,Z580⟩,⟨Z1497,Z6066,Z1497,Z1497⟩,⟨(R u100 Z2681 100),(R (R Z7153 u104 104) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3866⟩,⟨⟨(R u79 Z744 79),(R Z5145 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6222 u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z3106,(R Z7355 u104 104),Z3106,Z3106⟩,Z4146⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4686,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5600,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2212,(R Z6632 u104 104),Z2212,Z2212⟩,⟨Z3434,Z7729,Z3434,Z3434⟩⟩,⟨⟨(R Z400 u88 88),Z4847,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1369,Z5858,Z1369,Z1369⟩,⟨Z2478,(R (R Z6910 u82 82) u104 104),Z2478,Z2478⟩,Z3666⟩,⟨⟨(R Z617 u108 108),Z5007,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u86 Z1540 86),Z6100,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2912,(R (R Z7195 u82 82) u104 104),Z2912,Z2912⟩,Z3980⟩,⟨⟨(R u15 Z761 15),(R Z5192 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6314,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u127 Z3163 127),(R Z7437 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4204 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4360 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5260 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z6514 u108 108),Z2029,Z2029⟩,⟨(R u127 Z3252 127),Z7639,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z244,(R Z4734 u20 20),Z244,Z244⟩,⟨(R u24 Z1192 24),Z5693,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2300,(R Z6678 u108 108),Z2300,Z2300⟩,⟨Z3519,(R (R Z7777 u104 104) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u42 Z472 42),(R Z4895 u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1427,Z5992,Z1427,Z1427⟩,⟨(R u113 Z2538 113),(R Z7028 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3733⟩,⟨⟨Z691,(R (R Z5055 u120 120) u126 126),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z3024 63),(R Z7251 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z951,(R Z5303 u20 20),Z951,Z951⟩,⟨(R Z2131 u106 106),Z6556,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3269 63),Z7677,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4765 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1271 90),(R Z5740 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u42 Z2349 42),Z6721,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3582,(R Z7843 u108 108),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z544 79),(R Z4920 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1453,Z6030,Z1453,Z1453⟩,⟨(R u113 Z2624 113),Z7112,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3800⟩,⟨⟨Z721,Z5116,Z721,Z721⟩,⟨(R u100 Z1796 100),(R Z6198 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z3086,(R Z7289 u82 82),Z3086,Z3086⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4628,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1020 u82 82),(R Z5463 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u42 Z2149 42),(R Z6602 u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3328,(R (R Z7713 u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z349,Z4807,Z349,Z349⟩,⟨(R u90 Z1337 90),(R Z5829 u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6864 u104 104) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3633⟩,⟨⟨Z588,Z4979,Z588,Z588⟩,⟨Z1504,(R Z6074 u104 104),Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z7158 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3875⟩,⟨⟨(R u79 Z748 79),Z5168,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z6254,Z1871,Z1871⟩,⟨Z3115,(R (R Z7378 u104 104) u108 108),Z3115,Z3115⟩,Z4168⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4696,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1129,Z5606,Z1129,Z1129⟩,⟨(R Z2236 u108 108),(R Z6640 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3456,Z7745,Z3456,Z3456⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4854,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1389,Z5864,Z1389,Z1389⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6927 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3684⟩,⟨⟨(R u15 Z634 15),(R Z5011 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6112,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2943 113),(R (R Z7222 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3992⟩,⟨⟨(R u15 Z765 15),(R Z5214 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1968 102),Z6338,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3196,(R (R Z7469 u104 104) u108 108),Z3196,Z3196⟩,(R Z4224 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4242 u20 20) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R (R Z5221 u20 20) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z6454,Z1978,Z1978⟩,⟨(R Z3202 u54 54),Z7483,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z188,(R Z4710 u120 120),Z188,Z188⟩,⟨Z1167,Z5638,Z1167,Z1167⟩,⟨(R u42 Z2243 42),(R Z6655 u108 108),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3467,(R Z7753 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z426 1),Z4877,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R (R Z5870 u120 120) u126 126),Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z6981,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3694⟩,⟨⟨(R u79 Z656 79),(R Z5035 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6130,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2955 113),(R (R Z7233 u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4426,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5266 u20 20),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6539,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3257 127),Z7648,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4745,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R Z5705 u120 120),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2319,(R Z6688 u108 108),Z2319,Z2319⟩,⟨Z3547,(R Z7808 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z496,(R Z4901 u120 120),Z496,Z496⟩,⟨(R u90 Z1433 90),Z6007,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2549 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3759⟩,⟨⟨Z697,(R Z5062 u20 20),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3050 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4056 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z965,(R (R (R Z5311 u20 20) u120 120) u126 126),Z965,Z965⟩,⟨(R u42 Z2138 42),Z6567,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3274 63),Z7688,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4772 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1317 90),Z5748,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2358,(R (R Z6757 u82 82) u104 104),Z2358,Z2358⟩,Z3595⟩,⟨⟨(R u79 Z556 79),(R Z4931 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,Z6040,Z1465,Z1465⟩,⟨(R u113 Z2636 113),Z7127,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3830⟩,⟨⟨(R u15 Z730 15),Z5132,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R Z6210 u82 82),Z1817,Z1817⟩,⟨Z3092,Z7332,Z3092,Z3092⟩,(R Z4118 u126 126)⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R Z1046 u22 22),(R Z5503 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2154 42),(R Z6612 u108 108),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3373,Z7719,Z3373,Z3373⟩⟩,⟨⟨Z366,Z4827,Z366,Z366⟩,⟨Z1343,(R Z5835 u120 120),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6880,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3644⟩,⟨⟨Z605,(R Z4988 u120 120),Z605,Z605⟩,⟨(R u86 Z1528 86),(R Z6083 u108 108),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 Z2849 127),(R Z7166 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨(R u79 Z753 79),Z5183,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z6276 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3123 u108 108),Z7424,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4180 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),(R (R Z5244 u20 20) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2015,(R Z6474 u108 108),Z2015,Z2015⟩,⟨(R u63 Z3239 63),(R Z7590 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4720 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z5651 u120 120) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2249,Z6664,Z2249,Z2249⟩,⟨Z3493,Z7758,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z441 65),Z4881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5960,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z6994 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3708⟩,⟨⟨(R u79 Z660 79),Z5045,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1651,Z6135,Z1651,Z1651⟩,⟨Z2965,(R Z7238 u82 82),Z2965,Z2965⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5288 u20 20),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u42 Z2084 42),Z6546,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3261 127),(R Z7655 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4750 u126 126),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1259 u26 26),Z5727,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2338,Z6700,Z2338,Z2338⟩,⟨Z3555,(R (R Z7826 u104 104) u108 108),Z3555,Z3555⟩⟩,⟨⟨(R Z507 u106 106),Z4906,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1437,(R Z6012 u108 108),Z1437,Z1437⟩,⟨(R u49 Z2595 49),(R Z7052 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3763⟩,⟨⟨Z709,(R (R Z5070 u20 20) u120 120),Z709,Z709⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6174 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z3061 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4538,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R Z5440 u120 120),Z1004,Z1004⟩,⟨(R u42 Z2142 42),(R Z6583 u108 108),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7692 u108 108),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4780 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1324 90),(R Z5752 u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2367 42),Z6818,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3614⟩,⟨⟨Z568,(R (R Z4936 u20 20) u126 126),Z568,Z568⟩,⟨Z1494,Z6062,Z1494,Z1494⟩,⟨(R (R Z2670 u20 20) u36 36),Z7133,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3861⟩,⟨⟨(R u15 Z741 15),Z5140,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1860 100),(R (R Z6215 u82 82) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z3097,(R Z7346 u104 104),Z3097,Z3097⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4678,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1057 86),Z5587,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2191,Z6627,Z2191,Z2191⟩,⟨Z3395,(R Z7724 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z375,Z4838,Z375,Z375⟩,⟨Z1356,Z5855,Z1356,Z1356⟩,⟨Z2465,(R Z6896 u108 108),Z2465,Z2465⟩,Z3661⟩,⟨⟨(R Z614 u108 108),(R Z5001 u126 126),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u86 Z1534 86),Z6090,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u24 Z2878 24),(R Z7184 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3930⟩,⟨⟨Z758,(R Z5189 u126 126),Z758,Z758⟩,⟨(R u102 Z1906 102),Z6302,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3128 63),Z7433,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4188 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4354,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z794 79),(R Z5250 u20 20),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2025 u104 104),Z6502,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3249 127),(R Z7636 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4730 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,Z5661,Z1181,Z1181⟩,⟨(R u42 Z2258 42),(R Z6674 u108 108),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3500,Z7763,Z3500,Z3500⟩⟩,⟨⟨Z455,Z4892,Z455,Z455⟩,⟨(R u90 Z1423 90),Z5982,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2532 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3722⟩,⟨⟨Z688,(R Z5051 u120 120),Z688,Z688⟩,⟨(R Z1656 u88 88),(R Z6142 u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u90 Z2995 90),(R (R Z7243 u82 82) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z948,(R Z5299 u20 20),Z948,Z948⟩,⟨Z2125,(R Z6551 u108 108),Z2125,Z2125⟩,⟨(R u63 Z3266 63),(R Z7672 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4757,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1265 90),(R Z5731 u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,(R Z6714 u82 82),Z2345,Z2345⟩,⟨Z3572,(R Z7833 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z531 15),Z4917,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1445,Z6026,Z1445,Z1445⟩,⟨(R u113 Z2621 113),(R Z7075 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3793⟩,⟨⟨Z718,Z5091,Z718,Z718⟩,⟨(R Z1787 u36 36),(R Z6190 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3075,(R (R Z7283 u82 82) u108 108),Z3075,Z3075⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5460,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u42 Z2146 42),Z6592,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3324,(R Z7700 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z343 79),Z4800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1333 90),Z5826,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2389 102),(R Z6832 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3619⟩,⟨⟨Z581,Z4962,Z581,Z581⟩,⟨Z1499,Z6068,Z1499,Z1499⟩,⟨(R u100 Z2683 100),(R Z7154 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3868⟩,⟨⟨(R u79 Z745 79),Z5146,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6230 u82 82),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z3108,(R Z7357 u108 108),Z3108,Z3108⟩,Z4148⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4688,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5603,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2214,(R (R Z6634 u104 104) u108 108),Z2214,Z2214⟩,⟨Z3437,(R Z7736 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z401 u104 104),(R Z4848 u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1375,(R Z5859 u126 126),Z1375,Z1375⟩,⟨Z2479,(R (R Z6912 u82 82) u108 108),Z2479,Z2479⟩,Z3668⟩,⟨⟨Z618,Z5008,Z618,Z618⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6102 u82 82),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2921 49),(R (R Z7197 u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3982 u20 20)⟩,⟨⟨(R u15 Z762 15),(R Z5209 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6322 u104 104),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u127 Z3166 127),(R Z7446 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4208 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5262 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2038,Z6534,Z2038,Z2038⟩,⟨(R u127 Z3253 127),Z7640,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z247,Z4736,Z247,Z247⟩,⟨(R u24 Z1202 24),Z5694,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2303,(R Z6679 u108 108),Z2303,Z2303⟩,⟨Z3521,(R Z7778 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z480 u26 26),(R Z4897 u126 126),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1428,Z5994,Z1428,Z1428⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z7030 u108 108),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,Z3735⟩,⟨⟨Z693,(R Z5056 u126 126),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6150 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3025 63),(R (R Z7252 u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z952,(R (R Z5307 u20 20) u120 120),Z952,Z952⟩,⟨(R Z2133 u106 106),Z6558,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3270 63),(R Z7678 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4766,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1277,Z5741,Z1277,Z1277⟩,⟨Z2351,(R Z6726 u108 108),Z2351,Z2351⟩,⟨Z3585,(R Z7845 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z545 79),(R Z4922 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1454,Z6032,Z1454,Z1454⟩,⟨(R u113 Z2632 113),Z7117,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3823⟩,⟨⟨Z722,Z5121,Z722,Z722⟩,⟨(R u100 Z1797 100),(R Z6202 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z3087,(R Z7291 u82 82),Z3087,Z3087⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4634,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),(R Z5485 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2150 42),Z6607,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3352,(R Z7714 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z353,Z4809,Z353,Z353⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5830,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6865 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3635⟩,⟨⟨Z589,Z4980,Z589,Z589⟩,⟨Z1510,(R Z6076 u104 104),Z1510,Z1510⟩,⟨Z2806,Z7159,Z2806,Z2806⟩,Z3876⟩,⟨⟨(R u79 Z749 79),(R Z5169 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z6256,Z1885,Z1885⟩,⟨(R Z3118 u108 108),(R Z7379 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4172⟩⟩,⟨⟨⟨Z184,(R Z4698 u120 120),Z184,Z184⟩,⟨(R u24 Z1130 24),(R Z5607 u126 126),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2237 u108 108),(R Z6642 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3458,(R Z7748 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4855,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1390,(R Z5865 u126 126),Z1390,Z1390⟩,⟨(R Z2503 u108 108),Z6971,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3686⟩,⟨⟨(R u79 Z645 79),Z5030,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6122,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2946 113),(R Z7224 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3998⟩,⟨⟨(R u15 Z766 15),(R Z5216 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6410,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R Z3198 u54 54),(R Z7470 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩,(R Z4232 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24232 ok24232)
