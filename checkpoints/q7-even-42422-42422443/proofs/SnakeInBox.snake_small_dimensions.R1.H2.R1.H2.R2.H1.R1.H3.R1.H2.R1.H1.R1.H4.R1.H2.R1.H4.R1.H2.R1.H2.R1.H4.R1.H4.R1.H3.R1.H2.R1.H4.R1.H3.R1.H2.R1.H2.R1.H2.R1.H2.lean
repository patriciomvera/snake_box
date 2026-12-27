import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s16811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962874132037656) (lf 57349) (lf 57349)) (node (lf 8929061901273685835922) (lf 891817741525762098) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 860261) (lf 3309863)) (node (node (lf 11476885643) (lf 113261375242286) (lf 11476885643) (lf 11476885643)) (node (lf 136352328261812) (lf 9002677715489687502856) (lf 136352328261812) (lf 136352328261812)) (lf 16040714415) (lf 3440993)) (node (node (lf 14429905047) (lf 7600923348458071916596) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 7305757411287486660628) (lf 1630279) (lf 1630279)) (lf 70926621122649) (lf 13087244312)) (node (node (lf 19596214276) (lf 122606687084582) (lf 19596214276) (lf 19596214276)) (node (lf 16443400341) (lf 891813887195267128) (lf 16443400341) (lf 16443400341)) (lf 8658067553) (lf 113260637421646))) (node (node (node (lf 1089541) (lf 105561438289944) (lf 1089541) (lf 1089541)) (node (lf 101716973740181) (lf 122607895412792) (lf 101716973740181) (lf 101716973740181)) (lf 6912794663) (lf 3391803)) (node (node (lf 5301723143) (lf 117659958689846) (lf 5301723143) (lf 5301723143)) (node (lf 9224227823600260169882) (lf 828737105475076104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852679219) (lf 3342701)) (node (node (lf 84628054252200188107194376) (lf 7084387493895012302902) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259987013) (lf 828753595465138214) (lf 57729259987013) (lf 57729259987013)) (lf 136905641238713) (lf 12886237248)) (node (node (lf 1035927981061849222) (lf 122604674023432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332287348809) (lf 134148203937860) (lf 53332287348809) (lf 53332287348809)) (lf 3285391) (lf 79171279847440))) (node (node (node (lf 2617368583) (lf 12482723868) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 127556167467076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 136905372803303) (lf 3293509)) (node (node (lf 3422740499) (lf 131954281152576) (lf 3422740499) (lf 3422740499)) (node (lf 12953559221) (lf 846758097832804364) (lf 12953559221) (lf 12953559221)) (lf 68727597867109) (lf 3539321)) (node (node (lf 221199) (lf 1116994970491748410) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 1098971775352274986) (lf 15638012041) (lf 15638012041)) (lf 138004951548090) (lf 900827139535339566)) (node (node (lf 1540266) (lf 1004403881905946644) (lf 1540266) (lf 1540266)) (lf 1826911) (lf 3375377) (lf 810727104206766096))) (node (node (node (lf 13745036271623) (lf 864793387331960860) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524279136281) (lf 1044950575089516626) (lf 66524279136281) (lf 66524279136281)) (lf 16040943787) (lf 3195219)) (node (node (lf 10182836929063844724740) (lf 16643981408) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11806492703664705568800) (lf 765693307761541140) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8121147447) (lf 837759150552727568)) (node (node (lf 1318945) (lf 109957605965896) (lf 1318945) (lf 1318945)) (node (lf 13893181585) (lf 9003056040948131495986) (lf 13893181585) (lf 13893181585)) (lf 2105567) (lf 927847087293972544)) (node (node (lf 1974465) (lf 1004406082137194534) (lf 1974465) (lf 1974465)) (lf 942147) (lf 3522845) (lf 12214255640)))) (node (node (node (node (lf 155659) (lf 927841584031383576) (lf 155659) (lf 155659)) (node (lf 4094074931) (lf 122607492595762) (lf 4094074931) (lf 4094074931)) (lf 7852564549) (lf 3244331)) (node (node (lf 9887580933094851559428) (lf 136351119769646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 94905178124558541550665754) (lf 6936777487219280986120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 70926084186217) (lf 3539297)) (node (node (lf 18143619751945) (lf 8855301945472603127860) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687883271) (lf 846758101054357524) (lf 56630687883271) (lf 56630687883271)) (lf 70926621024345) (lf 102265520603164)) (node (node (lf 1368103) (lf 1004393985495842824) (lf 1368103) (lf 1368103)) (node (lf 48934106587207) (lf 103359999148092) (lf 48934106587207) (lf 48934106587207)) (lf 8658034753) (lf 131952334995552))) (node (node (node (lf 4630585349) (lf 963883575726948376) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573461) (lf 1004411581171810364) (lf 134702322573461) (lf 134702322573461)) (lf 15638257831) (lf 3350935)) (node (node (lf 13892968591) (lf 12214829110) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311931) (lf 8560136001704948105224) (lf 68723839311931) (lf 68723839311931)) (lf 7718199347) (lf 3457393)) (node (node (lf 6107144219) (lf 8855301946572114755638) (lf 6107144219) (lf 6107144219)) (node (lf 57729259986953) (lf 801734196724121642) (lf 57729259986953) (lf 57729259986953)) (lf 1153058410315284664) (lf 13423370312)) (node (node (lf 58827831894059) (lf 122605478772748) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106505241) (lf 1044943972181147718) (lf 48934106505241) (lf 48934106505241)) (lf 3350935) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 14362001436) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 134153237332036) (lf 135802102669491) (lf 135802102669491)) (lf 136904835899593) (lf 3260743)) (node (node (lf 10134659219) (lf 13422559304) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 93463454760972) (lf 516155) (lf 516155)) (lf 13724936101522781798452) (lf 3391869)) (node (node (lf 1319067) (lf 900825486912454720) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 9002839868166017318962) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 14020102025499227619436) (lf 864790095440904244)) (node (node (lf 11142328850567594852366) (lf 1004411578487455764) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 778319) (lf 3490065) (lf 9150449830861283524624))) (node (node (node (lf 9740205143286557491204) (lf 900825483422728220) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524816023577) (lf 14966161496) (lf 66524816023577) (lf 66524816023577)) (lf 68727060930661) (lf 3178841)) (node (node (lf 1677910035) (lf 16644014200) (lf 1677910035) (lf 1677910035)) (node (lf 9445602264933595545760) (lf 801722102096216084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7986667575) (lf 107212048171024)) (node (node (lf 6509830173) (lf 963883576398102606) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 846777889981956152) (lf 1728595) (lf 1728595)) (lf 2056415) (lf 107215269347392)) (node (node (lf 32439284441139) (lf 122606687174694) (lf 32439284441139) (lf 32439284441139)) (lf 1990885) (lf 3473695) (lf 14362001432)))) (node (node (node (node (lf 1138821) (lf 864793387331960856) (lf 1138821) (lf 1138821)) (node (lf 4094107701) (lf 101159633674296) (lf 4094107701) (lf 4094107701)) (lf 16376463589) (lf 3457327)) (node (node (lf 1206980094371930116) (lf 105565196386356) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 138001394393267) (lf 9002812823478508863496) (lf 138001394393267) (lf 138001394393267)) (lf 16175194345) (lf 3309923)) (node (node (lf 48929945329673) (lf 900818887963639860) (lf 48929945329673) (lf 48929945329673)) (node (lf 127008023060679) (lf 1098959680724041748) (lf 127008023060679) (lf 127008023060679)) (lf 113643491687329514818043960) (lf 13087014940)) (node (node (lf 1324114369164197927) (lf 1004403881100640264) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 65426915254295) (lf 1044938474623008828) (lf 65426915254295) (lf 65426915254295)) (lf 17249018097) (lf 1117024662070427760))) (node (node (node (lf 172037) (lf 1080981565829988376) (lf 172037) (lf 172037)) (node (lf 134702859460757) (lf 108864469516356) (lf 134702859460757) (lf 134702859460757)) (lf 16577781927) (lf 3473729)) (node (node (lf 1224996691971784712) (lf 131953878499386) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738221977629) (lf 74772696825864) (lf 35738221977629) (lf 35738221977629)) (lf 16443662515) (lf 3178869)) (node (node (lf 102264984453258) (lf 9150512902146787754038) (lf 102264984453258) (lf 102264984453258)) (node (lf 57730333745161) (lf 828755794488393770) (lf 57730333745161) (lf 57730333745161)) (lf 2056315) (lf 786499)) (node (node (lf 10994736881380318601226) (lf 14965833740) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 66526963769369) (lf 3227913) (lf 109960827043856))) (node (node (node (lf 11208302727) (lf 1015836) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 122608834773062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1080992019110461640) (lf 3162443)) (node (node (lf 14161207443) (lf 13825212494) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 1098979471933243404) (lf 1564859) (lf 1564859)) (lf 136905641205941) (lf 3359103)) (node (node (lf 1269911) (lf 1080969471202164800) (lf 1269911) (lf 1269911)) (node (lf 43435743043599) (lf 97861501485106) (lf 43435743043599) (lf 43435743043599)) (lf 1007735) (lf 878307492667850806)) (node (node (lf 16040452267) (lf 1044940126843371540) (lf 16040452267) (lf 16040452267)) (lf 1585320401457315872) (lf 3326229) (lf 229400))) (node (node (node (lf 109960827576452) (lf 109957605818396) (lf 109960827576452) (lf 109960827576452)) (node (lf 136901614297269) (lf 666607512983797768) (lf 136901614297269) (lf 136901614297269)) (lf 1957999) (lf 3359067)) (node (node (lf 3691175955) (lf 6863008549512073887796) (lf 3691175955) (lf 3691175955)) (node (lf 680003) (lf 9002812830075578630164) (lf 680003) (lf 680003)) (lf 16712130743) (lf 107214597963800)) (node (node (lf 4362346513) (lf 1080981565830070358) (lf 4362346513) (lf 4362346513)) (node (lf 12470404365078690807826) (lf 9002857885863061717048) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2023615) (lf 1116999922857476160)) (node (node (lf 102816619602099) (lf 1098983323579875366) (lf 102816619602099) (lf 102816619602099)) (lf 1990887) (lf 3195173) (lf 16643981336)))) (node (node (node (node (lf 1204359) (lf 963875879145439256) (lf 1204359) (lf 1204359)) (node (lf 4094074901) (lf 122607895134264) (lf 4094074901) (lf 4094074901)) (lf 7047274535) (lf 3424567)) (node (node (lf 3154255887) (lf 136351522422836) (lf 3154255887) (lf 3154255887)) (node (lf 7010609527555859234970) (lf 828737103193374728) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2105585) (lf 3342697)) (node (node (lf 84626873552489231146975240) (lf 8855401024664405458996) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466154191170060422) (lf 765703200681836582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905775554745) (lf 11678277678)) (node (node (lf 127005875364007) (lf 122604673859592) (lf 127005875364007) (lf 127005875364007)) (node (lf 999917328870719638) (lf 1044943972181000260) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075) (lf 9663873040))) (node (node (node (lf 9933226117) (lf 1117024657037197336) (lf 9933226117) (lf 9933226117)) (node (lf 1098981675520925844) (lf 115461539381316) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 66528037642313) (lf 3178821)) (node (node (lf 1319057) (lf 113262583201856) (lf 1319057) (lf 1319057)) (node (lf 11658630518499585720348) (lf 8560181037701221892104) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 16846315699) (lf 3342709)) (node (node (lf 33537050976269) (lf 864793389479493690) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101532535098123517960) (lf 891806189674348586) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 8255332411) (lf 16643981379)) (node (node (lf 12550758539) (lf 134155384815628) (lf 12550758539) (lf 12550758539)) (lf 12691900407449987383320) (lf 3178765) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 98962489376796) (lf 11208417415) (lf 11208417415)) (node (lf 31339772813337) (lf 1099000917913403462) (lf 31339772813337) (lf 31339772813337)) (lf 1925227) (lf 3457359)) (node (node (lf 1220629) (lf 786522) (lf 1220629) (lf 1220629)) (node (lf 11806208975238779568160) (lf 108857557303308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2023543) (lf 1335363)) (node (node (lf 1237135) (lf 1080969472007602240) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 1098976173398458418) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 115457138689183988937637950) (lf 107214866743354)) (node (node (lf 1581231) (lf 1004400584578973734) (lf 1581231) (lf 1581231)) (lf 843877) (lf 3375389) (lf 6442680344))) (node (node (node (lf 2885804043) (lf 98967723868206) (lf 2885804043) (lf 2885804043)) (node (lf 1116998273120780468) (lf 74772696367112) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7449731119) (lf 3539291)) (node (node (lf 12282159251) (lf 7084387492795500675124) (lf 12282159251) (lf 12282159251)) (node (lf 1459205866317692932) (lf 8560117993903508357140) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16577781943) (lf 13086965784)) (node (node (lf 12886220944) (lf 136347495694426) (lf 12886220944) (lf 12886220944)) (node (lf 14430134419) (lf 101160975892536) (lf 14430134419) (lf 14430134419)) (lf 9445859000902036996286) (lf 1117002671837872200)) (node (node (lf 6863008549520194945170) (lf 1004403883919212594) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8929278100447367282850) (lf 3326245) (lf 864790088797028376))))) (node (node (node (node (node (lf 90117) (lf 1116991671687872536) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 1004411580500721714) (lf 1482805) (lf 1482805)) (lf 7852630117) (lf 3326247)) (node (node (lf 93468824289419) (lf 117659421818926) (lf 93468824289419) (lf 93468824289419)) (node (lf 1531963) (lf 6789149491433807593480) (lf 1531963) (lf 1531963)) (lf 8855513644349823500462) (lf 3473761)) (node (node (lf 963870385950048390) (lf 7896071253637961613364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834058006599) (lf 846758098772656148) (lf 47834058006599) (lf 47834058006599)) (lf 66528306077785) (lf 1335324)) (node (node (lf 19596607492) (lf 122607492390962) (lf 19596607492) (lf 19596607492)) (node (lf 2007189) (lf 1044936275599753272) (lf 2007189) (lf 2007189)) (lf 8658067521) (lf 113262784905294))) (node (node (node (lf 872488965) (lf 963880277192015896) (lf 872488965) (lf 872488965)) (node (lf 134702591025331) (lf 1099000916973879352) (lf 134702591025331) (lf 134702591025331)) (lf 16040927463) (lf 3506491)) (node (node (lf 5301985295) (lf 12214599734) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 9002839845076273135624) (lf 1548349) (lf 1548349)) (lf 7986896979) (lf 3285391)) (node (node (lf 1269787) (lf 837769594571014198) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 846767996659007526) (lf 40136939708425) (lf 40136939708425)) (lf 141303956185273) (lf 12885450816)) (node (node (lf 8486322024707295297670) (lf 1044940126038065160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526963769431) (lf 127550597431364) (lf 66526963769431) (lf 66526963769431)) (lf 3293443) (lf 1116971880478343184))) (node (node (node (lf 4764852231) (lf 12885426204) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407757334) (lf 127558314950724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 132506789404873) (lf 3342661)) (node (node (lf 3422773267) (lf 136352327729216) (lf 3422773267) (lf 3422773267)) (node (lf 105565801365684) (lf 81368424022028) (lf 105565801365684) (lf 105565801365684)) (lf 68727597867061) (lf 3187075)) (node (node (lf 188431) (lf 7896107289032050409536) (lf 188431) (lf 188431)) (node (lf 127556839325832) (lf 6936804531906789441586) (lf 127556839325832) (lf 127556839325832)) (lf 68727732084845) (lf 927848737299611694)) (node (node (lf 1433647) (lf 1004406080929234964) (lf 1433647) (lf 1433647)) (lf 794719) (lf 3408145) (lf 7084369458605781860368))) (node (node (node (lf 13745036271621) (lf 102261024309276) (lf 13745036271621) (lf 13745036271621)) (node (lf 35737953542169) (lf 1098993770618060882) (lf 35737953542169) (lf 35737953542169)) (lf 16846250155) (lf 3277139)) (node (node (lf 10182836931262867980292) (lf 1015904) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559225) (lf 9002776801278559600660) (lf 12953559225) (lf 12953559225)) (lf 7986896983) (lf 864780748316999696)) (node (node (lf 2214830105) (lf 1080973869248675912) (lf 2214830105) (lf 2214830105)) (node (lf 1974473) (lf 1098976173398786098) (lf 1974473) (lf 1974473)) (lf 2105535) (lf 927848738507571264)) (node (node (lf 1974417) (lf 105014501081126) (lf 1974417) (lf 1974417)) (lf 13060808272824844976194) (lf 3359007) (lf 12482723864)))) (node (node (node (node (lf 548883) (lf 100062001020952) (lf 548883) (lf 548883)) (node (lf 3557187605) (lf 1044940128856637490) (lf 3557187605) (lf 3557187605)) (lf 958565) (lf 3309867)) (node (node (lf 1206973497100812292) (lf 11677958190) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 94905178124558541550600218) (lf 801715505026449416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13577380161132323242088) (lf 3162467)) (node (node (lf 31338296188949) (lf 9150449850652492824628) (lf 31338296188949) (lf 31338296188949)) (node (lf 98531217821735768226848834) (lf 9002857866071852417044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 113643749955258445950943320) (lf 107215269134364)) (node (node (lf 30239724199943) (lf 860285394489851912) (lf 30239724199943) (lf 30239724199943)) (node (lf 65426915254355) (lf 1044938474622844988) (lf 65426915254355) (lf 65426915254355)) (lf 8657969249) (lf 131954482479200))) (node (node (node (lf 1409392645) (lf 113256140750872) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447573) (lf 122608163569724) (lf 103916265447573) (lf 103916265447573)) (lf 16040911047) (lf 3375425)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (node (lf 33539064504349) (lf 846751503984590856) (lf 33539064504349) (lf 33539064504349)) (lf 16577896691) (lf 3482023)) (node (node (lf 3959644179) (lf 9150449851752004452406) (lf 3959644179) (lf 3959644179)) (node (lf 57730333745221) (lf 801734199408476202) (lf 57730333745221) (lf 57730333745221)) (lf 1121531563521933496) (lf 13826023502)) (node (node (lf 1342104577880973322) (lf 122606686879756) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 66526426882073) (lf 1098987168514900038) (lf 66526426882073) (lf 66526426882073)) (lf 3408135) (lf 100065222246416))) (node (node (node (lf 79187223900077411688054791) (lf 786460) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7010591510958326464662) (lf 134155384815684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136905372803273) (lf 3293511)) (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 828760191729549324) (lf 516151) (lf 516151)) (lf 16712114419) (lf 3416479)) (node (node (lf 1319063) (lf 927847082797678656) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 846774591044419634) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 14020102025499227619388) (lf 98966985982004)) (node (node (lf 11142328850567594819598) (lf 122605479215124) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1827031) (lf 3522833) (lf 927820694518611984))) (node (node (node (lf 79174032212100) (lf 105559559241756) (lf 79174032212100) (lf 79174032212100)) (node (lf 11511056563710617616408) (lf 134155384815704) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 13429788193594314408036) (lf 3211609)) (node (node (lf 1677910023) (lf 7600869301964008489006) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 7305712375291212873748) (lf 565315) (lf 565315)) (lf 16712130803) (lf 89619862355984)) (node (node (lf 2214797329) (lf 9150548944137946316878) (lf 2214797329) (lf 2214797329)) (node (lf 50033618214931) (lf 7748479288848530505784) (lf 50033618214931) (lf 50033618214931)) (lf 2056383) (lf 107215269396544)) (node (node (lf 63225878437907) (lf 1004418176765280294) (lf 63225878437907) (lf 63225878437907)) (lf 1876163) (lf 3490079) (lf 737304)))) (node (node (node (node (lf 1204357) (lf 102262903357464) (lf 1204357) (lf 1204357)) (node (lf 3825639445) (lf 105015709040696) (lf 3825639445) (lf 3825639445)) (lf 1892455) (lf 3506479)) (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 6936804508817045258248) (lf 102816351084699) (lf 102816351084699)) (lf 1974511) (lf 3342691)) (node (node (lf 48932092846101) (lf 900818889842688052) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466157489772093634) (lf 9002902902068126203924) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 113643749955258445145505848) (lf 131952334995484)) (node (node (lf 1324114368627269638) (lf 860290892048072712) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 103367511432038939215151126) (lf 103361341489212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018049) (lf 131952335093872))) (node (node (node (lf 4630683653) (lf 1117010363385823256) (lf 4630683653) (lf 4630683653)) (node (lf 1098981675520925874) (lf 122608834625604) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15503777959) (lf 3506497)) (node (node (lf 1224996691971768328) (lf 136351925076026) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723839311925) (lf 1044909887320522760) (lf 68723839311925) (lf 68723839311925)) (lf 16577880275) (lf 3195253)) (node (node (lf 15944730714125) (lf 1080963973644025910) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460469257547055112) (lf 828755794891046954) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8389615707) (lf 1597536)) (node (node (lf 12550791339) (lf 122608834625548) (lf 12550791339) (lf 12550791339)) (lf 66526426767385) (lf 3260681) (lf 9664413712))) (node (node (node (lf 13355786375) (lf 837768490630152220) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 1044943978019749958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1117020816129425608) (lf 3244363)) (node (node (lf 12013756563) (lf 14362083414) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 103358656905228) (lf 1564855) (lf 1564855)) (lf 16712114357) (lf 3383707)) (node (node (lf 1269903) (lf 1116998268757999680) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 97862441009202) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1007727) (lf 107214598307894)) (node (node (lf 11745419407) (lf 122605479493652) (lf 11745419407) (lf 11745419407)) (lf 12987084341976450662432) (lf 3375385) (lf 102258473926680))) (node (node (node (lf 1006739467) (lf 109959484866588) (lf 1006739467) (lf 1006739467)) (node (lf 136902151184567) (lf 828737101985054728) (lf 136902151184567) (lf 136902151184567)) (lf 7584211023) (lf 3391835)) (node (node (lf 5838659603) (lf 7084369478396991160372) (lf 5838659603) (lf 5838659603)) (node (lf 1630403) (lf 6936804515414115024916) (lf 1630403) (lf 1630403)) (lf 16577880279) (lf 107215269134360)) (node (node (lf 6509830161) (lf 1117010363385905238) (lf 6509830161) (lf 6509830161)) (node (lf 12470512451469747699730) (lf 891813885987291192) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1958111) (lf 105564056027200)) (node (node (lf 133602945179827) (lf 1099000915765919782) (lf 133602945179827) (lf 133602945179827)) (lf 1892547) (lf 3227941) (lf 1015832)))) (node (node (node (node (lf 1597575) (lf 105559559241752) (lf 1597575) (lf 1597575)) (node (lf 7852236853) (lf 1004418177973239864) (lf 7852236853) (lf 7852236853)) (lf 7449927751) (lf 3522871)) (node (node (lf 5301739535) (lf 12080611380) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029098) (lf 7748461248061741924360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990771) (lf 3178861)) (node (node (lf 84628054144109948558278664) (lf 98962489688116) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8486466157489704943750) (lf 765703201084489766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905775456441) (lf 12080930868)) (node (node (lf 819750800901554310) (lf 891817738707189768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1108007568553951382) (lf 127550328750148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139) (lf 810727101253746704))) (node (node (node (lf 1543577607) (lf 11677319196) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 122609640030276) (lf 1499191) (lf 1499191)) (lf 108807751488355205487820872) (lf 3195205)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (node (lf 106115557187765) (lf 1044909887320686600) (lf 106115557187765) (lf 106115557187765)) (lf 16309182643) (lf 3252619)) (node (node (lf 10478020867438799962132) (lf 9150449853951027707962) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15638012103) (lf 93464394547242) (lf 15638012103) (lf 15638012103)) (lf 8255135803) (lf 1335420)) (node (node (lf 15772115115) (lf 860278798225293332) (lf 15772115115) (lf 15772115115)) (lf 50033349713947) (lf 3244301) (lf 9664692240))) (node (node (node (lf 13355901063) (lf 98964368424988) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136309) (lf 122609640030282) (lf 66524279136309) (lf 66524279136309)) (lf 7315742795) (lf 3490127)) (node (node (lf 15944596496403) (lf 16107044954) (lf 15944596496403) (lf 15944596496403)) (node (lf 11806492703664705601592) (lf 127550328864780) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121147507) (lf 107212047581200)) (node (node (lf 1826967) (lf 1116998269026631744) (lf 1826967) (lf 1826967)) (node (lf 1695945) (lf 891810588660383794) (lf 1695945) (lf 1695945)) (lf 2105595) (lf 1080966176089964602)) (node (node (lf 1433745) (lf 860288695038050342) (lf 1433745) (lf 1433745)) (lf 942183) (lf 3391773) (lf 8321728536))) (node (node (node (lf 2885902347) (lf 102266258800686) (lf 2885902347) (lf 2885902347)) (node (lf 1116998273120780468) (lf 1044909887320064008) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16040943823) (lf 3318163)) (node (node (lf 14429642899) (lf 837768493180338228) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 828743702544842772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577650871) (lf 13087014936)) (node (node (lf 1368227) (lf 1117024657037197408) (lf 1368227) (lf 1368227)) (node (lf 1089988771729391762) (lf 1044936275599589432) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105473) (lf 113262784626766)) (node (node (lf 8929061901273753084066) (lf 1004406082942500914) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7315726437) (lf 3162407) (lf 900818886352863256))))) (node (node (node (node (node (lf 90119) (lf 98964368424984) (lf 90119) (lf 90119)) (node (lf 3825639475) (lf 105015306436658) (lf 3825639475) (lf 3825639475)) (lf 7315693637) (lf 3162411)) (node (node (lf 15944059559947) (lf 11677728814) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439015923739) (lf 765686708410073096) (lf 32439015923739) (lf 32439015923739)) (lf 1974385) (lf 3490145)) (node (node (lf 13745439023113) (lf 864790090541957172) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630687948871) (lf 846758099712180244) (lf 56630687948871) (lf 56630687948871)) (lf 66528306077753) (lf 548892)) (node (node (lf 160535408967684) (lf 12818571332) (lf 160535408967684) (lf 160535408967684)) (node (lf 16376283284) (lf 1098979471933669432) (lf 16376283284) (lf 16376283284)) (lf 8658034801) (lf 13087015002))) (node (node (node (lf 1409359877) (lf 109957605818392) (lf 1409359877) (lf 1409359877)) (node (lf 103915996995733) (lf 105015977476156) (lf 103915996995733) (lf 103915996995733)) (lf 16577798375) (lf 3522875)) (node (node (lf 11745222795) (lf 131953610063926) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026805) (lf 846751501300236296) (lf 35738222026805) (lf 35738222026805)) (lf 7986896947) (lf 3375473)) (node (node (lf 1946378259) (lf 7600923349557583544374) (lf 1946378259) (lf 1946378259)) (node (lf 57730333745223) (lf 91266713419814) (lf 57730333745223) (lf 57730333745223)) (lf 1153058410315284712) (lf 13087801408)) (node (node (lf 1400875) (lf 1044957718224109576) (lf 1400875) (lf 1400875)) (node (lf 53332287348761) (lf 1099005860212703300) (lf 53332287348761) (lf 53332287348761)) (lf 3318163) (lf 9663905808))) (node (node (node (lf 2617434119) (lf 13422362652) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957927) (lf 12818677828) (lf 101717107957927) (lf 101717107957927)) (lf 136904835915977) (lf 3162439)) (node (node (lf 5570256915) (lf 12885917760) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 81371108376588) (lf 1564735) (lf 1564735)) (lf 13724936103172250681444) (lf 3219847)) (node (node (lf 516119) (lf 900825485033406528) (lf 516119) (lf 516119)) (node (lf 58829979639883) (lf 828760192534904882) (lf 58829979639883) (lf 58829979639883)) (lf 70926889558125) (lf 107214061436974)) (node (node (lf 25841409253391) (lf 105013293121556) (lf 25841409253391) (lf 25841409253391)) (lf 778331) (lf 3440913) (lf 9150404794865009737744))) (node (node (node (lf 40133852274697) (lf 1116994970222805020) (lf 40133852274697) (lf 40133852274697)) (node (lf 66524816023605) (lf 1099000918718709842) (lf 66524816023605) (lf 66524816023605)) (lf 137454927306922) (lf 3424599)) (node (node (lf 98966046916740) (lf 136355548954736) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953526433) (lf 6789203541226405904404) (lf 12953526433) (lf 12953526433)) (lf 7986896951) (lf 878307490117713936)) (node (node (lf 2214830097) (lf 1117002666804510792) (lf 2214830097) (lf 2214830097)) (node (lf 1646737) (lf 846777889579302968) (lf 1646737) (lf 1646737)) (lf 2056439) (lf 963877535526600768)) (node (node (lf 131954281660560) (lf 122606687125542) (lf 131954281660560) (lf 131954281660560)) (lf 1892581) (lf 3408159) (lf 12885426200)))) (node (node (node (node (lf 9518817189505810874372) (lf 1080963973643681816) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7852171315) (lf 1099000916571226162) (lf 7852171315) (lf 7852171315)) (lf 827461) (lf 3326251)) (node (node (lf 1206980094371930122) (lf 100067638165556) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103916399648939) (lf 7305712368694143107080) (lf 103916399648939) (lf 103916399648939)) (lf 1657395039200723052) (lf 3195235)) (node (node (lf 48930482233365) (lf 864790092823658548) (lf 48930482233365) (lf 48930482233365)) (node (lf 98531217785703672605851654) (lf 81369766592532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 113643749955258445950943288) (lf 113260637044764)) (node (node (lf 56628540203047) (lf 1004400582565707784) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106587159) (lf 103361341325372) (lf 48934106587159) (lf 48934106587159)) (lf 8657969217) (lf 136352529055840))) (node (node (node (lf 106501) (lf 1117005965339246616) (lf 106501) (lf 106501)) (node (lf 134702859493557) (lf 122608163684412) (lf 134702859493557) (lf 134702859493557)) (lf 16040911015) (lf 3408193)) (node (node (lf 9346855575561) (lf 109963645616186) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860085) (lf 9002857859474782650376) (lf 68723570860085) (lf 68723570860085)) (lf 16846332147) (lf 3506545)) (node (node (lf 6107389979) (lf 864791192335286326) (lf 6107389979) (lf 6107389979)) (node (lf 48933166948361) (lf 9002812842170206535722) (lf 48933166948361) (lf 48933166948361)) (lf 1153058410315186360) (lf 14362894422)) (node (node (lf 1342130966160039946) (lf 122607894986764) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 66526963769417) (lf 3178761) (lf 102264245534736))) (node (node (node (lf 9597689991) (lf 16107044892) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 122608834658374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9150666052579048063176) (lf 3342663)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 1098976173398310924) (lf 516143) (lf 516143)) (lf 16443662517) (lf 3506557)) (node (node (lf 1319055) (lf 9150512907644345892928) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 846774592386596914) (lf 1695823) (lf 1695823)) (lf 14020102025499227553852) (lf 1080962877555081268)) (node (node (lf 11745452199) (lf 1004418175557320724) (lf 11745452199) (lf 11745452199)) (lf 1827023) (lf 3277077) (lf 9150548910053085855760))) (node (node (node (lf 900799099506311300) (lf 1116998268757737500) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11511308769138242404404) (lf 127556167499880) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 1639371844329750628) (lf 3277145)) (node (node (lf 3691192343) (lf 7379562416274619760686) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 801722103438393364) (lf 581699) (lf 581699)) (lf 16712130791) (lf 13086457880)) (node (node (lf 4362346521) (lf 1117005965339394126) (lf 4362346521) (lf 4362346521)) (node (lf 63227757748243) (lf 846777890921480248) (lf 63227757748243) (lf 63227757748243)) (lf 2023663) (lf 1080969474624847936)) (node (node (lf 11289920813158069854226) (lf 122606687289382) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1876131) (lf 3522847) (lf 786456)))) (node (node (node (node (lf 1597573) (lf 900825483422728216) (lf 1597573) (lf 1597573)) (node (lf 7852204085) (lf 122607895085112) (lf 7852204085) (lf 7852204085)) (lf 7986815079) (lf 3522863)) (node (node (lf 1140973579) (lf 12080382004) (lf 1140973579) (lf 1140973579)) (node (lf 138001260109995) (lf 828737102790721544) (lf 138001260109995) (lf 138001260109995)) (lf 17248952553) (lf 3211625)) (node (node (lf 48930482233353) (lf 927840485727911988) (lf 48930482233353) (lf 48930482233353)) (node (lf 7896134315035445444742) (lf 1098959680724205588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 113643749955257345633878072) (lf 136352529055772)) (node (node (lf 1324114369164140550) (lf 1004406080123928584) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 103367511432038939215052822) (lf 1098981670956761148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141303889133760) (lf 136352529088632))) (node (node (node (lf 565253) (lf 131948912312344) (lf 565253) (lf 565253)) (node (lf 1098979476296319124) (lf 12818399300) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9076870068535266164902) (lf 3522881)) (node (node (lf 1187983) (lf 12483264570) (lf 1187983) (lf 1187983)) (node (lf 68723839311901) (lf 1098953083654275080) (lf 68723839311901) (lf 68723839311901)) (lf 16577880243) (lf 3277173)) (node (node (lf 33537051025421) (lf 1116992771199860790) (lf 33537051025421) (lf 33537051025421)) (node (lf 12101532526851584983048) (lf 93463454973994) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 8389615675) (lf 16107044931)) (node (node (lf 11745452171) (lf 14965997580) (lf 11745452171) (lf 11745452171)) (lf 12691900407449987498056) (lf 3293449) (lf 9664462864))) (node (node (node (lf 11208351879) (lf 864790088797028380) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 1044957722384859206) (lf 1515577) (lf 1515577)) (lf 1117024664621465800) (lf 3293515)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 5906137100) (lf 1564847) (lf 1564847)) (lf 16443547829) (lf 3408255)) (node (node (lf 1564827) (lf 105561438552128) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 1044932977064706098) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 974959) (lf 1116999922186387510)) (node (node (lf 16040452263) (lf 1099000914557960212) (lf 16040452263) (lf 16040452263)) (lf 1585337444088922144) (lf 3424537) (lf 105557411463192))) (node (node (node (lf 2885787659) (lf 8322285596) (lf 2885787659) (lf 2885787659)) (node (lf 136902151184565) (lf 846751500762972168) (lf 136902151184565) (lf 136902151184565)) (lf 7584210991) (lf 3440987)) (node (node (lf 5838659591) (lf 9150404814656219037748) (lf 5838659591) (lf 5838659591)) (node (lf 1728707) (lf 828743699860488212) (lf 1728707) (lf 1728707)) (lf 16577880247) (lf 109964249595928)) (node (node (lf 6510092321) (lf 117656066457686) (lf 6510092321) (lf 6510092321)) (node (lf 12470512453668770955282) (lf 101160036368440) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1958079) (lf 107215269625920)) (node (node (lf 133603213631667) (lf 1004403883382341674) (lf 133603213631667) (lf 133603213631667)) (lf 1892515) (lf 3260709) (lf 819754091852234776)))) (node (node (node (node (lf 1204363) (lf 1080969471201902616) (lf 1204363) (lf 1204363)) (node (lf 7852171285) (lf 105015709204536) (lf 7852171285) (lf 7852171285)) (lf 7986798663) (lf 3277113)) (node (node (lf 5301723147) (lf 102266795671606) (lf 5301723147) (lf 5301723147)) (node (lf 9224227824150620029082) (lf 828737104132898824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7986913395) (lf 3244397)) (node (node (lf 84628054252200188107210772) (lf 1080962874132398132) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1646665) (lf 6936777503711955402790) (lf 1646665) (lf 1646665)) (lf 141303956283625) (lf 12080144436)) (node (node (lf 1035927981531652258) (lf 1004411577682149384) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1108007568553853078) (lf 127550328864836) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3219847) (lf 819734300642705424))) (node (node (node (lf 2617319431) (lf 12080021532) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 12818513988) (lf 31339772796967) (lf 31339772796967)) (lf 13282160193960349040712) (lf 3227973)) (node (node (lf 3422724115) (lf 12885639232) (lf 3422724115) (lf 3422724115)) (node (lf 12953559227) (lf 1098953083654438920) (lf 12953559227) (lf 12953559227)) (lf 9224480056519836713138) (lf 3424633)) (node (node (lf 10478020867438799962124) (lf 864793391358541882) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13490512009) (lf 1044928579018244138) (lf 13490512009) (lf 13490512009)) (lf 16846315707) (lf 1015875)) (node (node (lf 8633913991695749628042) (lf 1004393986301149204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12765696389844703002650) (lf 3293453) (lf 7084360451406527102992))) (node (node (node (lf 13356032135) (lf 837769590141796380) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558553) (lf 127556167467082) (lf 35737953558553) (lf 35737953558553)) (lf 7315742763) (lf 3539279)) (node (node (lf 29139004497941) (lf 1015898) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788228421268288241696) (lf 134148204101644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121147495) (lf 89619861569552)) (node (node (lf 1826959) (lf 963880277863219272) (lf 1826959) (lf 1826959)) (node (lf 1974479) (lf 9002902918560800620594) (lf 1974479) (lf 1974479)) (lf 2105591) (lf 102265521143866)) (node (node (lf 12953444497) (lf 1004403883113906214) (lf 12953444497) (lf 12953444497)) (lf 843843) (lf 3473693) (lf 11677319192))) (node (node (node (lf 5033517067) (lf 105564793733166) (lf 5033517067) (lf 5033517067)) (node (lf 136351858475188) (lf 6789068426640514777096) (lf 136351858475188) (lf 136351858475188)) (lf 16040943791) (lf 3375457)) (node (node (lf 12282159239) (lf 837768495059386420) (lf 12282159239) (lf 12282159239)) (node (lf 11953940559313576148996) (lf 9002839851673342902292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2039929) (lf 131954482479128)) (node (node (lf 1400995) (lf 122604673818632) (lf 1400995) (lf 1400995)) (node (lf 2007251) (lf 101162318069816) (lf 2007251) (lf 2007251)) (lf 8658067577) (lf 113262784675918)) (node (node (lf 8929043885775664726162) (lf 105015306387506) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7852597349) (lf 3211559) (lf 963869282075574296))))) (node (node (node (node (node (lf 155655) (lf 864791188308672536) (lf 155655) (lf 155655)) (node (lf 31339638579221) (lf 1004418177570586674) (lf 31339638579221) (lf 31339638579221)) (lf 893029) (lf 3195179)) (node (node (lf 15944059559941) (lf 131953073193006) (lf 15944059559941) (lf 15944059559941)) (node (lf 67623924949035) (lf 6789203534629336137736) (lf 67623924949035) (lf 67623924949035)) (lf 62129856946281) (lf 3514795)) (node (node (lf 48929945346069) (lf 864790090944610356) (lf 48929945346069) (lf 48929945346069)) (node (lf 47834057990151) (lf 8560136008302017871892) (lf 47834057990151) (lf 47834057990151)) (lf 66528305946681) (lf 98966985670684)) (node (node (lf 160535408967684) (lf 1004384089891045384) (lf 160535408967684) (lf 160535408967684)) (node (lf 1761367) (lf 103359059623996) (lf 1761367) (lf 1761367)) (lf 8658034785) (lf 136352529055834))) (node (node (node (lf 73733) (lf 1117002666804314136) (lf 73733) (lf 73733)) (node (lf 134702859460787) (lf 122608163520572) (lf 134702859460787) (lf 134702859460787)) (lf 15638257863) (lf 3309885)) (node (node (lf 11745222791) (lf 136351656640566) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026781) (lf 846751502642413576) (lf 35738222026781) (lf 35738222026781)) (lf 8255332403) (lf 3441009)) (node (node (lf 3959660571) (lf 864791190456238134) (lf 3959660571) (lf 3959660571)) (node (lf 48933166964745) (lf 891803991590617126) (lf 48933166964745) (lf 48933166964745)) (lf 9445854497302812360888) (lf 13422362691)) (node (node (lf 32438747488267) (lf 1099000913752653832) (lf 32438747488267) (lf 32438747488267)) (node (lf 66526426882121) (lf 134148204101700) (lf 66526426882121) (lf 66526426882121)) (lf 3326211) (lf 95667175669776))) (node (node (node (lf 4764917767) (lf 13825064988) (lf 4764917767) (lf 4764917767)) (node (lf 101717107957911) (lf 14966161476) (lf 101717107957911) (lf 101717107957911)) (lf 136905372803301) (lf 3211591)) (node (node (lf 5570453523) (lf 117661166649416) (lf 5570453523) (lf 5570453523)) (node (lf 532543) (lf 91264028819468) (lf 532543) (lf 532543)) (lf 13724918087124272316468) (lf 3375485)) (node (node (lf 86441664369572614215221262) (lf 8855337980866691924032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 828760195219259442) (lf 50033081278475) (lf 50033081278475)) (lf 68727329366077) (lf 1116999921649516590)) (node (node (lf 61026049810471) (lf 122605479165972) (lf 61026049810471) (lf 61026049810471)) (lf 778327) (lf 3457297) (lf 864770299735310352))) (node (node (node (lf 9740205138888510980100) (lf 102262903357468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524279119897) (lf 127558314950744) (lf 66524279119897) (lf 66524279119897)) (lf 68727060930667) (lf 3539287)) (node (node (lf 1237015) (lf 16107143280) (lf 1237015) (lf 1237015)) (node (lf 17248559289) (lf 6936777493816350752788) (lf 17248559289) (lf 17248559289)) (lf 7986798647) (lf 89619862077456)) (node (node (lf 4362346525) (lf 109959485063240) (lf 4362346525) (lf 4362346525)) (node (lf 131955221397648) (lf 7305757431078695960632) (lf 131955221397648) (lf 131955221397648)) (lf 2056431) (lf 105564055748672)) (node (node (lf 1466419) (lf 1004411579695415334) (lf 1466419) (lf 1466419)) (lf 1925349) (lf 3440927) (lf 13422362648)))) (node (node (node (node (lf 1106053) (lf 1116992771199516696) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 1004406083345154104) (lf 64324987412501) (lf 64324987412501)) (lf 16443580645) (lf 3359023)) (node (node (lf 1206980094170578948) (lf 102266661453876) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916399648923) (lf 801715506368626696) (lf 103916399648923) (lf 103916399648923)) (lf 1657395039200723048) (lf 3228003)) (node (node (lf 31337759285257) (lf 7896107282434980642868) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 1044916484390289428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 113643749955258445950812216) (lf 113262784528412)) (node (node (lf 56628003266567) (lf 828737102455177224) (lf 56628003266567) (lf 56628003266567)) (node (lf 65426915254343) (lf 1098981670956597308) (lf 65426915254343) (lf 65426915254343)) (lf 8657838145) (lf 13087244384))) (node (node (node (lf 4630618117) (lf 117654187327512) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025301) (lf 1099000917242314812) (lf 134702591025301) (lf 134702591025301)) (lf 16577781959) (lf 3440961)) (node (node (lf 1224996691971784716) (lf 12483035194) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723570860061) (lf 891787497708224520) (lf 68723570860061) (lf 68723570860061)) (lf 16443662547) (lf 3539313)) (node (node (lf 12550627475) (lf 927841585239539766) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 6936804527508742930474) (lf 57729259970569) (lf 57729259970569)) (lf 1153058410180968632) (lf 1335392)) (node (node (lf 1342130966965346314) (lf 12818350092) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 53332287234073) (lf 3211529) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 16643981340) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 1004418178912763974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1117024664621465828) (lf 3424585)) (node (node (lf 12013723795) (lf 13422788680) (lf 12013723795) (lf 12013723795)) (node (lf 1581247) (lf 101159633616908) (lf 1581247) (lf 1581247)) (lf 16712114405) (lf 3539325)) (node (node (lf 1826977) (lf 963875879816708160) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 9002857882564526833714) (lf 61028197556295) (lf 61028197556295)) (lf 1056887) (lf 98966986260532)) (node (node (lf 11745452175) (lf 122605479329812) (lf 11745452175) (lf 11745452175)) (lf 1585337444088922200) (lf 3293461) (lf 1116971880478933008))) (node (node (node (lf 109960827576454) (lf 105561438289948) (lf 109960827576454) (lf 109960827576454)) (node (lf 106115288719541) (lf 1099005865245966440) (lf 106115288719541) (lf 106115288719541)) (lf 1639378441399517284) (lf 3293529)) (node (node (lf 5838675991) (lf 900815589428756526) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 8560090972305744085012) (lf 614467) (lf 614467)) (lf 16712130775) (lf 548888)) (node (node (lf 6509830169) (lf 117654187360342) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668972421186) (lf 846777892263657528) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2023647) (lf 1080971125838446656)) (node (node (lf 11289920815357093109778) (lf 122606687453222) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1925351) (lf 3178789) (lf 16107044888)))) (node (node (node (node (lf 1138823) (lf 927847081589604376) (lf 1138823) (lf 1138823)) (node (lf 64325255864341) (lf 1004411580903374904) (lf 64325255864341) (lf 64325255864341)) (lf 7047274567) (lf 3162419)) (node (node (lf 1140973575) (lf 131953475846196) (lf 1140973575) (lf 1140973575)) (node (lf 138001260109979) (lf 7305739390291907379208) (lf 138001260109979) (lf 138001260109979)) (lf 1974505) (lf 3309929)) (node (node (lf 48932092846089) (lf 963869282746941492) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486430125394151096454) (lf 9003056024455457079316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905775554793) (lf 10939760668)) (node (node (lf 100617059360903) (lf 105012487815176) (lf 100617059360903) (lf 100617059360903)) (node (lf 1108007568553951430) (lf 108857557303364) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162371) (lf 79166716444688))) (node (node (node (lf 10000343173) (lf 136347495694360) (lf 10000343173) (lf 10000343173)) (node (lf 1098981675319574676) (lf 14965882948) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1908841) (lf 3547567)) (node (node (lf 1187977) (lf 109964048269376) (lf 1187977) (lf 1187977)) (node (lf 68723570810909) (lf 891787498916200456) (lf 68723570810909) (lf 68723570810909)) (lf 16846315731) (lf 3309941)) (node (node (lf 18143888187405) (lf 9150666024534118629430) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101532535098123534344) (lf 1044928579018194986) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 8255332443) (lf 16107724912)) (node (node (lf 15772016811) (lf 127556167467020) (lf 15772016811) (lf 15772016811)) (lf 12691900403601495359512) (lf 3326217) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 900818886352863260) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558581) (lf 122608834936902) (lf 35737953558581) (lf 35737953558581)) (lf 1117024664621449416) (lf 3359055)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (node (lf 1581121) (lf 127550328700940) (lf 1581121) (lf 1581121)) (lf 1117027414004498612) (lf 3506559)) (node (node (lf 1826971) (lf 9150666030031676768320) (lf 1826971) (lf 1826971)) (node (lf 16040714383) (lf 97863783186482) (lf 16040714383) (lf 16040714383)) (lf 909375) (lf 864793393975787578)) (node (node (lf 8781505959233624260750) (lf 860285396503117862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12987084341976450662432) (lf 3490073) (lf 117653515763736))) (node (node (node (lf 5033271307) (lf 136347764326428) (lf 5033271307) (lf 5033271307)) (node (lf 105565532897460) (lf 74771354189832) (lf 105565532897460) (lf 105565532897460)) (lf 7449927727) (lf 3490139)) (node (node (lf 5838921751) (lf 819754096549871668) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259681833026) (lf 828743701202665492) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16577781975) (lf 113262784528408)) (node (node (lf 12953329809) (lf 9150666042126304673878) (lf 12953329809) (lf 12953329809)) (node (lf 16309215443) (lf 945857082321043512) (lf 16309215443) (lf 16309215443)) (lf 1827007) (lf 109964249792584)) (node (node (lf 133603213598867) (lf 105014769516586) (lf 133603213598867) (lf 133603213598867)) (lf 1990891) (lf 3309861) (lf 837768490630152216)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116998268757737496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447603) (lf 122607895248952) (lf 103916265447603) (lf 103916265447603)) (lf 7986798631) (lf 3359035)) (node (node (lf 3154239495) (lf 105565330604086) (lf 3154239495) (lf 3154239495)) (node (lf 9224227824150619963546) (lf 8560117987306438590472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852679251) (lf 3309933)) (node (node (lf 84628054252200188107210760) (lf 98964368785460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166964805) (lf 6936804525309719674918) (lf 48933166964805) (lf 48933166964805)) (lf 141303956283577) (lf 12483584058)) (node (node (lf 1035923583015338118) (lf 1004418174752014344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798001593970114710) (lf 7248478276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907) (lf 864770297587499024))) (node (node (node (lf 4764803079) (lf 12214255644) (lf 4764803079) (lf 4764803079)) (node (lf 65424633258023) (lf 14965997636) (lf 65424633258023) (lf 65424633258023)) (lf 13282196222757368004680) (lf 3260741)) (node (node (lf 5570207763) (lf 12885688384) (lf 5570207763) (lf 5570207763)) (node (lf 12685107381) (lf 828743699054886924) (lf 12685107381) (lf 12685107381)) (lf 2007157) (lf 3449251)) (node (node (lf 221207) (lf 102262903668794) (lf 221207) (lf 221207)) (node (lf 128106595147913) (lf 1098971775351996458) (lf 128106595147913) (lf 128106595147913)) (lf 16846250171) (lf 878307492130979886)) (node (node (lf 1548459) (lf 1004400583371014164) (lf 1548459) (lf 1548459)) (lf 12765696389844702937114) (lf 3326221) (lf 7896017190651223769104))) (node (node (node (lf 1122313) (lf 864791188308672540) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 134155384815690) (lf 66524816023607) (lf 66524816023607)) (lf 7181262891) (lf 3162451)) (node (node (lf 83417800140907063963435012) (lf 16107044960) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11806492703664705601568) (lf 6567806583544469602324) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8121147479) (lf 810737552788455440)) (node (node (lf 8191210140627507527822) (lf 9150548940839411433544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695889) (lf 1098976173398622258) (lf 1695889) (lf 1695889)) (lf 2105583) (lf 900827140743299136)) (node (node (lf 1581201) (lf 860290894061338662) (lf 1581201) (lf 1581201)) (lf 942187) (lf 3490077) (lf 12080021528))) (node (node (node (lf 11476787339) (lf 109962840309806) (lf 11476787339) (lf 11476787339)) (node (lf 136352328261814) (lf 6936642379230459625480) (lf 136352328261814) (lf 136352328261814)) (lf 16040911023) (lf 3408225)) (node (node (lf 14429642887) (lf 7379562419573154644020) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259480481796) (lf 846758098370002964) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 66528440393833) (lf 136352529055768)) (node (node (lf 1466531) (lf 122605479125012) (lf 1466531) (lf 1466531)) (node (lf 1728661) (lf 1098979471933341752) (lf 1728661) (lf 1728661)) (lf 8658067569) (lf 1117005970372755534)) (node (node (lf 8929061900174174208146) (lf 122607492431922) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7047258181) (lf 3227943) (lf 98962489376792))))))
set_option maxRecDepth 524288 in
private def p16811 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b22339c6cb0ce5188636586208d171b4c34545a78da6169a338c6d30ce1195e36986568c3f1b4c30f46918d461ad2336c6a30cd91876351861c8ca71aec32945bb8d7616ea335c6c50cd517b636185ec8b2f1b0c2cb465f8d86197a2acc6d50ab11a3636b85588d171b442ac43e38d1a0f8a2f6c68b07c517ae34983e28bd31a441f141478bd6051a2f3c5e9028d178e2f681468b57179c0a345a78bc6051a025c5ab009500362d3800c8b47168c006459f8b3e00322cdc59b0019165e2cb800c8bb705a41e183d50cfe1b2c2ed812702761b2429a854b0cfa1b4c30f820f05112f962018be485130b24144428b85920a2a1dec3c507790e4e1e38392872b0f1c1ca435587920d521a5c2ef06950dd61788374879f0f0c1e743d187860f42218c17b086131260b98c1c8a77163c29d464188be1902607c4bb181d2f5e1758bd697d3101c5f4412d859204b25fac2ed17e9075e16a81d686b30f341ac480782fe201a126c2d304990946169825084a70b4c12942a185a20a8214dc2d105350a661688298834305ec0d0419d82f606720d1c17b034507e60bf81f883fb05fc0fe437b85ea0dea0cdc17b03350c661798318873f0f2c1cf439d87960e721cdc3cb0735092e169824a849f0b4c127420182fe08020fdc17f03f507fe0bf81fe837b05f40de431b85e60c6a18bc2f3062d0c4e1798312862b0bcc18a439787960e5a1ccc3cb07310ba616782e8814f0bcc0534bd387962f4a5fdc17f17f52f761698bdc988f103c26b4c45823a310e34085d58d7e17522ffc0bf0bfd3106207844f187f0fc426b46198d7e18625e3cbc703d930f626382fd0c1e1ada61dc0bd0bfd30e6028805d0685029e02e84330635029605380a5003d0bf617582fc986f049c09d45e182d21a2409d86370bc10f4e0ba83d287af0f0c1eb4c358852114a619c6810d7b1afc35e4c3198621f9412f87e0986309a4130889e985f10a42274c2d80a200dc03545ff85d600cc07085ff05f9006e00d87f0914f0bd41c243d38786163c1e98bfd05bd0a76168829c8c1b18a4306401b918609744534015802a006c0354c2b803201aa218c051034110b6218842d0af130a60d9829a8b6b19ec2da4c2782f610a40ce4c258132072a20fc41f094a08fc1f181950b521a4a14fc2d1053d1fd63fa896497530ffc21f41ab80ea06aa091c1230fd92e7623f847d07f12e5e1c483b692cb01d40d7495d92ba2e741948b9692bb0cbc1918ba892170ecc4ae48f587560e941d4896490070cbc1ff82fc8cab01d432a47f5978616e212dc25b0fea200c479826911e9200e12e826112151fd612d88030fea097c3fc4c238aca156c296480f8afe152a32ac2ef08be1954320468f805e0bfa320c07d035d0bfe20282fe8b33101422e82eb00ea00bc2cc460f8cf619022e7c67b0b9d182624a84910af117fe32185d18c5217422e3c3ef07e21502272c433101d048e0ec87dd03be1e640f087ef057a0b3c37783c30b1605cc1ea80f182e6162c1e18475059a0264141867d0d061b4c35585e30c1e1b442e386a91842072c05780b1091a123c0d28419007a01d4011845d07f606bc30586090cf61aec2d1868f0bfe00341f1819501e213940a38559024614c414f4c2188ea0b3404c81c8983f160c16e4c1d8786162c1ea4c1b880e117403a8be9035a30665e185ee982f0bcc1e683cb0635305628d85230af1304e03e81ac8c2f1b0c30b4c118816101c5d34c0f81ae0dea120c2cb048130362d7863a8a770b1c29d42fb80520bea605c2f300ae02a418d4c098da6183a603c67f180b1b2c2ed4bc58b160f0c2398355091e2f1432b419f82f6067a407c17b101d300e2078521089d300623a848e97ff0f0c0ba853b07aa2ff631986858d0e1a1229dc17505c104b629d812d05112fee25d80d703f92fae1f18beb08dd2fe610780bd01c52fde200818497eb1084024830e97e7060c5f8c06717df17c42d7c6c50b5d14be31c82fc8a5714bc2ae852a97db1a742f942f785d60bda5f5c69b0d861a2a5f4c02d030d2f9e22d846c97cb086c0c34be385d60bfa5f0c2fb08de2f6631e869d8d761a72302cbd90c09169632085a517bf17dc0c145a18b421ad42644599835e18142cc863905fd2f7627d8101049d2f6e05b806c97b31b0c31c4bd7881200cc17f4bd5881608740c34bd389f604041cd4bd182d22f3e0a383d30bc61b4c33e4bcd830e038c5e5c5f50b9b1a8c2e645e5828e19cc36585e480e3145c28e857880df01c4007806e9793116c23740c9819603240af4bc78c2e1b0c3584603879a12041ac45a98b52180a325c67b0c952f1636986a48ca31b0c32846458b3219125e1c6c30c092f061718280977b11745de4bbf88ba06b234ac45d08b62cd2331c5a10cc516762ce86948c8f16743234bbd8d3611ba32ac3490caa182a5ddc57f091d17f636285fc9773125c22846558b4a19525dbc5850a1d17ee36185fa976b1aec3044bb38d062ec635585c6925703ec07f801e903f03f407c801e901f01740d042df858e0b7a403c221019a07f212dc80f103e099c12d8806903f203c4958259103d203e132825704c6203a5d7c31906b60c6a55bc321065e0cac55b4b4996922ebc10a8205169d2d261088b48975f2ebc5a4c21b04122d225d7cb43041a2dc217cc2eb05f129c60138031005a29c25d6c17505b9) (q (ReplayFast.packedGroup 6 0x266e670899a9a1f0ca42fb860f05f50f8e1f1843e9a1b11742f64d079a0e23c24b7c3b112dd33e61fe820f19f1326633186488f9f100464c8bf68f9b1f343d183a50f9d158e2b182d30ae20b3c686479d8f3a097c3cf4d0d84fe09dc269852493e302f410589f099f3128467c4d0b8b4617da684c2d305aa10cc02e81a29a0f0b4c16a8c269a0b00c4109810f13e1278e225852491e3278c01a840d11e2080c671cbe319c6190a681c31f05f9340608b806899ff01dc2fb85bd011d328e20080350656328c0c34cfd80fa117c1a54cfb8c1e2f8a67cc503098d33de15788aa99eb0b441698cf381ae12ec10045a18b4217d2494c95704c224a2678c4b103f523f615388fc99df01d40474ced88ba259242dc32d05f9214e42a88530552216a4f8c0e117962fda4efc329082e00fc18749db806233aa4ebc03505f126ee25480c706e523de08980e091e30b4c4ed88f113ae26ec44648f185a60b3c4f889db11e2277c479c2d1059e0b0a478c2d3059e23cc16888f1055223da4edc2d3059e09dc4ed4ceb81c217342fa818699d3102c25086b9898e1ae4671c5f9030d276e67182cf13b6339e3ef825d1121339616982cf04ed338e4dd89d705a60b3c4f8c20504ee276a4ddc2d105a607ec65f84b1137608744f84ce185a60b54028819a99bf11d4246439387560e4a66ec2b30d690b2616485350d1512e601a85a505ed12d625c84b499b700c40c04cd98c1a1a32609c5330b0205a464582b71825335e013840b042a33560348bef0309334e01e802900d2303417c4ca582de04742ea868107ad04860b780650241316662c82e098f7049c29a828892e713e4129495f82e63292485c17307ad0e4e07784df072523d60f384bf046d186e30d868889d31384130850c8487098407684e104850e9e2748837104a0e9c41744e991ea242c4b940d589d20ebc06a483388e61a2a1cfc101073d209e0b78c7a89d313a44af83b1104513a61d183a5104d03561d683a11065034606a80d102bd03de07b84e899a30a2c62bc6210c59115e0ba8c5688ab11541f28456999f2ecc0574ccd83660a7a665cca1015d041e0b983c3016217045d885a70d06041c1eb4bcf87860e940778bce999300f40ca4cc780ca047a662c0dd02c604ea661c1691915196632c8682998307a41444cbf819a07e265ec1010739304e609854a983f160460f44e989d2090265dc01901c916ae09385aa986330c405845dd8162177409d45ab8baa16aa65cc2c90c3e169c14480e703ce093a65bc6290c450f8e2ce83e2996b04ac1444cb3811632c62df8642995f06bc01e85a30c15327629f81bb053d01361688c9c803f00dc026801e995b18a40948533028e0e341de4cab8cca1a02654c6730cfd2f860638be0994f0b7c09e85df0c65329604d80ae994731e417e4c85824e0abc6424ca19762179a64fc301086e017c1a1412187ae310c09046a18b7e1a8264ec53d053a12d625a8578993711e40e44c99887e325e2ce85f0992b18cc34283d6992700bc0474c918a7e0a7a647c5970bde061a634c2b518d10cde340864f066d11de1578476991b15b40eb4c8b8b020f52644c2b509cd321e0938c858a6a0a2a2a6c2df0a9a320e349862c990301940584c7f82ea2fe2626cc4d091931f60b98065075e31ee1eb8c43023d17162ea85c498f317e432140b380ca0ebc0598c7797660f5a63acc090b8131ce40f825098e3028c1aa44e782ce2fe223bc535024e0b242c08169078619f433f861f180a1a4c1458289027604f42a6854b0da601d422e84a1017a11b434d8bc30c2e17b40d681ed09ce11dc345435388e60d4a637c13d0bba02ba636c051033d307e60f83d498d710a40cf4c698b060b7a633c433063131960948533077d318e5f48c6197da11ba62fc16718bb163416f4c5b816231662e4863298af163c16f4bf98b1e2fe21a9c09b06a531565d880b098a71a8c2474c518c6a1aba627c5970c71313661e83d68baf175c3194c4b87aa30f634286ac9863195c2e04c29816e01ba612c429086117765d885dc81c714cc1de400981c600240474c1f8a9a304e349867e97ff31245f9cbb301610b765f982dc97f30b7c5f9c6330c1b1a141ea45eb8c1a17aa026c04d009e057a5f0c5a30bd12f560a3868c97a3005c0354baf881230f25d6c09b0161200e2c083d68daf189434446d581ae12ec0ff46d38a96100c2a640f185a203c2297c4090a5d1b461e18bd08d970bac5f046c9804e2fca362c2c717fd1b0e01488028d7f0b3461246bb85aa30a200dcc3100351ad61638c1e85ff0bac17f42fb85d60bea355c45f18251aa60188bd48d0f00cc5fc42e1858e0b820e4c2cd03910f561e183d486170bb4185430f85da0c3a121c2cb0485072e16681ca86930bbc1a4467b858e2eb216ec2c705b90b6e16382da85b30b1c16c467785e62eba31bc03305f10dce1788372861b0bb4186436f85e20dba1b8c2f106e10efe1e283be86a70f241a945e38c6e178a31ac6370c69189631b86248c3718dc30d46158c6e18522e5c6370b95051e34381468bbf1a1c2ef465b8d0e196a314c6870ced172634385c88baf1a1c2eb400d8c5200322fcc6290bf116fe31485be8b6f18a42db45a38cf6168a337c67b0cdd16f633d85bc8d471aac35446598d561962308c6ab0c21199635f86648c9f1afc32746938d96) (ReplayFast.packedGroup 6 0x106420b83d9145629542a68419082e0f645158a290826279c10582131486264c50c43dd86f60e121ecc02707ba0f64361868687b30f642d24a4387960f345214a29882e10645148674932701444c94a2999461a1a4f0ca29014e27822a6c0a10a99290e50180a713b128c61e583cd13d6029c5274a2b87960f344ce80a7131128661e583cd142e029c4ee454d87960f342a64a0b87960f3425349d3807a33524e5c3cb0fff272c50587fe93970e8c1d887fc935302844d449a5806a1896200862505f925fe1928321147d25d61fd8d0c8bbb007407245a18b7a2f7a282c051146110f606680e486d705942ee40a1814210f4282836b08b600b42cf83fb06fe060c17785ef0bee183c5f18a3b14961a1c24f85ec8a0b0e0c050443d805a0dac1c1859f14be141421e8a2a8a0b0dfc52d849f07f6151c5f2821b0b4110f61bf8a5b0b3e0fec21e85610ade08ac1718525050110f652f849f0b3e286428282150d710dae016859f0c4a167c52383ff17c50c1e19582fc832732c417e40a1939602844e3802f0b3e0ffc19082fd0c720bbc1b589d308b6064c4df8bed139a00bc2cf83ff06420bf431c865100ee274c22d834b07760dac32185bf132e0bbc4bf808b060e00bc2cf83ff06420bf431c8651132e0d4432185bf0c8a01dc1e0830f007e011c0478165194202c20c9c5ed095212844e6837d13a902864e389cb005e167c1ff8be30c76167431c86510c1e27240c989a5079a0f2c05389bd00ee0bbc1b5897f078225d42f483490a6e10fc21e858508e602820c9c3cb079a0c74197831500a6261a050c63b0b3a18e42fd843f09b61a3432d83550142028c0c949a5938e167c4e7807707fe00bc19582fd0c7219441a5897588b6274a1b5c3cb079a106420b89bd014e2722183c36b060e165a4b5c09b02e631dc058468787960f3420c84170cf327940538a328ceb0f2c1e689ed014e2942329c0cd03fd189620085a48b3f290c2068a67134a12e2186c04908420c32289c3b112d513262cf8653132d090e0b7858707ae30cc28941ef876225d2006c4a10ba21024175820f0d0e02f426484c702c604a40c781ef03da0ef415780ed0cea19e430c86250bc6090c0068c8692df0f2c1d5896e94ab014c60b49a5934a0c7c52a4c53896207fa4d2c3cb079a0c74196831500a6269204ec09d0142165a5f6c3cb14092f862588d1c97b7028c64d4bcd82d229be52e83d48cd719ac31d4a6d8b1a11cc0b88a6394a60b82530c58b1892297661e848e85b7163416d4a5398a618c2520c1750b1e14cc1598cdd1906152a34bc6970c1e0bda51ec051006e28c605b806a94170eac48b4a0585ea303a478c1df05011886171827a8a9b26cc05389aa894f014c18a4375856a0abc40843098b0614cc2a641ad88b61014478418f894e14d40f7412d80ba319a07ac0490325027e2148992809717b403a8bc312ca06b4178865f0b2e0dd41b980f5013e063c184812d0c42012a500c427062d274610c8139179926de281843a9347325c0c1499b80ee022a4cbc07708b60d224c9c2450341262e20c8cc8873f13ec1cf4923805a009c53b419d881a0672490c40d006a061a479cc690b4e18aa42ec167194d1b06206803519c501e631a86c080831624170400d80f20104006466785a20b4c167892112460ad442e45a98b52190a0d1c33b089903860f381a3081a102c68a8a490406088c1148a13138a00c43338cdb0bee173c0708113147923c65f18bd908d9199e05d8a628727078c2284329802600645ed41a3935e067601a818319f617da056c8f1033a10041c98027065202b40d1820317ee17dc30789a3135d02b6056819d0802345c478432986520e4c01380ad033a10044788a35140a0cbc17d81a30c86080c2fc8bf686530e4c01380ad033a10044788d0900ee0ca45008d0f13f90ca61778393004e017c0ce840111e2342467a81a304062fdc2f785f70c8a183c4d18a311a5a0ca45228a39082e0c3c2cb845b06da17b21c9c8f1015a262c68c88f081872fb423640ad932e067420088f11a120b14479805f030617bc2fb85f10c8a16d4307859d1346261451889af1a5a0ca417684171a42349c1878067087e05ac0778597015a030c06385e30cce0e4a479c997033a1004478899b030e080c1048ce111e6264a4cdc997033a10044788d090bee183c4cd8d1111e1266e4cd82fc932f23c46708027006a265a0cec8f119c2341c0ce8a6c9347009c4e8419d9a0e26dc4d18027080e297403b819d0bee183c52089d19a520bf20cecd071a5e101c4788d0914a600fc01382ed05a60b545f4819d1a32104c505820d041629bc4e8838114c212a45f04d2f88b62972350c08f0d422f22696c997007e28c2194c997065228c2695c60b0b7a33ba694cd0711e23424197832314a5298e05f82d105a633d410084b114c5349e03b8a34981b00a417e8c0d00cd1906322863905f917ae22f85eb0c81181630282fc9a4b03341004d2389a6149a673cce71119348601f80689a3f00c40878cd484b713f412d827b1425347629684d69a370fdc26b498b99c2262a68cc2d105a60b540cd801904020fc40ce4d179a120b4c16a89fd1402066c01a80511316343e687818283470b4416982d503f607e41f880190345345616882d3149233c44fe499b86420cbc4cd4d1380ea022a688cce1132d))) (q (q (ReplayFast.packedGroup 6 0x254a246c58b18961232466c8b7119a09a43f348d791ae1fc41d187e891af0ec446b4aa995522e4263dc92118f2275a5d1c401080e10345d14a6f8b1629ba619c8cd11920ec43f3480990120eb41d787f090131fb41d988e084bf097c4044877880e06123ecc7d910ed305e2c58a5c94a716345298c5e924b098449248779866305a405cab7087229720eec1dd10ee09a4405430b82520c2a4b8c97101ee24ca63bc58d05c131a64a783ab1035319e20684b8989b325429d4c458b1631324aac11115e525066288c5c8fb330cc0b681670fb124fe49f82a9056a218a49fc93f054e21d206bc0d7070924d6299812907791b5e66186d7190921de0ee893490cb21dc15482b510c921de43b82a7128115d61918ad48ae715d42b98461037a255403f815e98871b541cf4c19809206524f0c57d13c12fe613383b1178d21be15582ad10dd2eae15b893e8f8b0afc14f47c382ea0f5a3d1c1f117f20a723cec7a30f3a09a413087c28f471f243d1825d0f8925de1918baa8a9f00b42a749558102306241ac86b12720abc4aa483192ee310c418883498870ec41d5897090630e8c4184c3d896207f249bc5870b122542406c80d04be2072494c93712512fc60138bf103012c9e01f803d164d0de61bc839a986705d40b4816f0fa92aa6554832b06622a92554cb8b065a2aa25c8cb9117120cbc5534c1988c206f2607c67901a910ae2158312874f0f9460740d581aa0e9a28acb610a29219e15282b10566219a60bc81b02c621aa607c3e7090530362028c0c879f30f41e74bf982a2093a5f2c32f14f11b4609486d08cb30c0c32c83d697c7108c22846598cb231c25efc3f107ee120a5e7c26311312f26164862a81fb093c12680fd033d2f1e2c080dd023928a60bd817f049914466198510823b058c1eb86810cfe17546028a2902392f061648535055e1b1c2a54bbf8846113a5d4cc4302352d8617a82f3072d24ae02d82528a9f101c0c144bb89760e1228ac92b0739144628a854f0a210dde1bb839687a305bc07683d08cf709a433d43d1988a0f425aec1f117b92c4e080825295df157c2b685248bc317841ea48a181da03bc4504aeb82de05ac3da48d7874a235a49bc26904ba24da245c16f091516be1d980ef15d5090607682408b3716bc2cd42dd8b1e0b72575c30309be0e5255bc58b07ad27a6076811c879f162c1e7495d92ba27a2533c03517c5297e2ba85730ada094c149815e8917162c24583d68a87150c3454a5b817e0dca527c10104a1290e1d7890a81eb108407a46b582ce0ad435a46738ce618b2520c02d0b42344a001c02d0b42000a518c0dd023128a609f813a8bb716042ed49f18d2e2ea24bbc97b10720e944bb405980b206824f7c7ef1182097445249ed8daa094a4f5c05d033d27a655d8ab71561014627080ed17a9013e028804f04a5279e2c3816f13c30ec41eb408d82ea023233dc16d0cf527660ba83ad011919ee1d8808c812303340fe408d8b1e325433d40038122000c0464053867e014c50049d1868201ba353c6bd0d4d122e34186a3091514be175852e8bd70bbc2f549ab82de2f3a059c16b01651b2e20286ca934b00cc5f14993805e340a090c3af0241248e1098d1e8bb70ab42ed450982e61422481c02d03051896107862491ef08bc6724837805e2f8a411c40517911d760b98bf88e2f00d44914709855e31ea362c16718d11a3e175868e8cf7163c33d46c38d861d7415387168d870aa415a87088d0f01d45df467989f632f233ac423084a15e2120c4e104810d561ea865906a9198602d831480af015c0af464b8c9608341058b128c972bac10e8b5c8c8f191c5b0821d15dd191e106820b162d18ee25a81fe8a1302646678c488a0b163c36244d7813611cc1aa44af890a0d9a1ddc4d30a550dc62398a60861705a409d409d813602742dc808a83bb097c12e8836821b12840f6400180da00044bf89a4800301b44bf8301079610dc51f830b000226641a1811110460e241be8a3a80030f2c0868a3b095e0dec0098505000104361858a3f00da0f2c1c480bf080200c40ee89b113a2289c1b88113021a2854116891717f20b8c4814371880202fc4ed430b886e02844d843078962135a021c22d178100064f6806d064a0f2c21b89e507fe000417a8c0f13b200d417e863f0d220dfc4d48cf906fa27ca000c9e507fe01b419283d913d60e2402186610cc6191c31f830f00020bf2021c06d13d60e244f283ff086e27a4192898107b20f044d580a1005601dc18380bf0c72190c31d837306e219142df859d094614dc1dd830f0616011c021834f13de023c09b81470d1a1424244843a8c4b02f42508bc719f118863548c190d5507762b0856f086e080c10e82190426082c0ee89f3145e288c50682450a4a18820eec20b0426080c4f28a1513fe091425881fd00260144122806b0336077413b454d8c9617da036c43700da15320d6c3cb079a19e2036c67500da28ac013840107960f34198811113e2290c5f68a310c4a02fc50c81ad19d608644f046258802084c68280071a3d06b60368a2b022210dc12a82e30ac20f2c2b787ed0fd61fa43f283a30fe2149426984bf0fbe29043f9406d8d0e01b45198035063a1892036c0b70d0e279c02883cd06ce12140368a57004228cc0d68a4c8d0f0cf450545a5817e23da1ecc4370826) (ReplayFast.packedGroup 6 0x36433f88a70d2612fc38546f180821c921cfc2f305ea277c1cf86f10eaa0ec43a9472b89e214a2394c167025204ea385c5330b06152a379cc570e111b960ab85788da313c412645e587062c322bec02d00ee323a1ebc8fd10cd092e2c086d0802b005405b824a802b0054125c3d707d60fcc179857d17722572118c1f1049a092c2b282308afb0f5c39444df88ea11cc3bf89af0e8d0f5e1798343092e1cdc399858b09be1f0c48583d7013a05bc0ef86da89bf162c1798343086e1a0c351848f08e60d6c39544218e1e1b143c143918842306204ec09d0ee90e2e04c82cf82e602ba04ec70b0ed60e2c04e87710afa137c392873f059a0f0c0b482cf07ae1a144e2868c87171c9439f847508f21dbc1ae8762859f0ec4379409d859e1c9439f82cd0ed60f0c2c0816913be1d943b481290a661b944f0809d0ebe0d6c3b184790d1a0e2c1c885e507791b964ef87650e4a1cfc16686d101de1bca167c7250e7e026405186e506be1d8a162c2cf0589284e0b9848c93fb0f2437b49f782920ba23a8c7510f1a162c3c847518b0a161c3c5472583b21c9226fc2f305ea138426f8751073e1d924f0c3af0de5202e1d6880a93bf13bc5b049af890226ba4e2c5330ed126be17980a906b1257e4af8c7517b5180e0548602808b07c4022461b82de278430d824091fb0ad4136486784da219c47e498584e22d7249ec1690bc124b60b48c1e91ef21f463888b891af098c12c889e911b099c4484861856e2fe242fcb15041a2bb242ec55b09791346268841087cf0f9c68d466781f6199a1bcc4ef06f1214e2b6855f0a59204641082ad102120e615b893c8907235c241483782020c6a333c4ef073518760d981d68beb05a41ea4337866e2ada2a4c4fb162515166958cec8983045c690446b807a34021b6c03f05e219142cb836d13bd022604480a687db0fc41f4844c87c3125c22a42cf841a086c10e8ae6858b0b141058219169d0b16585820915e104f609382af02790a1e6218bdc850b05a460e8ca9077909b6429886710de21820e9c1d3033d09ae494883884b7103441b423f859603b42f1423d898211a42a4423182a20a72116c583025221720f6c09b1862135a0e3c2a718be049c668418b875e0f5a0c0c4750b162974485417187de0fdc0ff80fc821b0884140410b95d22d641058b1081c310342008b7a81bf0fbc1f3844e81830fd41f6844e815b05f4646408997a61392025c67913d6293a022c4f1049d002e16782d3058a02b44c280e10406096c51281bf13ee26bc5228d27005a11745f48c1b0bde17dc0e38bc30c2e06bc0228a490096002c509822b138a02f4086823f0316168c38287230e7a04dc16c85451791002e22e8be90bde2f0c0d785f30d3a17d430e85f70b7a185c60d81c5038e101c016800a80970114524825b144a26bc0708203148a2fa42f78407037e27dc22e802d1a4e02b416882d313fa33cc66a8a3905e2127c0c0804a801711741428287094208f40f6800b000e030420f826d0112059c0b1826a811302240b8885e808b096c51281bf13ee291422e89af1a4e03841018be90bde2f0c0d785f30d3a17d430e8617015a306c0e281c7080e00b44c282c505a60b3c1138231045a27f44e28a13050a0a1c05e823d03da0f842528597008a09b409b810b01bd09b60a386330d1a09b44968c5d08d509b62c1857d04d9096e0708203015a28d452289af08b6101c5f48d27005a318c2fb85470b7a2924667808f138a0abc11782290cce331c50940e181c2096c105820d040a271452488f71425096e07080ad05a63394509823d1119038616882d3059e27f468a80e1197e07ec01689c50936087412d86b899ab02ec16882d319e607e41128a39017e2712667c02b0272023a665c4070186153a664c2d105a608840fc4cc7847a27f265ec16d02e21e8265bc45d08dd32ce65982fa99630e244ef44b9881a0cb425c4cad8132332a655c4ef072d329e26784cb07f1328e2138312994321c441280dd12211b3e367863505bd321621284f307f119a60ed89ea888f164464d412b8cbe19a203dcbc300f606bc09585968697116c1a54395956e32ac1ca42dd82ea0b72219c2d309e215e202ec05d08651106223844107f12ba610e820d15d12a3e3d480650fbd10ce2198316951b13dc1ce4a1f996e321235cc40b0d7112de5478a8d063e2a2a259c4b7096615e2256c429034112ae25684ab0af1287650f8a1d02bd31362c781751899325627684eb07f10b8617081430c5e175464a4c5982e2316264dc4ef0a49316662c80b0992b05ac663490b8b16242a285c58512161a0434186bd0d46142c2aa848e8a7709a429d4abd89de0e724bbcba112ee2af2646c17b03ad2f2e646825281bf00c40c28bcb01bd321e2ad85650a51202e2c2880a93db040433c8bd313d627b2641c4fd04f931e62c481750a760eb464a40018002167a19fc427067e11420c0c03d1a1606025e6c58b179925661548840927f210c67b88c4906b24fc41a485b8b1616044ac4025804a216a4c9c405132524de2c2893684830984120437789e60dda638c47918e12fde0138bf6949f13ec52749eb886627aa04ec3c5195901ce039809c982f305c55b4c6998f22fa25d4c16f1751120e47088d307561fb2211c4230905175e08f85d705b130ce4048c32989706cc3e24b9198d2)) (q (ReplayFast.packedGroup 6 0x1142370c3d9136d1b7e29083e08dbb0f2c1e68ca28db325fc1e583cd147e28cc19884a713311b0e29080428d4326844c4899f0d3f0e245fa469b98ce28ca345cc6714751976106821b13f5152e1e58545140a152c4e6462d87fe2692314ca0b14a118560df81d68c1b044408989908b9700c43e7458f940e0e24501454b843a29922a2c54513aa08344df4545843a082c5064537893e128451d8bed13fd13b62c08c7c86eb0dd43e982a90fa9136613784d90f46093c2ad84ec8a27087456244f380222f42246c9eb0cf111a61de882d074620a21dec3a50a250e6627980fb07310db62078521060d016e20f805b0e361c0c39d82c10e421b14319868519861cba1a9c21d15c90d1e2dc8cee851313bc29442178252331202dc05b06ba1cec05681c303ca107c15e872f0b1e1c0a057c58b091d016e05684030e5e016c144821702e602642c583c308ea197432b86150b9619f43528c21039602c4057890b19be123c01e802308ba0fec198846f0d361a7c5e185fb0b6a16f4676898b00d233bc093823e842f100c02d82890f021cbc0b980ad08ea0d4c26b8217091a02b42348345068e0bbc04c8c490db614241b8867d004600fc1fd84170ce211bc5f5869b0a6e01ec1b683bc88d30d1c0b980990b1611d4610895f0c26302434285c90d4a17d40588cdf091e008c1fd86a0842f0a24201805b0f020d4c39780ad0b1611d423486130d5a308466f848f07f6085a234c1730b161832144c05b0dd5085e67e86511779016e397841f0546016c63f86dd042e1b0c2ed86e080b71cbc201854b02e602b402d84750919016e2a2805b0c521d8202dc0ad0132151436d8475198619f460481cb007a187c0b9858b0d0a11a41e1841f05460b341aa82ed0c520a24346805b024e06a2314c41f057a0b0438d858f8bb61c7a2a2c70d015a026423a81730b1e184c0e58c2108ce11a42c583c30c5219742e580b1015e00f436c85448c5302b404c84750b1e184c0e58c2108ce11a42c583c306a6135c17780490c5215142844629815a17ae04c86da8a8b188c20f82a3015a0b34011854519de14d42dc868d00f606a22c7c1730d0a322a2a5c54b0e5d016e20f82a30ec21d5c15f87670ee6016c09485811826087449e42178dce04a420f82a3057a0afc37186eb0dbe163c16e8c13042e24f2201c40303c21cbc390854b883e0a8c63f44038e261e243c9841f054631fc3b682c1057a1d342ed875a80b702b423c83c90e0e05943a7841f05460b3416187490506160c362874b0c6618ac3168533061218a432d8c090d161a4c2a5840318ca31c45ed841d093a17aa02bc05b00ad1bee224844507f114ee34486350a751be60c4842d0852000237bc12901c619cc35a46db82e62ffa279c3970cf213cc0fe417b885205ec36d4015802a329a37ac01519091bc600a8c948ddb005463946e9802a2e7200fc015003d1b9600a881e87f300541fc46db802a01c42318ca68d87107c36f82c10dc5175e0b685d682ab0554372438d88ea0e321ebc2d707ad062e0b7818a808b09c4022417582ea32f2335c58f10b519660668cc8814b00540e180ad014900361e2800c8a5f00d4297412b874204aa2f0c2b7178d122e1d7848a8b370a94437455783c209fa2a9c09913550a2e1068ce8851314cc3b341a9851206a414544ed82960ba220fc17d038106a60d4841e815b1cbc27680ac888f134c22340ad8aa61c8438c82a3015a1b0a2a9cc7f0e4213b60ec871882ff026c62c40ad82fe05f414c829b02a6159c05644df88fa075a26cc5650aba0aec4fb829c8953143c238c0d911e91106239839e88431064200843e87e713b421a43eb9222141447f42a1837e0a821e3c0150a7a14fc22043b9855e24321cfc58d14c50e4e2c889e2858f0b1c09488f2871f13c4128430b8b3601a217ac0dd06150bce56f820d15c50a160b98bf2845b11d4405412b88f21962028c2af186d00560288014818f0ad4116409d972e0e2406384a902560dca049c3b90cd60be2028c09306c601441f5805105e60d8c049c051073e024c142809d05e71ddc1d486fa813b0e7c049828505e60d0c1b2835b00be1ba43be878f00a21c4404d8165013a1c9462d86c4813b05942bf809b05ea0f1c3a280b10b822ec460486570c62072463886c5034a0e3c04e81c105920af43ac428580a20bcc1d083eb06860d941ad805f072605cc62486830d122ec431a80b10136026414284210e490fae1d083a50de90e7e028878b074a1bf2049c0930e650e362c6848e85eb11cc23a877d135e1d12049c43700a20bd41c98173189219f4530847506e20e840498285135e1c3a049c3a1179a11d40498285135e1dea142c74306b61d02049c47508e2155c2a983c705e604a4142838d0b4e024c1ac87830e8617843924393874a1b6a17ac3650725014639689df00a21c5437683b10e2101461798b610ada0bd41cc815906b20e7c16584d913be0fcc37b86f906c61d44028878d0f0e1e543c884df078614cc1f5868c80a3058c179835905960ec413087850efa1e2c3c783c5025211cc29980510d16028c31586f10e891be63bb83b10ef11bde37d86ff0df21bdc4fe87010dea161c29983630bea1bf4419867c87e7277c1f983af07661e321f9c9df0df60eb437f43eb8d0a17d21c9c3eb07e60e4a2f0c2b50b1e05a409485e107aa) (ReplayFast.packedGroup 6 0xcbc51f400180020a32012c999006a01b2006c4bf022a266401a82f90c7e1a4431c86170c8625f44c3838506d20094250819f00da00344b74115822a2662146c999040a045618f843c8003000408a427b839a0702000c0010641083e1f4844e800313f40a7800700021484013820f040a14dc35c420f800e31ec5254001829e15842b785250c82044400041ef82ae1fea0aec27502b7250c1d2881482af001c1e5890f074a24420a7c327087904560ae815b0ac20f2c0a781570ade264408a831d143a0354193852d0dba285a08ac11503de18340ab815d02b6053c50e4205800e31ea0f7ca15000e10342ff8a1b06fa2fb4511819f13f1045608a89c08363009c4e94001800e167c00081b117ed04560038383022a1c3450a419f8812083a08ac15d02b615841e5814f02ae15bc2948710818b127c4ba40bb985e094a050cc2f06c630d204fc31d0dba1b9c21e8a5080db001c4cc8baf134d00961e5898d140a267a003c007033e0c6c1c2400781760a340038203087a197418d8025134e26641ef840b0d2d009605d828d000e080c21e865d004a1c0c34d402581760a340038205040610f432e80d9063600942b0856f0b3e1494050806d05c609ec11d898b0bf626c429783da800f0a3405d819f000e267c193868a800f02ec37380bb051a152c0cf8007013e167c6588998813f152c146869f033e02ec00380250542080c062865d13fe027c4f240c58a960a340cf80bb000e0c6c525821d138d001e18d8385063e00d417c86390cbe1a7c1c480250542080c06c865d0a9a127c1b98007061e0f642cf80c5131a027c35040c5863e0e2401a82f90c72197c24f8373000e0c3c1ec859f018a0dbc31f866d0d221a7c20682050546009415083cb0a020454261809f130607bc187841d08360f0426244c3863e0c3c20e841b0782260426184c5876a1314299858119b1130e1e581ef898607ba280c389079620bc3eb8b970a0224f22a6c31b004a0a8450689a713e632c404f859e8a970a3405d86450c72152c01a840d1a05152e32685f90636292c4cc840b004e060a21ec31d06da167c36e899d065a28ca1efca2b133a1c0c2cf850308410f6e52c89b90e060282146c3db139e02ec101865d136a28fc050870314a21b9c63340bb8542080c1ef80bb14120a344e740bb8a96067c18d8385033e0c6c150820307960f3401b80e5087a02ec5068a0713fe127c205803506e6198c31f82fd063a0c7c2538a028a97067c150820307960f342a58037087a1974504858f067a0c522a5c3df139e0c6c1e6854b13520e2402989c887bf067c18d80d907090f6e18d821d14d50db618e832b0db10c6e1b6859f07b60c6c18e86d906560cbc4d0431b86da0c6c00083db18ce26644d88a3f148e04442a781b197de06c21edc36d0002167c1be83db07be26c451d8a3f0ad20f9452a8a471466153c2a6869e8ad30f6c15089ff06da167c1ef840107b20c6c0188203060e13f44d1843e87bf0c7436c43db86da167c633831d12fe0cac314436d840a1b0c012431b87060094150820313520db44df4205840a0c6c1ed82190c810f6e18d859f145a289c1958c6686530e0c4c3431b86360094102852106430f2c241431b840a0e0c5168219139d08161028a2f06361c6c535431b843202844dc4205843628b410d82a113f608744e18203040a0a3601b843c840b086c513821b097226520d8c027007a01a20cfc36906fa0dfc2a54025840a0094511819f0436283a0cfc205144208140128a23043a2704101856f054227e40ad819f04a232fc1418a15037e27d42cc89ac833f08140df89f5004a288c10e89c10362080c214819f038626b451086870c16183c0c48a1902ba056c0a78157143a264c50a419f8cba067a0d8c205004a288c10e80a11359009610282a113f2080c0ad83cb0ade0f3425880250b3e00040c4825103fa00640d883e50636285450b832118cd06c62b0856f17c1009610282a113f2080c2078307040a0f2c15089f9140a286c1c189c102ae05740ad814f143a02fc10185770ad215841e684fd142a00cc387802500a6285c1c4831f05f218e45e186450cbe1a7c1b989dd07be0f6c37c830f18da00140e181b118a60d0419441b185060a340d889f4804b10344c8860d065a009431f866d172e334c50c42a184120a82320c38313510a8610582a08a8b0c9c37f42a183ce081432082a1138226a436185448cbb003c65d42a187060814101820d1446079c15046418cba0e0c4e14205840a1c4c38f420584260f2c1e682550ade056c1028251014e0e0c4e789c9138e0c7c6334205840a00041be83cb079a0e0c32080a7184a084c4e789cd1392261c1c487068c83084c4de420584aa080c0ad856f0312094438c871f06fa084c10289a9139e27344df84b103fa00644e38703081a00d44e4831f0c821a7a38fc213042a275238cc3830e271c4c1c18719042a1c6e5258c67063a0c7c36e8a588e330e0c06c80a1042a26e238ac31d18cd1c4e10a8a6a8e23035450e420f841e30ea387c70f138208444e1470f84260864507470d863a31ea381c3cb079a1c0a383c1170fd11c0e213831a8e0302dc4e846ff87121a7c64c89ba8dfb1f9c13188b68dcf1b9c4d08323147d1bae01b80e48cbb1974517820914190a862b4815705c60a8416146e7864e0c7c4cc46e38852)))) (q (q (q (ReplayFast.packedGroup 6 0x24222e7c7bd0a0a1f022e6c247051e00922bacba318f615e42ba85f10b3a10842e5cb251632306c56345b3843608245ac45af974a2e6c59b8621161d1696432886c8af315e40c3441b8ada106a297c3e5187d033e067852e8a4b13c4292459b8b361fb22d0c7e104ae1f922cfc91b123e216447d8129143e038a2cdc59b0fa1040e08180148b371f7c3f185db0fe50fce3e0879b074a1efa0fdc91d10020e9448c419983320fca069c911189a23fa068c0d3019e03440fd43ab88ba0eaa132c2650b3609a45e7459b911a230a0a7c185029d035e06680d68207118c23081028b33061413b45638ac6040a2bcc0350af1043608688c083430684462458f8dae22aa2bec8bb0b5e22e225dc4bb07b915e60168031158515de63d8ba705162d5a2bacb5505162e922b2c5650ab61492004c1390011083e1f8820e8adf31ec5c4456990960abc471410d8872230a035c3df053d004e0098c2a809f13cc01b806b053e0434027430d8b220c32163c167058d0de60b4880281f703ec1bc4029805232ca2b0c2ef0af90b1e1e282c6847b161411e44fb89f627b20fbc21904362bf2097c12f03ed153645f889504c61fb2181c8bb060622e22a5c81501ba21a229ec269108514ee45f88e104d21fb229bc6fd11250a7e51486ec83bb0c9c5b9411783ba045a0fbc41f03ee0a7a297c0d30049149e46482dd116d147e42288cf056a22da28cc51f0a3106860d087f28a3f24fc15a82a71169146642889591085144e44a88e3056e212a14ec81b0752253a0fbc1bb03ee0a721dcc3b911f1141e2cd8838810302040de450390ae23fc15a89128a03079c38444f98d822e2227ac291043e06c226cc30118e1131e63d8aa4898b1984262431993d6109c4958318898b27ac4b98312891b12342a4408382a2020c372401d803a0092261c7ed117e097445140d185a20092064c0c901a20e12260c227060d12d65958b410c4a2b82121c3b1048512ce45b8c4d119112be46487e7074a231a255c05d062619844b940d581aa303c02e854884cb1f7c3f282650fe1129e1ba87da86531fb419487e8894314fc29e86fa893f22bc29a88e2889b067c0d68384887b29e42ba8ad8886715b42af8528885b109c546441b8aca106a20ec6f10a49106e23283de881310d41fc401d802e00721fec0010631068612e88a8829f053c0d0439997f60e6208bc927022e254a1f4c16f0f3d0f7e27c84f507f10f6e0e180ad08fe11f400a8aee87b32ea40c541038a32147c036401d803a040a1e3c157100d056e0ad8944822f098440d41138226045c1e343cd8de2149a1e5cadb17ca2b52089ca7f02262a9a1e3c10f16090f06549895516d90e8e46183a311750ef65b8821d15e507de0fb83f887571fd4689436f98a607ec07c836e871f11cc52940098056173c2de800884d724a4406826a86e7253412e893086df0e3c128842508990db601685a1005a266a1a2c01500190ca61d083a50fcd0c86147829303810c6e2898adc862f055c0fe430f89222f8a186c2d1078e01b2182c85f043a082c5af42f98a76279a150c6f50a290a360f882bb09b108162068a6683df0204012405789de14b2000c00100ad05ee000817a8363000431d41ad800212ca0cfc00109550616000843282bf000433a415d800218220abc0010969034600080d0803f000400f404d800201320a7c001085904560008c1480e3000403840c980020322036c0010af10096000815e801b1bc429440078002015c18b4001800e009418e83cd079600042538a5112fe1c042cf4007800e003418f8204801b00342cf8007065600961028006801b001c00083cd00a626cc5268a5700ee1a3c0038405005e00041a083cd0c8618f42df869d01162f9c05584ae800f28fc0038001063a30a2003c00d0ac20f2c2b7802501aa14a4003806d004a232204fc3f107d21142036c255079614140ae4007800e07ba012c025001a292c29b8001000e15841e5856f079a01b448a896910560eac4b685290a4a09c40298c251466279418686490d22102c263406d804a003452585370002001c2b0856f06820cf42cf852514660ff4281806d12f20d1451b406d85da131c35886b70bda19bc18283b4804b003400085610ade00941a08524804b00041a0800d149614dc00383cb079a167c1fe8503098e1acc2ce86e1004a0ef44164025801a292c2cf850300020f2c01280b70f990096000805f01361b6a006c001079628fc00680d506820f2c0128a3f001a035418e8383138e00c41be8a3b017e001c2cf83d90802172c0c289db0ffe17bc1d582230cbe26ec4ff400d804a0e0c4e385210019009651f83cb0906134c1be8a3b0002001c2b083cb0ade0f344e588990a5a014c51983890ffa245c1d7834102ad003651f859f06da0f6400384fd0b950006036899900da2684000809f134e141c012837f0019027e01a806d0002268404f800706fa267c17c86430ba21694194402580da269c04f899f093e009204fc31d00da000412a8561079615bc4d080d5013e14b2036c00100da001c08a8117029e31ec5258001000e31ec2058cd7036200fc0d6406d833e01b40038c7b147e067e1be8001004e001c0a7838318f6001c51d819f138e16cc2e685a4833f11ac26081ac8003000408ac06d1342009c0038a3f081a0bf44da8c6914d101b64d0809f0b3e) (ReplayFast.packedGroup 6 0x25041c64457871a314422b44a7833a2de224dc32d063e2ae2240c8430b1e23121eec9eb07b911be2ae885c82cf059c0b187f8889b141422641ff82ae07fc036446d880e31842a7443586be1982218c40d18210e9e1d38be28857251c1e989628817259c1e98948843721c41e988688413082410d8a90825b04b40eb818f08550fa65c68aab19a62c8a1dec40b0d910b46243854282eb05d416843a182ea0e840b587c6853b0a7457587ec876b224463f8894874305d4168881a870f05ac1c343998cf20e6218bc5b307410b460b983e884bf0b4418b408184be205a03fc55d076900760de808100fe00721a2c6f10a5a11141a24373877a0dca20bc55b082d0c4627b831085ab14fc16a41a98aa206a21b7c4b106dd10be0b28c6e87b30ebc1ec44178ace13d2204c1f701222d221dec2691249004600885dc849f020c127421391c2228c13087ec83ef084c0fb83bc88030cec1ac43ff8366194a109c21304220854585429d95d60a72188c311072d029e60580a703ad035e06b84ba851f0a3c16143f187fe27c2168c2d103f10f7e25b8b5306462d6a1eec54909890f6e14a831a87af2a2c1458ab486eb0dd41558baa879711cc3e543c98b0e143a1dcc8e3118a23a417c87f2852f2fec1c24155848e092414b815500490ab615b82ac854b204415282b3102509b61dc826d07ae141a1dcc3d7077209b2156c2ad1081066e0cd8c2718710ede23a868c876b157c21a437786ee1e921d4c47508e622021d0cb4b041a2e3a14bc025052e013a1cec6e504a502ee1ef80ba87271fdc40282a90ff10e1e1668cac86ef1eec15787ac801304e4004437590ea0ab4431432f865e0cf610d820916bd0cbe5ca820d169907f648f8859055e23ea068c0d103f90ca6137801e854f0a9c23642b985520f4a0bcc51f0a4d013602682b902f107be03f81ee82f301340bc431b819a06c2189c4b10da10bb61e582ed14f60cac53b42ed865a0cc456b40cf819e2a741768b7884b3228c44a82590fd90c36032817317e6062a182c8c5189a238a0ffc29503fd0bde2c881e300b60c340d842f380ca1f92046c7af011a1ed2176c32317010086010850285b31ebc3d282b50f7505fe032817e854f2f6417e408382b2020a14ec17302d21e5a0adc15b053a0ebc1d08818830b0b641768591092e214c61181850a56078415342d985da125c16c8591092e14b4277836302ed0bb624b81e105da0d8c00d88cd186625741ae819085db125c1b18c3305b32e0c54e81cd16f1061e36881028187101c061818685ab06ec3e242d3968a08345bf42b983760fe2119c895113620f436b888e83bb08cc6928238819f033c0ee8a94854f134c081c10319cd00de41a822b076200da115c375094e20841538812806f219401b41ff88c615020c8c05d0321073e1988aae839b0cbc63341ab884e0ff20ccc47706f1064652783130cc210bc128418f890202a40eb417999220fe20bbc4af06520ebc1d488d282e30f7c126400786be02e4003414181fa309a098c40f089d047e37d846108c601c208cc67900b1038e64586db0cfa050433880e282172e1410e820d15f602445a3410391ae1682073cc6b003205c202cc4e500b22af2067c32d063e2a5a052c4751889013e06781fe808705dc2c982e88013002431382b8806f169449d82af12b500862e78949056e21a200fc01f05a609dc13f84d3003e0b4c13f80b70ae20b54037839303c9007e00f828100421354266804304fe02dc037833d00b61c041b181cd03c9008600f80b700de00841b180368043007c13f8281016e01bc101833d0cf208ec18e80130e020d8c1ee84bb03ca08dc2ca81c3037e013c63d8ba30b5e172c2bc8419032217ba00fc0b700de0cf402d870106c607941ed801f09a6158c13b8199002a040c29f82c30381007e38080b700de0d8c0f283db067a004c12a8565003e09dc11d8679030a15ec37581c306b60d8c19e831d0e0202dc02f838507ba12ec1b48ba3093600840df82c305060294182864b0216191c176841705ee18e45e181ab12ea0bcc105821d1659029618d85f080431aec0e082c5034a0c6c2cf401f8e0202dc037856506c6079400984f300b60954138817900420884115801f0d7604c2010c0b700de1f6410187010aca0d8c0f283db03860d6c27e833d063a004c279805b00be0e145d184d1014a0e1c2778377073a145464d80e702a20564010857b189633cc11b82a3037e15dc25a83f90826047c63d86950af210042f785f70be6185c337869d076a0edc23783d50d0219fc2ea86930232063c5a88b290c422d620c7c0bd031e0a2c407411f8fb2174416c89271036252c3e3893910d60b2c08f83c9013616aa052c20303860f7425d83f1046e10c40df81d7014a00842ba4037850202dc3808411006d07360e081cf039a10222e8c66b189a17420c8c5fb03211746413879f12d6205a16cc175189a0b642eb863310561e842e48bac8b9f0acc1588872889b21c44b086f712cd10ee46782b51089013e0ea8c2d089900de0f2827f00b630b40278037036e0f7a204c6e903ae06dc1ef8408806f004c279805b006e30b411086e5014a2f2a200cc7b0b5e100421d8c970af1032606483dc896b0fbc21884de863717442e78505013624020d5c4b503560c6a2f8c8591236241c37b891e8ba3173c62c89070db6)) (q (ReplayFast.packedGroup 6 0xae4458429f86ca232c25b88df075e095462688de832f13ac25e4017801e005c0cb829e8227044c1e0420d89de134c2c982750a510576130815c840b083410a820484cf099c211440985c21fb21fec57d0fc90fb6362867318c9072635f8caf03910d163f987eb07fa1f9205dc0df01750c8e0df823885271a4c14942ab85560fb210bc2b7042d06ee29f81ba81cb124407240c181821082168c48905a1038e0b980e2830f09540c342fb86460d12103c2030811081617d8205040e0832214c6c11741108e470806791d2213c21188b30852176c44c86d70582019a214c8c311d23224427442391d2213c2118c891185108e21188890e720af40ef87b9080e0784472442383b2213c46188e91912238220ec7ef0f6e0194465440d951e224a203c0f118910456230846302290ffe265811e876f0edc45543e58be20f54282867d120a243442a8671126906ee0dd829a84f3124413c407f87de0f9403f841c846313c415f81f104621e8c0ed81411845096e00d825504b50ff62c186cf0e150fb60938cc087b70fb4623431b863618440e443cf8706014a1e2c37f08dd0e5e2e3815e80db01b4148819e839b1f1c3cf83b10f9103fe1cd839701fe12d2090c407024101be57a81cd14fa1c0403741cd879e0cb457b406f95f201bc0e68a7c80df02dc1e2806e879f319c57a43c58e2a2bd21e1cc7517590ede3f1825d113902be1e780ae874f0d7c0f181db074d0ece0ce8b9e800302dc1a180b9016a0d84000883700490e8e207815f08a10e1e5d9890a86af070c05686e885ff0e8c5c84245848a0bfa084c24502110d4e122838685a30914168432b848a2f5211fc245047d0c9e1228bc0859309141644325848a32e218dc2450bcd051e122814685fb09142d342f7848a178a149c2450ab109e6207817d07f1068e2078427034509161e283c311b1088620783b2832b00bc20282fc823701940ca85c50235083e1668552839f25740e7832b0935073e0e78327064a2aca0e7c1cf1731083610682fb04160812106c20d06a507fe25d8ad081930374029400b80160322068c00b01a107be00585cc83a7002c0ff401d80160072027c00b009d001e00580068357002c0d5414f8016053a0d8c00b07f90006005800082f7002c0bd419f801606c20bec00b033d057e005815e822b002c08a4071801601c2036c00b00d900960058024823f002c0be811e82d312fc06c8236827b05a46618c07027906b60058bdf0359074600581ef037906560b58c80821b043445b415d82c627a2066c15d019a08840ca82f70a4607440e982e5017207920e9c15d03a60334110819505ee039429181d106ae083c403835b013d074e29181d2841f091c1228a5f0ae5074e0058221019a06540ff415d8016088406681950636074c123827903a2057410780df0ca60a54149806d004a0d5c211415d801612441ed815c84f30884478849505ce083c1ff81e483a708840e982e704f10c6e172828085ef002c24882f683a3002c0d981d10635074e40381d30922083a1b9c4390289014e0298afe863f101430286aa80a7319c1db8b07063e2c041b98a7f1582014c1a68b091606265c32886390d1d0c7e18f8b04876f0cac582437389722c1217fc2cd076d0bbe1778077099102061b980811059060e27083c8801706740054035881a00d40c182ff0bed050621481408977080c10e820d157e024456544b783c61fba084c109020a2f5217fc02f0c1e0bfa20bc47511d50f1e1808c0e874311d40e54393844e314a0e9c659078d039623080e4825b10145f340a9815204b20cac56d0329015602a81d282eb05d41d0436f8ad6105a085c2030215039e0738c268567103c1b7424f9452093a153c405054d013620f804c800f0d9400342b18566231444d82b110a105e629b81788647133c224852a85f70bec6338b1085f72c54588832d06560e4a07ac32301ea16a417d446b86ca07921c9ca810e022c5a152c2a50725108661780df02e1106e29e884e877b2db45a18a93163e2dac2a28b6684bf2ddc1be8b7e83d714e40f58cb484af095c45140e583a2108a065c0cb01c9055e551820d150d03460ab80d084b70eec08141958aba092412f40838b2609cc3954067834a070201fc0830836094201ecb35007a2ce401f832300cd00fe033803d167200fc20680ab0d9100f61b2803d16360d7c02e4067816e2a1201ec0b7150a009c01e8b33166a019c2db864304b62b22033c46b167500f60338a85007a2cfc1de8b3b065a2cd2033ca85004e00f40558195167a12ec03384b70b5a16dc2fd86991316108411d8c82832b078c2908455063a06521dec0ab07790656013803d0156019c2d685fb03c6300c2098195047609f41018bf0898b061422a44bb86622cea25bc20317ee17dc30789d71669081625b85f70c1e08145ac446b865a11aa25bcacd0a9e2d8a1d9c4271771023e03a8bb50b761a74676808f055e32da159c2b3056e0ad444842b3907a0acc42142878a6a0abc4964155949e27ac143414593ce0ec428841438b121432096c12d0c0504860168cff120503460aa80d0818b0bc406241078b0213b40838120827f1a0c0a18c54820f050c09f8145020d0b860b580650766162413482e118b112d619d8a00835f11740d74187830e09920c9c02f0326324a257c8e3115e212c37986c4871b) (ReplayFast.packedGroup 6 0x5424b8009003e103c6178033149e00fc15184bf18fe073401b835b06e2205c0a2894c807f045c135879d06b60dc40404037903a09ac4ab814512a100ce00a8009006e103c2608032806f0a8c0048015092e007c25f8437094e0bfc418858d05b618bc31886bd0d46123c2aa84730a1a0d6c01b4039892e00541ed400983be016c380840f002a125c617801f01be002401f817100d601e401c403f802a125c22a835b003e076421b803f094e05741d480af042500fe0ef805b002a125c06f8455081e113c212800906b6120c3808015092e068c20780ff05420e0401c4009802a125c207844f08aa014c0ef8015092e310401f845504060c7416b84bf086e070427c81b906ee057421183830a1615a4004403f892e00541608c408067125c00a801f081e030400d402f87c2005624b8015006600fc2698258802b10dc2078015003e0164017851d05d205840a6806d061e1144213814b085a05740bb8c1706b20ea2036c51d00b2007c01782e9029a058400a81df00b610dc17d807d00da057204ec3a9182d024e3ee81810f3101f623d84008067134c00f851d00b200bc174814b081e00cc228842d003e01c60bb84a68067007c019838300dd00ce00a803f184e007c02c81df00b600bc28e82e902920ffc17d84590a2e327467884fd063a01c401984a7029610dc1be839b06b608640fd83f314c20dc420b4033863a007c2538437163e2cbc5a18b6f16d201f41be8b6516d600cc31b82a70dfe0c7c31c81c50ca22f141a4407199e2007c0388b1f1686036400f84a7081e0df45b28b6b0066024c37f8113067e2d9a038c37503f900be02c82bd0a3a103c079802f00b2005416082bd03be00fc21b835b0b362bac0ae825900db0ea4537402f80b20b0415e806d003e129c1c1834100de00bc088859a80db016415e80c280b3016400a82a303ca02dc01f801f097e134c081802f094e1f641c1806f02220d1202cc01503ca103c02c83650175016601f801f081e0164228842709a6040c253817706fa32aa02cc41f002a079401f840f088a1284097807100b2134c61e405985360d84072403f803e145c00a803f088a03f451484b10df6134c2358517003e03f4258851d00b209440a5815905d20af402740598a2e147400f80e7057a0ba40a48c9c807f134c28b801f081e1b8c12880f90da214741d1830f056601b400bc2950381005628b801f081e005401f80170dc61b44128815903ae06cc096403f86ae07541894017802a005c01f84b1023e070201fc01f0a2e09340ea817b0381005e00a851d081e145c0e180ad003e005c1a08383007207640df803f049e07540a7822705220b0a00ac1c3015a007c0a180150942016200ac701002901661e08070802b050c222851d03b200540ea84ad00b205f400c820106f612b4272801f063a13f42698103094e00bc32e806f02220a941618b6b16ce02745a140158286007c0ec81c3015a111426983ff002a0f040818cf1031e137c0ac8165014e0df413682c30779059619d8abc8287103c0ed86e3018608341b3412d89a60aca079c39708a1030e20780bb88a214741cb40a189c200c203cc229060d00c60a180790081007e36f8365092e03cc11782230d86107c290840f185e113c5df84250062007c13f81e5017605640eb81b500720e72018c521081e113c17382d701e608bc10180310dbe1b0c1cb8283063a15bc004cc7b161a002456a40318dbe1484018813100a70df4188848280631b0c079822300621b7c221841f0376083a018c521081e0284290803102ca04b201bc46912d900c60188521006e007c079822f04061b7c18e86c300a60444263403181e604b40c5801f045e080c36f831d0d8608ac02983e9006211640c984850185064e1f78c02831704b4290816583c2037a096c12d05ce03cc361841f081e13341cb83f8825b03cc111852104fe152424140f38d861484620852107ce14bc20f820e80ef11cc2c2848e805f263c25f8a9514e600bc2538aa1153201dc22d80f3063a0cec0ca86cb054e2a5c31c86430afe194432f85bf132e0d2c1a7853307060df40378a9b199e0e2452d880f09460a4a079caa114e603cc11080ce81e72a6424b840f0dc62a0c54a81950c72194403b834b132e116c31e869d0c8616fc3228405005e0bac4c784c5061e11440388413084e14c42f68a970326266c096882306a20d3c0248bf5025205942bf859701e6138c195413f82e6062c09f83d885730c94315429f82de0ebc60b427991da3134477420f892a09e2064c2b7019108360d9818e8333164c006415d91be0834211815d07621fba0aec7ef11be239c42683790d021af42ea820f041a108c2c0873510c2225c0cc88b1051a0aec45284e10c360984254815c841f213447384211181083642688e711be330c33f8c05041a083c3f782f511b5083e47388df19861a0c5d884611182164c14f87b702e61cd4201889708ee0b0413a81d911620ba4443814901320b5405882fb0839083647388df19861a0c5d884611182160414f87b7056e225c3f781d9041a0ae444388d5026a083a230c84d11ce108664488de878311f4219847f00290ae614f87b703b20e2c443429f8782213446f829f11ce0ad41e9429f896e0ec421184b711be0a7c15c88e68783077c46042b986ca0b5c46583af094e098c4f788970462))) (q (q (ReplayFast.packedGroup 6 0x3e0f088b711920b5c00788cd0a09003e16b859109e2141412a8537092e348a005c19d1715001e20d87d0800b0b3418d400381d203ac2d14001800600cc0ef801b037e000400f80b701560d940bc82ed14820db401e40038002007c0ef801b016e0ac4554836502f1000600081df0036000c05b86690686073c0bc400183be006c003827700060a04278800b03b602e405a800f003a054400083f500fe0d9421a400183be006c00382770006001405c80b7000206c40bb81cf096500760ed80b9016a077c00d802504a6007419081c10ca60fdc0e8401d804a0a3c129400f891a040427d83210049001e00d81df0006019a002c2550a560992001c1db03be006c0f1836508aa000c00282550206061c2788140800b000c1b2801b0016076c0ef801d091a09dc002801b016e033c213835f000e280400780ca800b077c05b801b03b6000c00e848d04ee078c1b2809f006602ac1f581ff05a6055c0858029000a303200ec00303c60d9422a84fd016e006c38b843703b6077c01f84a704ee146c18c801d04f2034c19e840b085615fc0268c00803b0f7c14589768007078c1b2809f0036002c05c80b50122013c19080250202091c03880b90036002c0f18365013e02d402783210122009408081ab006610dc0ef80b70a9a14dc0bb843d12ee08541af81db03be006c0f180ab0072059c001400b86ca077c00d804b05020074291827703b602e405a83a700160344246401d83be006c0258277016e0a0412a838506d202e405a85250af60d9400e86d503de1f641f2802105622aa2010c44d008625240648868803b0d940ef801b009609dc05b82810a4a15ec12a838506d2076c246835f07ba073c226802f004225140ad801c8097077c00d804b00cf14ac1328365094e14ac619404b870a0da40ef801b03c6012c5fd810300ce0d9422a82890af61f6410283e48097076c025806786ca002e05a80b903c6027c005402f80423284017853705b900be2a588fe803b21a408e8814803701ac017858b016e077c3ec801b10861f4400e81db10760d941af8845108e0ebc0e7812b189a19a44248255149e096a00ec01b03be01ac017843703b61f44421883b08ea115c14f83650875006e00e81df118a006c28c806c8037006c0ef801d118a01ac28282550462068200ec06b19120d9403581df0fca22dc1d7835f1172007444f82cb01da076c43e80a3049622f200ec01b03be0d7c45b806b198619f432b861f003a0c0c0ed88f6803b09c44c28bdd0a0222aa00dc07700d600bc033807900fa077c3f289e70d02199400d801d04aa0d9445b835f032219e41fe401d80ce1f944f3867f0d2602042a8855509b6137411e83651086019c3f283b10e46162c0f180ab116e04341b9848b08ce151c2f4801d023902063f281e304860d94086401b8fca279c34086bd0762006c44f861b09c20f440f38169079101f60ef88c480f30b5c1dc806b00ce01e415a82f90fa101e603580670cf6139c3e8407780ee0afc160806b005e162c05b80ab03b61c5c43e88c511561204421872308ea069c6618287027a2f3433e808b0c3e0b242dc8709094a10544ba4077854601b663f806b83be22fc471802f0fb202dc42582b500d61ad4319865b03b622141c6843706ca0d7c46488d109b2073a035c4c304aa212c15a802f016e0d941af88c9032223441c78437039d01660d082a9076d014e36880c0809b1f6410d86ad0d5e1a1431a8ab718be2512021c8150a0a209201fc36502ed00e604e815c806f10e421140338862007c5d1403180ca04fa017c1e302b9009e3d782f3116d00762de860f17ae2b4c5c3802b13350056679866703f100460ec8437001200440138043003a07040f0832303ee224c3ef8895075e005200ec01d004f070400480270896107c08a86fb002207642c9838506b606b2013c27504e60044004829703be30a413a8011001213f41628a71081a1b041eb4011801200442c9852909d6020c643815f05120ba40a68433092e010c018836706b219dc32e81dd0602081c0b0843703b2009c0ae812302ee22841d98429005e151c47140318022007600484330106164c29484eb040e321c0af82e90292112402681c103ba0694119401180121c0413a808306fe107c21b849705ca077c0ec81c1022a0334008801d081a0cbc18b832d006205743f3887f02d611d453788c880630cb43d8401d86761bec655819709420072008c71709fa00c43d48011037a057444a88790e3a101a018c20915120a2c556402f982e155423a83951105009e0bb84f8802b057443c87a903022252004c37d002a125c0048037005d002600480150905007e1b2802e8013103c00a8497185e068c380802f063a007c2538009006200fc5938027006617dc2da8069021e1794017831d0e02007c2538497081e005461781a3001200e4018403f956200e61088c7a80670844013892110ee2e7a018caa7164e2e4c5c4840512460f3a004c009002a125c207803108a600e42ca82bf072d00c6004840f002a125c617801f086e00cc5278031094e0d9401f403186ca00c201bc311026100c600f840f002a125c6178033149e002425f843702ea00fc01b835b0062254449980a112f500c60ba805300620f2c1cf403180a60e7c5368555006225b2029c94b1036254c493893700ee1a9c2744037886e) (ReplayFast.packedGroup 6 0x640b6858d07a900ee00483ba806f06940d98c21001900c604c8020805f212c03e883e805b005c010c1d90019005e00c803f0e0a018a007c017003200bc3f6800f0dde1fcc3e88cc3003e1f8c00dc1d9057a03c4006401780021fb43f98c890fa1003e0b9816f005d003644280171116003c00687dc801f01340b980190b1621fc445883b003e21ec15e87dd185202cc032803102720072006c04d003205ac41d8cc30cfa1a0c32b8bb100ea0d6c4404009805a0024222844900ba10cc0df833b0042005c0068abd0232056430a400d8892002400d802d00ba06fc01087d9000210cc151843706b61194033800d0af60b7c317861918fe0f1400081e7044a000c16181f504ae003c220896901ee24ba010c43308ca0082016c02d002209ec00b402d80220174004843300760cec1a0802d006d00ee00b803d02a6333201bc017038600dc28c807b16de2d945b38b1f080a03d201bc0010986068402c8c89009d00b600484330022005c0008445089213c402a802d007600f40f3806703e609b463f84ae8037006c004804b00e20afc19d80d7195619e4679401b801201c419d801a800f0c741f08423006e30a400388091575001e0038423006e0c7400c81d900ee30cc03c8065006608b40264007863a30a4211803707c21f6400080070a760104023862f153e193c140827f04060c743608339078e0cd2003c001075a31e41e98007056a0ee203ac37109ae327c5d640738a6624d44078369097e0e1201ec61d002d00ae2398bba800322fc00c8001117211cc01e809b0fca05ac2c5830d116e0dc436d8c9f06a9000645f835b003201cc0008301003200f445b87e5075e162c52186810c9e0ccc059830d012a025c0b983370062231439188bd0056038c05f8c4f0c5901ce45b803d0b161f9418680990c0621f201bc4fd006d01c611a8205000501be133800280d300441f0404b83ee08e4001401f998619fc3498c050cfa187c29a82af0bb61c24028880f0006079c06c84bf058208da001c04b1136007c43c883d112a05cc00c847501320b3466180530a1217ac509867d0d12021c042846718121c7403486bf00061f7a02fc2cd12160604340867d05a21af45db401f83b2007a02ecc230012321a009c07b002630a202ac15900aa0942029c47514c1001609a81c1034a0012009c05f0e2a004a01dc1b709bd009e15c8c5c8047162c2fa86830d462ec433e861f18121a240948173059a11d404c8027074230841c585eb19be298401d841900ea021c1fd80030045013e4218c7f10950126644835b11a100de01b8018801f003c4b8402d801e014a00cc00f02b9005e027800f86c630a40c280170aae005c1ae8499092600b415181c1001e035412481d2801f0064137800f04aa0d7403940479866108c0008c4d081200ca016c00f092e0064194826f04aa005c016801d00160004198842300e22764204402d801e0d7400c826f04aa005c10f80d500e5006600c802d094e005c0f08264805b005c619401983c20a0400bc1e1092e005c037835d008e095403984b2802f30a40c28017092e073c02440178b22124c1ae805d1852061413b802d09e2005c2a481d3038203ec1b74017862a12ac00c836f002e067a039c30500e631342c188d10fda05fc0194073917e1f94041803c80df111c0bb4049801e09da023cc29030900b62cc8280803f0ac41da401380261c0403d401396fa038403f8acf005a02040378139026e2d940df8b3100262d1405e820b17d217bc2fb85f30ca216f434e8b751336265c5f3808b0ac201240f6401381c22df403f8acf00262ddc040806f02722d940df8b3108ba007c4b282830daa080c5f485f30d3a17dc2de85ef0ca217ec679823b026e00b45ba899b132e2f9c045839103d9007e5e185ef0d52097a009c07b16fa01fc567808100de04e45b281bf166201d40998137005a28441b482f1017e2dd4047818901162fa400f820b168a004c14181af0caa0eac305834d00e62eb42d180890b822dcc02382fc8027004c1c9408b80ea17bc2fb8bc30ca216f43438997011611e41e186be811f0bc422e80e116f62c8420c890308da332c2f78489090e2f0c06285ed12ca128c193408181022d945678b7516fa116c236854707062dfa040c07b16fa01fc5ba845b01b2038456782a3037e2cc451e8b21120629042f78bc312ca1a1c09381c506d501fe5678b7d02422dd203dc19d1529018e23a8099059a05cc55b807f014a0604040867d0d1201840318c0918421afc22e8075000601ec0348346800708fc17e898b00061802034c099024e04940e4402388ba01d40118069061616b42d88bc30bda023c0f581ae812303bc048409381e20f52048c16b023502360b18a30810701940834081870e0b3a035c4d30b260044035407980f21fb203fc285121501f64f386810d7a18641d8858704c203b4120818308e23292013c2cd01320bda000c001004d01e60008092804300840cc400d8042003203bc001053901c6000808c80db000416c40138002004a035c0210799019e01086fa80b70004575404f80020792026c0010f4d012e00087a8808700043d5403f80021e9201ec0010f5d00e600087ac806b00043d8403380021ed2017c0010f3100a600087ba804b00043d940218002016a00fc21d16fd00765528a75006a2aaa00dc39901ad)) (q (ReplayFast.packedGroup 5 0x2e27e8011163a2d2c005818d07e1007e00e800f08460ec400f806f04fa129a00fc00f0846001400082c1005d003600081d9001a0af400e8019003615fc002800f00b600fc3828092803b0014425401b90a2001600280290032238c39e8007063a00040ec800d00462372002c00f00b6001c0008019000a00cc661801f0cfe00e460282bd0036000c10b802480370a34021807d0846004e13a803a800b0064007805b000e000400987310036003423a8099003a23642998027115e0af40158513051a228c076800506a500ae00c805b0e6214cc013809908ea0b342bf831d085e0214043802b0062176435286c70276123c66f880f0da6042420a846709fe12741f14031813211d41668c090ce20bf461083bf01d2117c0e4402b80b60064058836b0b82170c06c86710d2601ca013c09908ea0b342bf82af004e02c42e085c31812187c16482fd0d26072c075802a804f0abc04c8475059a15fc03080270c26188c3668245039600ae36981a8804f177c0a3810500a1007609488d8803707640004013863a006400f802119861a0c3518bb10cfa30242bf847500a617ac1c580991842337c0e583fb083233b430385fd0b3a262c21f826109c20ec402f4007801e016c000801b0026001a00dc019119200d446788450e4e330c00f801b1159004e00c801311c6162c0184013801e009c0328c29000200642bf80311096004c12a827504e6000c28988a3003a03b415e808d093e22bc2e9861f0555004e00c857f0062212c007802700ca00042c98c2900260b04034801d05d20abc0a4802b115d004e007802700ca00046148513003a0af40ec800f1096000c06e80650026096400681550132234c0bb80908063009c000800f00620c32013c001001e016c6148019005200cc01f83af003e00e415e8069004e00dc00182b7155100de15e859305d20524015cc9d09a61044035402784aa09d42f080028003003c000816d003200f4471803310961b1431986310b92196c351802708460b84464804909ae2eb464f802a804f003c01e88e30002212c36286330bbe009c001821711b1009e01e88e30002212c36286330bbe0ad4019816d004e228c07688d9018e0fb439482c70612021c06d809701360bba013c03d11c6000442586c50c56302415a803302da00642788271006e12bc24f88af03ce049c0e38bdd004e069404c809b0076003405488d0806f0afc01b8044807b00040b680190082098c134825d0006108c023806d007a2ff462e4047800205b400c858d07aa1d7433e82a30a32302401b80451152322441f404583e201140a88298808300040b6801918ee18cc342803d8002) (ReplayFast.packedGroup 2 0x1d001e000400380050006002421183b1005900262c9827309e200242964003800e000400f8013003e003400e801b000a001c000800f004220fc0018017074a00640e1831d007e0ab4420884903d20d6c00a819b108e002c008843706e100462c982e300ad)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16811 : (runProg 6 (evenMask 217) (s16811,get4 s16811 0) p16811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  intro h18 h20 h76 h82 h84 h86 h88 h102 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s16811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4976 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1287,Z6414,Z1287,Z1287⟩,(R u49 (R u18 Z2545 18) 49),Z3505⟩,⟨⟨(R u65 Z237 65),(R (R Z5214 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6747,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u127 Z2852 127),Z3760⟩,⟨⟨(R u79 Z557 79),Z5534,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,Z7119,Z1765,Z1765⟩,Z3083,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),Z5890,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 Z2172 106),(R Z7655 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3267 63),(R Z4646 u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5011 u76 76) u126 126),Z35,Z35⟩,⟨Z1317,(R Z6488 u118 118),Z1317,Z1317⟩,(R u49 Z2610 49),Z3591⟩,⟨⟨(R u15 Z318 15),(R (R Z5241 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1499,(R Z6827 u118 118),Z1499,Z1499⟩,(R u49 Z2921 49),Z3817⟩,⟨⟨Z591,Z5587,Z591,Z591⟩,⟨Z1821,(R Z7333 u98 98),Z1821,Z1821⟩,Z3112,(R (R Z4210 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z6012 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2247,(R (R Z7762 u98 98) u108 108),Z2247,Z2247⟩,Z3324,(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5061 u20 20) u78 78) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1364,(R Z6558 u98 98),Z1364,Z1364⟩,Z2678,Z3639⟩,⟨⟨(R u1 Z420 1),(R (R Z5265 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u86 Z1537 86),(R Z6890 u70 70),(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2976,Z3864⟩,⟨⟨(R u15 Z732 15),(R Z5707 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1863 104),(R Z7488 u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R Z3175 u109 109) u126 126),Z4332⟩,⟨⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118),Z6124,(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118)⟩,Z2401,Z3392,(R Z4822 u112 112)⟩⟩,⟨⟨⟨Z146,(R Z5127 u78 78),Z146,Z146⟩,⟨Z1404,Z6662,Z1404,Z1404⟩,(R u113 Z2739 113),Z3699⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5308 u20 20) u84 84) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1631 u24 24),(R Z7080 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z3025 63),Z4002⟩,⟨⟨Z758,(R (R Z5779 u109 109) u112 112),Z758,Z758⟩,⟨(R u104 Z2063 104),Z7631,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u127 Z3251 127),Z4522⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z6252,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R u49 Z2521 49),Z3458,(R (R (R Z4924 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4983 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z1293 18),(R Z6432 u108 108),(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R u49 Z2549 49),Z3521⟩,⟨⟨(R Z268 u22 22),(R (R Z5220 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1470,Z6807,Z1470,Z1470⟩,Z2870,Z3764⟩,⟨⟨Z576,Z5539,Z576,Z576⟩,⟨Z1785,(R Z7126 u118 118),Z1785,Z1785⟩,Z3088,(R Z4142 u78 78)⟩,⟨⟨Z917,Z5968,Z917,Z917⟩,⟨Z2191,(R (R Z7692 u98 98) u108 108),Z2191,Z2191⟩,(R u63 Z3271 63),(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5030 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1324,Z6500,Z1324,Z1324⟩,(R u113 Z2624 113),Z3613⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5246 u20 20) u84 84) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1504,Z6836,Z1504,Z1504⟩,(R u49 Z2932 49),Z3829⟩,⟨⟨(R u15 Z622 15),Z5605,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1828,(R Z7413 u98 98),Z1828,Z1828⟩,(R Z3120 u108 108),(R (R Z4216 u20 20) u84 84)⟩,⟨⟨Z1038,(R Z6032 u70 70),Z1038,Z1038⟩,⟨Z2251,(R Z7788 u108 108),Z2251,Z2251⟩,Z3328,(R (R Z4770 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5067 u20 20) u78 78) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R Z6566 u98 98),Z1371,Z1371⟩,Z2687,Z3647⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5273 u20 20) u84 84) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6938 u70 70) u101 101),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2990 u42 42),Z3874⟩,⟨⟨(R u79 Z742 79),(R Z5716 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z7577,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3198 u46 46),Z4378⟩,⟨⟨(R Z1153 u24 24),Z6136,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3397,Z4857⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5138 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1413,(R (R Z6684 u108 108) u118 118),Z1413,Z1413⟩,Z2764,Z3725⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5312 u20 20) u84 84) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1655,(R Z7097 u98 98),Z1655,Z1655⟩,(R u63 Z3037 63),(R Z4036 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z5824 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R Z7635 u101 101),Z2083,Z2083⟩,(R u127 Z3255 127),(R Z4536 u109 109)⟩,⟨⟨Z1236,(R Z6264 u101 101),Z1236,Z1236⟩,(R u113 Z2527 113),Z3464,(R (R (R Z4931 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4991 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z1299 18),(R Z6453 u98 98),(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R (R (R Z2593 u82 82) u98 98) u118 118),Z3540⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5224 u20 20) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1480,Z6817,Z1480,Z1480⟩,(R u88 Z2892 88),Z3773⟩,⟨⟨Z580,(R Z5547 u112 112),Z580,Z580⟩,⟨Z1799,(R Z7136 u98 98),Z1799,Z1799⟩,Z3095,(R (R Z4176 u78 78) u112 112)⟩,⟨⟨(R (R Z939 u17 17) u20 20),Z5984,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2199,(R Z7724 u108 108),Z2199,Z2199⟩,(R u127 Z3295 127),Z4724⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5044 u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1333,(R Z6534 u98 98),Z1333,Z1333⟩,(R u113 Z2635 113),Z3617⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5255 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1512,(R (R Z6843 u98 98) u108 108),Z1512,Z1512⟩,(R u113 Z2947 113),Z3842⟩,⟨⟨(R (R Z669 u78 78) u109 109),Z5630,(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨Z1838,(R Z7424 u98 98),Z1838,Z1838⟩,Z3124,(R (R (R Z4239 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z1049 u17 17),(R (R Z6064 u70 70) u98 98),(R Z1049 u17 17),(R Z1049 u17 17)⟩,Z2261,Z3353,(R (R Z4774 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5072 u20 20) u78 78) u84 84) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,(R Z6584 u108 108),Z1392,Z1392⟩,(R Z2696 u84 84),Z3661⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5288 u20 20) u84 84) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6981 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3006,Z3880⟩,⟨⟨(R u79 Z747 79),(R Z5747 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1990,(R (R Z7589 u98 98) u101 101),Z1990,Z1990⟩,(R u63 Z3237 63),Z4428⟩,⟨⟨(R u88 Z1159 88),Z6158,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R (R Z2476 u40 40) u46 46),Z3420,(R (R (R (R Z4904 u20 20) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5153 u78 78) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1424,(R Z6713 u70 70),Z1424,Z1424⟩,Z2806,Z3733⟩,⟨⟨(R u15 Z524 15),Z5509,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7106,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3051 127),(R Z4072 u76 76)⟩,⟨⟨(R u15 Z766 15),(R Z5857 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2105 u42 42),Z7642,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3259 127),Z4548⟩,⟨⟨Z1262,Z6290,Z1262,Z1262⟩,(R u113 Z2531 113),Z3489,(R (R (R Z4935 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5006 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1305 18),(R Z6464 u101 101),(R u18 Z1305 18),(R u18 Z1305 18)⟩,(R u49 Z2598 49),Z3575⟩,⟨⟨(R u15 Z308 15),(R (R Z5233 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1494,(R Z6821 u101 101),Z1494,Z1494⟩,(R u104 (R u88 Z2905 88) 104),Z3800⟩,⟨⟨Z586,Z5574,Z586,Z586⟩,⟨Z1815,(R Z7297 u98 98),Z1815,Z1815⟩,Z3101,(R (R Z4194 u20 20) u84 84)⟩,⟨⟨Z961,(R Z5992 u98 98),Z961,Z961⟩,⟨(R Z2237 u108 108),(R Z7738 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318,(R (R (R Z4734 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),(R Z5054 u76 76),(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R Z1340 u82 82),(R Z6546 u98 98),(R Z1340 u82 82),(R Z1340 u82 82)⟩,Z2664,Z3632⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5260 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1521 u22 22),Z6853,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u113 Z2956 113),Z3849⟩,⟨⟨Z688,(R Z5659 u112 112),Z688,Z688⟩,⟨(R Z1844 u40 40),(R Z7453 u101 101),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u63 Z3137 63),(R (R Z4247 u20 20) u84 84)⟩,⟨⟨(R u86 Z1057 86),(R Z6100 u70 70),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R Z2268 u42 42),Z3372,(R (R Z4782 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5111 u78 78) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1397,Z6600,Z1397,Z1397⟩,Z2700,Z3684⟩,⟨⟨Z459,(R (R (R (R Z5303 u20 20) u84 84) u109 109) u112 112),Z459,Z459⟩,⟨(R Z1627 u24 24),(R (R Z7004 u70 70) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z3018,(R (R Z3907 u20 20) u84 84)⟩,⟨⟨(R u79 Z751 79),(R Z5751 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2029 u101 101),(R Z7596 u98 98),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u63 Z3247 63),(R Z4500 u112 112)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z6244,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R u49 Z2509 49),Z3451,(R (R (R Z4917 u76 76) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5208 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1442 u84 84),(R (R Z6726 u70 70) u108 108),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u63 Z2826 63),Z3741⟩,⟨⟨(R u79 Z550 79),Z5521,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7115,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u127 Z3062 127),(R (R Z4104 u76 76) u109 109)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5864 u109 109) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u106 Z2113 106),(R (R Z7647 u98 98) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3263 127),Z4584⟩,⟨⟨Z1282,Z6404,Z1282,Z1282⟩,(R u113 Z2540 113),Z3496,(R Z4968 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4977 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1288,Z6416,Z1288,Z1288⟩,(R u49 Z2546 49),Z3506⟩,⟨⟨(R (R Z244 u70 70) u101 101),(R (R Z5216 u20 20) u84 84),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1447,Z6767,Z1447,Z1447⟩,Z2855,Z3761⟩,⟨⟨(R Z562 u76 76),Z5536,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1770,(R Z7120 u101 101),Z1770,Z1770⟩,Z3085,(R (R (R Z4122 u20 20) u78 78) u84 84)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z5902,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z7679 u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,(R u63 Z3268 63),(R Z4648 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5015 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1318,Z6492,Z1318,Z1318⟩,(R u113 Z2621 113),Z3595⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5243 u20 20) u84 84) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1500,Z6828,Z1500,Z1500⟩,(R u49 Z2926 49),Z3823⟩,⟨⟨Z618,(R Z5597 u126 126),Z618,Z618⟩,⟨Z1822,(R Z7351 u118 118),Z1822,Z1822⟩,Z3115,(R (R Z4211 u20 20) u84 84)⟩,⟨⟨Z969,Z6018,Z969,Z969⟩,⟨Z2248,(R (R Z7766 u98 98) u118 118),Z2248,Z2248⟩,Z3325,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5062 u20 20) u78 78) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1366,(R Z6560 u98 98),Z1366,Z1366⟩,Z2679,Z3641⟩,⟨⟨(R u1 Z423 1),(R (R Z5266 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1549 u78 78) u126 126),(R (R Z6891 u70 70) u98 98),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,Z2978,Z3866⟩,⟨⟨(R u15 Z735 15),Z5711,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1868 u98 98) u108 108),Z7567,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3182,Z4340⟩,⟨⟨Z1129,Z6128,Z1129,Z1129⟩,(R u63 (R u15 Z2411 15) 63),Z3393,Z4827⟩⟩,⟨⟨⟨Z152,(R (R Z5134 u78 78) u112 112),Z152,Z152⟩,⟨Z1406,Z6670,Z1406,Z1406⟩,(R u113 Z2744 113),Z3703⟩,⟨⟨(R Z484 u42 42),(R (R (R (R Z5309 u20 20) u84 84) u112 112) u126 126),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u88 Z1643 88),Z7081,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u63 Z3030 63),Z4006⟩,⟨⟨(R u15 Z759 15),(R Z5783 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z7632 u118 118),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R u127 Z3252 127),Z4524⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z6254 u98 98),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u49 (R Z2524 u17 17) 49),Z3460,(R (R (R Z4925 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4987 u76 76) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z1296 18),Z6438,(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u49 (R u18 Z2550 18) 49),Z3524⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5221 u20 20) u84 84) u126 126),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1471,(R Z6808 u98 98),Z1471,Z1471⟩,(R Z2880 u40 40),Z3765⟩,⟨⟨Z577,Z5540,Z577,Z577⟩,⟨Z1786,Z7127,Z1786,Z1786⟩,Z3092,(R Z4148 u78 78)⟩,⟨⟨Z934,Z5978,Z934,Z934⟩,⟨Z2192,(R Z7694 u98 98),Z2192,Z2192⟩,(R u63 Z3272 63),(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5032 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1326,(R Z6504 u101 101),Z1326,Z1326⟩,(R u113 Z2632 113),Z3614⟩,⟨⟨Z353,(R (R Z5247 u20 20) u84 84),Z353,Z353⟩,⟨Z1506,(R Z6837 u118 118),Z1506,Z1506⟩,(R u113 Z2940 113),Z3830⟩,⟨⟨(R u15 Z630 15),Z5606,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1832,(R Z7421 u118 118),Z1832,Z1832⟩,(R Z3121 u108 108),(R (R Z4224 u20 20) u84 84)⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z6040 u70 70),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2252,(R Z7790 u108 108),Z2252,Z2252⟩,Z3342,(R (R Z4771 u20 20) u84 84)⟩⟩,⟨⟨⟨Z113,(R (R (R (R Z5069 u20 20) u78 78) u84 84) u112 112),Z113,Z113⟩,⟨Z1388,(R Z6568 u98 98),Z1388,Z1388⟩,Z2690,Z3649⟩,⟨⟨(R u65 Z437 65),(R (R Z5274 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6959 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u106 Z2994 106),Z3875⟩,⟨⟨(R u79 Z743 79),(R Z5728 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R Z7578 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3200 u46 46),(R Z4402 u109 109)⟩,⟨⟨(R Z1154 u24 24),(R Z6140 u101 101),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3399,(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5144 u78 78) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1415 u20 20),(R Z6688 u108 108),(R Z1415 u20 20),(R Z1415 u20 20)⟩,(R Z2775 u22 22),Z3726⟩,⟨⟨(R u15 Z517 15),Z5423,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7098,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3045 127),(R Z4046 u126 126)⟩,⟨⟨(R u15 Z763 15),Z5826,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2096,Z7637,Z2096,Z2096⟩,(R u127 Z3256 127),(R Z4540 u112 112)⟩,⟨⟨Z1254,Z6272,Z1254,Z1254⟩,(R u113 Z2528 113),Z3465,(R (R (R (R Z4932 u20 20) u76 76) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5001 u76 76) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1302 18),(R Z6454 u98 98),(R u18 Z1302 18),(R u18 Z1302 18)⟩,Z2594,Z3542⟩,⟨⟨Z300,(R (R Z5225 u20 20) u84 84),Z300,Z300⟩,⟨Z1490,Z6818,Z1490,Z1490⟩,(R u104 (R u88 Z2895 88) 104),Z3774⟩,⟨⟨Z581,(R Z5550 u126 126),Z581,Z581⟩,⟨Z1812,Z7144,Z1812,Z1812⟩,Z3096,(R Z4178 u78 78)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z5986,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2212,(R (R Z7725 u108 108) u118 118),Z2212,Z2212⟩,(R u127 Z3297 127),(R Z4726 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5045 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1336 u82 82),(R Z6536 u98 98),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u113 Z2636 113),Z3618⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5256 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1513,(R Z6845 u98 98),Z1513,Z1513⟩,(R u113 Z2952 113),Z3843⟩,⟨⟨Z676,(R Z5647 u112 112),Z676,Z676⟩,⟨(R Z1840 u40 40),(R Z7426 u101 101),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u63 Z3127 63),(R (R (R Z4240 u20 20) u84 84) u112 112)⟩,⟨⟨(R u86 Z1051 86),(R Z6068 u70 70),(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2262,Z3355,(R (R (R Z4779 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5103 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,Z6590,Z1393,Z1393⟩,(R Z2697 u84 84),Z3665⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5299 u20 20) u84 84) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6982 u70 70) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u106 Z3007 106),Z3881⟩,⟨⟨(R u79 Z748 79),(R Z5748 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R (R Z7592 u98 98) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3238 63),(R Z4456 u112 112)⟩,⟨⟨(R u88 Z1161 88),(R Z6164 u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R Z2477 u46 46),Z3432,(R (R Z4909 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5156 u78 78) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1427,(R Z6719 u70 70),Z1427,Z1427⟩,(R u63 Z2814 63),Z3735⟩,⟨⟨(R u15 Z525 15),Z5510,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7107,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3056 127),(R Z4080 u76 76)⟩,⟨⟨(R u15 Z767 15),(R Z5858 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2107 u42 42),(R Z7643 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3260 127),(R Z4550 u126 126)⟩,⟨⟨Z1265,Z6292,Z1265,Z1265⟩,(R u113 Z2532 113),Z3491,(R (R (R (R Z4936 u20 20) u76 76) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5008 u76 76) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1306 18),Z6472,(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R u49 Z2606 49),Z3579⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5234 u20 20) u84 84) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1495,Z6823,Z1495,Z1495⟩,Z2912,Z3810⟩,⟨⟨Z587,(R (R Z5577 u109 109) u112 112),Z587,Z587⟩,⟨Z1817,(R Z7299 u101 101),Z1817,Z1817⟩,Z3106,(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5994,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2238 u108 108),(R (R Z7745 u98 98) u101 101),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3319,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5058 u20 20) u78 78) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,(R Z6548 u98 98),Z1341,Z1341⟩,Z2668,Z3633⟩,⟨⟨Z406,(R (R Z5262 u20 20) u84 84),Z406,Z406⟩,⟨Z1527,(R Z6875 u108 108),Z1527,Z1527⟩,(R u113 Z2958 113),Z3854⟩,⟨⟨(R Z694 u46 46),Z5661,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u104 Z1850 104),(R (R Z7463 u101 101) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u63 Z3140 63),(R (R (R Z4250 u20 20) u84 84) u126 126)⟩,⟨⟨(R u86 Z1058 86),Z6106,(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2313,Z3375,(R (R (R Z4783 u20 20) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5114 u78 78) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1398,(R Z6608 u101 101),Z1398,Z1398⟩,(R u49 Z2706 49),Z3686⟩,⟨⟨Z460,(R (R (R Z5304 u20 20) u84 84) u109 109),Z460,Z460⟩,⟨(R Z1628 u24 24),(R (R Z7028 u70 70) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3019 63),(R Z3976 u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z5752 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z7600 u108 108),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u127 Z3248 127),Z4502⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6246,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R u49 Z2515 49),Z3452,(R (R (R Z4920 u76 76) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5210 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1443 u76 76),(R Z6728 u70 70),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u127 Z2846 127),Z3756⟩,⟨⟨(R u79 Z551 79),(R Z5528 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1735 u38 38),(R Z7116 u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 Z3063 127),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5869 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2135 u109 109),(R Z7649 u98 98),(R Z2135 u109 109),(R Z2135 u109 109)⟩,Z3264,(R Z4632 u109 109)⟩,⟨⟨Z1283,Z6408,Z1283,Z1283⟩,(R u49 Z2542 49),Z3498,(R Z4969 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4978 u76 76) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z1290 18),(R Z6418 u101 101),(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u49 Z2547 49),Z3517⟩,⟨⟨Z249,(R (R (R Z5218 u20 20) u84 84) u112 112),Z249,Z249⟩,⟨Z1464,(R Z6785 u101 101),Z1464,Z1464⟩,Z2859,Z3762⟩,⟨⟨Z567,(R Z5537 u109 109),Z567,Z567⟩,⟨Z1782,(R Z7123 u108 108),Z1782,Z1782⟩,Z3086,(R (R (R Z4123 u20 20) u78 78) u84 84)⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5915 u98 98),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z7687 u118 118),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u63 Z3269 63),(R (R Z4696 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5017 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1320,(R Z6494 u98 98),Z1320,Z1320⟩,(R u113 Z2622 113),Z3596⟩,⟨⟨(R u79 Z340 79),(R (R Z5244 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1501,(R Z6829 u98 98),Z1501,Z1501⟩,(R u49 Z2927 49),Z3826⟩,⟨⟨(R u15 Z619 15),Z5600,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1826,(R (R Z7360 u98 98) u118 118),Z1826,Z1826⟩,(R Z3118 u108 108),(R (R Z4212 u20 20) u84 84)⟩,⟨⟨Z1023,Z6020,Z1023,Z1023⟩,⟨Z2249,(R Z7767 u98 98),Z2249,Z2249⟩,Z3326,(R (R (R Z4751 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5063 u20 20) u78 78) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1369,(R (R Z6562 u98 98) u118 118),Z1369,Z1369⟩,Z2681,Z3642⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5267 u20 20) u84 84) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1553,(R (R Z6899 u70 70) u118 118),Z1553,Z1553⟩,(R Z2986 u42 42),Z3868⟩,⟨⟨(R u15 Z736 15),(R Z5713 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1885,(R Z7568 u98 98),Z1885,Z1885⟩,Z3188,(R Z4356 u112 112)⟩,⟨⟨Z1141,(R Z6130 u98 98),Z1141,Z1141⟩,(R u63 (R u15 Z2417 15) 63),Z3394,Z4836⟩⟩,⟨⟨⟨Z159,(R Z5136 u78 78),Z159,Z159⟩,⟨Z1407,Z6672,Z1407,Z1407⟩,(R (R Z2750 u101 101) u118 118),Z3719⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5310 u20 20) u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u88 Z1649 88),Z7095,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u63 Z3031 63),Z4008⟩,⟨⟨(R u15 Z760 15),(R Z5784 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z7633 u98 98),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,(R u127 Z3253 127),Z4532⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6256 u98 98),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u113 Z2525 113),Z3462,(R (R (R Z4926 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4988 u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1297 18),Z6448,(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u49 (R u18 Z2551 18) 49),Z3525⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5222 u20 20) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1478,Z6809,Z1478,Z1478⟩,(R (R Z2883 u24 24) u40 40),Z3767⟩,⟨⟨Z578,(R Z5541 u126 126),Z578,Z578⟩,⟨Z1788,(R (R Z7132 u98 98) u108 108),Z1788,Z1788⟩,Z3093,(R Z4158 u78 78)⟩,⟨⟨Z935,Z5980,Z935,Z935⟩,⟨Z2193,(R (R Z7695 u98 98) u118 118),Z2193,Z2193⟩,(R u63 Z3273 63),(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5034 u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1327,(R Z6516 u108 108),Z1327,Z1327⟩,(R u113 Z2633 113),Z3615⟩,⟨⟨Z354,(R (R Z5248 u20 20) u84 84),Z354,Z354⟩,⟨Z1507,Z6838,Z1507,Z1507⟩,(R u113 Z2943 113),Z3831⟩,⟨⟨(R u15 Z634 15),(R Z5607 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1833,Z7422,Z1833,Z1833⟩,(R Z3122 u108 108),(R (R Z4232 u20 20) u84 84)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z6056 u70 70),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2259,Z3351,(R (R Z4772 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5070 u20 20) u78 78) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1389,(R Z6572 u101 101),Z1389,Z1389⟩,Z2694,Z3651⟩,⟨⟨(R u65 Z440 65),(R (R Z5275 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6970 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u106 Z3001 106),Z3878⟩,⟨⟨(R u79 Z744 79),Z5730,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,(R Z7583 u108 108),Z1977,Z1977⟩,(R Z3201 u46 46),Z4410⟩,⟨⟨(R u88 Z1156 88),Z6148,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3417,Z4892⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5146 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1416 u20 20),(R Z6702 u118 118),(R Z1416 u20 20),(R Z1416 u20 20)⟩,(R (R Z2776 u22 22) u38 38),Z3729⟩,⟨⟨(R u15 Z518 15),Z5454,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7102 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3049 127),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u15 Z764 15),(R Z5833 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2099,(R Z7638 u108 108),Z2099,Z2099⟩,(R u127 Z3257 127),Z4542⟩,⟨⟨(R Z1259 u17 17),(R Z6276 u108 108),(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u113 Z2529 113),Z3467,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5002 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1303 18),(R Z6456 u98 98),(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u49 Z2596 49),Z3543⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5231 u20 20) u84 84) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1491,(R Z6819 u98 98),Z1491,Z1491⟩,(R u88 Z2903 88),Z3794⟩,⟨⟨Z583,(R Z5562 u112 112),Z583,Z583⟩,⟨Z1813,(R Z7166 u108 108),Z1813,Z1813⟩,Z3097,(R Z4184 u78 78)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z5988,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2214,(R Z7726 u108 108),Z2214,Z2214⟩,(R (R Z3316 u112 112) u126 126),(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5051 u76 76) u112 112),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1338 u82 82),(R (R Z6538 u98 98) u101 101),(R Z1338 u82 82),(R Z1338 u82 82)⟩,Z2645,Z3619⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z5257 u20 20) u84 84) u126 126),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1516,(R Z6847 u98 98),Z1516,Z1516⟩,(R u113 Z2953 113),Z3847⟩,⟨⟨Z679,(R Z5648 u112 112),Z679,Z679⟩,⟨(R Z1841 u40 40),(R (R Z7445 u98 98) u101 101),(R Z1841 u40 40),(R Z1841 u40 40)⟩,(R u63 Z3128 63),(R (R Z4243 u20 20) u84 84)⟩,⟨⟨(R u86 Z1052 86),(R (R Z6084 u70 70) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R Z2263 u42 42),Z3357,(R (R (R Z4780 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5104 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,Z6592,Z1394,Z1394⟩,(R Z2698 u84 84),Z3668⟩,⟨⟨(R u65 Z450 65),(R (R Z5300 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6996 u70 70) u98 98) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u106 Z3011 106),Z3882⟩,⟨⟨(R u79 Z749 79),(R (R Z5749 u112 112) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R Z7594 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3241 63),Z4464⟩,⟨⟨(R u88 Z1162 88),Z6168,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R (R Z2478 u40 40) u46 46),Z3434,(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1433,(R Z6720 u70 70),Z1433,Z1433⟩,(R u63 Z2815 63),Z3737⟩,⟨⟨(R u15 Z530 15),Z5519,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7108 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3057 127),(R Z4084 u76 76)⟩,⟨⟨(R u15 Z768 15),(R (R Z5859 u112 112) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2108 u42 42),(R (R Z7644 u98 98) u101 101),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3261 127),(R Z4552 u126 126)⟩,⟨⟨Z1274,Z6304,Z1274,Z1274⟩,(R u113 Z2533 113),Z3493,(R Z4966 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5009 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1308 18),(R Z6474 u108 108),(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u49 Z2608 49),Z3585⟩,⟨⟨(R u15 Z315 15),(R (R Z5235 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1496,(R Z6824 u108 108),Z1496,Z1496⟩,(R u49 Z2914 49),Z3813⟩,⟨⟨Z588,(R Z5581 u112 112),Z588,Z588⟩,⟨Z1818,Z7321,Z1818,Z1818⟩,Z3108,(R (R Z4199 u20 20) u84 84)⟩,⟨⟨(R Z965 u84 84),Z5996,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2240 u108 108),(R (R Z7760 u98 98) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3320,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5059 u20 20) u78 78) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R (R Z6550 u98 98) u108 108),Z1343,Z1343⟩,(R Z2670 u20 20),Z3635⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5263 u20 20) u84 84) u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1528 86),(R Z6877 u108 108),(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2961,Z3860⟩,⟨⟨(R Z695 u46 46),(R Z5662 u126 126),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u104 Z1851 104),(R Z7465 u101 101),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u127 Z3163 127),(R (R (R Z4251 u20 20) u84 84) u126 126)⟩,⟨⟨Z1075,Z6108,Z1075,Z1075⟩,(R Z2318 u46 46),Z3378,Z4815⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5115 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,(R Z6618 u101 101),Z1400,Z1400⟩,(R u49 Z2707 49),Z3688⟩,⟨⟨Z471,(R (R (R (R Z5306 u20 20) u84 84) u109 109) u126 126),Z471,Z471⟩,⟨Z1629,(R (R Z7036 u70 70) u118 118),Z1629,Z1629⟩,(R u63 Z3023 63),(R Z3978 u78 78)⟩,⟨⟨(R u79 Z755 79),(R Z5775 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z7604,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3249 127),(R Z4510 u126 126)⟩,⟨⟨(R u88 Z1216 88),Z6248,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u49 Z2516 49),Z3455,(R (R (R Z4922 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5211 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6736,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u127 Z2847 127),Z3758⟩,⟨⟨(R u79 Z555 79),(R Z5531 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1736 u42 42),Z7117,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z3071,(R Z4112 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5874,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z7650 u98 98) u118 118),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,(R u63 Z3265 63),(R Z4636 u112 112)⟩,⟨⟨Z1285,(R Z6410 u98 98),Z1285,Z1285⟩,(R u49 Z2543 49),Z3500,(R Z4973 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4980 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1291,Z6428,Z1291,Z1291⟩,(R u49 (R u18 Z2548 18) 49),Z3519⟩,⟨⟨Z258,(R (R Z5219 u20 20) u84 84),Z258,Z258⟩,⟨Z1465,Z6806,Z1465,Z1465⟩,Z2860,Z3763⟩,⟨⟨Z569,(R Z5538 u112 112),Z569,Z569⟩,⟨Z1783,Z7125,Z1783,Z1783⟩,Z3087,(R Z4134 u78 78)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5960,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2189,(R (R Z7689 u98 98) u101 101),Z2189,Z2189⟩,(R u63 Z3270 63),(R Z4704 u109 109)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5019 u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1321,(R Z6496 u98 98),Z1321,Z1321⟩,(R u113 Z2623 113),Z3603⟩,⟨⟨(R u79 Z343 79),(R (R Z5245 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1503,(R Z6834 u108 108),Z1503,Z1503⟩,(R u49 Z2930 49),Z3828⟩,⟨⟨(R u15 Z621 15),(R Z5604 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1827,(R Z7365 u108 108),Z1827,Z1827⟩,Z3119,(R (R Z4215 u20 20) u84 84)⟩,⟨⟨Z1037,Z6028,Z1037,Z1037⟩,⟨Z2250,(R (R Z7768 u98 98) u118 118),Z2250,Z2250⟩,Z3327,(R (R Z4769 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5065 u20 20) u78 78) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1370,(R (R Z6564 u98 98) u118 118),Z1370,Z1370⟩,Z2684,Z3644⟩,⟨⟨(R u1 Z426 1),(R (R Z5271 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6922 u70 70) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2989 u42 42),Z3873⟩,⟨⟨(R u15 Z741 15),Z5714,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,(R Z7576 u118 118),Z1886,Z1886⟩,Z3195,Z4364⟩,⟨⟨Z1142,(R Z6132 u98 98),Z1142,Z1142⟩,(R u63 (R u15 Z2420 15) 63),Z3395,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5137 u78 78) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1410,(R Z6680 u108 108),Z1410,Z1410⟩,Z2755,Z3724⟩,⟨⟨Z512,(R (R (R Z5311 u20 20) u84 84) u126 126),Z512,Z512⟩,⟨(R u88 Z1650 88),Z7096,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u63 Z3036 63),(R Z4030 u109 109)⟩,⟨⟨(R u15 Z761 15),(R (R Z5785 u112 112) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u104 Z2081 104) u112 112),Z7634,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R u127 Z3254 127),(R Z4534 u109 109)⟩,⟨⟨Z1235,Z6260,Z1235,Z1235⟩,(R u113 Z2526 113),Z3463,(R (R (R Z4927 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4989 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1298,Z6452,Z1298,Z1298⟩,(R u113 Z2569 113),Z3536⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5223 u20 20) u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1479,(R Z6813 u108 108),Z1479,Z1479⟩,(R (R Z2884 u24 24) u40 40),Z3769⟩,⟨⟨Z579,Z5545,Z579,Z579⟩,⟨Z1789,(R Z7134 u98 98),Z1789,Z1789⟩,Z3094,(R Z4160 u78 78)⟩,⟨⟨Z936,Z5981,Z936,Z936⟩,⟨Z2197,(R Z7696 u98 98),Z2197,Z2197⟩,(R u63 Z3274 63),(R (R Z4720 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5043 u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1330,Z6532,Z1330,Z1330⟩,(R u113 Z2634 113),Z3616⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5254 u20 20) u84 84) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1510,(R Z6839 u98 98),Z1510,Z1510⟩,(R u113 Z2946 113),Z3832⟩,⟨⟨(R u79 Z656 79),(R Z5628 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1834,Z7423,Z1834,Z1834⟩,(R Z3123 u108 108),(R (R (R Z4238 u20 20) u84 84) u112 112)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z6062 u70 70) u98 98),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2260,Z3352,(R (R Z4773 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5071 u20 20) u78 78) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1390,Z6580,Z1390,Z1390⟩,(R Z2695 u84 84),Z3654⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5276 u20 20) u84 84) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6972 u70 70) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u106 Z3005 106),Z3879⟩,⟨⟨(R u79 Z746 79),(R Z5739 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,Z7587,Z1989,Z1989⟩,(R u63 Z3233 63),(R Z4418 u126 126)⟩,⟨⟨(R u88 Z1158 88),(R Z6152 u108 108),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R (R Z2475 u40 40) u46 46),Z3418,(R Z4899 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5147 u78 78) u126 126),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1421,Z6706,Z1421,Z1421⟩,(R (R Z2778 u22 22) u38 38),Z3730⟩,⟨⟨(R u15 Z519 15),(R Z5469 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3050 127),(R (R (R Z4055 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z765 15),(R (R Z5853 u109 109) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2104 u42 42),(R Z7641 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3258 127),Z4544⟩,⟨⟨(R Z1260 u17 17),(R Z6288 u118 118),(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u113 Z2530 113),Z3488,(R (R (R Z4934 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5004 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1304,Z6460,Z1304,Z1304⟩,(R u49 Z2597 49),Z3553⟩,⟨⟨(R u15 Z305 15),(R (R Z5232 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1492,Z6820,Z1492,Z1492⟩,(R u104 (R u88 Z2904 88) 104),Z3799⟩,⟨⟨Z585,(R Z5573 u112 112),Z585,Z585⟩,⟨Z1814,Z7171,Z1814,Z1814⟩,Z3099,(R (R Z4186 u78 78) u126 126)⟩,⟨⟨Z960,(R Z5990 u98 98),Z960,Z960⟩,⟨(R Z2236 u108 108),(R (R Z7736 u98 98) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3317,(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5052 u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1339 u82 82),(R (R Z6540 u98 98) u101 101),(R Z1339 u82 82),(R Z1339 u82 82)⟩,Z2647,Z3620⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5258 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1519,(R Z6851 u108 108),Z1519,Z1519⟩,(R u113 Z2955 113),Z3848⟩,⟨⟨Z682,Z5650,Z682,Z682⟩,⟨(R Z1843 u40 40),(R Z7450 u98 98),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u63 Z3136 63),(R (R Z4244 u20 20) u84 84)⟩,⟨⟨(R u86 Z1053 86),(R Z6090 u70 70),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R Z2266 u42 42),Z3359,(R (R Z4781 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5105 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1395,(R Z6596 u118 118),Z1395,Z1395⟩,(R Z2699 u84 84),Z3680⟩,⟨⟨(R u65 Z452 65),(R (R Z5301 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1606,(R (R Z6998 u70 70) u98 98),Z1606,Z1606⟩,(R Z3013 u126 126),Z3885⟩,⟨⟨(R u79 Z750 79),Z5750,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2013 104),(R (R Z7595 u98 98) u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u63 Z3245 63),Z4470⟩,⟨⟨Z1181,Z6242,Z1181,Z1181⟩,(R Z2479 u40 40),Z3437,(R (R Z4915 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5192 u78 78) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z6721 u70 70) u98 98),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u63 Z2824 63),Z3739⟩,⟨⟨(R u15 Z531 15),(R Z5520 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z7113 u108 108),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u127 Z3061 127),(R Z4092 u76 76)⟩,⟨⟨(R u79 Z792 79),Z5860,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2112 106),(R Z7646 u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3262 127),(R Z4576 u112 112)⟩,⟨⟨Z1280,(R Z6310 u98 98),Z1280,Z1280⟩,(R u113 Z2534 113),Z3495,(R Z4967 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5010 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1315,(R Z6476 u108 108),Z1315,Z1315⟩,(R u49 Z2609 49),Z3589⟩,⟨⟨(R u15 Z317 15),(R (R Z5236 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1497,Z6826,Z1497,Z1497⟩,(R u49 Z2920 49),Z3816⟩,⟨⟨Z590,(R (R Z5583 u112 112) u126 126),Z590,Z590⟩,⟨Z1820,Z7332,Z1820,Z1820⟩,Z3110,(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),Z6008,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2241,(R (R (R Z7761 u98 98) u108 108) u118 118),Z2241,Z2241⟩,Z3321,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5060 u20 20) u78 78) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1356,(R (R Z6552 u98 98) u108 108),Z1356,Z1356⟩,(R Z2671 u20 20),Z3637⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5264 u20 20) u84 84) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1531 86),(R Z6889 u70 70),(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2965,Z3861⟩,⟨⟨(R u15 Z731 15),(R (R Z5704 u112 112) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1854,(R Z7467 u101 101),Z1854,Z1854⟩,(R u127 Z3165 127),Z4328⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z6120,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R Z2319 u46 46),Z3380,Z4820⟩⟩,⟨⟨⟨Z141,(R Z5116 u78 78),Z141,Z141⟩,⟨Z1401,(R Z6628 u101 101),Z1401,Z1401⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨Z480,(R (R (R Z5307 u20 20) u84 84) u112 112),Z480,Z480⟩,⟨(R Z1630 u24 24),Z7069,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3024 63),Z3994⟩,⟨⟨(R u79 Z757 79),Z5777,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z7626 u108 108),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3250 127),Z4516⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6250,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R u49 Z2518 49),Z3456,(R (R (R Z4923 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5212 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6737,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u127 Z2850 127),Z3759⟩,⟨⟨(R u79 Z556 79),Z5532,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7118 u98 98),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z3073,(R Z4116 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5882,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z7651 u98 98),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R u63 Z3266 63),Z4644⟩,⟨⟨Z1286,(R Z6412 u98 98),Z1286,Z1286⟩,(R u49 Z2544 49),Z3501,(R (R Z4975 u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16811 ok16811)
