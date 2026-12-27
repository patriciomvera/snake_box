import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s10466 : Store4 := (node (node (node (node (node (lf 57349) (lf 66526963769431) (lf 100065759117336) (lf 97864320385074)) (node (lf 1253401) (lf 7584194665) (lf 131953878499386) (lf 1253401)) (node (lf 4362461225) (lf 17249018097) (lf 122608834625596) (lf 4362461225)) (node (lf 1153027620231119008) (lf 3195245) (lf 74774039298056) (lf 1153027620231119008))) (node (node (lf 10134560903) (lf 68725718605853) (lf 1080977167783411740) (lf 7785480252)) (node (lf 3959660571) (lf 2039929) (lf 131956428636256) (lf 3959660571)) (node (lf 7852154901) (lf 3490077) (lf 108858899685446) (lf 7852154901)) (node (lf 14497218758) (lf 1080977167783411747) (lf 81371108704276) (lf 14497218758))) (node (node (lf 11745222791) (lf 1843297) (lf 1080963973643681832) (lf 11745222791)) (node (lf 1269903) (lf 68727329366077) (lf 122605479100436) (lf 1269903)) (node (lf 8120639543) (lf 3195205) (lf 115456506323026) (lf 8120639543)) (node (lf 100949364644900102929432590) (lf 123151745089552) (lf 801732000116785190) (lf 100949364644900102929432590))) (node (node (lf 1220629) (lf 62129454243881) (lf 1135030259721961512) (lf 1220629)) (node (lf 88859811084653856798556166) (lf 2105535) (lf 1004418176765280294) (lf 88859811084653856798556166)) (node (lf 4362575931) (lf 3277139) (lf 7969660047360073564168) (lf 4362575931)) (node (lf 50033618214931) (lf 15033171984) (lf 936839988938145830) (lf 50033618214931)))) (node (node (node (lf 548869) (lf 1549304248956297302) (lf 117657945423896) (lf 936849884542795832)) (node (lf 84626873552489231146975240) (lf 17181843694) (lf 9298140903429819285568) (lf 84626873552489231146975240)) (node (lf 7583834159) (lf 17248821441) (lf 14966161468) (lf 7583834159)) (node (lf 680003) (lf 3482023) (lf 747678906567671828) (lf 680003))) (node (node (lf 13355835527) (lf 139103322218715) (lf 16107044892) (lf 972891875969794128)) (node (lf 14698373275) (lf 113643749955258445145505848) (lf 9298239996915272777818) (lf 14698373275)) (node (lf 1387141674337452052) (lf 3522847) (lf 1004423676739420234) (lf 1387141674337452052)) (node (lf 50033081278475) (lf 1008889885857349648) (lf 936830093333495828) (lf 50033081278475))) (node (node (lf 5435957257) (lf 9445746397716005191840) (lf 12885426216) (lf 5435957257)) (node (lf 8191210140627507527822) (lf 114852675792886373586534460) (lf 936830092729516052) (lf 8191210140627507527822)) (node (lf 8120639513) (lf 3342661) (lf 122610311331932) (lf 8120639513)) (node (lf 1712209) (lf 927837185984806928) (lf 7674674288259443916838) (lf 1712209))) (node (node (lf 10201768082) (lf 7315742795) (lf 102266258800686) (lf 10201768082)) (node (lf 3825541159) (lf 2023663) (lf 14965768234) (lf 3825541159)) (node (lf 4362575901) (lf 3277149) (lf 747672307753074696) (lf 4362575901)) (node (lf 102158438020456222074355730) (lf 1008923970718318608) (lf 972868786225610790) (lf 102158438020456222074355730)))) (node (node (node (lf 1204359) (lf 15101272217) (lf 138548666662936) (lf 6979878972)) (node (lf 84628054252200188107194376) (lf 7852679251) (lf 123159127523406) (lf 84628054252200188107194376)) (node (lf 7583637521) (lf 3285391) (lf 120952655151172) (lf 7583637521)) (node (lf 1630279) (lf 3506553) (lf 747678908983590932) (lf 1630279))) (node (node (lf 22541666230281) (lf 794719) (lf 819750793317302312) (lf 118755041280088)) (node (lf 10478164998020239958042) (lf 140754200232120) (lf 666607518017028104) (lf 10478164998020239958042)) (node (lf 101717107957927) (lf 3391797) (lf 122609103437898) (lf 101717107957927)) (node (lf 12175328519691862294538) (lf 229392) (lf 81371109064724) (lf 12175328519691862294538))) (node (node (lf 10403094675) (lf 942183) (lf 14362001448) (lf 10403094675)) (node (lf 2214797329) (lf 16980590812) (lf 122605479460884) (lf 2214797329)) (node (lf 136352328261814) (lf 3244363) (lf 7785480287) (lf 136352328261814)) (node (lf 62128917192721) (lf 1135002771930857488) (lf 91264028999718) (lf 62128917192721))) (node (node (lf 5838675991) (lf 200118633341034) (lf 138550143057966) (lf 5838675991)) (node (lf 7046766601) (lf 8658067577) (lf 1004411580500721714) (lf 7046766601)) (node (lf 1581247) (lf 3440993) (lf 747672312719130632) (lf 1581247)) (node (lf 14631461010) (lf 1117024657037197328) (lf 91267250618406) (lf 14631461010)))) (node (node (node (lf 1006706695) (lf 9224371956382669815962) (lf 131948911853596) (lf 114356994572348)) (node (lf 119309428007061) (lf 8121147447) (lf 131955757547606) (lf 119309428007061)) (node (lf 12215279762) (lf 3490073) (lf 7248535620) (lf 12215279762)) (node (lf 117661570228358) (lf 3416479) (lf 81371645427732) (lf 117661570228358))) (node (node (lf 10201669766) (lf 1843423) (lf 1008901980485435432) (lf 10201669766)) (node (lf 1319067) (lf 16980598971) (lf 122604674154504) (lf 1319067)) (node (lf 9076653869361651826838) (lf 3506491) (lf 1004423677276291154) (lf 9076653869361651826838)) (node (lf 1810635) (lf 105557411561488) (lf 909818389160345638) (lf 1810635))) (node (node (lf 14161207443) (lf 7449944167) (lf 16912449576) (lf 14161207443)) (node (lf 15100813465) (lf 2105595) (lf 122605479559188) (lf 15100813465)) (node (lf 104466155454618) (lf 3244369) (lf 6789068426640514777096) (lf 104466155454618)) (node (lf 15101206735) (lf 12885426192) (lf 972868784883269670) (lf 15101206735))) (node (node (lf 14429659287) (lf 16175194287) (lf 9298239972726016966702) (lf 14429659287)) (node (lf 104465350049934) (lf 8657969249) (lf 122607492825138) (lf 104465350049934)) (node (lf 1581121) (lf 3162467) (lf 74771354583048) (lf 1581121)) (node (lf 9076798002144061571222) (lf 10200875032) (lf 7785480234) (lf 9076798002144061571222))))) (node (node (node (node (lf 90117) (lf 53332287348761) (lf 102264782405656) (lf 101162049568824)) (node (lf 13745439023113) (lf 7584194641) (lf 9298239979323086733370) (lf 13745439023113)) (node (lf 3154452497) (lf 17249018049) (lf 122609640030268) (lf 3154452497)) (node (lf 565315) (lf 3244397) (lf 74774576168968) (lf 565315))) (node (node (lf 11208302727) (lf 68725987057693) (lf 14362001436) (lf 118754235842628)) (node (lf 6107144219) (lf 70926621122665) (lf 138553498501216) (lf 6107144219)) (node (lf 4094107669) (lf 3522845) (lf 122608834936902) (lf 4094107669)) (node (lf 13960265864) (lf 83565568262160) (lf 81371645575188) (lf 13960265864))) (node (node (lf 13892968591) (lf 106390194929471084095537184) (lf 12482723880) (lf 13892968591)) (node (lf 1826971) (lf 68727329235005) (lf 122605479165972) (lf 1826971)) (node (lf 66524279136281) (lf 3227973) (lf 118754504335448) (lf 66524279136281)) (node (lf 114912858267791) (lf 131948911853584) (lf 828753594928267302) (lf 114912858267791))) (node (node (lf 1677893651) (lf 1621361844068098150) (lf 1117024657037197352) (lf 1677893651)) (node (lf 12215238823) (lf 2056439) (lf 122606687420454) (lf 12215238823)) (node (lf 4094124061) (lf 3424599) (lf 666607518621007880) (lf 4094124061)) (node (lf 12470512453668972421186) (lf 16107044880) (lf 936839989206581286) (lf 12470512453668972421186)))) (node (node (node (lf 90119) (lf 16711885015) (lf 123155503644696) (lf 972878681561825336)) (node (lf 84628054252200188107210772) (lf 16175186128) (lf 9298239982621621616704) (lf 84628054252200188107210772)) (node (lf 7583686673) (lf 3162371) (lf 14966227004) (lf 7583686673)) (node (lf 21743837250) (lf 3252619) (lf 7305658332095684329492) (lf 21743837250))) (node (node (lf 13356032135) (lf 16980386013) (lf 16912449564) (lf 114356994768976)) (node (lf 51131384569877) (lf 140754200477912) (lf 9298240000213807661152) (lf 51131384569877)) (node (lf 1387172460931514418) (lf 3162407) (lf 122609103339594) (lf 1387172460931514418)) (node (lf 12175328519692063694914) (lf 1080947480969019408) (lf 936830093601931284) (lf 12175328519692063694914))) (node (node (lf 3422724115) (lf 9445746397716005126304) (lf 13825065000) (lf 3422724115)) (node (lf 2214830105) (lf 140754468946140) (lf 1004417076045676564) (lf 2214830105)) (node (lf 106115288719513) (lf 3162439) (lf 122610311397468) (lf 106115288719513)) (node (lf 62128917192783) (lf 11677319184) (lf 7969822193439333613606) (lf 62128917192783))) (node (node (lf 1220754) (lf 7315742763) (lf 105564793733166) (lf 1220754)) (node (lf 2751782921) (lf 2023647) (lf 122610311200810) (lf 2751782921)) (node (lf 8389107741) (lf 3318163) (lf 747672308961034248) (lf 8389107741)) (node (lf 14631485651) (lf 1117010363385823248) (lf 972868786762481702) (lf 14631485651)))) (node (node (node (lf 1196166) (lf 1117015867454570648) (lf 8855446045267516456984) (lf 111057654333500)) (node (lf 101715631349909) (lf 7852679219) (lf 131955220676686) (lf 101715631349909)) (node (lf 7583834129) (lf 3326217) (lf 122610311200836) (lf 7583834129)) (node (lf 12027736550504854511682) (lf 3187075) (lf 747678909252026388) (lf 12027736550504854511682))) (node (node (lf 9740061028098481635332) (lf 778331) (lf 837765192095219752) (lf 118755041312856)) (node (lf 270359) (lf 8389615707) (lf 1004393985495842824) (lf 270359)) (node (lf 135802102669491) (lf 3359031) (lf 1004423677142073424) (lf 135802102669491)) (node (lf 14698537163) (lf 131948911755280) (lf 81371645935636) (lf 14698537163))) (node (node (lf 12013707411) (lf 843843) (lf 15033172008) (lf 12013707411)) (node (lf 6509830169) (lf 17181941980) (lf 81371108990996) (lf 6509830169)) (node (lf 136351858475160) (lf 3457359) (lf 14966227048) (lf 136351858475160)) (node (lf 1513271053890756686) (lf 12214255632) (lf 972868784883204134) (lf 1513271053890756686))) (node (node (lf 10268893331) (lf 200119438647402) (lf 9298140893534214635566) (lf 10268893331)) (node (lf 10994736874783047434250) (lf 8658067553) (lf 1004423675128807474) (lf 10994736874783047434250)) (node (lf 1564859) (lf 3473761) (lf 74770817564680) (lf 1564859)) (node (lf 119861130453138) (lf 1135039055815114768) (lf 97864319909930) (lf 119861130453138)))) (node (node (node (lf 1543577607) (lf 1810525) (lf 1080966172666970140) (lf 118754235842620)) (node (lf 101715631349897) (lf 16712130775) (lf 123159932829786) (lf 101715631349897)) (node (lf 12483715218) (lf 3375389) (lf 7785406532) (lf 12483715218)) (node (lf 14027382921) (lf 3539325) (lf 828743702276407316) (lf 14027382921))) (node (node (lf 2885804043) (lf 1827035) (lf 1116988373152940072) (lf 2885804043)) (node (lf 1319063) (lf 16846119099) (lf 74774576095240) (lf 1319063)) (node (lf 9076653868811560468630) (lf 3350935) (lf 122609640210514) (lf 9076653868811560468630)) (node (lf 1810641) (lf 113254932480016) (lf 972868784883056678) (lf 1810641))) (node (node (lf 12013756563) (lf 7986815079) (lf 1080981565829988392) (lf 12013756563)) (node (lf 15101075617) (lf 2105591) (lf 1004400584578973734) (lf 15101075617)) (node (lf 137451705688242) (lf 3260753) (lf 666607515668217864) (lf 137451705688242)) (node (lf 1843409) (lf 1116998268757737488) (lf 91266444984358) (lf 1843409))) (node (node (lf 12282159251) (lf 16040714415) (lf 131953610063926) (lf 12282159251)) (node (lf 130854635823270) (lf 17249050865) (lf 122607895019576) (lf 130854635823270)) (node (lf 106115624272032) (lf 3309923) (lf 74773770502152) (lf 106115624272032)) (node (lf 9076798002144061472918) (lf 1080947480969150488) (lf 97864320057394) (lf 9076798002144061472918))))) (node (node (node (node (lf 155653) (lf 66526426882073) (lf 105563317338136) (lf 101162854875192)) (node (lf 18143619751945) (lf 7584161873) (lf 9298276008120105762874) (lf 18143619751945)) (node (lf 7583686697) (lf 17248952545) (lf 122610311200828) (lf 7583686697)) (node (lf 581699) (lf 3309933) (lf 747678904822841364) (lf 581699))) (node (node (lf 13355786375) (lf 1567320846489067610) (lf 14630469660) (lf 7785480260)) (node (lf 6107127819) (lf 66528306077785) (lf 136355548954736) (lf 6107127819)) (node (lf 7852204053) (lf 3359007) (lf 108859436556358) (lf 7852204053)) (node (lf 14497136776) (lf 10200743952) (lf 81370840334356) (lf 14497136776))) (node (node (lf 113261375774854) (lf 106390194929471084095471648) (lf 1008908577555300392) (lf 113261375774854)) (node (lf 1826967) (lf 68726792364093) (lf 1004411578487455764) (lf 1826967)) (node (lf 3825541145) (lf 3260741) (lf 122610311299164) (lf 3825541145)) (node (lf 8781650092566125297862) (lf 136347495235600) (lf 828753595465138214) (lf 8781650092566125297862))) (node (node (lf 1946361877) (lf 1621357445551800360) (lf 1135039055815114792) (lf 1946361877)) (node (lf 11678310534) (lf 2056431) (lf 122606687453222) (lf 11678310534)) (node (lf 8389107771) (lf 3539287) (lf 666607518889443336) (lf 8389107771)) (node (lf 12470512451469747699730) (lf 16643981328) (lf 936839989743452198) (lf 12470512451469747699730)))) (node (node (node (lf 155659) (lf 14564384921) (lf 131951596797976) (lf 101162318364728)) (node (lf 84628054252196339615170568) (lf 140753663541456) (lf 117661569302606) (lf 84628054252196339615170568)) (node (lf 4362412049) (lf 3187075) (lf 122608834625604) (lf 4362412049)) (node (lf 178125514752004) (lf 3424633) (lf 7674593213570546450452) (lf 178125514752004))) (node (node (lf 1122313) (lf 138553499295962) (lf 1080987063388209180) (lf 990910672257384536)) (node (lf 10478020867438799962132) (lf 140754200477880) (lf 122606687084582) (lf 10478020867438799962132)) (node (lf 93694038668630720082395158) (lf 3162411) (lf 111057922941002) (lf 93694038668630720082395158)) (node (lf 12175256455500754599946) (lf 1116976278524854288) (lf 972858890352525332) (lf 12175256455500754599946))) (node (node (lf 5570207763) (lf 9445746397715736690848) (lf 1008919572671741992) (lf 5570207763)) (node (lf 2214830097) (lf 17181942010) (lf 1004418175557320724) (lf 2214830097)) (node (lf 136902151184567) (lf 3227975) (lf 7248609375) (lf 136902151184567)) (node (lf 53331750412305) (lf 1008901980485435408) (lf 828753597881057318) (lf 53331750412305))) (node (node (lf 1245333) (lf 7181262891) (lf 131953073193006) (lf 1245333)) (node (lf 7046766631) (lf 1958111) (lf 14966226986) (lf 7046766631)) (node (lf 516155) (lf 3375457) (lf 747672309497905160) (lf 516155)) (node (lf 119861130453138) (lf 1080987063388209168) (lf 91266713714726) (lf 119861130453138)))) (node (node (node (lf 4630585349) (lf 51133398278219) (lf 95660598951964) (lf 114356189265980)) (node (lf 101715094446217) (lf 7718199347) (lf 119861129461846) (lf 101715094446217)) (node (lf 3959873587) (lf 3326229) (lf 6980100164) (lf 3959873587)) (node (lf 12027736546106338197510) (lf 3219847) (lf 747678909788897300) (lf 12027736546106338197510))) (node (node (lf 9740061028098951421956) (lf 778327) (lf 11677319208) (lf 7785513064)) (node (lf 221207) (lf 8389615675) (lf 122604673794056) (lf 221207)) (node (lf 135802102669479) (lf 3408183) (lf 122609505992784) (lf 135802102669479)) (node (lf 14631420107) (lf 100059182333968) (lf 81371645968404) (lf 14631420107))) (node (node (lf 14161191059) (lf 843811) (lf 16107044904) (lf 14161191059)) (node (lf 6509830161) (lf 1007735) (lf 122605479493652) (lf 6509830161)) (node (lf 136352328261784) (lf 3178833) (lf 14966227052) (lf 136352328261784)) (node (lf 1513262256791076880) (lf 12482723856) (lf 91266444918822) (lf 1513262256791076880))) (node (node (lf 10268893319) (lf 200119438671981) (lf 8855446057362144362542) (lf 10268893319)) (node (lf 1433647) (lf 8658034801) (lf 122607492726834) (lf 1433647)) (node (lf 1564855) (lf 3514795) (lf 74773770354696) (lf 1564855)) (node (lf 103367511432038939215052822) (lf 10200776728) (lf 101162049536042) (lf 103367511432038939215052822)))) (node (node (node (lf 2617319431) (lf 68725987057755) (lf 1116994970222805020) (lf 120953259130940)) (node (lf 119309428007049) (lf 16712130743) (lf 131956025983066) (lf 119309428007049)) (node (lf 4094058517) (lf 3391773) (lf 1004418178912763974) (lf 4094058517)) (node (lf 14564253833) (lf 3383707) (lf 81368424349716) (lf 14564253833))) (node (node (lf 5033517067) (lf 1827031) (lf 12214255656) (lf 5033517067)) (node (lf 1319055) (lf 2072701) (lf 1004393986301149204) (lf 1319055)) (node (lf 1515577) (lf 3547567) (lf 115455969452114) (lf 1515577)) (node (lf 14765654218) (lf 327696) (lf 91266444771366) (lf 14765654218))) (node (node (lf 14161240211) (lf 7047274567) (lf 1080987063388209192) (lf 14161240211)) (node (lf 319523) (lf 2105583) (lf 122606687060006) (lf 319523)) (node (lf 1126004372998078618) (lf 3162451) (lf 666607516205088776) (lf 1126004372998078618)) (node (lf 1974481) (lf 1135012667535654928) (lf 91267250290726) (lf 1974481))) (node (node (lf 12282159239) (lf 70926084186217) (lf 8855401025763917086774) (lf 12282159239)) (node (lf 130854635823246) (lf 17249050849) (lf 122607895478328) (lf 130854635823246)) (node (lf 140750441922744) (lf 3211625) (lf 74774038937608) (lf 140750441922744)) (node (lf 9076798001593970114710) (lf 95667712540696) (lf 936846586813218866) (lf 9076798001593970114710))))) (node (node (node (node (lf 286725) (lf 66526963769369) (lf 113259898847256) (lf 101162049634360)) (node (lf 48929945329673) (lf 140753663541456) (lf 131954281152576) (lf 48929945329673)) (node (lf 4362461201) (lf 17248952513) (lf 14966128700) (lf 4362461201)) (node (lf 614467) (lf 3285391) (lf 6789149498030877360148) (lf 614467))) (node (node (lf 11208351879) (lf 15101305051) (lf 15033171996) (lf 972891875701358672)) (node (lf 12550627475) (lf 113643749955258445950812216) (lf 138554572243056) (lf 12550627475)) (node (lf 7852236821) (lf 3440927) (lf 122608835002438) (lf 7852236821)) (node (lf 14497218696) (lf 963853888912556048) (lf 81371645640724) (lf 14497218696))) (node (node (lf 1140973577) (lf 106390194929471083827036192) (lf 1080966172666970152) (lf 1140973577)) (node (lf 1826959) (lf 114852675792889672658288700) (lf 1004413777510744084) (lf 1826959)) (node (lf 8120639529) (lf 3293509) (lf 120953527591004) (lf 8120639529)) (node (lf 8781650092566125265038) (lf 138546786926608) (lf 7453313359374526644262) (lf 8781650092566125265038))) (node (node (lf 10182728842672787832836) (lf 1621361844068098088) (lf 100067235512366) (lf 10182728842672787832836)) (node (lf 12215181446) (lf 2056415) (lf 122606687518758) (lf 12215181446)) (node (lf 68723570860061) (lf 3211609) (lf 666607519426314248) (lf 68723570860061)) (node (lf 12470512453668770955282) (lf 16912449552) (lf 8117540261217354580006) (lf 12470512453668770955282)))) (node (node (node (lf 77978150488493595035746308) (lf 16711950553) (lf 136349643374616) (lf 101162855235640)) (node (lf 84628054252200188107210760) (lf 17181843664) (lf 119860592590926) (lf 84628054252200188107210760)) (node (lf 7583834153) (lf 3219847) (lf 111057050353732) (lf 7583834153)) (node (lf 178125514752004) (lf 3449251) (lf 7969741118750436147220) (lf 178125514752004))) (node (node (lf 22541666164743) (lf 1826911) (lf 1135043453861691420) (lf 118754504409176)) (node (lf 85837127663781805736280084) (lf 136905708208312) (lf 122608834625599) (lf 85837127663781805736280084)) (node (lf 93696104730989123407855638) (lf 3375413) (lf 122609103372362) (lf 93696104730989123407855638)) (node (lf 12175328513094792527882) (lf 2684583952) (lf 972858890620960788) (lf 12175328513094792527882))) (node (node (lf 10134659219) (lf 876647) (lf 1080977167783411752) (lf 10134659219)) (node (lf 6509830173) (lf 140754468946140) (lf 1004423673115541524) (lf 6509830173)) (node (lf 136902151184537) (lf 3162443) (lf 14966161512) (lf 136902151184537)) (node (lf 62127843434513) (lf 1116988373152940048) (lf 828753598149492774) (lf 62127843434513))) (node (node (lf 3691192343) (lf 1639378441600868458) (lf 136351119769646) (lf 3691192343)) (node (lf 7046897705) (lf 1958079) (lf 122607492366386) (lf 7046897705)) (node (lf 516151) (lf 3408225) (lf 747672312182259720) (lf 516151)) (node (lf 14363025554) (lf 1117015860944044048) (lf 91267250585638) (lf 14363025554)))) (node (node (node (lf 4630683653) (lf 67626072694811) (lf 327708) (lf 114356457701436)) (node (lf 119307280490633) (lf 8389599349) (lf 123159664394326) (lf 119307280490633)) (node (lf 12483739827) (lf 3424537) (lf 14966128708) (lf 12483739827)) (node (lf 14430101703) (lf 3391869) (lf 81367887331348) (lf 14430101703))) (node (node (lf 10268778631) (lf 778319) (lf 963865983540641832) (lf 10268778631)) (node (lf 86441664369572614215221262) (lf 16980599003) (lf 1004411577682149384) (lf 86441664369572614215221262)) (node (lf 9076653869361651925142) (lf 3359035) (lf 122609506025552) (lf 9076653869361651925142)) (node (lf 1712331) (lf 102258474024976) (lf 828753594659717158) (lf 1712331))) (node (node (lf 12013723795) (lf 13060808272824844697634) (lf 16643981352) (lf 12013723795)) (node (lf 12953329817) (lf 115457138689183988937637950) (lf 81371645861908) (lf 12953329817)) (node (lf 94905178124558541550665754) (lf 3211601) (lf 6124985639985762959368) (lf 94905178124558541550665754)) (node (lf 1712335) (lf 1080966172666970128) (lf 91266713354278) (lf 1712335))) (node (node (lf 12282175639) (lf 7449731119) (lf 9150666020136072118318) (lf 12282175639)) (node (lf 3154468903) (lf 8658034785) (lf 97864320278578) (lf 3154468903)) (node (lf 1564847) (lf 3539297) (lf 801715507442368520) (lf 1564847)) (node (lf 119311441748167) (lf 783709901133512728) (lf 6979813418) (lf 119311441748167)))) (node (node (node (lf 9597689991) (lf 53332555816989) (lf 1080969471201902620) (lf 7248609340)) (node (lf 7969714099905612644488) (lf 16577650871) (lf 138553095848026) (lf 7969714099905612644488)) (node (lf 7852236851) (lf 3440925) (lf 122608834904134) (lf 7852236851)) (node (lf 14564335753) (lf 3441023) (lf 81370840268820) (lf 14564335753))) (node (node (lf 5301739535) (lf 1827023) (lf 1008906378532012072) (lf 5301739535)) (node (lf 1826977) (lf 68727329366109) (lf 1004400583371014164) (lf 1826977)) (node (lf 3825655833) (lf 3178821) (lf 122609640243282) (lf 3825655833)) (node (lf 44535523139655) (lf 117653515862032) (lf 91267250077734) (lf 44535523139655))) (node (node (lf 14161436819) (lf 7047274535) (lf 1117015860944044072) (lf 14161436819)) (node (lf 352291) (lf 2105567) (lf 122606687125542) (lf 352291)) (node (lf 137451705688218) (lf 3227987) (lf 7305577260705321746440) (lf 137451705688218)) (node (lf 16175079633) (lf 13825064976) (lf 7969930279830390702118) (lf 16175079633))) (node (node (lf 14429905047) (lf 62129722695761) (lf 8855301948771138011194) (lf 14429905047)) (node (lf 1071961176664227982) (lf 17249050817) (lf 14965833788) (lf 1071961176664227982)) (node (lf 140750441922720) (lf 3178861) (lf 74773770567688) (lf 140750441922720)) (node (lf 1777753) (lf 8855220865286147522584) (lf 97864320352306) (lf 1777753))))))
set_option maxRecDepth 524288 in
private def p10466 : Prog := (q (q (ReplayFast.packedGroup 6 0x2fc0618289018e07b42a4828102fe14140af848b02c2120a063c2ed018e0b7c05f823b095205fc07e83eb091107b62538281050a14dc0db81ed0a5e085429f42cf899e135400682ed05ce031c16f80bf09820b3c07e828902fe0b14140848b08f2041c1f942d38442088c24d41b5847a08fc12f825d03690786135834a815702ac1a041b58a46192c27241b1847a08fc12f825d097a06a632584c482df08f411f825f04ba137c325850c82db08f411f84e70c96149a055c30f04c5012e103816c801b154c00681270a0d00761b18324801b1344006808100d900360da852b0a9e09a428b801d0a8a012c29d82150156154c14881e7001a00140d882d3031902ae134835f00120d441a281b100060632025c01d0a8a145c11e823b03e613d40f684d1002e012c0c68349062a019c0558506803b0bb416f823d047606ec29a8287084606a42128517073e078400e84b902de0cfc0c5416f8a9e06d42958269062205bc0df851f085700941be401d8a9e145c0da852b04d2061c11e823f002a063c19f831102de06fc28f864b09c6037400e800e8353153c0da852b047e06a41418492884708fc11d848f0472126c17682df0a6a0a1c21144258a7607cc0f684f509a204842a94423839612720dac23f047606d21f7c239047610ac24f821f09450fae084847287d308f411d81f2873f0e7c11d823d092a08e424b8545043e108a1cfc23d0472125c11f848d073e12640e581bb0a690e7e17682df05110d761ae834083db08f411d81ec8733014c03441ed80aa07b210ec21d08490e1e15d80a902bd0dce134839a829f035c0a782b084cb0e1c1324205840a0dca15cc2b9059902b614f80ac870b066401281a6868f0d1c0c5427387320e14139439d84d609c21cdc18d065a09c21ccc3470ca1014615f80508703044c085846a86eb09ac12b4205840a081c1f4437387d60eb410183ee830b09740c2433983ee190218fc2db05d20a2218dc21d05660bcc067838b02d60ce2185c0d702f50b2605082b502ad092e06d824a84f70dd4164405d828601720b6c205092d02b603f81fc811f034c1c0408981a6023a02ec06f0111016602e80590191022617b80d3040e0e02021c27b008605d2023c0a102da0334056831f06360c5c185804701110c8619080ae86a70d4c1b9439780fe07ea19cc375058d0c8e10881db83b60d82008c01100d1092e184824a81630c8c058432186420ce21cac09900d90c76111831c80f301e419d437980860de21c3c30f06810306060817f017202f41c34393817a05fa1c7c2dd01fd08a615b8229059d0e2e11182f303250e2617f864e81830b6416e815f018203f21c3c0fd05ca057a1c0c2470caa023a19ec30f070108ae11582fd067901d603a813884330aec10c432386460e6a1bdc02301c90cf606d833c86f309ec07e437586d20dba1b6c1dd051506060b8818086d70d1c193433d83b6092a19dc19703f5091602f811a835f0044035418f8306063a01ec26d007903ce06f80f2832708c41224185830a064a070c0dd01c105be0c381ae825b05bc09641e5831207920f1c18903c507a60c481e8816f0cf405b432186ea0c8218cc37506310c4e19d831286a70e241a94363871e0d8a1b4c399072d0cc61cc833086170e741854337873a0cda199c39d06650d9e1c3836886b30e2c1ac435187160d421aec39506cd0d5e1ca835684af0e4c12b400f8726003a194c39306b90b5e1cf82d684af0de412b432786f6095a05bc329016d0c9619380b686170c9405b400f8616003a18ec0cf046209141b78399063a02840578397056a0b1c1b6839d066e04840abc16d02ad07d611a81f4838308dc0e041ad830e06b20d8c187036106ae0c381aa83cf06240f342438462090a0efc23903bd060606d8180860b08f41b541c782e60c1207dc17701f5071611f81c482eb08fc0e3413982ea04e209dc1750275056e0b9815a82b305cc0ac41fd847a07f20fdc23d03f507e611e81f8826f05d409b417d82e205f20bdc17102f5092611c8248843308ec10c424b8472092a147c23d051d195e045865586e20c5e1c783168ca701f402080388ca3005c0c6427984f20a22327c0d702fd1936013864901c9192e01581988c9301040094377819e0ddc0578323867a0c8a123c231048d0e361c7838c83df017c0f7415d82e60572323c0230071191600880388c8708f411c82128c8301540f74305857205720afc17302bd09361788297058d03fe0bb80fe83bf077c182824c8c73069c31c81a483030c240c0456f8ade03b42c0436b80f207e21a3c36b068d0c5619d83148c7f0bfc167463d8612036c0bf438385fe05fa1bec23f047a06621b0c30906c100f601e80f286c308e406d824c83e7017c0f9412f82de04ba0c7c015031d0d3e1cc831c856305c40c042af85620b6c157434b850209c2196c34306570e2c1c142d3869e0e4c19f418b8306062a147c29f00fe07e2145c28b05ba0a3a028c26904e5013e028804f019103f60bb80fc85a30b4416c82d281f303e4196431187260d3a186c30d069506561c9832c800f001c001826b01e50026188836080030024000825d03290c3e187837c81f30e4c1bf407d82ee03e203dc393065501d603e807b002501ce03a8073002505fe0b8817e8c7700ac073463983ae066231bc283050a187a0c6c1830319) (ReplayFast.packedGroup 6 0xfe01f840f00c210341d2830307f209e408183fc807f00fc20882ff00c210341fc80a904f20ff2054c103074901861fc81110749010e0eb804280970c1c0be403f85e20af41fc82a107ea0e94066814702d205ac30281530c7a102c11180af015207fc0258403053e01fc19d80670182101c0c883fd007e073413b80608153014c20082f107ea0e940668241015e02140ff804b039a0a7c03f833b080d014e0b2805280f301e4006828505da0b7c0e4828d05ce02fc061850502be05fc0b040798a66144c04b8017031a0cfc0db852909d6144c006800f0306037c13682570a960a4c14884f307d214e2031c3fb00ca1062029c141022a0ad414b812b06660cdc031402981620b1a002c0a9000a07bc15d815c8013065c03c82e9038900160548218800700a40cc40018002000c11b82310a3200141aa81e8800b0c440c281b90a1d00060018515000600042888519046e08c413f81d306b60d9c0d540038002089400181e303160cfc002832903a900160e4833f06820c341ab8053000a14f4290854303ee07ac11b8235037a06cc2464005846e08c400240038002000c0ea8009068a062a001c001044a086c11b82350462000c02981e3035a19441a0835703a609fc29e85430a4207dc0f58227092d078e11a8231054a062c1ae8208835b08dc118818b06820d5c12a4003846e08cc118834d061a0d641a8833f03a6063413f8003035a078a12ac1d304fe14f4269854306721482112c54d046e08c40c5834106ae07a614181d283c7151c0dc852c83ab08cc11a829103c506ae1198231057e0892000c0010a35061611b823304d206aa029c237046a0612000c00109ae005c0c6823704620d041ab81d3050a1542000c0010a35001613f81d2800308dc1198235046215440ea84bb050a074c1aa8357061a0ca41a0818d000a0004292802500260154029854109ee0a540f441d5802a012411b823103aa0d5c1a0818c84a70bfc0be4251858209ba020c0fd0082039a021c1970085085e14d81fa840b085c10241df83be115a07fc0130c92008c07f424d81de03b42e2424981d203bc2ea4247865a062a121c61b01da174a059c0b309410846080810f08d9055e30580ed0b9502ce059840c82130fe422b820708a502d621a844902121152025c04b0422102a031c063016a055a037c06f008d022e0a4808a847f0b9416e82cc841b0cf41374079841a01e2117c05f03e101861798060842f0e042368107090d01660228058840b0f2c1ec810907c50206040820481770ac405d813881070454041412d80de04b210ac617050218520b0c16108fe058c20f412f825e0a14141862e82d30a5c208416182d2058420d4211840210220fac05500d104ae197812a8117081c04541e7852e0f9a045c2f300ca088c045404782c6011a0f2c0b902fd06fe17880cf015d059e32a8242815f05ac0b3408b8196090c1b8836f062e0d3c057808a82cf088c14b81bf0485020e041816701420c820e0c5af050216b206cc0d90381077e14b8458838308440ef41bf86e20dbc1c68369054e0b5412641b580ca105a047c07105e6023a09dc07f027501ae17b8297044601ac0b5827a83630194214419386ee064a052c2f708c5022603782f500ba0224142831907220292059c203093102461278270811b0244059808c815f02d4057408585e602120d4c3c3077603960e583c0805700ac07241a3840e0eaa0c3c331066905be038806f08f905b6252840d040e12820a7c297094d037607080dc825f189c140862881c30a1414185b081bb16ac14085a881b7008c010813a818b195c12340b781e215ba052c2990551027e2f780eb0b05021e132818c810b059418e408382ce0b22035c0cf071500f606f803c809f013c0354067853e0e5a031c299025d01860c983530381013612f80e08077036c1848248806b0c0c0a74033892612840e683e2805f025c273812709b900760db81a08037014c035401980c2025a007c25f04ba003c06e842b012e097c12e816d024e1402007c00f03fe00b412e825f018a0b7c05f82eb012e0184043809f02da0aac152840e801f025c12e825f02da05bc00a81a904b60944127822f0242063419f834906860ca418a8313065600741f48187001e01340f2806703ce028c00d826104e206d2007c25f04ba05b4090801d07d2061c0b78015031a0cfc194825100c6079c042825d04be05bc0b6812700c600640d48083045e096c1288015031a0cfc1948121003a0fa40c381e503ea0d9405b836306820c3c12c825304aa029410b800f05ae00bc15181b504fa099a00ec23d047e068a00cc015031a0cfc12982550032003c01d84e8803700d401980cd0036006400e81f4835308f411f84af0c9612b20d1c4f10c96136a0c3c23d047e1384325851c81bb08f411f84b70c9612ca063c131022d025e04b84d9012e068c00681b1018e0bb416f81b90376131c26184d5050e132c0c3826904fe085411e823f01ba0e8425e81bf035108561a38326834708f411d8291052613340f984be812f031c0dd821505be0bac1568097018e06ec11e823f070a068204bc097034606bc1be4215818e01b41ca81bb012a069a04bc0970c8507b606f8374818f0b9c16f82cb018e07b42aa854b058a142a0f6c1ed057e0b0c28441ed8a920b0428240c7859e003417682e705be)) (q (ReplayFast.packedGroup 6 0x8418180bb00d205f40bf807d027a02e404b811902b2037401180c308a9008e000803f01a612041f1816f008d0086008819f05160432008c039002200641578067003204f401c836d03b6191c0128021042e007c01681a1039206ec168807d005e025c09181c1011d006600c8153005a00e4010802300ce06041b68063033e075c0be80a305b6024402e804f01fe02240ab40638072019c00c815300220db41298181003e008c012802d034207fc0be80a305ba02440ba80ff00c60172033c36d00bd006602c802d0072008c00f80a10c7a0db403a813d003207240cf81bb00ce020416880e503be01f4091407580ea0b6c0be401980b2191401c80a1034207fc1b6863d003e008c09e807d01220064099811b070e01fa031c15f052e037c05f40198022007c0118059005a036c03082db05c60ba4166817501e6018c00c80dd011d03ce0af829701be17f4061811d0c31037e14b80f302ba05ac0df80df0b4502860aa80a080bb017404840a18072008c010813902860282072c6310c660614140808e810302040728108812f025c031c06301f201941d7810b082902fe05f862a818716a4076858c812f025c08880c281ff05240a380b381f20fea017c02f030602ca069c42907620744213407f842601fc0f881fc811b0234069816681770c0c14e80ba81430ba407f408981020444050405d80320224220845d00ba0fea07fc64501fe0812086c151040902460ad8090811303e40868089076a042c21841238486048c0c282c302bf057c082811107a1061631880ed0bd5060e08281110795057e1f9810308f1057621083b3039a10b20adc15b020a04441e7415b88ee040c1f840f3820a04441e481cb07990286058810301410396088816c812303cc231401983520064048408f88b6119422e808f07f500660d480e5003105463238652815709740554143863e01d2097c5d901da188a05dc14d017501c6101807081cf0bd407341238bce03b43164107819a11241de8107086904862e180ed0c0503de0978150815b091c138402b80c200ac05640ab8156062a073c2f705e212aa06fc41300ca10b2053c2fb051101e6237846908e2014c2334057814e01e402b815c81af06c420640cf804e039a064c3e707ca0f4c02983d4818b0f7c0e583e0810302040a140c3836200fa043c0f1010d028e0bd817d017a0e3a050c475040e0ffa014c0a3056600a204bc3a500ca0ec2027c19b033e07ea006c00d009d01e600680c8807b028415a8028805f0fe4229820308a100660e8844c801f028c067400d801e048427c800d05ce030c0af800f01ee031403c80c70aaa00bc0dc803c801f025c09384e901be08ec11e8019024607cc04b81270a12140c1488189001a003c0ad81ed067e035c25a818f09fd035e11d823d0032048c0f98097024e140c1488189001a13fc06b842b0a01056e1358508824704842778127097d03de07b84fd09f6049c04b41218242047c08e801909b1048609181210a15050e1d483a704020eb2091c019098103de04b81250246142a01ec53109da0a0407b803c8283050424840c585be0b9c10d82cb07de08e411d80c5043a109a062c23904760b4a038c071018905060e681cf094103960e780e48113050c04441138606044a000c00109910226103808882770bf4114413785ba0e4a097c2e905ba0aaa095c30104f1031606980c481af194412e836a816b076c116407781ae052c03b80b5026d00ee107803a822f0bfc0f281c6822705340be410f821a1172067c0cf043e064a086c3c1021610e2045c16b011503e61fb810b074502d616d82b08123113c0e6845c80e702f416e80fc807b0e7407c803c80b301640128039061601ca02fc0af016a017a02cc059004a00e431d814b00e7066c1458073012202d6088810f07b101ce145845500bf01cc1de4059804a00e402c80fb05ba193c02f40af88aa02461f1810d090d01ce089844880b718dc10a4059805602bc048819b05160674012837d007202d4039809b006a052c02d817f051602d40b882db05b20bfc0ad812b022e065c02c81f882571194223846300a6110208bc28b016a0d8409780f3022e0804222846100a610fa08bc43702160efa079c43b02160f1202dc05b022e05fc16c815e80bf02bc0cd828b012206740128039016a01cc07d837905d2066415581f902a2017c030404d85fe0ae2005c0f704d6013400580f2815f00940094091833a066c09580af01de03b409d85e30bca17242ef828102820a942c68017031a0d041a1830f06560244131413b815e03b4077813b0b9e17c40a081698b26049c2eb413b815e0a14076812b033a062c1a08343061e0cac1a5839d049e098c2df82a50b7502be095819b015e17b42f0828303160d0c195839d0b7902be0cd80e9015e18ac3048169012a04ea0b4c025007104ee2d481270c2902be074812b004a05a4057828303160d0c195839d027617d2057c025027602ba0b4c12b02d216c431a81270c3d05a6141818b06860cac1ce82750bee0b042fc412b825605a407480ed0c0e05042d281270c2105a609585db049a05042c48161824e17420a0c0250277025401c412b8c4a03b42ee4101842211ac0828486819b0334081810107b10336235810d079502fe07685e48163068c1f640af8c1a03b42e740a9807e1012030c29f0275) (q (ReplayFast.packedGroup 6 0x54001800b0002004403380c1001e00240038013000a044400c800d03ce013a00ac00b00ce011c007864f00ee0b74020400f8182011c063806080170db40078001003a005408282050c7a040c04483ed0022004c0058091002e04f40a98131076606fc0b1815f022e0f5a00ac2050c7a043c000800f0166007422a810b010e005c09e83af002a0f1c032801b00e20efc00f802d02c6013403a401f8002005c0a981f5073200aa00dc01d08aa042c1d7800f016601940088017039203841ca81a6802b003c05982050c7a0054087400f840a18f40008091003a0e24011801b08aa043c08583af02d6003c31b828100d5006e10280170296038c0054017803a005c081810b06da115200bc001004a005c22b815b00960f6a00bc017004a006c1b683b90c7a0c2c08783af011602ca00dc017003a0414066863d00960c2c1f683b301160eaa00bc025002e006c080808d07b9006e025825302bd005e1e3825307710056000808b012100061b6805f06da0002009c01301e2003a009c57d0006003c2b982810af2008400f400f8c22003c001802c801f005c0c683430656004c007862080270a2c02d8004801f06ec0db861d0c26014430f4009870602f411f80fc800f01b401f40018012001c002800102160072000c03500da030400080390026110a004c001082d001e00083bc800b0024007805f08aa0f8c2528147000a103400380d700620adc31f813b043612840b6805c800b129402f8429002a129c00d80c1000a12040428053094200dc23d401b88aa0f8c081801c802b0e2402f400f80be003c1c4805f001e10a4206801502c60134240400f893a017c21484a702d600a425082f30036009c007803501ad006e21484a700be006c002831a8053017c0148323000d00a610780b50075001e00d806d01ae001a013c0af000b0014004c00108a90016002840d07c60024115816d0066035c0368455002200c42b081030426010c00e4009894a129c17883e3000a103406881c900360024120824b005e089c214802909390026002840d094a12840458428800b12941f180270712128401980e7094e006c21480d502d6088c014803d093a120400481b30009002600480328003000402f403f83be001c01cc1b5007d00de0a581808013075c004402f82d618f421640098366002200ac1b100290006089800b01c603d400e80010256017a000c01d060600041d88417022209e42144001806a01b4008817901520074060800104a606040898065019600bc01b8559028a04fc21e4037806201242218459010a114a017c3d507a60f9c1f08223010500060bc8035015201940368011054204f40a6802f00020ef41ea83d301d6058c08a8129030e04b2000c065006200dc11882370002114c0ec844a805f04f403284b1005e00dc1de402f805e002a01bc065088601bc21e402f8ac6157401782810ac900be31d80ab0abd00960bc8106803b0db423683cb022210d200dc14f09490056036802c8027058c016400d823a0092005c01b0022005404d809d00b200dc0d0801303ae077402f814b006a0e240bf804705b20114006800a802b0054001801d01d2166c03181270c1d007600a80030b22173409285ee802b006c02c80ef01da00540ff802f0006173c2c382810b8a005c1b9801d0b8d00be00d807301da005401c802f0b1205842ee403981da0a0401c402f83fe01640d0802f007305a42f8402f805e00b4003858b0b0a0a94160825d04d60834131402f802e0dcc0db801f0b710056076801b002200bc039809d030a17a42c7812f0ca20a042dd85d3002a0d0a017c0ed01de173c00182810b0e171400b839b04d616da00dc01b005e03c407585da805f15fc076856c803700bc034805500ae158c01c801b00fd015e07680030aad0156017805500fa00e416080810ae9015601780ed0ca20d0c195807d03c215a2017c0f101d617542f680390b7a0b0408f826b0b82006c1398590805b16740c5859f0b420a041a1832b073a165a013c0d90646017a012c11f000d0056135832b04a100360b98056801703240818078800f001c2da800b0b65001e0038566801700542d340078b4e16cc2da828100161664003839c801716cc2da8281073609ac2cc400786fe065403d8007001603d41bd8594800701b4047809500e60264049800d005e000c3268027026a0154182863880070254017808f0126003404c8073004a06940168002805f023c04a8093001a0264067802f008e03dc07d402f812a0264047809300e60034016802e812b0c2c033408f811e05dc0b88204811f0bbc1708288809f17fc2fd8601050217cc13580ac802b0054140804f049e0e6a01cc039013d023611f80a6811302c41f84087810e0be4052408788ba0bd422f407d816e01f2034c06901e203b42b5408184d609ca03fc11f0aed01f62c080eb0bd901d6223843302160eda039c095002101a62bd80eb0ba9002e076800a80530884014406384920482027c015010d00ce019804f018901860be807302f5017617b808c809f07440a0404780fa04dc07d4019803210bc0b2841c807303b40788570805f06bc022800c805b069c0e181a4804b0184147822f070e0912011c47107ce042c2534021802e00542ad401f84d60e6a00cc16302d61212008c6470032191401c801f0022067c107820b0516) (ReplayFast.packedGroup 0 0x6da))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10466 : (runProg 5 (evenMask 217) (s10466,get4 s10466 0) p10466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h70 h82 h84 h88 h90 h100 h102 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u86 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84) u90 90)
  have u114 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u90 90)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u86 (R u82 (R u70 Z1108 70) 82) 86)
  have u94 := (R u86 (R u82 (R u70 Z1119 70) 82) 86)
  have u118 := (R u86 (R u82 (R u70 Z1121 70) 82) 86)
  have u98 := (R u114 (R u102 (R u100 Z1750 100) 102) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have good : Claims4 f s10466 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2248,(R (R Z4984 u42 42) u106 106),(R (R Z7632 u118 118) u122 122)⟩,⟨Z565,(R u24 Z2872 24),(R (R Z5690 u42 42) u106 106),Z565⟩,⟨(R u24 Z1187 24),(R u127 Z3295 127),(R Z6500 u94 94),(R u24 Z1187 24)⟩,⟨(R Z1657 u88 88),Z3811,(R (R Z6881 u116 116) u118 118),(R Z1657 u88 88)⟩⟩,⟨⟨(R u65 Z116 65),Z2358,(R Z5169 u78 78),(R (R (R Z7731 u94 94) u116 116) u122 122)⟩,⟨(R u15 Z621 15),Z3071,(R (R Z5847 u42 42) u106 106),(R u15 Z621 15)⟩,⟨(R u26 Z1298 26),Z3456,(R Z6595 u118 118),(R u26 Z1298 26)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u116 116),Z4637,(R (R Z7126 u94 94) u118 118),(R (R u100 (R Z1865 u98 98) 100) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z2454,(R Z5244 u84 84),(R u79 Z343 79)⟩,⟨(R u79 Z748 79),Z3195,(R Z6128 u94 94),(R u79 Z748 79)⟩,⟨(R u26 Z1398 26),Z3633,(R Z6671 u122 122),(R u26 Z1398 26)⟩,⟨Z2002,(R (R Z4780 u72 72) u84 84),(R Z7329 u116 116),Z2002⟩⟩,⟨⟨Z459,Z2654,(R Z5309 u84 84),Z459⟩,⟨Z940,(R u127 Z3252 127),Z6272,Z940⟩,⟨(R u26 Z1501 26),Z3703,Z6743,(R u26 Z1501 26)⟩,⟨Z2096,(R (R (R Z4885 u42 42) u72 72) u106 106),(R Z7380 u116 116),Z2096⟩⟩⟩,⟨⟨⟨(R u1 Z7 1),(R (R Z2263 u36 36) u42 42),(R (R Z5036 u42 42) u106 106),(R Z7670 u116 116)⟩,⟨Z586,(R (R (R Z2907 u88 88) u116 116) u118 118),Z5746,Z586⟩,⟨(R u24 Z1191 24),(R u127 Z3300 127),(R (R Z6528 u94 94) u118 118),(R u24 Z1191 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3830,(R Z7058 u98 98),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z127 65),Z2377,(R (R (R Z5175 u42 42) u78 78) u106 106),(R Z7825 u118 118)⟩,⟨(R u79 Z660 79),Z3096,Z5867,(R u79 Z660 79)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z3467,Z6616,(R u26 (R Z1309 u18 18) 26)⟩,⟨Z1886,(R Z4747 u72 72),(R Z7155 u116 116),Z1886⟩⟩,⟨⟨(R u24 Z372 24),Z2503,(R (R (R Z5261 u42 42) u84 84) u106 106),(R u24 Z372 24)⟩,⟨(R u79 Z757 79),Z3203,Z6143,(R u79 Z757 79)⟩,⟨(R u26 Z1410 26),Z3641,(R Z6696 u118 118),(R u26 Z1410 26)⟩,⟨Z2030,(R Z4805 u72 72),Z7336,Z2030⟩⟩,⟨⟨(R (R (R Z506 u66 66) u78 78) u90 90),(R u49 Z2706 49),(R (R Z5447 u42 42) u106 106),(R (R (R Z506 u66 66) u78 78) u90 90)⟩,⟨(R u24 Z975 24),(R u127 Z3257 127),(R (R Z6308 u85 85) u94 94),(R u24 Z975 24)⟩,⟨(R u26 Z1512 26),Z3746,(R Z6764 u85 85),(R u26 Z1512 26)⟩,⟨Z2109,(R Z4890 u72 72),(R Z7390 u118 118),Z2109⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z2286 100),(R (R Z5041 u42 42) u106 106),(R (R (R Z7694 u94 94) u98 98) u116 116)⟩,⟨Z591,(R u49 Z2920 49),(R (R Z5819 u42 42) u106 106),Z591⟩,⟨(R u24 Z1201 24),Z3324,(R Z6555 u98 98),(R u24 Z1201 24)⟩,⟨Z1765,Z3863,(R Z7065 u116 116),Z1765⟩⟩,⟨⟨Z158,(R u63 (R u15 Z2411 15) 63),(R Z5209 u84 84),(R (R Z7847 u116 116) u122 122)⟩,⟨(R Z695 u6 6),(R (R Z3123 u116 116) u122 122),Z5959,(R Z695 u6 6)⟩,⟨Z1369,Z3564,(R Z6628 u122 122),Z1369⟩,⟨(R Z1896 u38 38),(R (R (R (R Z4761 u42 42) u72 72) u78 78) u106 106),(R (R Z7170 u116 116) u118 118),(R Z1896 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),(R u49 Z2515 49),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u65 Z437 65)⟩,⟨(R u15 Z763 15),(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z6160 u116 116),(R u15 Z763 15)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3665,(R (R Z6707 u116 116) u122 122),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2050,(R Z4812 u72 72),(R (R Z7343 u94 94) u98 98),Z2050⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R Z5493 u42 42) u106 106),(R u15 Z519 15)⟩,⟨(R u24 Z989 24),(R u63 Z3265 63),Z6416,(R u24 Z989 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3760,(R Z6778 u122 122),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2134 u97 97) u106 106) u121 121),(R Z4901 u72 72),(R (R Z7397 u118 118) u122 122),(R (R (R Z2134 u97 97) u106 106) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2347,(R (R Z5070 u78 78) u84 84),(R (R Z7717 u94 94) u122 122)⟩,⟨Z607,(R u63 Z3025 63),(R (R Z5840 u42 42) u106 106),Z607⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z3437,(R (R Z6563 u98 98) u118 118),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨(R (R Z1817 u97 97) u115 115),Z3875,(R (R Z7081 u85 85) u122 122),(R (R Z1817 u97 97) u115 115)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),(R u127 (R u79 Z2437 79) 127),(R Z5218 u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨(R u79 Z742 79),(R u127 Z3154 127),(R Z6020 u116 116),(R u79 Z742 79)⟩,⟨Z1392,Z3595,Z6660,Z1392⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z4773 u72 72) u84 84),(R Z7299 u85 85),(R u102 (R u70 Z1959 70) 102)⟩⟩,⟨⟨(R u65 Z447 65),(R u49 Z2595 49),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u65 Z447 65)⟩,⟨(R u79 Z791 79),(R u127 Z3248 127),(R Z6168 u122 122),(R u79 Z791 79)⟩,⟨(R (R Z1494 u85 85) u94 94),Z3691,Z6736,(R (R Z1494 u85 85) u94 94)⟩,⟨(R u100 Z2061 100),(R (R (R Z4852 u42 42) u72 72) u106 106),(R Z7357 u98 98),(R u100 Z2061 100)⟩⟩,⟨⟨(R u79 Z545 79),(R u127 Z2841 127),Z5507,(R u79 Z545 79)⟩,⟨(R (R Z1176 u85 85) u88 88),(R u63 Z3272 63),(R Z6448 u122 122),(R (R Z1176 u85 85) u88 88)⟩,⟨Z1606,Z3765,(R (R Z6829 u94 94) u98 98),Z1606⟩,⟨Z2238,(R (R (R Z4930 u42 42) u84 84) u106 106),(R (R (R Z7487 u85 85) u116 116) u122 122),Z2238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z2249,(R (R Z4995 u42 42) u106 106),(R (R Z7640 u94 94) u116 116)⟩,⟨Z567,(R u24 Z2875 24),Z5706,Z567⟩,⟨(R u24 Z1188 24),(R u127 Z3297 127),(R Z6512 u94 94),(R u24 Z1188 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3813,(R (R Z6882 u116 116) u122 122),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z117 65),Z2364,(R (R (R Z5172 u42 42) u78 78) u106 106),(R (R Z7760 u98 98) u116 116)⟩,⟨(R u15 Z622 15),Z3082,(R (R Z5849 u42 42) u106 106),(R u15 Z622 15)⟩,⟨(R u26 Z1300 26),Z3458,(R Z6596 u118 118),(R u26 Z1300 26)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R Z4734 u72 72) u84 84),(R (R Z7127 u94 94) u122 122),(R (R u100 (R Z1867 u98 98) 100) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z2477,(R (R (R Z5251 u42 42) u84 84) u106 106),(R u79 Z346 79)⟩,⟨(R u79 Z750 79),Z3196,(R Z6132 u98 98),(R u79 Z750 79)⟩,⟨Z1404,Z3635,(R Z6683 u118 118),Z1404⟩,⟨Z2010,(R (R Z4781 u72 72) u84 84),(R Z7332 u94 94),Z2010⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z2668 u36 36) u50 50),(R Z5310 u84 84),(R u26 Z462 26)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R u127 Z3253 127),(R Z6284 u116 116),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨(R u26 Z1506 26),Z3719,(R Z6745 u116 116),(R u26 Z1506 26)⟩,⟨(R Z2104 u42 42),(R (R (R Z4886 u42 42) u72 72) u106 106),(R Z7381 u118 118),(R Z2104 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z8 1),(R u100 Z2276 100),(R (R Z5038 u42 42) u106 106),(R Z7679 u116 116)⟩,⟨Z588,(R (R (R Z2908 u88 88) u116 116) u118 118),Z5751,Z588⟩,⟨(R u24 Z1192 24),Z3317,(R (R Z6532 u94 94) u122 122),(R u24 Z1192 24)⟩,⟨(R (R (R (R Z1733 u36 36) u38 38) u42 42) u50 50),Z3854,Z7059,(R (R (R (R Z1733 u36 36) u38 38) u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z130 65),(R u102 Z2388 102),(R (R (R Z5177 u42 42) u78 78) u106 106),(R (R Z7831 u116 116) u122 122)⟩,⟨Z690,(R (R Z3118 u116 116) u122 122),Z5870,Z690⟩,⟨(R u26 (R Z1310 u18 18) 26),Z3498,(R Z6620 u116 116),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R Z1892 u38 38),(R Z4748 u72 72),(R Z7156 u118 118),(R Z1892 u38 38)⟩⟩,⟨⟨(R u1 Z414 1),Z2504,(R (R (R Z5285 u42 42) u84 84) u106 106),(R u1 Z414 1)⟩,⟨(R u15 Z759 15),(R (R Z3224 u118 118) u122 122),Z6144,(R u15 Z759 15)⟩,⟨Z1426,Z3642,(R Z6700 u122 122),Z1426⟩,⟨Z2038,(R (R (R Z4806 u42 42) u72 72) u106 106),Z7338,Z2038⟩⟩,⟨⟨(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R u49 Z2707 49),(R (R Z5457 u42 42) u106 106),(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R u24 Z976 24),(R u127 Z3258 127),(R Z6336 u85 85),(R u24 Z976 24)⟩,⟨(R u26 Z1519 26),Z3756,(R Z6768 u94 94),(R u26 Z1519 26)⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),(R Z4892 u72 72),(R Z7391 u122 122),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z2291 u106 106),Z5051,(R (R Z7709 u94 94) u116 116)⟩,⟨Z603,(R u49 Z2921 49),(R (R Z5820 u42 42) u106 106),Z603⟩,⟨(R u24 Z1202 24),Z3359,(R Z6556 u98 98),(R u24 Z1202 24)⟩,⟨(R Z1786 u36 36),Z3866,(R Z7066 u118 118),(R Z1786 u36 36)⟩⟩,⟨⟨(R Z165 u36 36),(R u63 (R u15 Z2417 15) 63),(R Z5210 u84 84),(R (R Z7848 u118 118) u122 122)⟩,⟨(R u15 Z727 15),(R u63 Z3127 63),Z5968,(R u15 Z727 15)⟩,⟨Z1371,Z3572,Z6640,Z1371⟩,⟨(R u102 Z1899 102),(R (R Z4765 u72 72) u78 78),(R (R Z7171 u116 116) u122 122),(R u102 Z1899 102)⟩⟩,⟨⟨(R u65 Z440 65),(R u49 Z2516 49),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u65 Z440 65)⟩,⟨(R u15 Z765 15),(R (R (R Z3229 u94 94) u118 118) u122 122),(R Z6163 u118 118),(R u15 Z765 15)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3684,(R (R Z6708 u116 116) u122 122),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z4831 u42 42) u72 72) u106 106),(R Z7348 u94 94),(R (R Z2051 u36 36) u38 38)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z2778 u22 22) u38 38) u50 50),Z5502,(R u79 Z539 79)⟩,⟨(R Z1046 u22 22),(R u63 Z3267 63),Z6436,(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3761,(R (R Z6782 u85 85) u94 94),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z4902 u72 72),(R (R Z7422 u85 85) u122 122),(R (R Z2135 u97 97) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2348,(R Z5135 u78 78),(R (R Z7724 u94 94) u116 116)⟩,⟨Z608,(R u127 Z3050 127),(R (R Z5843 u42 42) u106 106),Z608⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z3451,(R (R Z6567 u98 98) u122 122),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨(R u100 Z1851 100),Z3879,(R Z7115 u116 116),(R u100 Z1851 100)⟩⟩,⟨⟨(R u1 Z206 1),(R u127 (R u79 Z2443 79) 127),(R Z5220 u84 84),(R u1 Z206 1)⟩,⟨(R u79 Z743 79),(R u127 Z3166 127),(R Z6027 u122 122),(R u79 Z743 79)⟩,⟨Z1393,Z3613,(R Z6664 u116 116),Z1393⟩,⟨(R u102 (R u70 Z1965 70) 102),(R (R Z4776 u72 72) u84 84),(R Z7302 u85 85),(R u102 (R u70 Z1965 70) 102)⟩⟩,⟨⟨(R u65 Z449 65),(R u49 Z2596 49),(R Z5300 u84 84),(R u65 Z449 65)⟩,⟨(R u79 Z794 79),(R u127 Z3249 127),Z6244,(R u79 Z794 79)⟩,⟨(R (R Z1495 u85 85) u94 94),Z3692,(R Z6737 u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z4857 u72 72),(R (R Z7359 u98 98) u116 116),(R u102 (R u100 Z2067 100) 102)⟩⟩,⟨⟨(R u79 Z550 79),(R u127 Z2852 127),(R (R Z5635 u42 42) u106 106),(R u79 Z550 79)⟩,⟨(R (R Z1177 u85 85) u88 88),(R u127 Z3292 127),(R Z6452 u94 94),(R (R Z1177 u85 85) u88 88)⟩,⟨(R (R Z1653 u88 88) u94 94),Z3773,(R (R Z6836 u94 94) u116 116),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2240,(R Z4934 u84 84),(R (R Z7596 u98 98) u122 122),Z2240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2252,(R (R Z5005 u42 42) u106 106),(R (R Z7642 u94 94) u122 122)⟩,⟨Z576,(R u24 Z2878 24),Z5707,Z576⟩,⟨(R u24 Z1189 24),(R u127 Z3298 127),(R Z6520 u94 94),(R u24 Z1189 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3816,(R Z7053 u85 85),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z2369 u38 38) u42 42),(R (R (R Z5173 u42 42) u78 78) u106 106),(R (R (R Z7767 u98 98) u116 116) u122 122)⟩,⟨(R u15 Z633 15),Z3085,(R (R Z5850 u42 42) u106 106),(R u15 Z633 15)⟩,⟨(R u26 Z1304 26),Z3460,(R Z6599 u122 122),(R u26 Z1304 26)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R (R Z4744 u42 42) u72 72) u106 106),(R (R Z7134 u98 98) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z2478,(R Z5254 u84 84),(R (R Z349 u69 69) u72 72)⟩,⟨(R u79 Z753 79),Z3197,Z6136,(R u79 Z753 79)⟩,⟨(R u26 Z1408 26),Z3637,(R Z6692 u116 116),(R u26 Z1408 26)⟩,⟨Z2024,(R (R Z4782 u72 72) u84 84),(R Z7333 u98 98),Z2024⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z2670 u36 36) u50 50),(R Z5311 u84 84),(R u26 Z471 26)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R u127 Z3254 127),(R Z6288 u118 118),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨(R u26 Z1507 26),Z3724,(R Z6746 u118 118),(R u26 Z1507 26)⟩,⟨(R Z2107 u42 42),(R (R (R Z4887 u42 42) u72 72) u106 106),(R Z7382 u122 122),(R Z2107 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u100 Z2277 100),(R (R Z5039 u42 42) u106 106),(R (R Z7685 u116 116) u118 118)⟩,⟨Z589,(R (R Z2910 u88 88) u116 116),(R (R Z5817 u42 42) u106 106),Z589⟩,⟨(R u24 Z1199 24),Z3318,(R Z6536 u98 98),(R u24 Z1199 24)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z3860,Z7061,(R (R (R Z1734 u36 36) u38 38) u42 42)⟩⟩,⟨⟨Z141,(R (R Z2397 u78 78) u106 106),(R Z5187 u78 78),(R Z7843 u116 116)⟩,⟨(R Z692 u6 6),(R (R Z3119 u116 116) u122 122),Z5890,(R Z692 u6 6)⟩,⟨Z1362,Z3517,(R Z6623 u118 118),Z1362⟩,⟨(R Z1893 u38 38),(R Z4749 u72 72),(R Z7164 u116 116),(R Z1893 u38 38)⟩⟩,⟨⟨(R u1 Z415 1),Z2505,(R Z5288 u84 84),(R u1 Z415 1)⟩,⟨(R u15 Z760 15),(R (R (R Z3225 u94 94) u118 118) u122 122),Z6148,(R u15 Z760 15)⟩,⟨Z1427,Z3645,(R (R Z6703 u116 116) u118 118),Z1427⟩,⟨Z2039,(R Z4809 u72 72),(R Z7340 u116 116),Z2039⟩⟩,⟨⟨(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106),(R u49 Z2719 49),(R (R Z5491 u42 42) u106 106),(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R u24 Z977 24),(R u127 Z3260 127),(R (R Z6348 u85 85) u122 122),(R u24 Z977 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3758,(R Z6769 u98 98),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z4898 u72 72),(R (R Z7395 u116 116) u118 118),(R (R Z2131 u97 97) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2300,(R (R Z5058 u78 78) u84 84),(R (R Z7715 u94 94) u116 116)⟩,⟨Z605,(R u49 Z2932 49),(R (R Z5838 u42 42) u106 106),Z605⟩,⟨(R u26 Z1236 26),Z3420,(R (R Z6559 u98 98) u116 116),(R u26 Z1236 26)⟩,⟨(R Z1788 u36 36),Z3868,(R Z7067 u122 122),(R Z1788 u36 36)⟩⟩,⟨⟨(R Z167 u36 36),(R u63 (R u15 Z2420 15) 63),(R (R (R Z5215 u42 42) u84 84) u106 106),(R (R (R Z7852 u116 116) u118 118) u122 122)⟩,⟨(R u15 Z731 15),(R u63 Z3128 63),(R Z5988 u94 94),(R u15 Z731 15)⟩,⟨Z1376,Z3574,(R Z6644 u116 116),Z1376⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z4771 u72 72) u84 84),(R (R Z7172 u118 118) u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u65 Z441 65),(R u49 Z2517 49),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u65 Z441 65)⟩,⟨(R u15 Z767 15),(R u63 Z3237 63),(R Z6164 u118 118),(R u15 Z767 15)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3689,(R (R Z6712 u118 118) u122 122),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z4842 u42 42) u72 72) u106 106),(R (R Z7350 u94 94) u116 116),(R (R Z2052 u36 36) u38 38)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z2779 u22 22) u38 38) u50 50),Z5503,(R u79 Z543 79)⟩,⟨Z1129,(R u63 Z3269 63),(R Z6440 u116 116),Z1129⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3763,(R (R Z6790 u85 85) u116 116),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2214,(R (R (R Z4914 u42 42) u78 78) u106 106),(R (R Z7431 u85 85) u116 116),Z2214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2351,(R Z5136 u78 78),(R (R Z7727 u94 94) u116 116)⟩,⟨Z611,(R u127 Z3051 127),(R (R Z5844 u42 42) u106 106),Z611⟩,⟨(R u26 Z1294 26),Z3452,Z6580,(R u26 Z1294 26)⟩,⟨(R u100 Z1853 100),Z3881,(R (R Z7118 u94 94) u98 98),(R u100 Z1853 100)⟩⟩,⟨⟨(R u1 Z213 1),(R u127 (R u79 Z2446 79) 127),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u1 Z213 1)⟩,⟨(R u79 Z744 79),Z3177,Z6108,(R u79 Z744 79)⟩,⟨Z1394,Z3620,(R Z6667 u118 118),Z1394⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R (R (R Z4777 u42 42) u72 72) u84 84) u106 106),(R (R Z7304 u85 85) u116 116),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R u49 Z2597 49),(R Z5307 u84 84),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u127 Z3250 127),(R Z6252 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1496 u94 94),Z3697,(R Z6738 u98 98),(R Z1496 u94 94)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z4858 u72 72),(R (R Z7361 u98 98) u122 122),(R u102 (R u100 Z2068 100) 102)⟩⟩,⟨⟨(R u79 Z555 79),Z2870,Z5640,(R u79 Z555 79)⟩,⟨(R (R Z1179 u85 85) u88 88),(R u127 Z3293 127),(R Z6492 u122 122),(R (R Z1179 u85 85) u88 88)⟩,⟨(R (R Z1654 u88 88) u94 94),Z3794,(R (R Z6837 u94 94) u118 118),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2241,(R (R Z4959 u42 42) u106 106),(R Z7617 u122 122),Z2241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2261,(R (R Z5029 u42 42) u106 106),(R (R Z7649 u98 98) u116 116)⟩,⟨Z580,(R (R Z2906 u116 116) u118 118),(R (R Z5735 u42 42) u106 106),Z580⟩,⟨(R u24 Z1190 24),(R u127 Z3299 127),(R (R Z6524 u94 94) u116 116),(R u24 Z1190 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3823,Z7056,(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z126 65),(R u102 Z2376 102),(R (R (R Z5174 u42 42) u78 78) u106 106),(R Z7824 u116 116)⟩,⟨(R u79 Z656 79),Z3094,(R (R Z5851 u42 42) u106 106),(R u79 Z656 79)⟩,⟨(R u26 Z1307 26),Z3463,(R Z6600 u122 122),(R u26 Z1307 26)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u116 116),(R Z4745 u72 72),(R (R Z7136 u98 98) u122 122),(R (R u100 (R Z1870 u98 98) 100) u116 116)⟩⟩,⟨⟨(R u24 Z359 24),Z2479,(R Z5255 u84 84),(R u24 Z359 24)⟩,⟨(R u79 Z755 79),Z3200,Z6140,(R u79 Z755 79)⟩,⟨(R u26 Z1409 26),Z3639,(R Z6695 u118 118),(R u26 Z1409 26)⟩,⟨Z2028,(R (R Z4783 u72 72) u84 84),Z7335,Z2028⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z2673 u36 36) u50 50),(R (R Z5436 u42 42) u106 106),(R Z481 u42 42)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R u127 Z3255 127),(R Z6292 u122 122),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,⟨Z1510,Z3726,(R Z6747 u122 122),Z1510⟩,⟨(R Z2108 u42 42),(R (R (R Z4888 u42 42) u72 72) u106 106),Z7388,(R Z2108 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u100 Z2285 100),(R (R Z5040 u42 42) u106 106),(R (R Z7686 u116 116) u122 122)⟩,⟨Z590,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z5818 u42 42) u106 106),Z590⟩,⟨(R u24 Z1200 24),Z3320,(R Z6539 u98 98),(R u24 Z1200 24)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z3861,Z7063,(R (R (R Z1735 u36 36) u38 38) u50 50)⟩⟩,⟨⟨Z149,Z2401,(R Z5192 u78 78),(R (R Z7846 u116 116) u118 118)⟩,⟨Z694,(R (R Z3121 u116 116) u122 122),Z5918,Z694⟩,⟨Z1364,Z3563,(R Z6624 u118 118),Z1364⟩,⟨(R Z1894 u38 38),(R (R (R Z4751 u72 72) u78 78) u84 84),(R Z7165 u118 118),(R Z1894 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),(R u49 Z2514 49),(R Z5289 u84 84),(R u65 Z434 65)⟩,⟨(R u15 Z762 15),(R (R Z3227 u94 94) u118 118),Z6156,(R u15 Z762 15)⟩,⟨Z1439,Z3661,(R (R Z6704 u116 116) u118 118),Z1439⟩,⟨Z2040,(R Z4811 u72 72),(R Z7341 u118 118),Z2040⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z2775 u22 22) u50 50),(R (R Z5492 u42 42) u106 106),(R u15 Z518 15)⟩,⟨(R u24 Z988 24),(R u127 Z3261 127),(R Z6408 u94 94),(R u24 Z988 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3759,(R Z6777 u118 118),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2133 u97 97) u106 106) u121 121),(R Z4899 u72 72),(R (R Z7396 u116 116) u122 122),(R (R (R Z2133 u97 97) u106 106) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2314,(R (R (R (R Z5066 u42 42) u78 78) u84 84) u106 106),(R (R Z7716 u94 94) u118 118)⟩,⟨Z606,(R u26 Z2978 26),(R (R Z5839 u42 42) u106 106),Z606⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z3434,(R (R Z6560 u98 98) u116 116),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨(R u100 Z1796 100),Z3874,(R (R Z7071 u85 85) u94 94),(R u100 Z1796 100)⟩⟩,⟨⟨(R u100 Z176 100),(R u63 (R u15 Z2421 15) 63),(R Z5216 u84 84),(R u100 Z176 100)⟩,⟨(R u15 Z741 15),(R u127 Z3153 127),Z5996,(R u15 Z741 15)⟩,⟨Z1390,Z3589,(R Z6648 u118 118),Z1390⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z4772 u72 72) u84 84),(R Z7295 u85 85),(R u102 (R u70 Z1954 70) 102)⟩⟩,⟨⟨(R u65 Z446 65),(R (R u49 Z2524 49) u50 50),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u65 Z446 65)⟩,⟨(R u79 Z790 79),(R u63 Z3247 63),(R Z6167 u122 122),(R u79 Z790 79)⟩,⟨Z1470,Z3690,Z6732,Z1470⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z4846 u72 72),(R (R Z7351 u94 94) u118 118),(R u102 (R u100 Z2057 100) 102)⟩⟩,⟨⟨(R u79 Z544 79),(R u63 Z2826 63),Z5506,(R u79 Z544 79)⟩,⟨(R u24 Z1130 24),(R u63 Z3270 63),(R Z6447 u122 122),(R u24 Z1130 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3764,(R Z6815 u116 116),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2217,(R Z4922 u84 84),(R (R (R Z7441 u85 85) u94 94) u116 116),Z2217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2352,(R Z5145 u78 78),(R (R (R Z7730 u94 94) u116 116) u118 118)⟩,⟨Z613,(R u127 Z3063 127),(R (R Z5846 u42 42) u106 106),Z613⟩,⟨(R u26 Z1295 26),Z3454,(R Z6592 u116 116),(R u26 Z1295 26)⟩,⟨(R u100 Z1862 100),Z3883,(R (R Z7125 u94 94) u116 116),(R u100 Z1862 100)⟩⟩,⟨⟨(R u15 Z309 15),(R u127 (R u79 Z2447 79) 127),(R Z5243 u84 84),(R u15 Z309 15)⟩,⟨(R u79 Z746 79),Z3194,Z6120,(R u79 Z746 79)⟩,⟨(R u26 Z1397 26),Z3632,(R Z6668 u118 118),(R u26 Z1397 26)⟩,⟨Z1978,(R (R Z4778 u72 72) u84 84),(R (R Z7306 u85 85) u122 122),Z1978⟩⟩,⟨⟨(R u65 Z452 65),(R u49 Z2598 49),(R Z5308 u84 84),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3251 127),(R Z6256 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1497 u85 85) u94 94),Z3701,Z6739,(R (R Z1497 u85 85) u94 94)⟩,⟨(R u100 Z2073 100),(R (R (R Z4876 u42 42) u72 72) u106 106),Z7378,(R u100 Z2073 100)⟩⟩,⟨⟨(R u79 Z557 79),Z2871,Z5660,(R u79 Z557 79)⟩,⟨(R Z1180 u88 88),(R u127 Z3294 127),(R (R Z6496 u94 94) u98 98),(R Z1180 u88 88)⟩,⟨(R (R Z1656 u88 88) u94 94),Z3810,(R (R Z6845 u98 98) u116 116),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2242,Z4963,(R (R Z7631 u116 116) u122 122),Z2242⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10466 ok10466)
