import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s34332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 846758098370002964) (lf 57349)) (node (lf 10805813393) (lf 1008885487810969616) (lf 1062970465587003472) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 954868685796278318) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927727) (lf 122607492595762) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 990883183661187110) (lf 9887580933094851559428)) (node (lf 1941645) (lf 783709901133512728) (lf 1941645) (lf 1941645)) (node (lf 8929206032956583854226) (lf 8855365002464456196160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130803) (lf 1099000917913403462) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 107212853018652) (lf 846774592386596914) (lf 7748434236364146507923)) (node (lf 1098981675520901268) (lf 819740897712603164) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1567320846287716380) (lf 9298276025712291807322) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139104664395965) (lf 6789203534629336137736) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 981891934036115520) (lf 891816085010546748) (lf 12550627475)) (node (lf 16980123837) (lf 1008901980485435432) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 860290892853379092) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 846753700323491852) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 8707754996888236507156) (lf 1409359877)) (node (lf 56628540153895) (lf 8855256889685120040976) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906463885) (lf 1135023666007867438) (lf 15906463885) (lf 15906463885)) (node (lf 7584194665) (lf 122607895248952) (lf 7584194665) (lf 7584194665))) (node (node (lf 3154255887) (lf 3219847) (lf 9003056034351061729318) (lf 3154255887)) (node (lf 4362461225) (lf 9150368770466037219352) (lf 4362461225) (lf 4362461225)) (node (lf 65426915254343) (lf 9150593972437638709312) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 127558314950736) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295474325) (lf 105557411561507) (lf 1062947375842721842) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 8264925057125391384604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 846751500964691976) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 846751502105542664) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 131955623329859) (lf 1044938474622943292) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 1008908577555300392) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 1062972117538930708) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 945832893065330700) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8560280123490093989908) (lf 13355835527)) (node (lf 1035927981531652230) (lf 8265069165716397735952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644899552838074382) (lf 8855301946572114755638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 122608163684412) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 107212047712272) (lf 846770194340085802) (lf 9346855575561)) (node (lf 11289920815357227327522) (lf 8043645190834743672856) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332287348761) (lf 8855419053356566134862) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315186360) (lf 129755190755416) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253401) (lf 138551552344104) (lf 8117414170323392626744) (lf 1253401)) (node (lf 136902151184567) (lf 8265006121918684200988) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095471648) (lf 860278797688422412) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 6789068428839538032652) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 1117024662070427760) (lf 111056580591684) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1117005965339246632) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 1004423674323501094) (lf 8255283307) (lf 8255283307)) (node (lf 3195179) (lf 747678906567671828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1812045835) (lf 3195235) (lf 9002812839971183280166) (lf 1812045835)) (node (lf 12550791339) (lf 8855446040869469945872) (lf 12550791339) (lf 12550791339)) (node (lf 50033618214931) (lf 9298023806540972556346) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 122610311200836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 878297595049787416) (lf 1062942977796276266) (lf 1204243)) (node (lf 1548467) (lf 8043744270026546003992) (lf 1548467) (lf 1548467)) (node (lf 138003542139091) (lf 1117015867118256224) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 6936606350433440595976) (lf 2072701) (lf 2072701))) (node (node (lf 101715631349897) (lf 1008913531129298998) (lf 101160975990840) (lf 101715631349897)) (node (lf 9224227824150620029098) (lf 9150548916650155622428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 122604942458892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 765688907835981836) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826967) (lf 6862891436130552741904) (lf 1062958370959065158) (lf 1826967)) (node (lf 13893165191) (lf 1080987063388209192) (lf 13893165191) (lf 13893165191)) (node (lf 13429788193594314408036) (lf 105014769680426) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 801722102096216084) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 7748479269057321205780) (lf 548869)) (node (lf 12953329817) (lf 6715398548333900709904) (lf 1044950569250914386) (lf 12953329817)) (node (lf 15772278987) (lf 8855301942174068244526) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 860290895269298232) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206980094371930116) (lf 3195253) (lf 909818390100131878) (lf 1206980094371930116)) (node (lf 3154468903) (lf 116558433419288) (lf 3154468903) (lf 3154468903)) (node (lf 134704470319253) (lf 981901279884951616) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 111063492919370) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243008891927830546) (lf 116561320050716) (lf 97861904138290) (lf 1243008891927830546)) (node (lf 65424767508531) (lf 116558701854748) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890977949) (lf 105014501302310) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 9002812823478508863496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 1135014321366990912) (lf 990895278289092668) (lf 14698373275)) (node (lf 1548445) (lf 837769590141796392) (lf 1548445) (lf 1548445)) (node (lf 7986798663) (lf 122605479165972) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 846753701665669132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 9002920916466635718676) (lf 4630683653)) (node (lf 56628540137479) (lf 9297996761853464100880) (lf 56628540137479) (lf 56628540137479)) (node (lf 15839346828) (lf 8855419035764380090414) (lf 15839346828) (lf 15839346828)) (node (lf 1153054011731837160) (lf 1062954527768805432) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301985295) (lf 3506557) (lf 8560090984400371990570) (lf 5301985295)) (node (lf 7583834159) (lf 954863186761662488) (lf 7583834159) (lf 7583834159)) (node (lf 65426781003799) (lf 9298276011418640646208) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 115461539430482) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838675991) (lf 113262784528424) (lf 1062947375842787378) (lf 5838675991)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 122604673859592) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 8560136001704948105224) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 981902379597906006) (lf 990895278289256508) (lf 121506572230805)) (node (lf 869299194305118368) (lf 927847081589604392) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500738601) (lf 1004396186532397094) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522845) (lf 1062926485121794060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3539291) (lf 9003056024455457079316) (lf 1122313)) (node (lf 31338833174537) (lf 981901276663726096) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 1080980471016194102) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 1062972120223285308) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 878304191582781456) (lf 93464394498090) (lf 44531361882121)) (node (lf 12282388627) (lf 9298023787849274884120) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977304) (lf 9150666037728258162766) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8389615707) (lf 1044957723861254236) (lf 8389615707) (lf 8389615707))) (node (node (lf 48930482233365) (lf 878307492130979886) (lf 891813885987291192) (lf 48930482233365)) (node (lf 16711622809) (lf 7896134290838605381660) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564941984) (lf 860288693293219852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 666609716570521612) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 5756068777307456864272) (lf 134148203872324) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 123159530176552) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 8707610881700160389140) (lf 3326251) (lf 3326251)))) (node (node (node (lf 5033517067) (lf 3211625) (lf 828753596807315494) (lf 5033517067)) (node (lf 15772115115) (lf 9298239956233342550032) (lf 15772115115) (lf 15772115115)) (node (lf 120410953392339) (lf 1080980471284629562) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662549) (lf 129757338239044) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570207763) (lf 927848735823216664) (lf 9003056036550084984874) (lf 5570207763)) (node (lf 2007219) (lf 9298122867041077215256) (lf 2007219) (lf 2007219)) (node (lf 120410684874907) (lf 1135043459767304312) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558077) (lf 8117197971152999383048) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 828746454143238280) (lf 927848738104918074) (lf 1098979471933440056) (lf 828746454143238280)) (node (lf 1548349) (lf 9150593952646429409308) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 801717704855011340) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 8043483056850111528976) (lf 945866978328461386) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1135039055815114792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 1062954526829281322) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522875) (lf 8707664924895688933396) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 9002857866071852417044) (lf 286731)) (node (lf 15101075617) (lf 954858788178214928) (lf 1062970465587003480) (lf 15101075617)) (node (lf 15772246155) (lf 7896134300734210031662) (lf 15772246155) (lf 15772246155)) (node (lf 16040911055) (lf 1004411580903374904) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 3342709) (lf 1062940778772955174) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 1116976278524985368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653364884) (lf 1135023667215827008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 1099000918181838922) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 1080971123422527516) (lf 1098976173398458418) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 1080949679992406044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 127558314950719) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 828737103596027912) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025429) (lf 1080977167783411747) (lf 7453376421863937851452) (lf 33537051025429)) (node (lf 1564735) (lf 1008906378532012072) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 122605479264276) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 76971183210508) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 1098959680724140052) (lf 2617368583)) (node (lf 100617059360903) (lf 8043645186436697161744) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806795) (lf 9298167915131978907694) (lf 61028331806795) (lf 61028331806795)) (node (lf 140753663541480) (lf 105015977476156) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892722831) (lf 3408255) (lf 828755794488393770) (lf 13892722831)) (node (lf 7583637521) (lf 8855256894083166552088) (lf 7583637521) (lf 7583637521)) (node (lf 118211661586583) (lf 1080980472626806862) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 1062972121699680338) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893319) (lf 123151745089571) (lf 9003056040948131495986) (lf 10268893319)) (node (lf 35737953443865) (lf 954865386053386268) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 1004418174752014344) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1098953083654275080) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682637) (lf 1135024766928781398) (lf 8560280145480326545468) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 1080969471201902632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 1004403883113906214) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473695) (lf 1044912086343942156) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 765703202024013862) (lf 9740061023700435124228)) (node (lf 7046897705) (lf 1135023663994601488) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 9150548930943806783542) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 122608834625604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 909820589123387434) (lf 79724190736521)) (node (lf 16308920467) (lf 9150512885654113337368) (lf 16308920467) (lf 16308920467)) (node (lf 51133398278219) (lf 1080981572541087830) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1099005860212703295) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 1008913530592428078) (lf 1044936275599589432) (lf 48932092846089)) (node (lf 33539064487979) (lf 963886878959517724) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 105012756250636) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 6567788564747913576460) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 954846693550129168) (lf 134148203937860) (lf 1564833)) (node (lf 47834057990151) (lf 981902372551442472) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 1004406082405629994) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 6936741465019331723284) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13624254603) (lf 3342697) (lf 846767993974652966) (lf 13624254603)) (node (lf 1548459) (lf 7084252369413516525592) (lf 1548459) (lf 1548459)) (node (lf 120410819158163) (lf 8265123232001670463546) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549845) (lf 108858027147334) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570453523) (lf 963877532842246168) (lf 828760193340211250) (lf 5570453523)) (node (lf 16443220153) (lf 9298140881439586730008) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956933029609626) (lf 8855446079352376918102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 8707529810309797806088) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 1008913531397734458) (lf 1062950674377670712) (lf 3959660571)) (node (lf 68723839311901) (lf 9298275991627431346204) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 9002812825677532119052) (lf 3252619) (lf 3252619))) (node (node (lf 6509830173) (lf 9297861653864642740240) (lf 9003056054142271029322) (lf 6509830173)) (node (lf 15570878600) (lf 8264961095818015064110) (lf 15570878600) (lf 15570878600)) (node (lf 1941739) (lf 1004406082942500914) (lf 1941739) (lf 1941739)) (node (lf 3440961) (lf 7305739396888977145876) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1044916484390289428) (lf 1597575)) (node (lf 417827) (lf 9150368766067990708240) (lf 9003074085033454960744) (lf 417827)) (node (lf 129207314768011) (lf 981901278676992046) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 945860937456959544) (lf 1974385) (lf 1974385))) (node (node (lf 1187981) (lf 3449251) (lf 1062940778773020710) (lf 1187981)) (node (lf 1071961176664260774) (lf 954858788715085848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 66528440164409) (lf 14965997648) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14295408787) (lf 95662008287272) (lf 9002920932959310135346) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 6862972507520915324956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 1004400582565707784) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 8707691939896383438856) (lf 1007711) (lf 1007711))) (node (node (lf 51129237020685) (lf 117661972848726) (lf 7748542341442337062972) (lf 51129237020685)) (node (lf 516143) (lf 864793387331960872) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1004423673115541524) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 1098955282677530636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 990873288056700948) (lf 10134560903)) (node (lf 100067236438150) (lf 9298023783451228373008) (lf 100067236438150) (lf 100067236438150)) (node (lf 61028197556295) (lf 7084387493895012302902) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 945860937725395004) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 107215269134371) (lf 9002839863767970807850) (lf 13892706439)) (node (lf 1369155863667130384) (lf 7896044216647034552344) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1108007568553951382) (lf 8855401038958056620110) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 127556167467096) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 131954482479144) (lf 7453331383668640809016) (lf 14429642899)) (node (lf 12953526455) (lf 7600923335263932383260) (lf 12953526455) (lf 12953526455)) (node (lf 53332555800657) (lf 1044957718224109576) (lf 53332555800657) (lf 53332555800657)) (node (lf 1827007) (lf 1062924286098604040) (lf 1827007) (lf 1827007))) (node (node (lf 6936696433977169445004) (lf 1117015860944044099) (lf 9003074060844199149628) (lf 6936696433977169445004)) (node (lf 614467) (lf 963883575726948392) (lf 614467) (lf 614467)) (node (lf 16712081641) (lf 1004413778718703654) (lf 16712081641) (lf 16712081641)) (node (lf 3211559) (lf 8707908114877520871436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10268844169) (lf 3490145) (lf 801731998506172454) (lf 10268844169)) (node (lf 10994520702000933650442) (lf 9150548910053085855760) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1513271052884099088) (lf 954868686601584698) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1675407239156768882) (lf 14965932100) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 79724123619464) (lf 1116999919636250640) (lf 1098971775352045610) (lf 79724123619464)) (node (lf 12685090995) (lf 1008922874964869144) (lf 12685090995) (lf 12685090995)) (node (lf 104575551798932480008470554) (lf 1080983771564343386) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 1099008064269221996) (lf 16846315707) (lf 16846315707))) (node (node (lf 84122774184073) (lf 878304194132918326) (lf 8117459206319666413624) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 1117009266290393116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 122604942393356) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 8117315066942334484492) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564827) (lf 9150269686876188377104) (lf 1099008059235991620) (lf 1564827)) (node (lf 12027736546106338197510) (lf 1135024762163740712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 1004411579963850794) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 8707628896098669903892) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624369291) (lf 3244397) (lf 9002857875967457067046) (lf 13624369291)) (node (lf 15906349227) (lf 8264843990133075312664) (lf 15906349227) (lf 15906349227)) (node (lf 133605092909203) (lf 9298276008120105762874) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 122608834773062) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1116999920173121560) (lf 9002839868166017318962) (lf 14161191059)) (node (lf 1548437) (lf 9150666008041444212760) (lf 1548437) (lf 1548437)) (node (lf 53332555816989) (lf 9298239994716249522262) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 747672310840082440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 116561117970467) (lf 9003002001051137835064) (lf 10537361555)) (node (lf 12685107357) (lf 927837185984806952) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 828743699524943892) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 828739303156154380) (lf 3178761) (lf 3178761))) (node (node (lf 4362346513) (lf 864770297587630096) (lf 127550328864848) (lf 4362346513)) (node (lf 1663051) (lf 8264979110216524578862) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 1004413779524010034) (lf 2072813) (lf 2072813)) (node (lf 3178821) (lf 828743701202665492) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7305757411287486660628) (lf 90117)) (node (lf 12953329821) (lf 1080943082922639376) (lf 1098999263142838352) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 7896071250339426730030) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 1044957721042681906) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 1044926379994939430) (lf 1206973497100812292)) (node (lf 15906349197) (lf 819738698689347608) (lf 15906349197) (lf 15906349197)) (node (lf 8929206034056095482002) (lf 9150512907644345892928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 111057050402890) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 878301993364799516) (lf 8560136024794692288562) (lf 1220629)) (node (lf 1499191) (lf 837755296490520604) (lf 1499191) (lf 1499191)) (node (lf 123709890978005) (lf 9150666047623862812768) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104127525053) (lf 6936777487219280986120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111123) (lf 1008913531800387648) (lf 103359462277180) (lf 14698111123)) (node (lf 12953559197) (lf 1080959575597105192) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 846758100181942292) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 7305757406889440149516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 9002902902068126203924) (lf 4630585349)) (node (lf 30239724199943) (lf 9150404794865009737744) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906611341) (lf 8265105211006091182126) (lf 15906611341) (lf 15906611341)) (node (lf 7584194641) (lf 1044940129259290680) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301739535) (lf 3375485) (lf 9003074048749571244070) (lf 5301739535)) (node (lf 3154452497) (lf 6863008534118911098904) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254295) (lf 9298167925027583557696) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926620893241) (lf 129749620613200) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 954848893111279762) (lf 105557613084712) (lf 1098976173398556722) (lf 954848893111279762)) (node (lf 1515577) (lf 8855220867485170778140) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 846751503112175624) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105567) (lf 7748479262460251439112) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 131955624009840) (lf 1062952873400860732) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 1080966172666970152) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 1098983322371915796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 76971720179724) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 8707854076080038838292) (lf 11208417415)) (node (lf 3825541159) (lf 8855364976076177129488) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717255) (lf 9150449851752004452406) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 1004423675799896124) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973581) (lf 783705504496336912) (lf 8560136020396645777450) (lf 1140973581)) (node (lf 11289920813158002606098) (lf 8265006119719660945432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 9150566958536455831630) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410180968632) (lf 129757338239064) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 31337759301653) (lf 878304193596047406) (lf 8560136028093227171896) (lf 31337759301653)) (node (lf 136901614297241) (lf 8855301932278463594524) (lf 136901614297241) (lf 136901614297241)) (node (lf 106390194929471083827036192) (lf 1004393985764278284) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 6936642381429482881036) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615890572) (lf 1135039060579942512) (lf 5906235460) (lf 8117414157133615890572)) (node (lf 178127595151426) (lf 1135020364117164072) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 1044957720237375526) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 747678907372978196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885787659) (lf 3309923) (lf 6936804525309719674918) (lf 2885787659)) (node (lf 11745452171) (lf 9150593946049359642640) (lf 11745452171) (lf 11745452171)) (node (lf 12470404365078690807826) (lf 9298086856935755857978) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641320661) (lf 127556167467076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 878301993096364056) (lf 1098971775352111146) (lf 1543675923)) (node (lf 12685041813) (lf 8265105198911463276568) (lf 12685041813) (lf 12685041813)) (node (lf 121510733439131) (lf 1135030265627770976) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 630578719186059272) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6789122479188201341064) (lf 1080971125167358006) (lf 990893079265935416) (lf 6789122479188201341064)) (node (lf 9224227824150620029082) (lf 8855419025868775440412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1004423672578670604) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 765688908372852748) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 1098987168514900038) (lf 1564815)) (node (lf 15503909063) (lf 1117015860944044072) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 122606955724842) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 801722102901522452) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 90119) (lf 3260743) (lf 846758099712180244) (lf 90119)) (node (lf 15100813465) (lf 6862972500923845558288) (lf 1062964968028831826) (lf 15100813465)) (node (lf 13893197963) (lf 9150449847353957941294) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 1004406083345154104) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3228021) (lf 91265371340838) (lf 86321394720907)) (node (lf 3154468879) (lf 963853888912687128) (lf 3154468879) (lf 3154468879)) (node (lf 134705007206549) (lf 1008922877649223744) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 122609103208522) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243006692703223812) (lf 963877533110681628) (lf 97862441009202) (lf 1243006692703223812)) (node (lf 65424767508519) (lf 963856087935942684) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853205) (lf 14965833791) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513899808129212) (lf 6936804508817045258248) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 116562058567758) (lf 1044938474622844988) (lf 8043618171440365453450)) (node (lf 2072765) (lf 864791188308672552) (lf 2072765) (lf 2072765)) (node (lf 7986798631) (lf 1004411578487455764) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 8117414146134136815628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3277139) (lf 81369766690836) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 7600923328666862616592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15839494284) (lf 9298140893534214635566) (lf 15839494284) (lf 15839494284)) (node (lf 1153054011731837160) (lf 1062972119954849848) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956875) (lf 3539325) (lf 8707664936990316838954) (lf 9731956875)) (node (lf 7583686673) (lf 7896026202248525037592) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151126) (lf 963886882314960974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 122609640079442) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659603) (lf 14228676648) (lf 1098976173398622258) (lf 5838659603)) (node (lf 31339772715033) (lf 7084369465202851627036) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 1004411577682149384) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 8707709954294892953608) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230797) (lf 1008923977362178134) (lf 1044938474623008828) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 116561117970472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 860285396503117862) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 1098955282677628940) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3244381) (lf 9003074038853966594068) (lf 22541666230281)) (node (lf 57728185999399) (lf 1008922874427998224) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 1117009268035223606) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 1098983325056270396) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957261) (lf 878307490117713936) (lf 1044928579018194986) (lf 5435957261)) (node (lf 16308953267) (lf 954876380901392408) (lf 16308953267) (lf 16308953267)) (node (lf 12691900407449987498008) (lf 9298276019115222040654) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389615675) (lf 1062972122370768988) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 927848737299611694) (lf 101160439021624) (lf 31337759285257)) (node (lf 136902151184537) (lf 8265069172313467502620) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564941984) (lf 1004403881369075724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 8559955859918876213260) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 684626310882066448) (lf 115454627168324) (lf 1319067)) (node (lf 1459221259480481796) (lf 131955623329832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 109412288176133265261412394) (lf 1004400584847409194) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359023) (lf 9002758786880050085908) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 3228009) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 15771984011) (lf 702645107438092312) (lf 15771984011) (lf 15771984011)) (node (lf 133605092925651) (lf 1135023666813173818) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 134153237332036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422740499) (lf 116558433378328) (lf 9003074050948594499626) (lf 3422740499)) (node (lf 16443138197) (lf 8265123213309972791320) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675210) (lf 8265123247394833252438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 6789068426640514777096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828750302635278472) (lf 116561320296506) (lf 945857082723811384) (lf 828750302635278472)) (node (lf 35738222026781) (lf 9298167905236374257692) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1098983321835044876) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 801717705391882252) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 8264843985735028801552) (lf 1044946171204403274) (lf 2214830105)) (node (lf 15637995657) (lf 1135043453861691432) (lf 15637995657) (lf 15637995657)) (node (lf 1639378441600868452) (lf 1098983323848310826) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 81369229721620) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 7895990169053459496976) (lf 1062977062656868440) (lf 8265006124671490523280)) (node (lf 129207314800843) (lf 8855364992568851546158) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 1004413779926663224) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155211) (lf 3252619) (lf 1098969576328790054) (lf 1155211)) (node (lf 96218744414351) (lf 1134990677302902808) (lf 96218744414351) (lf 96218744414351)) (node (lf 134154714497172) (lf 8043744292016778559552) (lf 134154714497172) (lf 134154714497172)) (node (lf 2039929) (lf 115455096930384) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 1116999920441557020) (lf 9002902918560800620594) (lf 10268876947)) (node (lf 101717107957927) (lf 1116978477548240924) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 860264503768612872) (lf 15101305045) (lf 15101305045)) (node (lf 1056879) (lf 828737104132898824) (lf 1056879) (lf 1056879))) (node (node (lf 18143888187405) (lf 1080977173353726030) (lf 891816085681651772) (lf 18143888187405)) (node (lf 532543) (lf 1080963973643681832) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1004418175557320724) (lf 15638257863) (lf 15638257863)) (node (lf 3227925) (lf 76971720081420) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 945837291514511380) (lf 4764852231)) (node (lf 127005875364007) (lf 8265006115321614434320) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139599) (lf 9150666020136072118318) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753663525096) (lf 122608163520572) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222795) (lf 3473791) (lf 828755795293700138) (lf 11745222795)) (node (lf 7583834129) (lf 9150404799263056248856) (lf 7583834129) (lf 7583834129)) (node (lf 135804116066455) (lf 1117009269645836366) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 1099000918718709842) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282175639) (lf 123158389325864) (lf 9003074055346641010738) (lf 12282175639)) (node (lf 66524816023593) (lf 8264979100320919928860) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 105012487979016) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 74772696924168) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 1008926176385433690) (lf 9003002003250161090620) (lf 121506572181645)) (node (lf 1597507) (lf 1116998268757737512) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 860290894061338662) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490079) (lf 1062926485121859596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098481635332) (lf 3408225) (lf 8560054953404329705510) (lf 9740061028098481635332)) (node (lf 7046766601) (lf 8043744265628499492880) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412305) (lf 9150593966940080570422) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 111063492804676) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 981891930814890000) (lf 93464394596394) (lf 88520417976457)) (node (lf 133602945163411) (lf 9298086838244058185752) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626072694859) (lf 1117010369560117334) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 1099005865245966440) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 1080971124630487086) (lf 1062950674377506872) (lf 84626873552489231146975240)) (node (lf 67624059232299) (lf 981901277469032476) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 122604942295052) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 747674508521160716) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 7895891089861657165840) (lf 1044956066809086020) (lf 1826977)) (node (lf 56630151012359) (lf 1008923970718318632) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943819) (lf 93463052279850) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 765693305882492948) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11476787339) (lf 3391851) (lf 846767994779959334) (lf 11476787339)) (node (lf 1400973) (lf 954848893110288408) (lf 1400973) (lf 1400973)) (node (lf 133604958691475) (lf 9150566947541339553850) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863572) (lf 122608834707526) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10134659219) (lf 981891931351760920) (lf 828760193877082162) (lf 10134659219)) (node (lf 1515669) (lf 8855446045267516456984) (lf 1515669) (lf 1515669)) (node (lf 9224371956382669815962) (lf 9150593984532266614870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 9002677715489687502856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 1080971125435793466) (lf 1098979471933505592) (lf 6107144219)) (node (lf 12953559227) (lf 819750793317302312) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 860280997248581652) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 6936804511016068513804) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 783705503087001616) (lf 115454627168336) (lf 2214797329)) (node (lf 15570878600) (lf 8855256906177794457646) (lf 15570878600) (lf 15570878600)) (node (lf 16980517101) (lf 105015306387506) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 7453313349478921994260) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1062930883168206868) (lf 1204363)) (node (lf 1368103) (lf 9297942718657935556624) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1008922876441264174) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 1004418177973239864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286285) (lf 3506553) (lf 1098969576328855590) (lf 1286285)) (node (lf 1071961176664260750) (lf 7895990173451506008088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 8855419045659984740416) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122617) (lf 120952655151184) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537345173) (lf 107214061027368) (lf 97862441107506) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 7084333436405832597532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 860288693024784392) (lf 15101304989) (lf 15101304989)) (node (lf 115457138689183988937637950) (lf 9002839845076273135624) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 119860996104282) (lf 909830484728037436) (lf 51131384569877)) (node (lf 1581247) (lf 116560715268136) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1044957719029415956) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 891789697402585100) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 1044916484390453268) (lf 11208302727)) (node (lf 126456052433063) (lf 954876380364521488) (lf 126456052433063) (lf 126456052433063)) (node (lf 43435743043599) (lf 8855274924974350483510) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 1004418178241675324) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 878285499884830736) (lf 846770192997908522) (lf 13892968591)) (node (lf 1369155863667081232) (lf 8043618169236979400728) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1108007568553853078) (lf 9150548944137946316878) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 127550328922200) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159239) (lf 136347495235619) (lf 846777890384609336) (lf 12282159239)) (node (lf 12416639129) (lf 954868684588318748) (lf 12416639129) (lf 12416639129)) (node (lf 70925010280529) (lf 1099000913752653832) (lf 70925010280529) (lf 70925010280529)) (node (lf 9445859000902036996286) (lf 6124985642184786214924) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 108857020432452) (lf 8117288054694580748428)) (node (lf 680003) (lf 981897974504865832) (lf 680003) (lf 680003)) (node (lf 136355549880550) (lf 122606687223846) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309863) (lf 9003056020057410568204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 83572548509830) (lf 3514795) (lf 801731999043043366) (lf 83572548509830)) (node (lf 10994736881380318601250) (lf 8265123208911926280208) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513271053890756624) (lf 8265006138411358617658) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1675405039932162148) (lf 115461539381316) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 87970662170764) (lf 1135014318145765392) (lf 945849386142416938) (lf 87970662170764)) (node (lf 1515699) (lf 1080980469002928152) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357961242) (lf 1117012568583372890) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1099008066416705644) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462601) (lf 878307492667850806) (lf 8707755016679445807160) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 1135023664799907868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 945860934504169484) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 9002758782482003574796) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826971) (lf 9297843639466133225488) (lf 108857557385286) (lf 1826971)) (node (lf 12027736550504384708614) (lf 1008926169741606952) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1004413778987139114) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 9002776801278559600660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624500363) (lf 3260781) (lf 909818389160558630) (lf 13624500363)) (node (lf 15906201741) (lf 8855139800492854706200) (lf 15906201741) (lf 15906201741)) (node (lf 8929206034056162730178) (lf 7896134310629814681664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896951) (lf 1004423676470984774) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 1134990677302861848) (lf 846774591044419634) (lf 14161207443)) (node (lf 2007229) (lf 9298239960631389061144) (lf 2007229) (lf 2007229)) (node (lf 68725718605853) (lf 9298276023513268551766) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 8560036922513145774088) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 116561117995072) (lf 8707908139066776682552) (lf 10537361547)) (node (lf 16980091067) (lf 116559909863464) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 860288693830090772) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8117396131735627300876) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 927820693310341136) (lf 129749620555856) (lf 6509830161)) (node (lf 58829979639883) (lf 8855274920576303972398) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 122607492530226) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 8560117993903508357140) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7453331363877431509012) (lf 155653)) (node (lf 15100813469) (lf 1116971880478474256) (lf 1099005860212703312) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 8043645202929371578414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 1062972119552196658) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094371930122) (lf 3482023) (lf 1062940778772856870) (lf 1206980094371930122)) (node (lf 129754989936780) (lf 864774695634141208) (lf 129754989936780) (lf 129754989936780)) (node (lf 134705007206611) (lf 9298086860234290741312) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 122609103142986) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 878307490923020316) (lf 8707709977384637136946) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 864776894657396764) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 9298240000213807661152) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131228) (lf 801715506368626696) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 1080971125838446656) (lf 945859281344299068) (lf 12550627467)) (node (lf 16980123837) (lf 1116988373152940072) (lf 16980123837) (lf 16980123837)) (node (lf 7449927751) (lf 1004406080929234964) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 846753701128798220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 909808494495481876) (lf 1409392645)) (node (lf 56628540203047) (lf 7084387473004291375120) (lf 56628540203047) (lf 56628540203047)) (node (lf 15839494346) (lf 8855401021365870575662) (lf 15839494346) (lf 15839494346)) (node (lf 7584161873) (lf 1044957721445335096) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301723147) (lf 3391869) (lf 6789203553321033809962) (lf 5301723147)) (node (lf 7583686697) (lf 7084369463003828371480) (lf 7583686697) (lf 7583686697)) (node (lf 65426781003847) (lf 9150666030031676768320) (lf 65426781003847) (lf 65426781003847)) (node (lf 66527500640313) (lf 129757338239056) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 107215269134376) (lf 8560235103986494619698) (lf 1237015)) (node (lf 35737953558569) (lf 9150368772665060474908) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 1004406080123928584) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 846751502642413576) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 136353670520952) (lf 1098981670956695612) (lf 85837127663781805736230924)) (node (lf 4362575929) (lf 1116994970222805032) (lf 4362575929) (lf 4362575929)) (node (lf 66527500754985) (lf 1099000914557960212) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440925) (lf 990868890010124300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 9003001981259928535060) (lf 13355901063)) (node (lf 2751782921) (lf 9150512881256066826256) (lf 2751782921) (lf 2751782921)) (node (lf 113813078204559) (lf 9298023804341949300790) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1044957721713770556) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 878297594512916496) (lf 909820588183814186) (lf 18143082815497)) (node (lf 11289920815357025861650) (lf 8855301930079440338968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769369) (lf 8855446074954330406990) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056315) (lf 134153237332056) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346069) (lf 864786790262095907) (lf 8707709980683172020280) (lf 48929945346069)) (node (lf 12953526425) (lf 9150449837458353291292) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668572) (lf 860280996711710732) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067521) (lf 666609715228344332) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 1135043453861691459) (lf 127550328799300) (lf 270363)) (node (lf 178125514752004) (lf 117661971955752) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 1062954526560845862) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 747678907909849108) (lf 3260715) (lf 3260715)))) (node (node (node (lf 5033271307) (lf 3342691) (lf 828753595465138214) (lf 5033271307)) (node (lf 15772016811) (lf 9298167898639304491024) (lf 15772016811) (lf 15772016811)) (node (lf 12470512451469747699730) (lf 963886880972783674) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 127558314950724) (lf 16712114419) (lf 16712114419))) (node (node (lf 1812111379) (lf 878304192119652376) (lf 8560280135584721895466) (lf 1812111379)) (node (lf 16443220147) (lf 8855401009271242670104) (lf 16443220147) (lf 16443220147)) (node (lf 138003542139083) (lf 1117024663211278448) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084829) (lf 630578719991365640) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 720660063086346376) (lf 1135014320695902262) (lf 1044936275599687736) (lf 720660063086346376)) (node (lf 9224227824150619963546) (lf 9150566931048665137180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1044957718492545036) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 6936777489418304241676) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826959) (lf 7600761199080276983824) (lf 111056580640842) (lf 1826959)) (node (lf 14430036103) (lf 1135030259721961512) (lf 14430036103) (lf 14430036103)) (node (lf 1639371844329750628) (lf 1004423674591936554) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 801722103438393364) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 8560136008302017871892) (lf 155655)) (node (lf 12953329809) (lf 7084333429808762830864) (lf 1098993765584666706) (lf 12953329809)) (node (lf 15772377291) (lf 9298023799943902789678) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 105015709040696) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940491) (lf 3277173) (lf 990883183661285414) (lf 9731940491)) (node (lf 7449468971) (lf 1008889885857480728) (lf 7449468971) (lf 7449468971)) (node (lf 134155184283858) (lf 1080980471687282752) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577781975) (lf 1004423676739420234) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243008891726479364) (lf 981891931620196380) (lf 1044932977064706098) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 981870486713860124) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766869) (lf 122608834625599) (lf 139103053766869) (lf 139103053766869)) (node (lf 9335178535360133824700) (lf 828737102790721544) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286173) (lf 963883583041880142) (lf 1062952873400762428) (lf 1286173)) (node (lf 16980091037) (lf 927841584031383592) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 1004413777510744084) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 8560136003903971360780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 1044916484390387732) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 954868683783012368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 8855446057362144362542) (lf 1695823) (lf 1695823)) (node (lf 132507124990184) (lf 1098983324787834936) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731956871) (lf 3359103) (lf 9002812842170206535722) (lf 9731956871)) (node (lf 4362412049) (lf 8043600154838469885976) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038939215052822) (lf 981901280824475726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 1004423677276291154) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838921751) (lf 117660831105064) (lf 8560280139982768406578) (lf 5838921751)) (node (lf 66524279136297) (lf 8855256896282189807644) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 74773166686216) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 9002857859474782650376) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 1080981571400237142) (lf 1062952873400926268) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 963875879145439272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 1004400584578973734) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 945832893468000268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79790579942186610048679940) (lf 3277149) (lf 6936741474914936373286) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 1080980468466057232) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 8265105215404137693238) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1099000917242314812) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957257) (lf 927848735286345744) (lf 1062942977796112426) (lf 5435957257)) (node (lf 12550824083) (lf 7896134288639582126104) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297240) (lf 981902380738756694) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8255135803) (lf 1099000919389798492) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 116561320198190) (lf 101160975892536) (lf 48929945329673)) (node (lf 1116998273120780440) (lf 8855364982673246896156) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140752589668512) (lf 860290892316508172) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969249) (lf 8707529812508821061644) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 6420151563962208682000) (lf 127550328864836) (lf 1319063)) (node (lf 1630279) (lf 136353669906472) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1004403883382341674) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 6567806583544469602324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10403029131) (lf 3260777) (lf 8707691956389057855526) (lf 10403029131)) (node (lf 129205167055019) (lf 6420169582758764707864) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211795902611) (lf 8265105217603160948794) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980582645) (lf 134155384815684) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422773267) (lf 116558433640472) (lf 6936804531906789441586) (lf 3422773267)) (node (lf 1548473) (lf 8855419023669752184856) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 8855419057754612645974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 6936642379230459625480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828750302635262088) (lf 963877535123947578) (lf 8117513249515194957880) (lf 828750302635262088)) (node (lf 68723839311931) (lf 9150666010240467468316) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1099000914021089292) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 8560090967907697573900) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 8855139796094808195088) (lf 1062960569982320714) (lf 2214830097)) (node (lf 1900742) (lf 6863008546213539004462) (lf 1900742) (lf 1900742)) (node (lf 16175177963) (lf 1099000916034355242) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 6936804515414115024916) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 81369766592532) (lf 1138823)) (node (lf 319523) (lf 8264925050528321617936) (lf 1099005860212703320) (lf 319523)) (node (lf 120410416439435) (lf 9150512897748741242926) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 101161445752888) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 3375481) (lf 990883183661350950) (lf 10537279629)) (node (lf 131403384971431) (lf 7084333434206809341976) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 8265105220901695832128) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440393817) (lf 122609640030288) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117108257235091) (lf 1135014318951071772) (lf 909824987169898546) (lf 117108257235091)) (node (lf 101717107859607) (lf 1134992876326158364) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218709) (lf 1004384089891045384) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056863) (lf 8117396129536604045320) (lf 1056863) (lf 1056863))) (node (node (lf 33537319477269) (lf 1117005970372755534) (lf 7748524327043827548220) (lf 33537319477269)) (node (lf 516155) (lf 1116992771199516712) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 105013293285396) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1044912086343778316) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 8707809040083765051412) (lf 4765048839)) (node (lf 127005338427527) (lf 8855301925681393827856) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028331806791) (lf 9298239972726016966702) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 1004411581171810364) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3506559) (lf 828755795830571050) (lf 13892706443)) (node (lf 1369129474180055056) (lf 9297978751853001097240) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1108007568553951430) (lf 8043744299713359953998) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641238713) (lf 122610311200856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429659287) (lf 131948911853603) (lf 846777889579302968) (lf 14429659287)) (node (lf 66524816023577) (lf 8855274910680699322396) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 122604674023432) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 990866690986868744) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730837) (lf 1135026965952036954) (lf 8707908141265799938108) (lf 121508719730837)) (node (lf 565315) (lf 1135012667535654952) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 122606687125542) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 1098955282677694476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9731907719) (lf 3440993) (lf 9002776811174164250662) (lf 9731907719)) (node (lf 10920940896786378440712) (lf 8265105194513416765456) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843434513) (lf 9298239977124063477814) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 122609103093828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 720655664502898824) (lf 1008913528579162128) (lf 1044928579018293290) (lf 720655664502898824)) (node (lf 133603213598867) (lf 963886878691082264) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033349713947) (lf 1135024768069632086) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 1099005860212703327) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 1116999921649516590) (lf 1098979471933341752) (lf 84628054252200188107210772)) (node (lf 32439015923739) (lf 1008922875233304604) (lf 32439015923739) (lf 32439015923739)) (node (lf 827427) (lf 1004411577950584844) (lf 827427) (lf 827427)) (node (lf 17249050865) (lf 747674509326467084) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 8264825971336519286800) (lf 1062977062656868420) (lf 1269911)) (node (lf 12027736550504854511682) (lf 1080981565829988392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 105014769516586) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 765693306419363860) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 846767995316830246) (lf 13624270987)) (node (lf 1941675) (lf 7895909108658213191704) (lf 1941675) (lf 1941675)) (node (lf 133605361377491) (lf 9298167921729048674362) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 1004418178912763974) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 8560118010396182773810) (lf 10403094675)) (node (lf 2007225) (lf 9150593950447406153752) (lf 2007225) (lf 2007225)) (node (lf 1810525) (lf 9298167937122211463254) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 6789149491433807593480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107127827) (lf 1135014320964337722) (lf 8560280143281303289912) (lf 6107127827)) (node (lf 12953559227) (lf 837765192095219752) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 1004396185324437524) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 828739301813977100) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 819734300642836496) (lf 1098993765584617552) (lf 4362346521)) (node (lf 15570878600) (lf 7084387489496965791790) (lf 15570878600) (lf 15570878600)) (node (lf 16980517101) (lf 122607492431922) (lf 16980517101) (lf 16980517101)) (node (lf 3522881) (lf 828743700665794580) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 106662426919046) (lf 3539279) (lf 1098959680724041748) (lf 106662426919046)) (node (lf 30239724216359) (lf 7084369458605781860368) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 1080980470479323182) (lf 15906611403) (lf 15906611403)) (node (lf 70926084186217) (lf 101160975851576) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 3539321) (lf 9003001991155533185062) (lf 1171471)) (node (lf 1071961176664227982) (lf 8264925054926368129048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254355) (lf 9298140903429819285568) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528306077785) (lf 122610311200848) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 117108525703317) (lf 107214597963816) (lf 990889780731052082) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 954858788983521308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 828737104602660872) (lf 16980353237) (lf 16980353237)) (node (lf 2105595) (lf 846751501300236296) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 123159530987616) (lf 103359999246396) (lf 51131384569869)) (node (lf 1564859) (lf 963872580610506792) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1062930883168165908) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 891789697939456012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3293529) (lf 1062930883168370708) (lf 13355786375)) (node (lf 126455515504774) (lf 7896134284241535614992) (lf 126455515504774) (lf 126455515504774)) (node (lf 100949364644900102929465358) (lf 954868686333149238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 103359999107132) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 878287698908119056) (lf 7453331375972059414570) (lf 7600842263877932630150)) (node (lf 1466419) (lf 954868684319883288) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9298122896727891165262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 127558314950744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 136347495456808) (lf 7748479288848530505784) (lf 14429642887)) (node (lf 16711622839) (lf 7896071240443822080028) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095537232) (lf 860268902083624972) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105473) (lf 6272559594774731063308) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 1135030264486920288) (lf 108857557303364) (lf 8117414157133615939732)) (node (lf 1630403) (lf 1008919572671741992) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1004418176765280294) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 6789149498030877360148) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1138699) (lf 3539297) (lf 8560090982201348735014) (lf 1138699)) (node (lf 10994736874783047434250) (lf 8855419019271705673744) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 8855301948771138011194) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417700) (lf 122609640030276) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 87970662170760) (lf 878287699444989976) (lf 990885382684606506) (lf 87970662170760)) (node (lf 12416606357) (lf 1117009266021957656) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357895706) (lf 1135026967092887642) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 5460866824533992112136) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954912905) (lf 927848737836482614) (lf 909828285704781880) (lf 88520954912905)) (node (lf 138001260044443) (lf 8265105201110486532124) (lf 138001260044443) (lf 138001260044443)) (node (lf 876611) (lf 1004418175020449804) (lf 876611) (lf 876611)) (node (lf 17249018081) (lf 6789167508031340363788) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237135) (lf 702640709391581200) (lf 945864779305205830) (lf 1237135)) (node (lf 14430101703) (lf 1080983764853276712) (lf 14430101703) (lf 14430101703)) (node (lf 9224444023324234301610) (lf 945860936517435434) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 6789203541226405904404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7453250302387237781643) (lf 3309933) (lf 91264834371622) (lf 7453250302387237781643)) (node (lf 1548429) (lf 9150287705672744402968) (lf 1548429) (lf 1548429)) (node (lf 8043744303020015894674) (lf 8043708263219759530048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 1044957722384859206) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1134990677303123992) (lf 846774591849726002) (lf 14161240211)) (node (lf 16443220117) (lf 9298275989428408090648) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057693) (lf 9150593986731289870426) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 6789167505832317108232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 116561320345664) (lf 9003056044246666379320) (lf 12550643867)) (node (lf 1581245) (lf 963865983540641832) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 1004403881905946644) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 8560117989505461846028) (lf 3293449) (lf 3293449))) (node (node (lf 6510092321) (lf 116557896548368) (lf 134148203937872) (lf 6510092321)) (node (lf 50033081278475) (lf 9297996778346138517550) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 1004418177570586674) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 8707691946493453205524) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 846758099175309332) (lf 286725)) (node (lf 10805780625) (lf 1134986279256391696) (lf 1099008059235991632) (lf 10805780625)) (node (lf 14698537163) (lf 8265006131814288850990) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 1099000916571226162) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206980094170578948) (lf 3178869) (lf 1098969576328691750) (lf 1206980094170578948)) (node (lf 1433647) (lf 927825091356852248) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 963886881375436864) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 1004418179181199434) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 927848736091652124) (lf 9002857882564526833714) (lf 10182728842672787832836)) (node (lf 31339772796951) (lf 927827290380107804) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218715) (lf 9298276029010826690656) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 8707664918298619166728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111115) (lf 1116999922857476160) (lf 103359999148092) (lf 14698111115)) (node (lf 139101174472861) (lf 1135002771930857512) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927719) (lf 105013293121556) (lf 7449927719) (lf 7449927719)) (node (lf 3260685) (lf 7748479264659274694668) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 8707773011286746021908) (lf 4630618117)) (node (lf 56628003266567) (lf 8855274904083629555728) (lf 56628003266567) (lf 56628003266567)) (node (lf 14765605004) (lf 9150548926545760272430) (lf 14765605004) (lf 14765605004)) (node (lf 111225898279995991999184976) (lf 1062950674377465912) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723143) (lf 3416479) (lf 801734198066298922) (lf 5301723143)) (node (lf 4362461201) (lf 7600878297068635340824) (lf 4362461201) (lf 4362461201)) (node (lf 47834326425623) (lf 9298239982621621616704) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943320) (lf 134155384815696) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691192343) (lf 113254932480035) (lf 1044932977064869938) (lf 3691192343)) (node (lf 35737953558553) (lf 9297942725255005323292) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 105012487815176) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 8117414143935113560072) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 138552693776508) (lf 945859281747066940) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 1135009369000722472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 860280998456541222) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 1044912086343876620) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 8707908119275567382548) (lf 13356032135)) (node (lf 7046766631) (lf 963886878154211344) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998051014) (lf 963886880704348214) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 1062954528037240892) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 878301992559493136) (lf 93463857627178) (lf 1140957193)) (node (lf 12550856883) (lf 9150449835259330035736) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248956297302) (lf 9150593980134220103758) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615723) (lf 134155384815704) (lf 8389615723) (lf 8389615723))) (node (node (lf 31338296188949) (lf 864786790463569966) (lf 9002857885863061717048) (lf 31338296188949)) (node (lf 16711688377) (lf 9298023790048298139676) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095008) (lf 1004400582834143244) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034801) (lf 666609716033650700) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 1135043458626453624) (lf 129749620490308) (lf 778273)) (node (lf 1459221259480481796) (lf 119860995244072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960491) (lf 1098983323579875366) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 8560036929110215540756) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885804043) (lf 3178857) (lf 828753596270444582) (lf 2885804043)) (node (lf 12550758539) (lf 9150666003643397701648) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668770955282) (lf 1008922877246570554) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 129755190755396) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 878307490654584856) (lf 8707908131370195288106) (lf 3422724115)) (node (lf 1466517) (lf 9150548914451132366872) (lf 1466517) (lf 1466517)) (node (lf 121510733373595) (lf 1135039061720793200) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 630578720528236552) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 828750302635278484) (lf 878307492936286266) (lf 1062950674377605176) (lf 828750302635278484)) (node (lf 9224227823600260169882) (lf 8855446047466539712540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1062954524816015372) (lf 1892547) (lf 1892547)) (node (lf 9482761497348356702400) (lf 801717704049704972) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8191210140627507527822) (lf 954848892573417488) (lf 1062960569982255178) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 1117024657037197352) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868458) (lf 1044957720505810986) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506491) (lf 8560090972305744085012) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8707709960891962720276) (lf 155659)) (node (lf 15100813457) (lf 7600842263873569800208) (lf 1044956066809086040) (lf 15100813457)) (node (lf 14698504331) (lf 954876382377787438) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 122607895085112) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940491) (lf 3309941) (lf 1044926379995037734) (lf 9731940491)) (node (lf 7449468967) (lf 1080947480969150488) (lf 7449468967) (lf 7449468967)) (node (lf 120960574963860) (lf 1117009268706312256) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781943) (lf 1044957722653294666) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243008891927830532) (lf 1008913529384468508) (lf 1062947375842623538) (lf 1243008891927830532)) (node (lf 93696104730989123407855638) (lf 1008892084880736284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 12818571352) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 7453313342881852227592) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15944730714125) (lf 1008919579315667022) (lf 1098981670956597308) (lf 15944730714125)) (node (lf 16980091037) (lf 116560446799912) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 81370236452884) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 9002857861673805905932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 1062930883168305172) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 7896071233846752313360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 9150593962542034059310) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 1099000916973879352) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745239183) (lf 3383707) (lf 6936804527508742930474) (lf 11745239183)) (node (lf 7583834153) (lf 8264961083723387158552) (lf 7583834153) (lf 7583834153)) (node (lf 135804116164807) (lf 1008922878588747854) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 1044957723190165586) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893331) (lf 119859854393384) (lf 8707908135768241799218) (lf 10268893331)) (node (lf 66524279136281) (lf 7084387479601361141788) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 945830694914506760) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 74772159954952) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 1117010368419266646) (lf 1098981670956761148) (lf 121506840682645)) (node (lf 1153027620231151776) (lf 1008911876090232872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 860288695038050342) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 990868890010189836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 765703200681836582) (lf 9739988966106397196292)) (node (lf 3825541129) (lf 1117009265485086736) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092016033906830) (lf 8855401025763917086774) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 108864469516356) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 116561319952400) (lf 891806190613872682) (lf 82209907356971112272592904)) (node (lf 16308986035) (lf 8265069170114444247064) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 1008923978503028822) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1062977070374420584) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846101) (lf 963877534318641198) (lf 990893079265837112) (lf 48932092846101)) (node (lf 1531963) (lf 9150512887853136592924) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1004406080392364044) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 9002677717688710758412) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 7084234350616960499728) (lf 129749620555844) (lf 1319055)) (node (lf 56630687948871) (lf 138552693194792) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 860290894329774122) (lf 15906726091) (lf 15906726091)) (node (lf 3326257) (lf 6789167512429386874900) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11476770955) (lf 3309929) (lf 9002839861568947552294) (lf 11476770955)) (node (lf 1053944579064422538) (lf 6715317487938654404632) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361361107) (lf 9150548933142830039098) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114389) (lf 1004413780866187334) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570256915) (lf 116561320017944) (lf 828760192534904882) (lf 5570256915)) (node (lf 12685090965) (lf 9150566928849641881624) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029675162) (lf 9150566962934502342742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 666607517010395144) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 981891933633462330) (lf 1044936275599753272) (lf 1269787)) (node (lf 68723570860061) (lf 9298239962830412316700) (lf 68723570860061) (lf 68723570860061)) (node (lf 133056612319426) (lf 860278798225293332) (lf 133056612319426) (lf 133056612319426)) (node (lf 3227907) (lf 8707664920497642422284) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 9150287701274697891856) (lf 1098989367538155594) (lf 4362346525)) (node (lf 1622152) (lf 954863188238057518) (lf 1622152) (lf 1622152)) (node (lf 16980484331) (lf 1004403883919212594) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 828743699860488212) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 990873288056537108) (lf 1204359)) (node (lf 352291) (lf 8855220860888101011472) (lf 1099008059235991640) (lf 352291)) (node (lf 129206509461643) (lf 963886880167477294) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 122607895183416) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537279629) (lf 3424633) (lf 1044926379995103270) (lf 10537279629)) (node (lf 855780147877691534) (lf 7600842268271616311320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134155184283796) (lf 8855401031261475225664) (lf 134155184283796) (lf 134155184283796)) (node (lf 66528440393785) (lf 6376063056) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537312403) (lf 95660598951971) (lf 8560199075189475590194) (lf 10537312403)) (node (lf 135801968418983) (lf 6715398554930970476572) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890928797) (lf 1004393985495842824) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007735) (lf 8560117987306438590472) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 1135020368882270286) (lf 891816086218522684) (lf 33537050976269)) (node (lf 516151) (lf 1135007169977434152) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 122605479329812) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 1062926485121695756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 9002956945263654748180) (lf 9597689991)) (node (lf 127005875298439) (lf 9150449830861283524624) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523106831) (lf 9298276001523035996206) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679251) (lf 122608163618876) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3539327) (lf 8560118005998136262698) (lf 11745222791)) (node (lf 1369155862459121680) (lf 954865385784950808) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 999917328870719638) (lf 8265105228598277226574) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956185273) (lf 127550328864831) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 131948912074792) (lf 7305757431078695960632) (lf 12282159251)) (node (lf 66524279021593) (lf 9150422815860589019164) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 990866691188293640) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 1062924286098538504) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730829) (lf 1080987068958376032) (lf 9003056046445689634876) (lf 121508719730829)) (node (lf 581699) (lf 116562057609256) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 1004411579695415334) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 8560280119092047478796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268778631) (lf 3473761) (lf 801731997700866086) (lf 10268778631)) (node (lf 1400875) (lf 8855401004873196158992) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 7600923351756606799930) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681444) (lf 6375997508) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720655664502898824) (lf 1080971122617221136) (lf 1062942977796210730) (lf 720655664502898824)) (node (lf 1089973376620322962) (lf 981901277200597016) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357961290) (lf 1008926177526284378) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 1099005867393450088) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 1135014320159031342) (lf 891813887195267128) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 1080980469271363612) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 76972189941772) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 747674509863337996) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 8855121781696298680336) (lf 1099005860212703300) (lf 1269903)) (node (lf 12027664488512300269574) (lf 1117010363385823272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 122606955561002) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 8560054943508725055508) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476885643) (lf 3195245) (lf 8560136018197622521894) (lf 11476885643)) (node (lf 12684976269) (lf 8043483061248158040088) (lf 12684976269) (lf 12684976269)) (node (lf 120410953375891) (lf 9298239979323086733370) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 108864469663814) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1080971123154092056) (lf 8707691962986127622194) (lf 12013707411)) (node (lf 16443187349) (lf 9298167903037351002136) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057755) (lf 9150666042126304673878) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 6936723444023752441864) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 927848738507571264) (lf 8707854095871248138296) (lf 6107389979)) (node (lf 1548475) (lf 864786790262095912) (lf 1548475) (lf 1548475)) (node (lf 7852630117) (lf 1004400583371014164) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 828739302619283468) (lf 3326211) (lf 3326211))) (node (node (lf 6509830169) (lf 837748699420753936) (lf 120952453791824) (lf 6509830169)) (node (lf 1900680) (lf 954865387261345838) (lf 1900680) (lf 1900680)) (node (lf 1974509) (lf 1004411580500721714) (lf 1974509) (lf 1974509)) (node (lf 3547567) (lf 7748461254658811691028) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 891794095985967124) (lf 872488965)) (node (lf 30239321546759) (lf 7896026197850478526480) (lf 30239321546759) (lf 30239321546759)) (node (lf 14832722061) (lf 1117009267498352686) (lf 14832722061) (lf 14832722061)) (node (lf 62129722695761) (lf 105015709204536) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973575) (lf 3187075) (lf 8707908129171172032550) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 8855220865286147522584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 8855446067257749012544) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077753) (lf 127550328922192) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295441557) (lf 107214866432040) (lf 1044932977064804402) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 7895990175650529263644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 1004403881100640264) (lf 14832803997) (lf 14832803997)) (node (lf 2105591) (lf 7453331357280361742344) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 131955623329827) (lf 990895278289190972) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 981886979388424232) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1062930883168428052) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 909804096448970764) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3342681) (lf 1098959680724205588) (lf 11208351879)) (node (lf 126456052375686) (lf 8043708236831480463376) (lf 126456052375686) (lf 126456052375686)) (node (lf 100949364644900102929432590) (lf 8265006136212335362102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 105015977639996) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 79169333821456) (lf 846770193803214890) (lf 1187857)) (node (lf 11289668611578869858322) (lf 7896071238244798824472) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769431) (lf 8265123242996786741326) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 129749620555839) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429905047) (lf 136352529055784) (lf 846777890921480248) (lf 14429905047)) (node (lf 106115288719513) (lf 8043645193033766928412) (lf 106115288719513) (lf 106115288719513)) (node (lf 106390194929471084095537184) (lf 1004384090159480844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 6567707499954620760076) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 1117024657037197347) (lf 111056043720772) (lf 8117414157133615939724)) (node (lf 1663171) (lf 1080977167783411752) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 122606687289382) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 6936723450620822208532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006739467) (lf 3162467) (lf 8707664934791293583398) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 9298140877041540218896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026216531) (lf 9150449853951027707962) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407239156768868) (lf 14965997636) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 87970662154376) (lf 107212584583192) (lf 1044928579018358826) (lf 87970662154376)) (node (lf 16443187379) (lf 1135023664531472408) (lf 16443187379) (lf 16443187379)) (node (lf 121510733439179) (lf 1080987070099226720) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 6789032397843495747592) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094446217) (lf 116561320263734) (lf 945857082321141816) (lf 101715094446217)) (node (lf 7010609527555859234970) (lf 8855401011470265925660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876579) (lf 105012756414476) (lf 876579) (lf 876579)) (node (lf 17249018049) (lf 765688907030675468) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564823) (lf 6420169578360718196752) (lf 990900775847395398) (lf 1564823)) (node (lf 15503843527) (lf 1135026961187029032) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 1004418177033715754) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 6936777493816350752788) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1155085) (lf 3342701) (lf 91265371242534) (lf 1155085)) (node (lf 1941693) (lf 9297861658262689251352) (lf 1941693) (lf 1941693)) (node (lf 8929188018558074372242) (lf 8265069192104676802624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 1062972120894373958) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1135014318682636312) (lf 7748479285549995622450) (lf 14161436819)) (node (lf 2007189) (lf 783712100156768284) (lf 2007189) (lf 2007189)) (node (lf 1567305453124927516) (lf 9298239996915272777818) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139104664527069) (lf 6936741458422261956616) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698127515) (lf 963877535526600768) (lf 9003074058645175894072) (lf 14698127515)) (node (lf 12953559197) (lf 981880382318559272) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 846758098034458644) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 8707691942095406694412) (lf 3326217) (lf 3326217))) (node (node (lf 10805813401) (lf 963849490866176016) (lf 1044956066809086032) (lf 10805813401)) (node (lf 12175328519692063694914) (lf 7600923345159537033262) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 105015306551346) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 9002839851673342902292) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p34332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ba276c53109d913c629884f08a8f14bc2a345458a5e15122a5c52f0a954d161de934a86870d0c9a2530b87824c2a96ac20325a9498e2999262a4e70e7c93945498a5e144c2a453718c1618c29b7c0e705864b1c086536d910e196a9b5c15526d321543cec8990f390a6e11c823f0b320a6a9b3c297016e02bc02d47ad8f5a07229b2c02907914d8e0869361a5be0f223dec8990f7920d642d88348fbb22643ee524ba4960b0a9afd3550cb54d76305862aa6b709841af4207840e03729acc65b26af0f249aac801111d4d4e0739328a6a3080c1d7534f84120eba9a6c797111d1b0e01d86c2a697011c2cf83e8a69302dc059801c87930ed41e453478ace006411e5345873e1a1c099831ca687149c3a8853ea6830e840579252a67f04d4991533d83de0dac99dc17103414ce60f8885d266f06843d4c7f70f51150e2938542a66b3f1483a81971ead181e30386050add4cce1cf813306312a9642a88979132225a541caa526662a141948a82a6670cd41978b8a954b0cdc196833315494cc699888df066a2492998c3370666239a997c5950b754cb6161932b81be1fe2994c3b50052042c96f83c8a62b2ecc589836b17492e565ca9314a64f0f0424953258eaa17d438353238a661a341f184baa643082c0b3531f927e261c19888f8a63b0efc2ed856ea637159c00c823e86c70e741b15319839607540b153178076016a2a4c20b0a91310e2e280630ac2097443287c98fd61f225cacc4306620c9c5ca4c4397660cac621531595662a441928ac6a627006402d531182464c3e00b805aa61b00ec11f530b8a6214cc23d530984c20d82161c21905854c1e0ff8162a60b0aac60553038daa0d8a980c5c5042e4a1223fc3c108fd1df6437884f0ef94bfe2ca823aa5fb0e6c104838107590d961ce8364a5f7080404a80da853b0e8414e52f98736080c1d452f78aea16c212cc21700c6096297ac29925e7184c307856ea5e3031c4e54765842e018c12f454d8ec215321d8c76507614bbe9218780a5db032c0668edea5d704d425c43c7804e0f1a974c1cb03aa0592973c21700d2097a1e5c5790b8a0ed410b8063004e097c3df83ca9003213c40052e5839607540b54797909e1e5a971c3370cb54b861da819924ce4a6c96fc8030f331fac3cc522d8b3e48b296ec39b0eca08441d652db8eca152a96cc76504220eba96bc0af01b54b561c392d38eb20eba968c745074d4b3e293874d08ae1502966c20d075d4b2e1da83c78af20f1a946c063251948f62bb923ca59318e4073810b05864b1e06f878ea58b1b3c3a9873aa5870ef429a853307d14aee3b292baa58305440a68feea57f1ac435b873a8fa301a412e40df913e1f4206cc0df039e036295ec2a5055e283295dc52f042215320b6c16d238e15ec903416d8aee15e48e4416982d207340b652b981fe120a187c397061d4ade01183c7009e4ad63bd87faa567008c00f8f90a563008c1e34041877a010405d83e8a55f0c4c91652ad89822b7a955c01d245e0b4c18e52a988da11dc65647cb915e1f2a0cfc5270a82067c953c8530f47229c3d152a5826a05aa368c4c524a11b3e36886cf0add4a8e1cd875f06820ec2950c39b07614a7e0b984dc889714d405d844aa53b1fcc42cc85b10b1070e2db86b8838307040e581c2a50b158494285e8a537039c08652998b1a00d41ed5297830200723bdc8a10ef54a56305862e8d87011c1f946bf8d861c7c35f52938b420fda948c831115e1e6a947c6eb0bd14a3600f80c901054a2e3b587f8a51343cc1738ff8a50f1584942c875113e217a941c61f2503170c2f2527f8b8a179293ec6ed0bcd49ee0ff8166a4f30f1c2f492778ffa21e64498878a4eb0a2485a526f8dda19723dfd26f0f7d1dce3b9888d0cb949ce348813f063949c60638082901f203c937c89f0ff11dc63b8887924d549b60638f12a4d718842f2526982ba05640f352678af600a41e5526581d20432931c691027e12e2930c1f1039214fc3d588af10a1497e1dd863701d2119a3cac8810f2949760e48843114e1eb292dc6af0d661cea92cc1290cee055c35592578f3e216c44d52558c1218ba929c60b053949461cb81270cf20c4444ac6ab0fb622bc44a46d38da613ba319c52f0a990c5618a85eb808608fa2f3c5eb0aa2179a316c62d0e4218ca927c5c30bd14936926901105ea3fb2926c2fb05da3ffa923c6dd06c103d60038005248d03ce07a80f303cd492e3e8889f110d112e30a844aa4930e8430a829c8e1f0e8414d470d8e1a1c7438752478c720b0a922c53508952036427880ca46f48dc3df4805913e203a3b5c76b1009490e44f87bea483201c408523f800e000c2e2825ca47b1bb42f448698b8a170c862482b8ee620aa3b6c76d10d11f563b987d4900f1db4403523b8bd248e64079237913e21d23dcc8a10f710a5e1d08296a46b1d1c35447b7913e1eda3e9c7d30f87224c3e152338b0616c23c6c857110a1e32918c139027a0072917c13b026e0072098c131025e00721d7c39b075d48b6023823ea4571f8c45788a2a453293c52584bf148d489e312862322f506a63928723035206bc0f35225839e075c0df48c5918a2614465922385562522462c8c512a60a9c46b52218c4618948da521f8c46189489748c585520acc462521d85520acc50c43c5876a0f1290dc1fd074d) (ReplayFast.packedGroup 6 0x50e62ba83c8a86f098c3875435826a4b6aa19c3950fc61ddc1ac812528630af418e542f82e6136aa16c1d709e150ae3cb87c6a85311a493153e186ea4f82a13c375075d4e1605d9384a84b009c1e49423810650863c58802a83f200c1e4541d8eda1feaa0dc41d0c5d489691281bf01ae01549ff53f9873a4fe29a5d34b003950669a5805aa6f34de429f54178bea18baa0ac7eb02e61b240e4849f09b5504e0998166a8230f84226540f9086214aa06c7a70fe5502e3b092b6a8131d542fa9294a7c34f8c13083af0396073c9f054078e524f0aa02c83110a2150aa01c111037150063b192cc86b705c41ad53ff82f205ec00e435b86de0d6a969c20d25a54ff638f87270e154fee344873aa7f31b641b186498c921cea9fbc20327eb1d8c1d753f38c72217a9f8c72105394fbe42c8542a7db009c04353eb8dba0d929f4c1ed27ce18061b78600a7cf13f49f2c7430a814f8e130871d0e420d940eb93c2a7c34f0c3948364a7bf05c41adc6cb06b54dde3b09376a7bb1d8c31853db911a1fba9ecc7eb09b54f5e088801ca7ab146c10288a0a7a7150c9b48156a6f71d349bd92cea74b14643ab93a4a7a307740b1538b874e4e2c0ab53cfa45e0c7a9e6c0a9087d4f2e36f84f2a793023400e53c78bee18b2300c6cb02e20e5427e874303e2149c42888530fc61e8c446835b06b206840d186f90dee4a3c03185c50c72039c2f288752486037c42f825d058619f4300886086cf04cc18e42d58db2060416a8366a78b02bc9e1c2610e1d4f063d187aca77f106c21453bd8df24eee3d488aaa77305dc26e53b7815e4bea9dac1cf03ba05929d9c133063d081e02c8206a76300ec11e40dd87d603729d7d37b0a814eb62ca823ca75704a40ab443d8bfa10f29d4c17309f64e9e36484dca73707c49cd53a58422152a9d1c40708954dde1029376a7430f74226872f09754e7e05880daa73b02bc387539ba59e4e6695381a2a72f02bc9c35395a53a15029aad35507854e4e04c842aa72300d49c7c7690ff14e36107854aa7171e7c3f95389815e09849c3c60b0e1d4e1630a870ea7071654986538190561ffa9bfc6c909b54df60ee816aa6f71be49bcc88d10a50ec61cd83b0a6ef146c2a5537590021eca3e4c7c90f694dce3bb8850a6b7080c950534b806e00e40f347758eea1eca998c20925414c7e0e48862a613182422652f5802a016a970c57b26b14b6e1ee84baa5a31b2442d52c98e864af627e853ea56f17dc94a52b180524d62955c60b05314a7e3f4885ca53701fc06c528f8dee15dc37c4c43842e310a93cc39f255549862939260a4b30ed493c525187424bd290dc2192591067e0f8819e972b0ed495b48b78986496245ac32f24a122ce2bb928e8da30cbc36848b1873a4d6a457d331263d22b61d09308914f2a0c5ca48a585624af2450c52f25b5227e1c992d091330ed4958489380524b823e8c5c90fa122163b1862e90b714a494f484f80524a6a0e1c68303850afe10c82be84b7085c12d425f842e097a12ec21704b91506293854087ab0edc1ea43db876e0f6a188c397062108be10a822e84570854115422d842a08b2201c3b908050a461cc8290858b086416242c184320b02423c39324350e9e1c983a68fef00a41e243c3876a0f0a232c3bb08c90f5e1db83d687b30edc1ec44638776118a26cc52909b1137629484dc887b14b421e44d78a52135a3d7c7f70f5d1fd63fb87f48fd31fdc3f447e18fee1f820e4c85b03911e9e42d87a68fd7216c423479f90b61e7a009c7eb00251f3e3f587ce8f171fac3c5477f8fd61dfa3ecc7eb0fb11dd64278774907b213c41e4825909e20923c4c84f0f1120b6427882c91072214441481b910a206a419c8991065172e45385ca911b229c4524843914e210a3f2c8a70fc9218645788608eef22bc3bb4841915e2102418c8af1061205e45788168fc722bc3f147db915e1f6a440c88111192136440884c9077220441d484b9126212a411c8931045204e44988128f0b224c3c24839914220e2410c8a110411f3645087cc90bf227c42f4769913e1da2413c89f104d1c6e459871a90e722dc38d486591621c6a431c8b50e352186456871a8b9721cc2e5456190c2158242fc85f0ac11ed643285608f67218c2b041c98f6607223d8c7b103911ebe3da81c88f571ebc0e447778f560722009c77700251dd63ba80128edf1dbc00947698ed2004a1acc39506b10d6e1ca835a89b714a426d44ab8a5612aa256c52b095911062968440887f14b421f440187721002202c3b908090ffe1dc83fe88cf0eec233453f8a4e14fa29ec5270a794d0e0fe93428da714c4369454d8a5e15321d8c21107614bae29992eaa6070e7498152fd868a4bf2957c59f255d4b3e0fd92cea5cf172497352d7841a4b5a95cc64f2571499e1da9266a5330edc94c52538742494a923c39d248d0a661d08298853f0e8414f444f8a6a113a275c53109d5106e1df841a889314d422444478a6a111a226c53508990c6e1cf831a863f0e7c18f4321873e0c8223dc3c108f50d9e1ce836686c30e741b0435f873a0d7a241c3c1090511f61e0847c897b14cc25e44bb8a6612ea25cc53309710c661cf8318863b0e7c18e43e9877a0fa2240c3c1090112d629984b4896f14cc25b43ab87360eaa1d6c39b07590ea61cd83a889e714c427944ef8a62)) (q (ReplayFast.packedGroup 6 0x37a60748637005231841d0839b04860a246f494d716ed37a61cf83a116e537769378d6baa32223a6adcd5b1c7209cc6a48ddc9acf0b6c17082e91ad6392c71682731a9237aa6a2cd451ace0b6c71482e11c8e09cc6f48d49874a318412183a107360a245bb4d458502351416d8d489a8b0b8413a8d4518c20e841cd8d4d04860a241d28b76aa0f1e543ff92669db33b642bd85772a0e354276cd51f0af20ba46b582811db1547e1748e6aaa3b0f24a8dd2770bc954664009266a4df18dc937551785120e9415a55158d3e196aa89c3a5176122ce2e288b2aa231604a86550f80a21df42d7550d8c4a16baa85c0690b9210bc2015509829e042a6a0c3511a81344e6898023003e3542689cd27004e344aa83c2811ccd541643e878929dd290e31880db0c4a032c5215501a482100a630cc6129725402a81c2ab05662a52a80cc612a0209041f8550198c20e7c1d092fea9db018c0328dd529da394aa7fc02307924ad402854fd901a1eca3e4c5c90f924b9aa7dc19b021953e615982ab1801312e1928c4aa9ef1bfc33954f59102196a23dc4df08f553ce0178052a9e300bc0a58052a9df018c04154ed873a0e84a75c5db00f609baa74c83510c5539e2e2885ea9cb172420153efa7de1f7aa71c4c519d53b4e2b98ed2a9c320ac40554df898233f2531c4c3098a295252cca5913b2130453154dd8a5a02a40e44ed38c7236ba120c39f0742167c02382409c47388c7698ec50d3e3ae2769c6a50d423b4a711ce1f1c461a7471654d58b721ae2a69c0cb010553460a880529b8f16041ea4dc58c3e17926d9c5f90e1536be34e865a9b57190c3394da7873a0e7c6b7c0ff0c9e0b5a6a0c003000a097c684c7d305893186396839d0e4a0e841cd8d0904e60a0413e8da71b8a36cc6a08daf05ea0b6c6e387071b561bb41a88ba717fa0a846304d419a1209f46d982731b4e0a041ce87370e4a0e841cd83a51a820ba46d5835117ea2e64152862f18b935066d983a51b8a1cb439b872507420e6c6e387070dda30345da82a50c5e329a684cd4129a235bc01294d31b5e53546d9838b05c20bec13f8271071236ac6e38dc51b4e15dc68494d98c72039ca6b82c30fae037c3cb888702160cd432d54d786520c9ca6c4d098aee039c6a080251a120e741c8839f07420e6ca6b818f0326536c5cc8b8b16ee2ed41ab830706120a3414586e7263d536e31c80e729b60b0c3eb80df0f2e221c971d2e30215536e195832d29b3042c9a6865aa9af00941cf839b29962c14595878706561e5408254d59b5e35bc6a081e303a207641d0839b06d2065c1d281b9160a2c6c15180db13c5534ea688d6f1a821cb41ce81d103b20e841cd82ed05ea0b6c6d981b91b8e36ac0cb94d5160a2cbc58d8351054a369c5a18275264a534c6e254d59b660e741d094d504ea369c1a88b0305422c62a6acdc71b661cb439283a11b8a1c1c3768b2705422c52a69c6ed168d534617c8db305ce36ac1798daf05fe0e74392839f0e660e6c1d294d129a609d46d3835118720cb435e8c5ea9a736cc6d78dc70e5a1c941cf87330736371438386ed188a0cb435e8ca8a9a30be46d982e71b560bfc6e3872d073a1c941cd8b9906a2369c13a8dc5299f1c1c3768bb4a99b15c493554cb80c6021aa64c3510ecb17143b254c790020f22a62c1990219530e01783daa983160497b54bf8c7a03c423254bd8c72196aa5dc349023e059aa5cc39f074252de01d8238a923130ca4854b5872a1b2c43054b3839e075ca28464d88f212f2324c64d0c9152c636586f8a86f00749a49436a71b1d849c654af841e1532a56c1cf24891ab629f8aa50d5952ae2ef8428a95301d40358428a94f08241d454a5805a008c02992b50789528e3ae86bc815b02ac056801ca94305c4365835891430844450549f8d1e0c82a4ec74309ee1502a4dc20f0c6552661c183aea92f19fca4ac12d0621524e27e81a2a92304a433b84aaa91f13f45e7548d868e1d7c950545d82e20dbca2e53bd86de4ef2a2ed45d27bd1f863f0885ca91748bc00e82c906390b361668362a913026496b54879e3205347fe539983e205cc27c93990a7d51ce1979472a90b0cbc09386790621520ea41917b0d424862a41c69d0d4a45faa40c4c3199d50be364942ea8ff066c0ce8f48a8fb04fc25e53d383ee4f4aa3dc4f714fd51e636493aea8ef07dc0ab54758cee1aa2a39c12728d505e60bc81b8a8e303f407d81e695fb2bf425f8ae8a8df2e8c5f493df162151b623484b485c70d9c09982e302cd51ae3a481f7098a4f4aa34c38125a5519e0be83790371145e10285170a8d51961ce817d03cd504605c86092821518e20684f0a8c31b6436e856e996732cc2298a4e99932bf427b8aee948b29146818a6708a63322522ca4508ae11546634a4594c61144522545f8c2a02ec2265447825a511a9dcc6cd27715176a1d81a2a8b702dc118829c822b045400e545988d212e29b9c527098204a49b98542a8931854a2454578d921be2a2ad43b0341514e40d8856a8a3026c0dc544f827e12eaa26c13509754ebe3a193aea8974d2414e44ed87820efc276544981760a72a23c67f061d5116207818709e1510e2898546a883101c38e872109e250fe0eb924498e71b2c3648c72a87b4eec0d1543b8f4e1f9a9dec1710d964ef40d147ab8f3a1eaa9e0d3c10341) (ReplayFast.packedGroup 6 0x2bf2177c70315be23cc33682ee91e7035c2978abb1d790bbe39587230e623b5c38382ef1c4a1aec75e86a115b91c0e1728703084623cc7328d650a3a1bfc01395451dae3abc2bd863700cd1c0e3818d9a9583035c391852f0e623af435c8abb95ba12fc56c4a7d8a5e14c457580d70e461cc475e86b914f9276e2998531005215ec93388030ffe1e64440810b0cba0384074863509063aba381c2e508463594479851d0a421c0c722819714e523ce1728ea10846079429781d30a6a2b4c57b845301b6276a172cabb1d9214bc29888f314ee0b940e981db15820bdc0de4ac195760bc417246f5a7b61bd255dcabb1b363b5c764852f0a6223cc53b82e502420bbc72286ef15bd2aee764852f0a6223cc53b82e503a6076c08182ed03792ab629985312a7529f625f8aee91e70b94764872b0e46074c0ed82ed0e120bdc0de8aba871b4d3432e42e59d921cac39187310a62389417286bb11e61c241c68381155a2b0457784f914f92b0671282e51dae1a8475e4aad8a5e2bd45618333151923ce764852f0a6229dc391873105ca1aec76b8e2503c214cc4798aad15ee23d457a86ef15b23914090837f092a2b0c95c8329063a2aba556c52f0a6229dc0e981db09ee2b7c090809b037523ce764852f0a6229dc391873105ca1aec76b8e2503c214cc4798af115de1bbc56b8e4502420dfc24a8ac125720ca418e8aac85cb3b24297853105ca2aec53bca7719922bac27e8af0999313e427d8af6957714bc298867115ae2b6427c8a7285cb3894764872b03c21c8c0e981db0e6214c41728e45075a06fc0de812105d6551418e83631d5e2aec38584211d1e134456b4abb8a6233245608abb06da2bc2172c1e10e6214c41c682e506fe0c746648aad15820ca4577866f15ad3326297853119922b0c557832915b219bc57a4cc989ee2b2455a8adf065219bc664553f893639f206bc52f0a6614c406b955115c22b8ca9f8ec909f213dc53a8ae90ce21cac391838d0e11557e2bd9328aa7f035c73285332aa254fc71287230e623af43608ae70d423b5caaec48b090a366c75780292aaf03a4aaac7f729af535c401555381ce380aaa8d53f01ae047c0f081d302cd531e01394c6a983046c2914b518a6614d4aa895531972555c2298a5681af14cc56a94c11d9214cc2988ccd0a5e333c27c8b5103ca074c7509555012e035aa60c5330a5e333c29a8cab2aba5304668555d8a6614bc667873503ca1c8c0e98ea10c52555421180d6aab71324aacc8390ff554feaa5953eaaab14cc29a8cab148f114c523554fa6163abaa9fd53f0a5e14ccaaa954f19e1555e0f281d301ad55561a281e50a66074caaa9559055e555c4ff55598a6655540f281d3145e555e04c80d6aaab0ac41598bacaa9f3a8429a8533197207940e984532a9e036c52b555383ca14cc0e9853508a2115c06b8a3caaa30794297853303a614d465b8cf108aa295406bc05901ad553e75085330a6a55347648423083e3b3c7328e8f0af255442288457147a0164aa783f0aaa314cc29a8cb908a610bc52b8e7d00b2553e9a28d391b8600b45ca554d8a723af2aa5c7350e4618c2a9fc7350e4618c429a8533159a14bc5718ae5298311447504d4f851208b2436d54b05fe552c6b08d650aea35b434e953f26b253044368d4eaa7f14cc29886350c6e3574919c0f9090521b62ba953f05ce352c6a382510c7248cc32d888110d9552e6b08d650aea34fc01483c90ffe1fec440876d2a9635b434e923304a2352c76982db1a8d552e6b28d3f005215d41e487fb0eda553491982512a9555366b086a52a970bd46a555498a6614c407080e901ce35746a3864f0905551ea63886eaa8b14cc2989544a617190c985554581f211f2aa1c803033655063cc810caa7f0bcc17a82db1a7e35b46a38ed9805218e407383c90ff2200c3ff80df0f323b62a9ecd5d1a8e54ee1e092b8a98300a417c8d3ea46715d42998535298235549a292331a8554e627b8b52aa6f1b7c0c4836481eb15ec443888f01be200407a83c8aa6b170ca99c5792a3951ee58292d9161d18ee31d86cb05894c0e104834b25410dee1bd930294ef29dca3d8a78aa631d6c360541da83a16ba531c5750d4a092c2d84a5994c62962a97c035045954b62ca9516aa57209c3c7482d905a1f5a943d2871b8954a60cb9264aa4f1a742d6552580be0722a91c0c901115486032808281df0eec07780610ed1547e0bf84f2aa3301942e18402a4df49bc0cb888f0f2e4992a8bc313047d20be41794d78f32042aa3ec69128f94d5e1f4803d07ed48ee03285c32476100a963c267030a0d7a76cc8811c970b144278e4786de19726c0cd811ba938e610a821f04421dd2115c305051208aa716c0f10c7a119a714c2890fa13866a6e88629c1331841a885c50512096a6f5c14d00a537a600782c49bbb1fd444e4dcf910221ea3dac2c50fb21ed26c0c28918c1019e9ab865c806308540338031002535ee2b486729ae717142f44d6781ce00a408592c70585356e12195169a9b0a2412e4d45aa3221f42f44d3d9a8a0b9c76c8da705c20b6c6b38d3d1c1a35ec70c8ddd1c1134f66b382e11a8a0ba41738ed91b4e34f46a88e3104e635246ea4d3d9a9a34f46c082731a9235ca6a6c7250bbe1cb43838d5b1b9e37746a64dcf98c20e6c1398de91b9e1bb412183a51769))) (q (q (ReplayFast.packedGroup 6 0x1a841798e248c773b5c172863725c10b961728ed70af60f243ff88810ff2037c40180111a2214cc29285311d5e0f0495c8e030c720bbc6cd9545090e3af432d8ec91dae18e400884c3098a14bc299865d09f604845ae42ef8c721e642bd83b5109e039c32e865b03d605cc31d82c5058613ec26d836f024e211442487dd0fd21ebca42803127bd0b9600887230a5e14cc39885311d7a1ae408394df19dd041e29785330a62130ca7140d7825207dc260874326d614fa053c337116d00461778e8f020e170c73280111d92029c75784d101ae0b9476b863708ce003c0028405101e4b2a172c0a71d5e004476482ef1d1e1344732810701ae38b47018af705d6366a06bc5c3105220ac40987ff080a000c96540a7820e3994299853107824ae470180a71b3600a407394d72595029e57880a680230b940088eaf090e2bbc6cd401185de3a3c57a801116a61fe417281071cca15e42e183b901ae2bdc6cd848b1dae18dc42f857d15812bde57a800f0006535c5a94af596a61fe4402810705de3a3c2e1840515ea366c5778af71d5d2bbe732802916a6200c3cc85330a620f0495c8aef1c052bde57b8ea095eb2bd41724c2b807a4b0a5a9c1071cca2b4e2bc83c285cb041c73285790bbe1cd439185330a623a8431482e515a62bdc757954508fa366c070932895ef041c732857901ae118422f8af71a722d4c3fc83c296a7041c732857905de3a3c2e183b90a6614d44028403085e39f49a2803d1b864b0c10a857d10bd2bde0838e650af20bbc74785c3077214cc29a802311321fe44028403085e39f49a28dc3042a00b43b44ad3820e0bbc747853507fa188c65842e58a6a14c4656852f19ae1cd43918ea10c522b4a083ce6505ca041c6b28ecf0a6614c457b8d9b00522bf41e092b91c06039caaa4afd8846123a57bcaf505c91dce3b987fe95df039c08542e58a6614c41728eaf2a8a11f49858d9b01c23b5caaf8e6495a7114466c42e5820e359476782ef1d1e14bc29884231d92134456941079d9e0bbc74782e515de3b247328027020e4c2c75784d115ee366c9858eaf078a1fe441382eb1c5a380a083ce65004e2bbc76485330a622bf475783c1257212247018d9b01ce041a57ec0a715de047c22e848e95ef01fc0e981db0a62040c0cc81bb09a22d4a577ce6515de366c01286ff15ee1214aab8eae95ef009429785310a460634381c703021d2bbe37f80a70a5e14c424594c085cb3b5c5778ec905ca2bdcaa28eaf0c6e029c29785311cca009c2bd83c90ffe220432e86e129812bde1728af5823e029a172ced70a6614c46cd802515ea0f0495c8e031cca039c1724af59dae366c0128eaf01d2042ca838e6495e3047caa24aef85de13d4575c07f084d2b4e66b954d1d410bbe29985310a6a0bbc7578ad31b3603e424185650ad2106c00a92c307d92b5e2b4848295a72b4c6b285330a620efc1778eaf2572380c29a8ad71d9e173c20e841b1cca3b2400d88930906190c76b4ad79cca0ed45698d65004a14cc29883bf05de3abc95c8e0301ce535c1e34ad38a6614c41df82ef1d5e4ae470180e708423b3c732857926510bbe06b85350a620bbc6b280710836158c560c5330a6a3af49ab953e8f6314bc2988b5b19ba13e467142ef814e0bbc6cd811b0f61276e1548c2a8f63029c1778d9b0f623b3c4ed8ec91582047c56982f91c892b4e378819d16b52b061778d9b0f62276c395872315770be43854a7d8af249624edc0a705de366c3d88ecf11fa379c2e283bb01ae276c0da8a7d0dc21c0476b85770bd2399453fc87d10020f1a53ec8fd1bce17141dd82170a5e14cc29885350a46122c7328ebd1dae15e41e3849b0c6e1fe473e885f0afa4d5a4edcecf11fa379c2e28e4514fa276c2458e651dae0f1c93b923c94fb1cac39182ff0e0d276e2978531298123f6298853511f701ec2ed841a91e71c0429147b18a6214d42e78ea10836399402e8027078a1c4e401878b29a50bbe074802505de3b3c20e8e651d92041e0cc81070e071e5424fc7ff07890bbe177802501d20eec08387950ffe0f1c73242ef8206029c0f081d3032e39141778ed705ef0bc40b342ef83323b240c6845d05de276c73242ef8ca6040c29785310dc2124c29140a7814e3af2172d4d724cd029e24f87032a9e029c06b849f0e261b2438186530a5e14c417286e10a4613d4688873503ca14cc0e981db0a4a14d424d849d1cfa4d1456c8acb0e860bdc17781b906d21bdc45188610c060a7454c42ef85ca1cd4391842305dd0bde3988723093e23cc36082f70e051c4e2988ad68e072b0424fc0d70e461cc4732849f1dae29f435c857b0e0612fc47c83c30ffe220432d85330a62117c31c8eaf2572380a381ce65093e3b5c2bd87310e461ae429785330a6223d457a86a11c4a0bcc6cd849326524ae4aa9449f9cca557417240a78e061cd439180a705df3a84314852f0a6a2b64565845115b5029e1778d9b0e063b3c17284f501ae344429785250a6214d428e851f15e223ec47e8ad315ee29fc0b981f1157612147328eaf1d7a00a496580e90936127c3fc80a50eee1ec4428881b014e10fc3898540814f14bc57b853515a61cd439184510c522bea052c0a5014e1da255dc2e50a3a1c8c39886b90a5e2bdc2998afd1d790bbe17287230a5e14cc39882ef0a3a122c57b8ebd0d72) (ReplayFast.packedGroup 6 0x2bd475686371b834dd41e34aeb8b8a085c2b88e5d1c4a39841dd86eb0c6e4a1253fc8fd00222bac34e8de31cbe3ad4459c3b514fe22ca575c01111fa290e17f87708b47171410b8571076a0f243fc87fd10be21e42d185e48ee315c47368ded004e0f242e287710ff91c4e0088da10e2615cc23047138e26009c734471380221c4c1e48e688f930bcc3e4865a8e2736843898eb10ffe220417f82f31db638ac31b95148f931a7c7154713aa8a344473484891d8618d42ba802716a63b6a22fc63d0c6e37d41758e6c829333fc004c4f91a09001e5758a4319b600440a480070012009c22f8e551cba3894aa58713091639b472f85730c6e1a7413a8dd70b923702389c01100fe07940e98e5901b61894980445f80221cd4391862b004e336c7348e5d0ae2009c0048003000e14cc72a8e250b8618849358875100a217c202863708be39b42458cd082932bac5218cdb0022052438987c91d6218dc7618de71cd139263128ea49bcf1a742b993589bb70be472447c995d6290c00887130ae6336caa58ddb1caa397471283b90c6e0be471982751bae085c3e483511bcd376e00885730e6a1cac0f2872303a6076c17c8275075e1c3c1b28ddb07924d34401878b0106032c71b536d885e2bda9a6c0110ae6336c1e488030ffe1e2c4408083269a032c31b8e949bb701940318ddaa69b020c0438e470cba0dc462e82ab17e91c4e521871326d91dbe17c8e4c8e271c4c17f8e6c8e270194008857505fe3a9c38983c888c30bfc76d414994862bac00887350e46177c315814908c2122c748934d1cd9118666d936d0ede1884230476f85fe3aca230c5c300ca0ee42b8852f0a6614c4935887510fa21e440287892a321014a9080870196063429186e1133e334422f84611cca4a143b7857d00564b0c739536d85fe3a42980c0cb14991576297853110061ff43c59300829300449b685710aae15742e18e551d1618841e3869d02921fea9b6caeb148600442b88cdb26da3a1c72a83bb27bf1884a8d83c6a6db1cc4329872315d6290c35c87350bbe18ac0088cdb07724d342b88e5d1c4a397c31b869d24d6188443a89bf10bd4d363109534a60321e404385e92467063437085229daf18dc376930091e710bc24d8acc836b06d42978531091623ca767c3970cf22182764c3051b69336e24395449487363466d8d91085e364403f80110e6a079439181d30a6a290a75ec21910be18f431c8d93090a3692757c2e105f635dc6d2821927e5336e6c48027002215d41e48d8b0a6a14cc9a28d710ff61db47508d91048e54320ddc1bb19b53a8629985350b0616046b88e8fa68a362a66dcda51b320044391852f0e6214c46cb86b9092e1a7466d8ce109f22d6273ece7d0d3e1a747104e7d9d8e1a947174e7b8f36055a732c46107a21da2418c79b106212b2722c2e705e637ba712c5330a6a160c2c08e039b6a4d147284de785ce37d26e0c85f26d9366e29985351b7e4d1473c4d658aea15642c185811a72009c9ac4d398a6614d46e493451d013446299853124652d4e34e935895eb14cc29a85830b0237049a28e7a95e3021c268c78b283d0b962688e2c82931db42d6401185ca004457a81491b363af40a782f51c4905260a48e6515e235940138b5305ca0044244848b1d5e3b2475e83c50ff2200c3ff88270f16213404384ff001e13042314af585ca2bd45788d6505ca065c17d8e4482932bc46b28b5305ca00440a48ec90916366c75e814f1c4a34440cb82f11c8934465a982e502923b242458d9b090a3abc0748e6515e235940138afd878a550440141499cca2bc46b2802716a605241e288030f320b94299853109a23abc1e092b90912380c6cd80e7298905267328af11aca009c5a982e51d1e23f46f3806302923abc24484851b363b240cc83c510061e2c043414995e2359474788fd1bce018c10b8e65004e0ed45a982e5002234442928afd1d92122c6cd8ebd02920514074841d1d9e4b2c3fc88030ed21e2c03180270796021c04181770d9a216c04f925c95fb2bc46b28e65004e0f1440187990f162bf46cd8af11aca23f46f380631cca009c1728087033a0bf47224afd95e23594732802703324992578cebd05ca00445a98ea11d92122c6cd814f1c4a34e43fc882705be0b945a98ea11d92122c6cd84851d5e03a47018afd15e134e673282e516a6122c3fb8d9a95fb2d4c1728ea11d9212147578e030c7a086424581db03c204040088d9b029a34e47328029076a126c57e8e7d1d9e0ef401e857925860f242be87f9003a217c03785c51bcd3a8676b80111d42200c3cc84f51cca2d4c29985311b36123c014814f07824ae47128e0301ce4d34a7d8e44a69b0bc41724ed785fe0b92750ce6505ca1fdc57a4dc39b8614bc2998cd3098233826e1c52f0a6633762629480999310bc6554b5385ca0bd4172801103c21c8c0e987311c4a2d4c18e82fb1c8a0eb4664832b066230f2664c3a517552d4e17482e495ef00d42c683d895eb0bfc6cd4af18c7a1192577c4c519750b961728e648c7702fc02d42e59d7a0b940148d9b1dae15ec1e187ff110218ec71286a10cb618e41738e028c7700a41798d9a85cb3b5c2bd83c90ffe220417286370cb6004476b82e50c6e15ec1e487f9104e18ec074846509863af2560c7490a7e211655286aa8c773b5c6cd863b1d7a)) (q (ReplayFast.packedGroup 6 0x189429a8533268a36d46cd85a1001215d401483c90ff61db40dd85810b5a1a9417a87a8837722cc2b385330a6a168469c857303764d146cd8db50d3a1ce24dfc10300111ce669c873925620022436c52f0a6a370c6708add00b232ca39cc5330a6218dc31c87c9257221b20ddcdb7007634e40dd87a90b42002416d886d01ce18e44df8d9b1da6221c44580df10f20b1453f83511bb106ee2d08009020636dc69c85730e461cc4191869f0d761ce41808aad0f920eec31b865b110e222c43c81ba8e731ce40f281e10e620b84138831d053506ee34f85a10012040c2c081d303b638d453f8dd9138a06ec0dc82811cfd29fe47e82751cde39fc2e1923c938b38d40e983230e460eb439581db06ca094498a48b38b4230ac4e2886d155a22cc3e487a900120ba469c869f1ca218dc2ba92b093b703a4a8449c5985636dc01d81e10e620af44e2831d047d27166158db7261a271417a8d390ae636dc31c8a7f01be221c6d78d9a916730ac4ed486d8a6614d445945818b02160c4368d9a94ff0c0c1898df701ce0b0a521c0cd29fd26fe1768e3490db16042c185a110da34e471289bf0011276e6db803b2a2d27162d08008937f1a742a78559256126463bd879090db0bd42d080090b0616043d48d9b0d4a1cc42d087230d82078429981d30a6214d4081814f02ce23e443680e901ce1f2495c88b39bee4d146d6486d8b02160c6cd87a9029e153c9948e248f9314cc29a8dbd268a39d23d9c5330a6a34ac9a28d168f5314cc29a8e11268a36c23b7c7b70ef1195e10b8e2889131224aa246298a6214d4038841a8abb363447e8d7480130044004855d0cae3a84314857f1b2636242ba84231b42107c6c685c307760bec1748d851aee086431e80f10f6a0d441398d748c53195c6d286570ede00442b98ea10aba002439a8723083e108c6c68d891b4218a46c883b90b86187c3d485330a6a08544c88d71085e3a3a3d4c7b30ee320041e1476f8a6614c431b86390e27364ca9d8d768caf15740048423002200242ae865705e6336c38982ff0ede3ac476d863707861ffc44087c88edf00442ae80090cae0bcc389876f0a6614d42be935707d91dbe31083c30ff61db473e85ac8e271cd43918629083e004432b8cdb0e6239a47128e0f1cba395472c861f0776170c17f86bb1cda1a7c31b89bf10be219c2d646578ae215d4734455d800e157230dc49b1ac115764368d528377085c2b894e680131cac39181bb0aba2aec004422b8b0608aa004c55d0376002417f861b1db63b34378876e8c37186c37586ef1bb5186e76586ed05f2390a004c55d0376001c00887350e561c8c0e981db0c56186c0048d631d9609f41398621075e390c6f28365194e31dc1d283511c89186e39a81e50e46074c2988cff0c4235a413e8273075e1c3c4ed8c9c801300243108e48801314bc004812119cd00260048b6e829305245b7455d9b3206ec6d080071a7e004439a872b03ca1c8c0e9827d04e602646c2870b0e1e18ac1d786f10c42329c61a82a714d106ee00381bb050234fa0ddc27503760be40ed872b06ca004439187311bae398471982ff05ce0bcc73686bb0e1237d470786ef06a21a7c63c41bb850221b2003c0110a6214d400388fd037610742e7841b00ba186c389855d1bca375c17c94390cae3742389c07f00221cd40f287230a5e074c0ed8531004e398472c80db0c620be4065862514ba29840df84f913d9157629885350b9e106c02e841d0022157474e8e5905f250e471b865790061e2c30e455d883a004432b855d2871195e03f81d303b6398417c8e33037e0674065807f002207940e985f701b618944f6461d833a021a30dcd751b2236242ba85a3804e0f242aec80308bf1e2c1e5c0cb29dd06ee22f8d9708be1c4c003807f0022074c0ed83cb037623f46ba85c51d4215c41df855d0a6614c46c48493076a0f1c95c87f91d7a35da2aec8fd1aea15c42ae43cb800e117c00887130b460f2a2aecd89004e15741e445a38afe364c1dd88fd1aea17142b893df1b1115fe242930a8797117c389800711fa35d42e280111d4215c41df85330a6215fc6c992b91aee36241da83c707961fe41a885a28aff117c6cc845d091e1c4c22f857e8b473abc6c2457f80221cd4391852f0c52364430f853919bd117e00887130ae2001c47e865719b6117c4598011000e1c4c32b845f0ee215fc47e82ff1bda15c40138b528aff00443898571004e001c32b83c90ffa21e4401878b0ff2490c1da845f09ea1c8c29287310a62085c03185c505fe168c3b2808324b2532c2f2885f0d720e541a78c7302e20dbc0f6861b0c3a15fc0d087a910e5117e66d855b08be271431b863d05fe2bd24e2c571004e0f243fe88791b8a3a523b8ccdb0ee23aac31b82ff1d8d117e66d845f1cb91dc666d857111fa1dc4459cdd71c4a397410b85c507764a1c72c477191fa378c1da8571042e17141e387f910be160c2c08d9a8abb171403180270ab9195e00888fd14fe22cc6eb80271bca15c41e487ff11021dc432b82ff1bd9195e37586568ee318d46888ddf05fe18dc3b848b3802223f44e286351a2222cc52149c594fe00442b8872b0e461cc417f87050d7227146b28aea938b171410b85711c4a398473686eb138a4a1257ac2e71c0d2bae1da85c5042e3702459c5c5042e15c457583b51166) (q (ReplayFast.packedGroup 6 0x19e46274a7183fa07c40fb8a70a1bb426414490e0a12b43741449094abf7175413755f9829640aa64ecc9d15f157de6538b4306de317264ecac705522a82561caf32bee2b0a5a3cb4709f23272afbc2a9153956861c586672649514ead495a085a715bc16993c8a687514c9a155f5958607ac5a055df8c8a577aaf9cc2705523262af4d5e9184557c604c80d8abdf0a141b1826eabdb15e4a7f55eb815210fa681cd0319420aa461755e999e20aa464a55e78e6e1cd4035c06d00d6079aaf2c4bf15a9578e0ea831cabc30f0424655dfab4e124a09fc13f2b4e0c82aeec01b0245576e2628c8aab870734ae1522ba45652c2aecc4f902e64982953c4fd254e4d62aebc45117fd220e28584ee86f30de444155d5897e2aaa441c2cf1105574e3338650aba31c8439794d4ab9f107c24b55cd897211b405655a38676568aae5c4750ca1150e0fd84530a85572628284eeab8f073425c55c5863a0c6c09d823cab87077406d55c188d612e2adfc1cb075d56f633786bcab77047c0b455b988de101c27555b78b1e16eaadad2fd06de05c4a2a4e038c22380aad9c2cf06c556c6ad4856eab5f0bd438355ad8e521cbc23586690ca156ae2378650ab530f041de84b4ab4f0f04327856eab4b0b2c18e55a385960d9aac7c1f7098a563c0448854ab4348c425d559f88d64baaacec46b0969566e2359262ab33082c2a65597817a079aacac1f113c5564e27981d509794a469489476a7771b240b986f7277606829c5c129271556463f287aca6f34de4a58558f898a1d242a1558d84221532ac5c13f06414fde1bf93f68113049c3ce889702ae094c0445589809651ca99cd3390a81561e0fb81f314014a9e953853e97af13045eb479f824e1d1ca3994770c4a1e7c44d8088ab0b14142a25583839613baac0d29102ad55fe27e8371253955f62898544861f049c18753958ea24e5442353ef8e924fba256c67709594fbe0fb93eea90b049c0aa47db8fb61e6a9f7d485098a4fbaabdc679065e1aaa30bc3dd0c2d1eae3d58154a4d7495c0ab50e7a4d6188c84f828921cd55e62289472aaef1bc43769178aaeb13143a4952f82ae495c354478d827e0c7a067c78d019d525e2c6952e912b2254a4b5573839a12eaab8c1cd0c651f6e3ed8310aadf07bcab6c371113d55ae42187eeaad3080406d41a589fa4ae495381a4aacf4d140208296aacb340c57c8cf7898233daab1c07b0851558602c88a6aabb0cb4620555397620ca45c9555189ea10aaaa7c3050c72359aaa6ca0313f655162288a00a0d7489c8b3862122c93c5e19b8ac49deb41ac78b82471de941ae129824520d555065478bb1064e2e4aa9fc0e7265634e29c5c1f5271554a65478be709862f52a89d51319c9548e0738774aa37011c11e5517898a275a640cc8108a6327a6eec1f5074e377435555158252049c627551395b6131466f55098a1611a424654f18c42471aa71d4f129c52d4e2628b52aa0f47e431091faa9e318943119046a9c740bc310902ca9bf1cfca6ec679024e4c7aa6bc03b00720c82a63c74903ee13142a154c5a45a0fbaa60c2b50f9a1f02a4cd27725954eae26193aaa6d74dac2a1529da6864a74423477d8efa0142a49c20d254121164228542811319e435540858112000c0425491a5162262552caa50a85220e0be836290af02bc14b462790ae220c3135481840206e2a3cc029289f18e4970541f8aae5332a0ec027280b50741e453f38b0616ba9f3d4c710f94f7e0738d38a6e707dc9b952798ada49e2773c6891dcd4e662b995148457091c115526f8aee49ba9bdc01f2a4537162b88dc4a6eb13dca3c535983e2524a171c33b05c538a60f88e289b5f13e46d74d2b897e34aa9abc57526c9298e2c18a62a69b0094a945315804e0f22985c579249d4a0e2b89282a6070e64a6e46d18e921b42980c76325411936344864ca5fb0dbca5052b983e24f9a952c20b25490f1e1da83c68fa3085c3e848478ea2211a958c0b126114a1e3ac92fca4d74354144908ea4b3072c0eb80daa497018c2e2825ca44b15ec1e44ee78ada48c400e83e509753b3610092249d7b102c05a84489d6b1a44a274eaf8b1e164439d4ead89fa4dea750c20329310c3e33c830e9d1f01bc035870e887f1504a29843e840b08142a34e7d8e5e1ca432886069c93106c21245d38ba6106a220c0a90c061102722ce45019a032c7734e459e66031c7d14e43867a08ea71bc583045938d629a80b103cd38a627c853e91e323c42b74e2583de07e40fa89c89ad312fc6b44e038c1a15ba6f6c505080e51042a581cb039e13c439492449bcf1d4c35c4de38ebe4c0a6edc20f01b5376610183ac9ba319bc35f4dc38692059a6e0cb4908a22d7a6d7c1731b5d36de0f881a09b5f07c40d140a5814602943c080829b3307940e980da9ad31d24a3a4d659d2223f46f64d398c720b0a695c74903ee5014a484d17893652fa19fc33f02cd33fe5e284bf179132ce321848298e714bc29a8bb7976e2f242288bca96a71d249cc4af59962337c2298a4c837706ec1e685a107d92bae00083c89577039c31c924b1da529fe18e83ad114d27162d083f491670084a7841bb8b4206ec1fb47398a6614d470141bb8e7239cc39c81bb0e6a1c8c0e985a10c6218944598e35075e0bd43d482512a2522ce17d81ba8e7314cc29a93451b76) (ReplayFast.packedGroup 6 0x14a4b6156c780e20072b62c06f0039371e296852b1b8d5b0e0328400ad83066427f44638a5214ac0748462ad7f03e400e56bd8ec21512b5dc02f07ad5ae631e82c2ad0b1484b4256b78eb20eaab5ac35105120962b59c01f00a15ac63a68540a72b07f49ca56af873e1a1c39d56ad8bda15ba053c1f30096029aa56d4ad0a8d5aae1058546ad531a3425d545582e251541ad56a783e6012c45b56a5802a02cc11f92528c8f192c323873aad47165411f56a188b656e641187fc9c43190431f873a9c3f1b5cadc482d8c7203c469c882d08c91e9608b93488e231d6c94a43a79c42387c0f34153824e06843d287a30f3a1f743f78153074e091438883108d071a0c340856ead3f1d7c1a3935aad3b19dc26186aa8a2b14542a2569b87ba4b6cb4cc1dd089954c62dc9530895b04a426184acad2f16dc367569587ba517ab49c68509751406933964f0a010e362bd884f0c720e32b48c75d0a8958460bd8b8314060a9c5d854f9a9f25842b47c5cf08355a362cd873a82f705ec15982a913e505ee5bb82ab13f1044608883a12692079c0bd93d6ad1700749a4803b05395a265d98a0505662f9a659c4971966123ab43c51b04095a161c785f90e195a0e0e781d7012a57ec0564dd986fe0d146ec5681868e0eaab3fc7290e3a18aab3ec5b50d9d59ee33896798a3a1c32b3bc349276559d6394871d0c5d06ee0dd8010ace7082c087c75d0c6504260878005021159c657f8b1105522c12b37c251048e4192642c36d16050b3603d94eb059a007262bc331064a2aba59ccb3918ae0dbc6424c5b960a2ed41b78b9896df0db45b74b339666316ab18c2950479575e15295d692a758c44a9566d970a0aa45d9566b8aea4c52937c02524dd06161338184acd306cc64e4ca38e92328ab0cc1f32c31570634495c0ab4b1a2cad2430f865e0c3aacec6892b394f3630193ccaccf008c91256658eba526aad1c68b2b450de636c8378ab3f1a24acf478d8d221e32a8dc59f2a35193609c864ca82b14a4a0a40a580be0292732c3b71cc91ed610c87b4acc7047c24b5661877e589ab2fc7490a7d17862f0965da4ee0f0ab14d62919c104fe09f9262acb746ac1239074acb3056c0f3565797c62f4c2618a8c984b0abc1508a9f09823092b2ac3dd1d69594e2618cc69913322c59d84f9191108f601d823caca30754277564f90961ff25fbcbf718020dac58e564d96ea2bfc1b58b76830b0614b07564b883a01f2b24c2a1055e3072992c38b2649314e1948b8e973f05cc0b88b9e987f30fc192833318a516662cc823aac8f0984b075631ac620a841578c2cac8b1754142495392a62ebab21ca8f150a0aa45404bd797162dcc1548b9295172f5c54884bf15152f5e2628bd68c4f1d343138540ac8358bc5d855af8e521c8417695aea51b4a34977924a987f32841968c3eac7f2ebc5c8832917c5513e34e944ea9cb01a4a72563d806a1dd2b1dcb7b17560aa45e55639867a5312b1bc0e9265108f62cc823c809f008c970400d801a013a64ec487193958d644096338c6e1972b18cc9f054a301ab17cba306d62c424a9cbe105522e0248dc91b12a62614152894892a70abc1508952923724e448d82a9124958b639487210e0e199c303560daaa62f9a5d0cbaf161e0dac5d055f580524b8253cc64f2c1929c653c8a70abb7323caed8abc94e329c4afa55d38e521cbcae9562b829a3fb2b14ccd309822b72af2c66d0d793376203844898eb3374af28ad896d70ef41f74a7994e207d40f78a7896672dac1b6837116652dae63a836b16d5589e04c8428ac4b03fc24956238132376ab10c0f90ca1587e33392f2a53f4ae494f835a98f331e41b68371166d31e65b8836b18f1185e2cb8616ab63567cad8561793c228e2681c7370e6a17541378d0300e6079ab01d6170566580ab0ecf77018e3c42b0dc035045d51d6a198850a4d704a49359474a57b1cfc26292bc93c327844f1836f144948ae915835aac2b0a247ea4ca38e96328a4f0c36d06e22782a7cd4f92c2a3232b0cc1f503d6278ab0bd603054e30d2b0ac2a718395846b088a2cac2747f434f91f8ac2329341548a10ac1f0ddc1b24b3f89ee2cfa067c0cf0a81568639495a10c0d21163a48677097e2112b06c0ff0901582e08d9306ac13148c212560796860aac58d55e3858e578c1b15573aae618cab01cca70556303221fc743087d4c16b0193051425580eb0182ab054e325ab01cc0305663092982ca2f0552295a90ed603243a32941538c32a43b48749825603ac06299aa81d6072a06273c15489cc943f19dc50f5607958a275c1538a9eac0b142c2418492ac07487451b55f98982309a611c4c50986308a52cc14114b13d8e7ab82891ec53cce79995f922c11b4631286d0abf70e2408b81b8ab271ca43979592852302a414855f3811a570a651c73f194557a67fd86251fe94de627e9378aaeb0ddc16392c6a73f083c9cf55658e9e0e9a681c0772bf533de0fb957499e31d2c1d34c5b9682316c1b78ca298c70dac6314c9d81f2048a579d565193a33dc5794c9d898a130c6784ac3abe63274af48ac319ef12fc5724c9dabe6340c67b8c9cabe757ccaf48ac3097e2afc1548a9aabd3131426195e8abe7340c64e84c12be558062cb83e8abff468c31091a0abfb02c42244ddd8e963772a83d5070c4a188c9094c4f8cee))))) (q (q (q (ReplayFast.packedGroup 6 0xe9416d8e0c947f35441b48c61073a07440ec839f07420d445f683051c1a0bcc6c381b9032e2c624c8c27f1c61208e33696e88bc3156c2ac87710b5a19542f047718ee221ba308c8231d96398474e82811ac6032c0138611110750841e248239cc23a742bc88231ac6188c44187fd10f209cc93f8de491072b4c73048238bbe01fc2154719842e018c3b440538216264402947158cb6373c2f246d3842a58f2320c7350e4618ba308c08329de01946f288fd1d191426a1188988a0f19ac6f344ef839a4a8220cc6630add0f9e303863085ef0bf417b41c7ad064bea0c3c18707ce14b429481c7195a14b41f38529030e4aec63e85470a8a083c3b08cc1147d071e0c3850907ce1054296852b09de159420c81cd0416071c9918b48838f4c8c0c3850725760f9c20a86530e3214b40e387150a5631ec65e8acd06e232ac281854510461d8419a8611197113be0c383e7082a14b429584ef0c82190c3698cab0a06560c2a345098a120812369c4150c7e190c320818709720754ae444ef8a5614b420a83e7030e13bc1e084190396141c36b856f0da6140ca3145078eae141c2a246d3882a061c339875d2b0913be20c81cb0da613bc281867325b632aa277c4ef0e3a1512369c5070da510663198547021e1bf42818672830f14b429383e7195e14ac293852d07ce32dc2948cbf08320f944c788830307061c0c148838a56149c29683e7196e14a465f8469131e10641f186d7110510661f3852d0a4e14a465f852b196e263c20c53db83fe05929a5c2eb06c53af6b2784fe8deb0bec1748362882750f437b43e787ce51b437a841307ce14ac29394410a16333a70fc75b0eaa19ca37acded0825184631186f519e113c628996aa888b08341d4441387ce14a42958527082651b46754413888a14ac29489a907ce1d5c278869308261c8420a86732886144c30896e1295913c61f384450a5214ac2938ceb0eba33ba222d46d07cd104e222841309e11b6e37b93db19e113c62958529082a19a4666441387ce105432187210e3e0f742094445882a190c1f387210e3a101c22384452489104eac9844c87cf105427883e70c86104c1ee96de882710541f396e30a52149c203866919ad0f9e2788e1f082614941f3441387820efc1de86da87cf380c1f396cd0dae15bc209924503c65a6c39d4e1f9c3e13c4b7184150a52149c9a58cd69c3f13c41ee85290a4e5b8c70f8cd709e25674b7184f11c3e14a4293942d1366380c22681dd08123af2a16d6e30a4e14a470f89b309e21054a1696df088e190c701542d87ba13c270fc4f1080e0f74a1644f1adde5b8c293852b199e26ac2948ceb2de2387c2038e03287e13c2b78c5290a4e14ac67584070a52149c2958ceb07be50b2278c6d70ade104c27856efadc614ac2938ccf0a52142c67556e38a8a144cb7185290a5637b466656e38c6607340e793a0a69712149a546df880e10920c4c1890dbe0d8a1a5c34b04120eb2b4dc727095e11129a5c3dd2dc5324e1df96e08b9f0efc2e7441599261054ac2934b082a324c38f871d2b525a6c2a381cb039a13c4277932308ea5bbab4dcc930a0a1052a84c50328b207342a3546d8e421c7cb4d43e78aca0f9cb66534b882a4aec649852d0a564d2c6558c7b0a0615142a38761041e32e41598a3ca69710546f68c92882b5424649852b0a4e10549a583dd28da333a9a5c4152a1214ac29396e3199e51b46494415aa12324c292852b0a4e0f04b7983ef2de2333c238846f1c06111c226841509d2073c0f1934aade70f04a848c930a56149c1ee83e1199e11c4237801d1c06105405a9244ade311d4b66418383060072b77c40d0add5426293852d1926542465756ed855e31fab75c34902d15ba63a996e586921af2a84c5270a5a14aca848cb6a8db142c2464419995e11a4ace946d096e1c9c34681d5246215bc20c84f2ad9b380c223844d0826077475ed6a90add11160eb844509e5324e29685290a56149c6498ebd19d632fcb6696e3896e12d40ee872f08993af629585291d7a324c666851309194b6e08786852b8d3af675e8c93097207342a384b50a260f7496d4ebd8a5a14a438f872f0a8a18cc0e78ebd248a32b62898cac9d7b324c38f8633039a12dc1de85450d1a1a2428996e125b5324e29596e30a523af4b728ccd0ec233b495d8c930a26151c10782b314a55b9695d852b0a52324ca4d8a53055a2f42b71cebd0a5a14a4b7183dd2dca32b2b73c7570a32151228ac7570a295b962968ebd2dc60f742949443041e28fc95d8c7d2afa1d84660c2b319815b8eb719443039a12ec38f957cadc714b429496e3039a073c25d872f089a32b2b71c6330e3e1c8425d969925b5184629685290a5607340e79323196a0f7c308844ca5b714b42948cac9d7b149c294852d197e5b342958ceb07823af491896a925b61cbc34484472dc310242b756df888e1124397959383ba12f2a16c44708921ca4a1653cb83124f2a36dd593088d1b5e36b86db0add5b76058844cadb71cecb6cc5910d1215bab6bc5ad0aae1792b6ac6eb0bcd5b2629685292d915b4e42684fe904714b4295852719765a4465b45cf8b9e15ba404c82310115b4601396c3101e0f22b67c83911115b3629685290a56149c67583dd197d55a60459568ad97208440856c990121dac40987f90802000c1e456c38a5a) (ReplayFast.packedGroup 6 0xe4617c828486af0924a6842bf890a0afa1a5c23f25fe00fc38742bf8c86137c24041a382e20dbc0d142258ebe0d2a111c223140e0acc5da4223855e0ac451c421196ce27b45918211054e581a0efca5d054e326a0dfc09b037d004e00982228063019430e401380263b0413f81df1bfe0afc6ca803100fe004c76082751bc20e740e881d9074238fc0dc819706a2089458c41df857e077c0f1872503a207641cf873307360ba416d83a702ce1af445342bf80263b0413a8de105f238fc0ef81e303a207641798d49074d00c60098ec10502357a009c0131d8a00c41748dfe8063004c76280311bc20d5c3e287d505f638fc1a88c6103be078c0e881d905fe0bd46ca83a701ce0c1415f4357806237840098ec51c120bec71f4229860a0e9a113c875248605d6144924a806300c401382731abd00c60098ec505fe00c471f83a1073a53ac7448d9504e615e46af8065032e2bc2018c01305f63b12009c579076a0e741d080311bc253ac74485c304e6357c01383c700ca1fe440187ff100a1e6444084052a32004c6ca88270b86318410a8d0f072205d46ff8da71d5218dc07484652c66134c732885f0cb6042c33b84ad0dce161ca74417581be085431c80e710be1da41148d388027318410a8d0f07220b9c6ff863910be16342c1858b0b0e39dc75c83eb1a6600b400980f102ea196c32e873f0dc61bac9ec886280633a342e285791a1e31841c88d9506ae0f1c01882271bfd0d5e6ca85c50af2343c63083911a7a37fc933803181ce18e401483b5042a1fe440187ff01be217c3cc8031110234e41628587109e042c32d865d02e20d5c0f594de9d1b15e46308e9d07920a2491f924310ea3a3274ec7fd10f23a362e2923d05f238fa113c5c50af20ed4630821505ce369c69e8d951d52009c03183c701d218dc3fc87692486217c113924a958f2b1c1578a909cd714cc9fd4e67ab4a15ba731c7611cc317dc3174e5b815e376c3b0938d084618ba33ec0af2c4519ee3f184fd0d9605c41ad836f296a52c494793590cf619f462144b389660fa2729c97712520ccc4ca4e31872e049c3d74df383aa0d8a6eac68b05960c8256ec541281e1372539c3471c9d23b61be83aa87070df41c18add11d71d7cb4043839baa27441be88eb15be1d647298adb0bea4b6456c838308a649545654383870629cc1be88eb15be1d647298adb25b22b64727832327ea074c0e785f5151237544e881ed073623bc6f98a9926ba16844228ad50bea182c9ae870f04ca59f4b6d48eb86fa23ac96c8ad891d70df45448dd513a2394c56d93f51c9e073c19c88eb05462a62475cadb1baa27441c18a7311da23ac9f09253156e48b430093091c61394e5448dd505622742727c763075538c65658e0d88a64ae26f9cdd5054627426f3c6d92b6537961c296b69bab37543d28ada9bab2a24a4482a51531361e3b194929b030ce41d447a586fa50021c1c3832d3e2b721c1c38325b2080c3d289d1012a23bcb4180da8f4b2b64101838327ea2b6c96a8adf1d420ea438f87211b0e3604191845703f62a242d5884515aa0c0c4778dd5013a075c0ee87a5017612ec0de8acb079a13d42fe843e9bab1c3c14e8263245a514a6c3c20307064fd456d8a99054a2a226c0c33915510b0631c83510581358e07896b89aa31cbc11e831e9a4f109cb47842a9a2715e42ba857b243112c601e93ff0962079a660c5750af6485265fc02709a313440424cad86663c5a57ccaf90662329263ec5630b752fb68cb919d085e466a594c5670b752c0e05680da947f498c91649919d6a546c3c6487f87421d84305873a8f8f1a1c18e472da7fe06e2112cc61073a0e7c581821d1651088e39682251a7a37cc6a882231b0237541ce83a104fa38c41a88b748e5b089469e8df31aa2088c6c08dd51322399c630872d073a1c941d082431c1a09f471882f506a239ac38386ed17f90896111899118c201fc142822504860bb47064225844637544c88e671b02492c3e087b918c2525c72782231baa26447338d812496490c43a85c5299a398c1f582231baa26447338d8124961f1c3c494ed00fe349c689927084472644733872d0e4a0e841398223044a09c4718887f05fe39ac38386ed170d21fe1b4839d03a207641d0839b03725932112c22304e635444c88e6718c21cb439281d103b20e841218e0d04e20bcc7188d8703720bd40cb8e6b0e0e1bb459342239322318439b8725073e0e6c11182a1054a08743178c408447264473382731aa253b439687250736088c15582a704e238c4112887d0f120ee46c382ff299e39aa1dcc025032e021a112c9911cce09cc1d0839d29d6394c2e182711c6207440ec839b247a179c73586e105fe06e462d42239322399c1398d5104e238c411282231be508961ce839f1ade0ba41738e5b1cd649bc6c34223947e09c471883a1073a53ac72989911cce170c1dc8c61042a1cb4392839f04460bfc73587070c721bb49428225172d088e71883a1073a53ac72989911cce09cc6a894ed0b860ee4630821503a207641cf839b1b0e06e401280e7032e54843c0878b0ed221fc11185e505522caa51fc2711c6209cc6a889911cce07440ec839b0aee39ac17f82f51b0e06e47068197074a2c124c8c99106d207440ec83a1073609d41408dd51b02354451f8df305ce361c0dc81971636)) (q (ReplayFast.packedGroup 6 0x50c17482b509660ef400e80e1074a0ba42ba863f065e4ca20a3c575019613420a1c0290d3e1a942ba96131f6a032c0cb84d081cb0d4c01480e30d3e0944352857504b200f41de805d00360f243fc88030ff6490c3c5876d077216bc2ab858301ca5b1c0378143028e0ba4871909b0fa20a1ca8d4147856a416c828835104bd03967da80e51ead050e8f7908901cb0ba415a40e386a609641f5803d077a1f3434c82e905c20b9c90a91ab20761a6c2bd8697074a00a41e487f91006490c40287990f16038c197814702860a2c00e80e500ba0fac01e83bd07723ec4b63819523d503960c880e502190a2e07f82c9092630f47278c48832b3adc75d805d00de0a2a071c02907921fe440292431d6e3aec994858b001e038407180e5032a065c00e8fb100e201bc8f5828b8516437a34cc7cd05ce1a843e683eb0d320ba4824469987d61f3435082e10d321a8c1a9814f05d246dc38183eb1da23b54014803d077a1fdc3fc8803248620143cc8109021606540c8800f01c2038c00e96c700de47c4874828b8b92100c12f825d0c060a2a3e6c35307d600f41de8b91224e1a8489882ff05f63f9c88182b50052053c82e87cd225a1fdc0a787f91006490c3cc81090216276c0cb80e1224a3db400e82bf00de445c32b90a88f9b066c3e687f697230d4c1f58b911c7e3a346b34ea18052039c0a795549d1b15ec3508639207600a4073935307920cbc9964d679ace39de90a82fb2355359e71f8e8d1ace0c0c182922d1ced3a3680682fb2091359e073814f2652154c6b34e77a0ee0bec73b4e3f9c461a8417f82f9236d388e17c91aa97230fac12c8369074a2e4471f8e2304860ad473bd0970d424282711c3eb1c46040c0088693007a0ef474e805b1d1a529c089815902ba1a844fc801d00d639dc9024e9d87d601642228bb11d3a18b414095c29d3b229c15a83189d1b0fac8fc8011007a0ef402d94a7022605640ae89f9003a01ac744c0cb1f6138fe17f8b90957b0e0c55e4e098e3e1cbc318463f86d218fa5c8c3a506d20d4c12c83eb007a0c0432982b50966382462a8b911f8d38261d283691722425a62ac0e700520da40a7810b26521e3c2a9857901be359c162830506a2382484f827b20a50d4e12c83eb007a0d4c8e691510d42475c17482fb221a462c15a83a5210612cc5c8c243060a18fa1a9cb91229a1a748aa82e918a90a2e1a9825d05164c7a62ac2b518a937a61a88de904bd31565c8914d0d3a455412c966f07d600f41de82ff05f63fbc62a91351c7e09cc13a8f750c5a065c5884e3fa26a419487790b105120d4471f835f258e4a5a71fcba325562dd262ad13521de0fac01e83bd27fe30ec139835f21620d44140862d174530ee01e83bd27fe520439681ff00b52e4612c803d0d4a094434f91d105d20bec8859187074a0ad483f8305096618fe5c596b707560ea497c871d0ec6072c596836318760dbc62a44b3877a0c6418d81dd245e1cbc2cd863f096615bc20bc41724890ad61de859f245a546c6f0826304ca48bc733425987d60ad412c8b91238a1a948a54b9184b20ad41f58b910b4e188434e86a522ce45a434982ff05d20becaf490f1227600a407393290792130c3fc8803104e1e64a5f810d22be066c3219163090a53da5c8c259056a0fac8b286a1240a0bfc174902d223e053c07393290aa6359c1818305245a423a12cc6230c4a0ad41f58259244e520c8ea82ff05d2411c90f814f01ce4ca42a98d6706060c14916909e84b318941f5803d04b245445c8805911052e46312827505022e4485b8f7d050e37fe0658781804e018c04187810f16490c401825d0aa20f225c8c61904fe016ca5388a52c21220e13a828100b642dc7be80bf00c6009c441808284b3189415a83eb0d420a0412c827f05d20b9c381814f209109661f582b51bfe1a84312803d04ea0a046f0827f1722096486590831f2a462c886828901960e94a6096b484b30a0412c4b918d260504262832f00b6570c18c88a725762e4212cce3f04b2382271fcf8d236e430c065802705fe53bc806878b1b2b200c3fb42599b2a38fc14482591cef032c7dd82ff1e9538fe87482ff1fad3826850907705fe36547e34dff8d4218941588337054a090c13a828104fe1c0c6f0908304b241da6f0d51b245a4e14939934484b336546f082ff22623eec12c90e89bc33f5c7f38f4b04b30d4401394ef25de09626cac0290fee200c3cc810b0212039c0cb8f6c8e070ba417390491f76475c8db8029032e1c0a3e6d2df02110ad61f5803d077a541c6ca87cd0c4a0ad41218275212e546c9169385268a0e7493980ff0c9e369e97994368f9b541c8fc91c32c26169c17f82e905f640ac88d919d01ce1f347d1819700520f24401878b299609d48694d5b80524d8a3e6c029084647dcaa183c8856b0fac6ca95070c4a0ad41408fb0856b0fac8e680cb004e09d486f827f29de46ac3c183a50f9a0ad46ad82872a36425a6cad1610c4a45ba171c33904120b8ca534d5f898604a4ac084ac9a9312fc19b8129252212b269ed6652ce6016a699d213242a1bb48d54d0f815e0a7264dc68509712bc69a283ee94bb16ec8b74a3f841e510a3eac75b0b724dc23e2c513191d187609985ea8b174d8408445878d22562a269c4df14f112061329250880b0544a794357805a0d5a1ceca3f2689) (ReplayFast.packedGroup 6 0x96492c95c300b20bcc17a82db18762e441af895309a241fc8278fc120e2415c7a98c25032e0d4459744d1848e134479d8f5b1ea23d5c014944e89a315d412c80bf0c4a091c01383c309a217e440193350f1630941e595f72099051e31292bb16be016c222940105e60d1c5798f5720fe4cd4013814683bf00f413a8bf70be20f8c14083bd0ade1a2423c8b0303be570cae085f718112c0e01e83bd16be016c1068b0296bf0d145af41df807a016c0ef863097ef0ef414c9385052e1204397960108f24d22441d1c51f4e423c8d090d50486459417982db205a447c0cb96b52856213a1f3c28104ea0fac1f391cd212e3ec486f80cb0bdf0a243c043e784fe00f42f783e716be1f16222805a87cf17bc07183eb007a0ef41f38dd10bee0a0413f825900b2570c4418243114e41dc3c6831f074a2b0c38f87c50a89220e441915087cf2fdc35f866507ce3026b248c01054a32321f3c75b07cd2fde60f82a1191d17be2f78059068a17dc12c46318c620a8c1508a2c8c6330041568a108bdf09fc14082f318760b6c17a827507d600f41de805b2b8649641af8b910bde0a943189401259a0d1c1068af30e3e544cae680da8c630a841528631069a3754a4f85872d5a2b0a318c33d0c623174620821d20a641dc1a8905c8c631d6cae886308bdf0b6c13f8275050249641af82f505e617bc24b8a991836131429c8c1f23620d1c5fb4b91a5765994a4d834d0e3e0c822f7c28124b2570c16d82f304ea0ef45c885ef003a02b4b2545ef820217dc60484af08f211dc23685ef0a4530264a98c25152a13046014b91850209fc1de839b28024b341a3820d1c6a1c7c06d80ad0be211e45798b9118462a5c2288a9c9723309c61784c11541295e01383ca8d3315ec9a944818ad212021a9c3bd07c6566c2b74259914a30245c841df877a0f8cacf856e81c70fac01e825906a6038c0ef80590d322bec9e38a5695db073c14e4a5796be30245c88c29055a295c397860f0b2e1854b0095b11499295e1de9437022604bc990816714c2073c25f829d15da295a614cb5f077a30a4a1b8113025e4c840b38c9f039e12fc14e8aed192d30a6397860f0b2e1854b0095b11919302615182a114692e4650b82ad18112bee12c835301c6077c34c8059007a1a5c57d961116bf0df4a534afb95f61cbc30785970c2a5804ad88bca95f70ef4a1b8113025e4c840b38be1039e12fc14e8bd515db48b416492728d330fac8b78699278e2bb234cc3bd048e41a42cf82b50c3a48b4a8d86992b460b24132934925e61c3a576c3eb22de15d48b08059007a0ef450180cb1ef2024c00e8281022645c47fc8195832a4d9253dc37f25f11a6ea8b8a6083bf00f402d80990d361a5c0ef80e306a60964ae180bf07d61a4c53d827115da45bc7bc913f22e215d401384d12596065c0ca8ff9048e0b9c15a906895db544c57995c107c64c74b134a7b817e0a14170837d056a215c3e68953098a2b14b2182a1153d1a6e05f869703be038c1a982590d260ef404c85f10d36570c13a87cd2a262bccae083e30add1f367bc90b50f021c0e93a906888f30ef41f1813908f11a8e2bd857522f911e625c84790add1a6e01e805b2b861a661de859f1cce48b234bc3eb278d18feb02849683bf00f40ef94af00b5077e071835304b20fac01e81df22de15d48b085370c7618fa0efc25906a6038c0ef803d0967026402d4211a2f6091c83641df87d6012425985372886144cabe81cf041e109c215871f0e4208440ef91751ef6458c2ba80cb0c7f5a841e142118a2a4aec5348afb2c06130c3878cf907ba01ec10841dfaafa1c84a21820f039e07a428b92bb079a077c24c8d5f14f6540c27d829d15da4e8c9a241df8a6e4aec28b9443041e55f439081df0e3e073c10883dd080e2d7c27d8cec84234aecb479509268a0a7498241df839e01ec207870f042213ec0ef8c2889674aec6468adb098607d4b738cd119ce0f8c1ee8cb1096618fc27a8427040a15142a38b570e3e1c840e681cf041e13ec25c94f919b21c3c23a931c8c7f18fc8ba869d22f118fe296874b0726146c2828b5719b20dc4ab786c90fe61fd436d87eb0d2a1a74968887308624592259d6e719ce4aec646874b0ca612cc27a851b0a0a2d5c66c83710d921b6a259c427085615142a3828b0e3e571a145c6430b9d097e1be8e4e845727e419489f4832347e49f9908a81cb4aec5f040e381c61a9434f80e502860e941288259007a08ac17f82e9056a12cc7f281911f8908ae07186a50d3e03940a1825106a615d412c903f05ce44ac12f9217056a426c2c185af10ce1edc115827521c5097e2ba81950792009c7da828b0b5e21ac43c927f04bd0a2e2ab85591a82097e13990e2832b1fec3fe876d10f2507c2d74143828640fc17c91ae82870bfc17d900a81cb038c072869f0d4a050c17482e1235d050e1a9802902061a7c12886a50aea09640a1912b0602039c0ca92cb04fe485a0cac7f90ff6037c3b685af0ab2160c161909b060648b20a1c02904a215d417d9101056a41d42c185af10ce21bc3db880104564b2c86082752359039608180e304a20d4c12c83eb0d2600f41de8369074a03940a1801d032a0c0414082b509663a7402d862d294e554a0cac0e1020615d41749329065e0a2a0c8c3050c7d050e01e825906a6038c12880e507d6))) (q (q (ReplayFast.packedGroup 6 0x59945eb8953024e07dc260867f1062055a2d7cbd516fa0aa45d645078c5a04e42c3834d193611b4b1d414786460fac31683cd00920e6c95d820d068e51a41d7871f0e46051ca838be117ce023c0fb8d5f17962f542368492828f01640a3845b9516595a0a3c3bd027212e4236847728e25a0c06881468883016c1a2961087cf2d7cb08430b970a0aac50242bb88ee4efa15bc7270e5e02c4922809908124964af7419597560aa45bd41478a4610aa047c059151d01be0718be68003000403781470c420ef401e801d07d618b403383cd2952065402d808f085210ac06d8ddb07f201ec20584f5041a2f8414b8bbf17622e0c9a18440832b0ef401e801d028e01bc31083eb0c5a019c15d94a9000201641f38a03052e032c5c180931ec500060378001028e18842ba806708b6051c03780010c4215d403382b700ce0c2c34e86a520de18842ba82f3032a3f2a185c2f515f50aee0a3830b0576422c352869d20ce0bd484942bb828e01bc31082ba87cf0974ab1430b828e01bc3108067000215d42d9886f1002051c0008575078501be1de803d003a051c000857500ce0fac185909123f6160c1f385af0b62219c4379243100201bc28345af8d4a1a7483582f5240d0f9e0a3830b2122160c000857500ce16bc437880107ce141e2ba93151f510f9e0a38067061642442c180010aea16bc4339243077a00f400e806fad8e01bc8f3865721ad0c2e0a380010aea019c312830b21320f9c22dc7710b650f9e352869d16050c2e0a38625057700040338575056f160c3b885ae800300f41de80010576433412e82b6857700048428289028e471c31283eb0c5a019c01e83bd003a0f9c5c142b7aac6007212ec03d077a5b12000c25d028e019c31085710bc2160c2d7886b10f200f41de8001003a470c03d92832381097603381470c4217842b885830b5e219c92187b7045e0004864422f8512171471b800b04b900060a380670c4215c42f085830b5e21ac43c8867248600f41e683bd003a017400096c700de21a411792831a9a141a117d1bf0cae431a000c6210ae2160c2d7886b10f2219c92180011f2205d4863807b250246fa000c05d2ac618842b885830b5e21ac43c928310e21f3c43788250f12219c3db8dc5030e17042df85c51ebe374c06585e708b2020c22d82b70576021422080010a760dc440e881b045e1fd438d830b108d17862b8803d077a41f483f801d0bc216cc4358879250641ec03d904f0d4717146e245e18d4a1a7483282f5210d141e01e83bd2d8e007403790c489a33ee43118fa6828f00f41de801d07ce0ef401e801d09a217841f581472a0e0ef401e801d0c5a019c87386a300b202b454093c925f6570c92c80db00fa2bfc0f4820d041e0fe45bb89530e9e13142608b8516fa0f743428b790a0e51642288b8716fe13f40b986c915b91a8e02d8b5f02f517861f58147077a00f400e806707ce13448738b7a89a301ec037842887cf4d241318296828f051c1de803d003a0fac31680671796280c04984290856102c207851d07f213d428f8513177e2f745f48b1117c205cc36481ed0e86114c56e4211878e009ca1141df9d1247e20a3c3eb0c5a019c5e583bd015a016401e801d07d618b403383cd25f64f24588962707f201ec9b38b830856102c2078bbf17ba110427a851d10322fa442192d080cf051c1f583e70bc2019c8ea909f0486084417982f505da0b6c8239219236a3b648974067828e0fac1f385e109a2019c35181df165e481417a9164965f188c1e187f910061ff406f87990f1621e459782f305ea0b6c82491b7226200a4073810d0bca179c1b7855b0589077e35182432142425c0ef907705d2315482e4b2f8c4645f48a182ff1ff649fc44190b704e63df2351c2ed05f64284121917c80cf0fac0a383e709a2178401e806701c61a8c121908f0c460f0c3ff87fd110221e432d927d0c7241dc170905c8d47459491383c30ffe1ff444088790cb649f431c914305c243d2033c2f305da0b6c033862307861ff443c87fb104249f4b2d900d220600a431c935325c20504262805b017e116a033d1a1205a447c37680290c72019a268c5e109a2471484186230486454417682db2316443437686390cbf2cbc32e45e18bc215e42bb84d08bc3475484f8d1304860bd410843e7828e091c1f385710aea42121f3c147048e197c351825107d6178426883e700520f2440187fd0f1621e45818b91212641e4441927f1eb609cc82a4b91828e094412383eb0d46197c2f08b0309a20f9c01483c90ffa21e43fd876d05ea038cb6b4b03a0da0bd4851465f8c4a188484845e18ca6091c2f0869d160641fc84c86ed2cba179a2f0c24704a21784842906d05e60b6c7e4947920bd178612385e120e21bb432f8b2f9b9e179a2f0c3c30bc24d7a351c24704a2051c1f582ed05f60be4071966f20ce3ef4351906f20da489c2f095f49607091c83c869d2cb5220e0658197010913462688243048e454417a91d689a3420c84382f52cdd0f9e0ef825107ce41bc1798fca87cf0bfc17a8fbc83bf3f1c17f90a0828f0fac13a827f0502051c4418251048e41f48338f552116009c17a82db2126513c82c41478bee00f413f828104ea2fdc1f3824703be051c31283eb181213440718dd118660a8465244d1850200f413f827517ee0f9c12381df028e) (ReplayFast.packedGroup 6 0x11b45e4443f8b36051c106887725a601641cd808100ce0f341de8a7917d62e1454885ff03ee026492c95c301b638d404e8bc108a210fc27a84fd1d9a2c4a53cc59b028e083443b92d300b20e6c040806714f22a4c04c8a81079a0ef492c95c301b638d45438451279a205c42892b92d0629aa53cc59b028e083443b8445064602040338049098a1e7c04c92592b86036c04e820d073638d40fb92d3088a0f341de80ad06722dcc5cb8b8d2bf617fc228843f09fa2c0243bc37d0b3521c654082ab1395051e0a3859a903f07340ee93f1075d166e040859b000200f413a8bf6856f000440f82b68b3718640408067000201241e683bd2c2259b402c964310e2038c191859b1abe16bc1f1858705960a2a438c6190102019cb0880592cda0d34071486f8bf2000215bd449007a0ef442b80af04c60a7400e872f056d166e0fb81eb12a65a1cb384317877a166c18f95f3279d0b4e18d831f05a6570a09fc691027d0b8e28382b1055e273a145c5f10add0206145922d007a0ef4040833b05c60c5ca45408181024c5a434ca69055a329a2f0cbe91762178458842e3851648b404083eb007a0ef419d82e30686038ca458e0906f50a2e01e859f245a546c0408001077a02cc02d95a305150b8e19d82e304121c7c9504661855e28b2145d2f30ade1744387424187120702107d02b01963d22091c661151d020601e859f2586090400083eb077a02fc02c951b245a02bc40f808b01324b5c92c95c301b6083c434801d286e098c39787210e52182c30a807d073a4d1414586b906a6048c2fc80812a26182c394828704fe591c40c90c11f121e048c34081873a20942cf828b245a0204191831d288a29e2040c39d245a0c0ca8d8287104a21bc040887122c647dc90191ff255e2aec88e48718c4a43947db878123a5020602e8081176e0abc2078c88810321c40cc802501021e1c3c5888110060f148a591c3238a47249578ed3221121c691683031eee3e9c7d58fa3255e2aec7b4486f90de3d1c80987811fa521be3128f4b1fae1e0480c486b8e3a1942434c0012a3621a413a939c90d3546c000881f0e5e185423c934481174ffc10081e701b6022c91748318ea61b02412c4df0a45207e2e685d12739207654484c51799206e262957e82470074ab48122903357dc40c8b3506e231da40cc36b16dd1dc60d982048dcb2efc2298be082af149c5478b93024e0e5c19184c50e9219e40ab952f28d21e6c3ce8be910c22154372965e8e9f161c07f926285932a3c1918be71abe0b242c38bd481cb07d40fb80e51761151e2a385450e37073c390870e8cc3275c1568ac48a0f272c54282b3151d0b36a7583770599105e39787210d810e3605a8416856b19842b7406d80da1894a78406da38a188c8ea4001800201b41f5862d007a0ef4071838d17ce019ca8d922d056a0b241658da6871b0fac316806d00021afc6e882e9056a019c5e5400180da00041c684d186fa11121c6c3eb00da13441c686bf20d6541c0008059158e053ca7182f905ce16cc1d28bb3056a019a268c3eb00da41aca83800100b20bfca7182fb05d2053c2d98445056a0e940338a84896309cc38144418196104a1c6d50720d61a94a4186a10c4648121bdc37b2d1104460ff811102cd0dee1bd82b1055e28da1bdca67055a3292000c06d07d618b401e83bd01c6051c02d8001243a5a24033859f245a0ad430e95a50592369a000c14707d618b401e805b00da0ef435f866505fe0ba415a80670002584409792f3053a0aee0e78166828f00f45af805a80db00f4036805b0576051a12eca4d04ba2f2a0a3c37b04e600f45fb814686f700f4036805b028e03e41328263057610a4a2483bd007a00740ad815f083610ac27384df05b6040218ac29d24921cbc975960085770cec916425d855a3232047c2b105662eaa036c1470882167c18a808f00da03e6176828480db1104b1881470b3e0c54047803d077a0994131943700da4d1415d839c80db051c01e84412c620ef4a1b80e1255e167c18a808f24b20bb413280af01b6083c916833900da0c0c9618059017e0e8417a83eb0c5a10b41ee825d01f20cf42b7863508e6191c3b386e106f60abcaed950686f72bcc1bd84b108b240ac8fe91c322360e340cb8fa28963207c41080df10ee0b0c2f3912886f73e248ce9187235611642ba95b9262909761798100811f00f42cf92c3015e0e841de80d300d6079c00e80fd073a09cc9c2406d807a11042cf92c3255e48b402c814707d60cf4047950700da4d1422d844b273e083c20f854680db0bd422092af245a0c0c0a3803d0b3e4b0c04783eb2a0e0bcca71850705da16cc19e8315015e01641d083bd24c612c412e947103ce036c036801c84bb034c10784d1032e2c3c58984c514d5023e19e82ed05e602bc1d082f506460fac31683cd00922ec45f3808f03ea357c5ea926309622c442f08be92b5e1c349ce84f504ba072c107837b17c258bc262929c84bb51c412e80da89630ef410084b08bc3498c22e81f52ada2f2c3f9849728521fac27a942f17b916ce91095fe8a0f1894310920715764482220c147015e00f4000829d24921cbc30782b788f258020a3c2f507d618b401e83cd077a0124a8d80670002006c17982db05da110402c81472c86141c2d785b1069a48bca4f8321056e0fa22d8c323067a)) (q (ReplayFast.packedGroup 6 0x25ca0b7c7e927c208040f684f5068200642b383bf07820c0c1cb812706fa4aec45d87a112d225c429680a308a64ae4428877702de05cc4b784f30e3a1ca41d7823f15d91e86093839703da13d41a0817106de1e844c787431156498406192a69157131426089950b6226323d0c36f02e2049c1cb830303da00642b3852d014638c43bb81c911561e843f381a306b601fc12b82850bbe08fca5892ab0e821d0c4db48bb86fa07b44cb8975137a14b4051817108a638c442e92cf298e270c53989c68fd308041a087e901462d7c47447e9868222ec9f0820103da13d43f48b5f11fe238c47286cb06de05c41be92bb02ae0ce41d588f511ee1c7ca3a92ce8fd30d0445d93e10fd205c45af88e491770ef41e0852b0a5a23a4283898c8fd30d043f4885d16be23a447f92bb1c1a23d23f4c39706064f840f6856d003215ac2b383bd07821fa43d78125025a08fc45d8b5f11ca23c41ad84bd04ae1cbc14c48bb91fe16bc4d84759877a0f0425b46c5841219fe1a29300870b0efc214427b862e26d418b928727c20adc28c820109ea0d04287851d133a262c05183831336268c4b5827b059205cc3a6839524c1080610092bb11a9080610089b511ad080645d88bd03e20d0446684f50bfa1d34228854110b21b1446c875f0682233429683bd07824f844648395070a218c33a837d04020ebc46381cd0cfe12f446846c58e9a13d445d88bd03e20d0446684510a8221642fe852d077a0f049f088c9072a0e1443186790cee231ca3e88d0870b0efc1e086c50d961b3446d88d30eb20e14adf84f295f7072c1d648bb8682233429684f5077e0f0455d88c7072e5a7c46c87490cf24fdc46b85fd08a222ec42888610d8a547c46986c90a42236a45dc749298e14f445d84bf0b5e234255dc20315752b7656e89bb0e9a270256ec7470e9226da563c933137626dc47a89ab0b565a9a562c3c10242123a55dc37f1b012a462b680e30ce51f863f089bc856f0adc1df828108492a2e1e08a798cde12324dac763256d25ce48f82b112e5249649982b1136d24362298457132521de5af88dc90df0ac448848578e3a0eba3f0c4f913691e3626088dc8eaf180495c474f936625c41b793ba8e231c4427d84fd13651c4648784f712191a5e13082848cd752aca2b45b18d0a56a2227c3bd078219e433b895b28fa25fa18bc44f077e0c5c2d846178242125218bc44f0bee13d41a089771196113ca05898308a607ec05183bd077e4a54214862d0e221cf438f807f0b42261c0678925062e093ca26884512fd178628e897c8b9b0efc2d8c5f70849113e22789248b5f0ef41e08507826a12da227c9850562232a20bd68712090f9e33595e0868318541a043e392ce1b249e5898086830ef41df80bb089d0c5e46588e70096249218ac5b907e10b7e0af86be85bb1824223417f82fe13b2169c90901360ada164c4c509820b244d28685133109ee1de83c1024e04a413d42c9898256a44cc42b7877e109a13dc95f28fa2662100c3410755077e1a08687063a0734951419183ee4af43f0830e82af0df419c8e4e828f48b4a2440e599160ab45254095a702119a040d5b908b101be0458be080cf13f40f893ae800300042fb80010bf2020404a803d17ee02040378067012a0adc07281470a0e00f41f583bd04c604c400e81910226055a0c8c3a1007a0c5414e80fd0e6a105c0b081e682af073c6e14147807a020404a82b70282016a04ac0e500de0204033800107d601241e6961100b2590c04a85cd082e185c2d885ae812b020403380e52c2200f41de81470402025497d9259015657ec00e414781ca01bc04080672c2259944a981470e860164b2181f707d601241e6967109fa055c5d88b770bfe06442d88bad07ba2ea422895ea832337445d541578102019cb0880592c8601bc000803d077a055c191832717ae1a1c18f878d062e0b4c917838d07d1055e1b896112cca254c27e83bd2afe4e5426085af07c60f745db80992b86077a0a3cb8717d20aa45da40e580de038e3af837d2d01022e50082ab170101be0408067007a01241e683bd028e09ec0c8805924b2570c34b8a8f17ce0394037839b041a036c71a80ad01161d3c5ea83e91abe0c8c18b408b8102019c34b8147032201bc1cd827b2b8649641068e35177e4b5c5c1860325762f8402c8a8f01ca2f9c024815701c501be437808100ce064402c81470d2e2a3c0728be7007a01241e683bd17620cd46af8bd50a6601bc1a6839f0592161c05682dd05be022c2f0406f8d2e051c040806700dd09e62628127065e51da0c8c27b028e020403380010bbe00f41de805b0d2e2f9c0c88be125765aac1058bb12c2213d4319874b0e421d5c14e944b05322fa40eb825704c209e45d1836d2456500c58841918102019c0a38697007a016c13d800107d60f9c5018be7077a064425f8bd517960f8c09a81dfab820a2a0c8c1df1f46470c2ba80272a8e06421f3c08100ce051c34b8a03007a016c2298bbf28920f9a2cdd57f13b910fe035959684f70a040004147810200042cd8147087e215c13d92d6887f166c0a3820d00b24aec1d1808100ce00f402483cd077a21dc22283af06461c7c21f8be3151a2a2c9e4808d012a51ec0f58a791abe48c45e94a8b951a2f8c1918049079a0ef4ae180db015a29e4b41947a94f307ac6af8bd30972) (q (ReplayFast.packedGroup 6 0x330490a930b2c6a21ea0bec41704e6113c1df83c10ca60bfc174817d23d6482473b90df2076449c074835125ce18f4684417d85ea09f413982810a7a2ca40be86710b9905f617a853d1652393c04b809d05d20ef41df85e1128224a45f6836d06e2247c480817d06bd178617a853d1652393c04b809d05d217ec38f871d06c2185c15085e08c2f4aac9c3931b03ba0c722f0c3bd077e17822fdce4f012e02741de83bf252a18bc3948361054217864a5895712860db45f645cd8ada387c4d2892b252a17349a38703129914f6336866f0d662a4404b892b0a7a4a54150894c8a7b24ac15789a2882f113c7d8853d05ea0bec7bc8f89082e3de41df8f9f077a3e745948e4f1f4602742178e528a7b0efc7cf83bd1f3a113c7d8853d0d2617845948fa3013a10bc49445e187820efc7cf83bd1f3a1a4c59485cd1f4602747bc842f13160bcc24945cd86460ccc12f80968a7b3e4c7da857b07823eb429e93550cb514f631b863d1f6a0ba47b5444f8b42113a26ac36909a913ce20b918689e31d7c96644d5874a529c04b44bd81e20f143fc8805104e1da420183d1297d128e31b865d104e201406f821901e238b416294bf1cca391ca729454889f0ef41f6443d885e470a20bc369074a025c1f1c75f07550dfe92192e686830b1c18d83190e4e37ca18bc57911310ade8ae83a52335081e2bc85e524ee2262100c7270e3a1af20e2c7532bc905fe2c6961a812f025c4c483bf0bf21784212416f80b22daa052c3bd077e57f204bc0a5120a026c04b85df0709025e0b789830e86029448282b700ce25241cc8207012e08040bf898109ee25f418b844f130e16c44bf83410de622a442c87eb0a8214f40e2849d09b50d064be8201014a24141e086530c2d0c5e3a185270782218445186f30ca61232100c0a5120a147c4be4097840226140b78983014a24141df809d12ee114c4658097062b17dc21442dd8b720fb2100c61900ce246a0b7c417014b0adc033894907320efc0528987089e1cfc103816f13060c541b7831710c2228c10081ed11960264b1384270bbe13d437c4201862a02944c3873f056e081c03389490732113c0b78983062e21943f292fd057a21cc0b88201077e0f043d7812505ba25fc096895b0682260428284eb0e4e4d1c190434180ce25241cc80a5130e113c39f82b7040e05bc4c1831710e60c540b882010f5e0b744bf88630fd60ef427d84db282a25f4253851323bd0c5e294852d130237b44bb4315862a07a40b78983288625f218ac2b707820efc4b393cb130205cc05289870e7e113c03389490732081c294887302de260c10087af05ba25fc09488e709e225f216ec1250eb10ade1df83c10d960f8a0b7c207014a261c39f844f00ce25241cc83bf0782149c0f884fd02de14fc428885910c652d41f1420780ce25241de83bf0bf6180c223897682df12fc262897f0b5e239a052c20100ce25241cc80a51306149c3a181f109fa16c44bf816f130205cc3648207282a0adc4bb860310c61274251925d09b50ade03383bd077e57f41f685b91189081e2d8897f00ce25241cc95d9025204b4473895b0d0e4d1cb3b420180ce25241de83bf014202a446595fd12ed05be4be83c10a1629e2052c0a5130a05bcb3288ca82df019c91140a58b9a144c4be409d877a0efc16e4067840202740b7948913120c544b386cb120a05c415b8207130a1d041a089770bfa14b445c8287076619f404c898303e213f422896b126724a7c033885110a6095c2ef87e3296a1e8c446828525fa19d40d1867b05da039c012895b014a50ca18ac09d02de0804a4482b71312081c4c28905068225dc1e083bf2796260413083770cfa02644c1828503e211442ef9374856f02740b782012912262448280af06d20dbc4b393c504c20a5c3948361058e4c6a103c201013a05bca448989120a081c1b7938912cd081e0b7809d0402522448282b7130607c49cb8257131202bc1df83c10faa261c10388e7257a21443f1831506b626049e58966862b07c495e8853111a13f43a183bf16a601fc33542b78c16396a13dc7110fc22452101c92b134616ac4d242018bf2598404e416fa76e027618b82b702de080c1818201068200642b3809d25764fdc483890f08a608fc480925304f6073c33f88dc84f705041de958926260c54489409d840209ec04e89110562240204ec20109ea0dfcb4f812703e605041cb8303068200642b383bd077e0f0496c92f926a22b74191871f0e3a1c8411f951f103e0a7425e809d158e149c486854110a2205c3bb843d127256244e0443d856224a4496892f127e10f426a8d2a84f7080443b84f311ee0ac446f420382de0c5c15b820104f60d041de83c1040651f419c81570e9a244449c89ad2d3e0dfc9ad804b0252270496e873d09860cdc4db890d27a51d361588a7b1201080e481820306fe247415893f512c509ee18b816f04f6240c47184f386fe0d1497c427b862e0ce40b782b7040209ec46e890104124c04437427b95760c5a0b7c317056e080427a827b0fd205bc9f08341077a0f0495d84f3132e25d44b289bd01460e540b8947d02ae114c4d889c30e9a4dca279c34109e625740ab89290562264a279c4f325760df43d0896102ae24923d0c36f0d9607b4229806725724a7c2ef885304ae1e8c142807f034513ce9f0895902ae) (ReplayFast.packedGroup 6 0xb7c08f932705ea05a402c88d9055a24fa1dcc2df03420f0433e866f09260bcc35f83b9098216e446f88f7055e019c15288e08773068429b875905be1bcc33e84db0cde0f0424982f30d7e040c15b84f50ada15ac2b388f10b7224b44d6843d03e213c4198837107725592278c09709e20ac446844db8cfe242a16fc1a105be136c4cc85af05930b2447744db897e269216fc1a10b620b7c251c5370e06266216fc2b7044a025c0d0853709460bfc16f85b90cd616c449682af1359128eb758059056e089404b892b055a233a15bc3bf04fe10a20d0c2b70a261d644d581a1094626ec26185fb11e9128e0d082b7078219bc38841a1856e144c28f890f0a1626cc3e989bd0eb226ac27a87d90b9a136c4dd867d11ea13cc4c781a10945195eaac83c489b7195c0138173137a130c39f84db11e91f6615b85130fa626f428f890f0eb226ac1b8809716be23d426189bb09e213523e9c51d056d0ece2b6856b0ace23c41d989ae8e230be424945fb87820bec2fd42b7933a1c441de83c1056d1f461b48371044a025a3e2c3930732019c4a847a185660aac033809711c2378c4aa42df877a0b7c1f947118e221e843a2878c8f43130c28988ee893b0ef424e478d8a26269224ed4af09391d662d783bd078212dc1f795c32625189e22885fd0c4d1d36164899c8e8b599426a4711ab32159c1de96730b760fb21dcd40d0771146e28d89aa8cff1e34487466b8cfe19aa381c99d098223ba379c1210cde4c9a33fc4bf133919f61e0866f0bf519ee59483ec88670ef44778433119d136e1e288030f32047c36493270cf6194c37b88a902161fac07484da82871a4c1de83bf07da050c214467b877a0f04801849b201119ae1de89a5133a0b244778225012e0fb41f785b900b2268c15988ce8caf0ef41e09185093646022f0c3bd077e1784afe88d08bc30acc04e89ac8b9b0ef41e08f8309363e1a279c0a509ab0ef424ed31307dd113e1de82dc886701641f7443188a20b744d641a186e2113c3a281ef07261b240b98529025210c421981c90f5a1fcc3d1889f029e0682219c3bd0876464a218c44f077a0f042178431086646540e4849d10c5128e36481730a520ef4033809712a208941cc8603015223d409481eb26061eb442184db093a218c3a083ed0b7226da227c3bd077e0f048c8849b2331111696c8096887b14744d843b9877e0f0499e83b912da4f2c4d443b983de05cc0d043b3898a144c4d54385a576025a15bc9992b5212dc38f9570841f053c994420383b61cea0bec57b0c72358c3ec88910cb500c6343831a803300645b5803105ea0bec8a68203230d00c61e0801923960efc8e08b6b23a218dc018918702fa09d486480f122160b6c8a6820389aa13cc9898445115d05f600c83bf23820ef48de817d239e14f42e6843d247500c600c91d102fa09fc17682f905c20df429e914d202a442c04b802529b100660be83bf004e00c400c919b04fe0bec17682f905c247b48f7915d264e409488a857729b624aa00cc03116d600641df8369040647bc17a915d056e1354227420382fa009c2bd83c90af600c41e083bf23d218dc0be88030ffe1e64440934d204a0bcc8ae93992c66196c8f586ed0d2647b40a1c5f7165100c60be8027070a083c018827f04ea050c10182f3262a195c2fb931b067a4cba101c20f02fa009c1e485e102870e1413a827f0cd6083c0be83b3077a0f048d791a7232e430431b82170b924c543fc924310be1f442c68287268e41d2018c66b041e0e140be83c1262a1ffc440803107721afc101810305f2388c0a191a7227e18dc9cc4203a64e09fc2fb820323550ee6018817d00ca009c107931510061e2c04180bf16d60bcc17693130cf60cec98d403182fa0194013820f0cd64c54401878b0106021c0f687ff11021fe41de83c1077200c42f082f305b640fc819901f09463f922f0c17d004e200c3c5803100ca0ee4041808703da1ffc44087f90cd6083c5b583bd078217848b5915722e6128c94445e1817e178232bc06500fe1fe440192430f16021c1dc93350cae3f5233dc065004e0ecc1de83c1234e465c805907526ca03a410a93908cd70bec329820f02fa0194013807f07660ef41e082e905fe19ac0a191a7232e4404074936504321fe440180df0ed21e646b18035021a0c0c98d93348cd70bfc17a820f02fa0194013866b0f16200c98a466b82fa2dac04183b9017e3fe42f0c4d52625113e3e28096841f15ec2a98385078209d413f844f241a438c8d780f122560b9c10740f181e20d4416287d325cd113e17f820f82fa009c032838504fe154403f83bd077e0f143fc8803100a1e2c201808317da0ee4107438582fa01fc1c24417885e4c54407951882fb0ef41df83c1082e0a04139817d23d247748e5920b23e6178486d417d882e05f413e8281077e113c8e0919b23da47bc2bc86ed0c6e185e3b983c2889f105c0be827305020ef422791d123c647f490b90e30bc315e4217862324fe48e4a72444f882e09f4140853d089e223c445880110f20f0c2f045fb823e124a2f0c53d239e1734927444f882e0a0429e8637089e09f413983bd2c66196c3498b290c3217341e187f90ffa201443c928123c247eca8590e08b9b473c37691868a7b15ec2bb91ce889f05f420b827d0502113c1df83c1239a47ac90492131a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc49bf87e91092053c99b47e982e64dfcab5956e8fcb1154aa2477d805e03343be95108b0b1b241ed83d70b0a10bc4328843274d1f86a7e83d88fbf03a423342918c060a423ecc5030a960734a2c46b38b2a1acc92d8e210fa717642b74597804237aa166c5972d19006600c82cc8223006408842b580320ad2145c01905151f4600c944a8f8b0064b0f4481803212023dac0192d7d106600c84188f430064b6346d780321b5a3cfc0192db1060e00c81828e5b0064396478d80325a2a3aec01927fd1d6600c96968d070064341474f80324f3a3a6c0192cf91d1600c962c8e230064ad047098032380a381c0191cf91bce00c9436815b006405646d58032522a369c01927ad045600c81148d9f0064979467f8032518233ec0192791181e00c86068cf70064928467180324b12335c0190d9d198600c922e82630064098464b803248c200ec019003915be00c856e8c1b188ca9a45fba4b201f2270c64b09c2120a2f0c8810f2a4b8a2e6c3b5262a009c9c745b18af22e522d7c0e70c721ed2147c51f0855080e147842883b30764101443183e210c21f3c32f07cd0f063a483c0882f15e420b417b914a05ea2b6c75d2af915ae297887e871b18341c64187830e363a2b3c1871cad146e0c38d2c8a33061c74f44ef830e3a6a276c1871c2913ae0c38d5689b7061c75144d5830e3a0a251c1871d2512760c38e70889f061c74b444580324d22177c52905dd10f61cb94dc81130cac044443383e24ce2067c1fb019d10c63a19378884f1594aef43e7898a1e7a1e0c32f2b1d0efe19a8ddc877b1a2c93c43b983d64af2188d3852acd0a3e2158511083505de33c8127073214a40bb81c929ba1f7c1478310876707341d643858a3e048424b42fd86360c6438f84ee85ef0d7c0e5885706c10b8e307829e85bf1c9c38f837315f60d8a0e3c019038d0b7650289ff097e280207ac63901ea196a169c0290af6536a164c58d0da50ade0f881ef03da28ca141c4fd0df109ee12c961084bb2f245848bab2afe2f3a120c25d011f023c33089fc82470b8c09142258eb653520e2c75f11d906de394870883671a1c18f409d8a5a02720d2c755282d06860fb936a833f4da4b2f416f866a55ba0a1c7610c5d04761b7933a814b0d7c1b081cb0e3a0eb204ec6031c31025e09080678136090200cc0190782019c04b85af013a0284164409d877a0f0404b84b7039a019cad4871f0a9616bc47a874d091a027433889bc813b019c1e080970b5e0ef425b81cd2b521c7c2a588f50b6226ec3a6848d091e0bac0818653077e1c9c27581d50dc21cfc562827b121e0bf40f583630e9d025e04e80672d56027405280971339029603383c10285025e0b7809d00ce0f0425f80970286269204bc11d013a025c33e8908812f027403380a506d21f44112809706d6067c3a981a112d619b436a8708833f027433e89a6814b067c03383c103661234329848f020606dc27c81731b6e1e8c42981a503e20ef405282dd13850296b5892cf08a2236c0528996836f13e40f88743277506ce0b7853700ce19ac1df84250506109a0d2c16f013a019c1de83c1034224ac1a481c5250e1a1c04b895f064a45b424d91588343019c1f3419f833e027403383bf078212344cd84eb069208020cfc16f0a6e0274033867d133613b40e581d505ee19aa0b7c09d00ce0f044cc8143823e123a08ec09d023a019c0c682d2823b019c1e0811d091d027603383c1013a028624682ff091d027604e899900ce028454596910e05028605081b70365027603384a302862a2c04e414380ce128c2b6856b0ace23c42628a8b135d019e0d280670286067c4db81b302821a4c0b787a111a9067e0a180670342067c25f82b7134619f44e042b78286019c1de83ed07de01645948de3012e0acc15788c08287135404c814280cf06940d0819f00ce113c04e80a191ea130c4dd409d897e130447c4067877a0b740b781a1033e0b7c1c28067056e027425f82a312a902760d281a1033e14ac27a87c51376254433b80a1013a26744c7851d0a3e142c30189bd121e26cc39f86c903da50544314385855a0ada16fc1a50342067c46a84bf11b10ade0d281a1033e24cc25f893e834b06940dbd599093906ce1de867a834b0694b398744834b1e340d0819f09864aec289809713460acc21941a18b620ef4ad4872f0e3e050c21183ed0c5e2ca20cfc19f0a3a26620cfc1430132068404b81b3135606dc4cc89b10e86069448581f100ce253c0a1807f09ea15b42b5856711a20284155850b135a02744d48763131a05cc9a7845311e2067c0a680ce836f06841be8096836706841c241a5834a050c0d881b3036e0684033894f012e15b42b585671356266499382b7135e13144788dd9068a1d8c0b489ad00b20aac46842b7877a1d7c1d686b507d906960a181b7088a06860d082b7034a1bcc251851a834b06944d882df0a3226aa16fc1a51362068428e84a2834b242c15b856b0ace15b40d088f103ea050c03f83bd07820dc416f89ab09461784337898d0926040c21881a485bf144c4cc42b783420ecc4cc41a1925a2dac02c82ad11a103c631e80f08287050c3ac82df056e06841dc89af098223e408f893f264e0bd40b4805911b210f426d44f383fe06e4278c1d502cd136e04b8e4f0562270221ec1a107721d644d784c111f2) (ReplayFast.packedGroup 6 0x24a2382c0a10c22122c6c48e5f13b61e3c3c888270ef60d5c39c8d170e09059604d852281ab0fdc17681d305e6035416d8723075e078429981d30e6214d40b2834d15e20c8206ac2f503ca074c1a3894b01aa25044a6c73503ca09d44a4c70f128717dc13d494185ea0bb41a382f305b6252c0ed87230e561c1c1b182850b72074c0f280d50d261c8c4a0827b038618d4132856e9283074c0ed81b903ca035448989491282206411189e11286031c69f494b81321cc41128908929338cc9708e4c928725040638d612a9235b46a9814d2abd250669492e11a7524fe5568dca92730ed41db8e508efb094c3be47b18a6614c468c953b1a61190601d952c8abb2ab470344898af61bb49858d730ab906fe320932e821b27544e984bf13b1028605089bf021906f6361823e821b06fc27a84970f6202840088009037a053c0df84f50a6614c472f8cb326ae00a407088030f321224086493385f60eb23d8c0a1001206fc27a85330a62125c65980e105f61ec405080111c1e4d5c4018799005253ec705492f860a1c161748df4837b1ec4050892f0376086c00489bf0e0a004427a873503ca1c8c0e981db1c1e092c17d83ad037a38ccaa5829d033659c2497c0a1001226fc38280110f6206fc27a8e0f092a39b45568df50c720c049cc888f0f2e04240cc827d1aa51c16382802901420022382c0a1002215d41e487fb0eda26fc4978705126624e453181bf09ea123c5568e0092731ec41748dee9267028400480110aea4d4a497c0a1037524b670781e10e620c746fa93831d92358a495d2670ff2037c073863927be15ec933955f0ffe0cbca7a4913922600a40118d14922736240108d288c53054412494a4896715ec212c30501e90b9629985351239028617281bf0f6213d40f0853303a61cc429880a1155a0c7421281671966005c31484b31b1237d40a78913060a5a8c6da44b38c5214cc0df84f50a62109465980e101422ab417284b3125235da259c6290a6606fc27a8531084a32cc00b801b01c21ec40e981e102ce1cc40508aad063a0b9429a89292d4635c4182891302a234542598d26922714bc2998aaf122657545594929829e249601495548c5314cc0df84f50a62109465980e1092e397c6cb88ff0913066c17d8e40884b18a40508d110aca1cc43d8872309121af427a890d0849246e35092e08c53028468885690c5213d421580a11a22159439887b10e46122435e890d8bee16ea050c1bf09ea028247bc8271a2d0b963d881e503c2074c0ed83a705ca23dc6f7890d1b62246c48a8e1a92371ec44868db105ca246c70784891a2238bc2b4857b07861fe4401876b0f16385c9b68e1311fa18a46e68a571a9524363d888f703c21cc418e82e5079a243247bc91b037e13d4299853111ed0b9648d81bf0f6213d4299853105ca37bc47bd53b05d61232172c7b11c1e1ea470888f707d6347c70b8593258600ac4928e1300460f143fc882712360b9470d84891c5e15ec48f49258f6210847158579123f0914521491b837e1ec427a85330a6214d465980171236384448ec59307d1246e3d881bf1c1e076c0f281e103a60e9c6be87f710061e643fc876b09ea123c5568731063a14cc2988cb30036038401487350e4614bc29a891b2706385c6938db10a724db414e8e1311fa10846e68e2b0c5e0a243118c2c92371ec40ed81e503c2074c1d388db0215245624d88f929c252fa489c7b1037e1c8c39895bc92230e9472048e183ca07840e981db11c1243ea9d8e74921b4e0c1f7490b8b02549a484c73503ca09ec483c2730e1d241656b841a9207158c9d8490189ee2c322c5c0290b1523fe0148afc91f3126c94c48f789ea14c429a85932586005469348f581921422478c119003923be72a88fd1bad23b629985311bf254ec74348e98a6614c4702953b1d61239e32e855b2479238e4f889e909ee27aa46cc0e71c0d1ec617982f50e0b06fc27a8496837f1c140f0852f0a66074c46c87b1037e21cc17f8166837f238c3d881bb03c200440f281d303b60e9c12581be91c30e9c69a814b1b2d1ec638287b109ea1cac39188e091cb0ccc62548e391c61ec42fc87050f6213d421584250c5219b463e48e38f621c8c2f987350c5d23861788db291b705340a78d1e837f06fc297853111b5232e4658cae91bf14bc29988dd99fe2f3246dcb09179213e45e348d98e0a19b43d848d79bf237ec2178df68e0b1c8c39584f50f6217e438247b1837e1ec40df852f0a62235ca9c8b5491af14bc29884fd09f6335a46ac057003906fe1c481be91a737f424d8df6837f13d40e981db037d23460f081d30d6a059a467c6370c72037672e8aad1be902c605880dd08990ece36787d085bf0ce416f95e3063a1c741d948cd802a01dc02d81612cb1232e229845519bd232608f96ea918f19942b745f58eaa17d4388862e918b2a642628c1e903b20745e448c1854e0ab45c048bdaa363ad2455c8ab0b7222ee45c8ad1097e2b3245cc4c115dd22be28e8872915732dc56785b92ca522a631c85770dda171432e88872486037c6f4446581d211923b9c57b0dd61dcc96545498ec215220d1d43b0345229608d81689123144c24b487f89864e2a43bc13102c921ce63a962890df16dc2b7446f88de123242bc1ff263206e205cc0b90039207e19d9412902f09a42b7480f82e6)) (q (ReplayFast.packedGroup 6 0x2bdc40588810cb615dc734828101b62532125c1b500a6028430881e103a614c429a824b07d624e47288e590a761da402c83d30b0a12fc24d8cc3023e059c28f851d06460d145a78ccb0fd2320a2c2c1b502ca39b405086110a6614c429a8cbb196a1a8428f851d023e383c5a48cbd09260d1422e87e918f50f4e0b28e6d119e342c05086110a661494298845108a610bc72a88fd083a154c6eb8e691aa6085c2bb85c50bca21d443e887b24861dac42f878911021d942c483d3079e021432e81710b0a294a3b4ce590142184439a87230a5e14cc2458451085e2bcca0d8e54891714cc29a88ba8497059473688cf0a6614d400885730d3a196c444876d1216092c24588b915a1122e2288e5885d70bb4719424b82ca39b42b9869d119e196c444876d12161864029852f0a6a01645228e58836b059473688cf00a61c8c29785330e6206d400886b90ae61a74439865b111201643b6922911be0ac448541b59cb2014c1f58e511272059473688cf014218442978533036a10bc72a88fd083a375c73482170b8a15dc175824b10e631d419e865b2706221c6da83d18b1a217a175c1651cda014c39187311c1e1af4350886c8497059473680a10c2239440da842f1caa107473485770aa6354c47e8dd700c6171410b80530a5e14cc0af8d8900b200941258a47199d092e728893902ca39b4467849b079e0f44a9180dc836b014c391852f0a661cc429a8cab195e130425f8acb2dca21b20b2c053014218440f0853303a614d42bf8e5d036a354c2a98e5502ca0bd412583eb1ca2397c24d81670916332472c424b82ca0bd470780110376092c72f80a10c22078439181d30e62059c360848b11bd059617a8e5f1c1e0284308852f0a660594439848b1b12053c17580110376092c22d42eb836a354c2a98e55014218442bf8e5d00a614cc29a83eb1ca223cc72c4165836a354c05086110a5e14c4337866d02c906d60da866f05d606d472f80a10c22122c2bf8e5d00a61da41f58e5109361e3c1788d8900fe14bc29981d303b606e4719819714ea2d842628b5c8f1f06d472f80a10c2215fc72e853500a61da41f58e51093614cc29782eb1cb2122c6c480250f1e383c0a789db15c62b343c984530f0a020a3b4c1b51cbe0bac0508611091636240f08731002206ec10d82f51c1e0c7c352814f125e2aca175c0a10c2206d424581e103a61da20dac07f014218442bf8e5d00a6078429785330e62397c3c88d89000e0fac72881b510e60bac0af892d063a1f5c9c1880d11f236d20dace5f014218442bf8e5d00a60fac728849b0d6a383c0da87312a622d4472c41b58d6a1c8c0e980a10c2206d41d681e10a661cc46438ad505d60c9c18e8c468f23397c05086110afe3974029853302061e441f58e5109361ea435a88d11c1e053c56a47918206397c0f0852f0a66074c3c887230e620bd436047a99cbe040c0f0852f0a66074c3c8c76910e51e3e032806311dd1da617a81668e272af456f836d156d1c160648b948c5318dc02745538142107c308440587de164c2dd41638a6614c438940d59c762ab46f8405382c6035402985531c5e028430881e503c2074c0ed8cdb155a35f46f783a71c1e236c34c41638e62035439180530aa61af4299852f080a076c0f281e103a60e9c22d81631a3e18a470881db03ca07840e983a71c3638bc70784930046489417387f911ee37ba314c3cd048a1ea22a9c40500a6035439187310d7a18a42a9855511c1154e314873101aa1c8c02986bd0aa610140f0872303a61cc495088a7049e0c7454282e1122118a606a8053080a154c39887230d7a14bc299824f08b515560f0872303a61cc417382f914fd154e39880d50e46014c35e8d3b1a6a1a84299852f080a116c0f081d32542229c121831d0f660af417087b11a4a126c1d28c98880b03540f081d302d5058e06a81e10a5e14cc0e984050aa615540b1887311c20784398862905c20c741c188a68c5314cc29788731c820e9455e45558aa6101406a81e10e46074c39882e705f20c741d6816b114d154e39180d50e62014c35e42498142184429781d303b614c4124440580a603540f281e10e4614bc29981d303b61cc435e816b077721cc1d3405381aa1cac0f281e10a5e14cc0e981db00a60eec17f86f505f6058c6be8e0b074e236c4398abd15aa2b6455b866d06da4ab21ddc40500a60284308857f01aa07840e9873105fe0ba40b1831d1c0234d46cb8eab11c2008472f83bb060a2aa2202c0530142184406a81e10a5e14cc0e981db0a6205ac43982ff05f619b4124d4510a45014e05086110afe035424580531a3e34546948d310f2234d2029c0a10c22122c489857f01aa07940f081d303b6014c70d8e0f074e35f446d955680a70284308848b122615fc0298d931cba3aac12483570f92093c45943fd866631e2124c77f1b29014e05086110916244c06a870507fa00b412486291b2e2384074805287fb035405086110916244c38285330a6a0eec20287910ef21dfc6b8876b10064d141e48d8b0a9e126ca6143bb877602843088d9711c2366c0749329005e042c2aa85530a9e15e43c78ec30ed6209c3b4841d07b21f7c1fe8e8a880b074c0f080a10c22122c0b387050a6614d40a887911ae24d146c58405093624cc3378ae692671c8c29981d3066624cc55f479181d2) (ReplayFast.packedGroup 6 0x124074863724ca58dc23295f50bc2064c45b43a781ba15ec01483c90ffe220440187990ff2037c329805300220fac0a2821b079e105c21c938306064f7c47688fd05cb24fc6ef41bb81ba15ec01483c90ffa21e4401878b025a018c93f82b1010500460dd8011048e04b2124c0a10c223b6c20e8e90825b04b40dac7f701b905fe05086111d8e15fc755412d90061e6408181e503c21c8c0e981db0e6204b40bf8693036a3b1c17a82e905f6059c53f83a6836b0374014810303c214bc29981d308b605040b3810b05ea0b6c46c417f8ff61db406e817f0022160497b417f828a14bc29a817f17c62f042298a05013236620bfc12d0ff21dac02983eb020616e40bf82fb0cda19bc124417f828a14bc05086110e561c8c0ed87311d021af417682db067a0d1c6398e4d06c606d428f9641174237242288af6825b1ffc44088030f32037439187310ca615ec1e9821b025a05fc34985b70d7a57d416d86350c720a2c702417f8e6a079439181d302fe0a0413a827f01b61c3c1d7890d0b6a09ea0bfc0dd0a5e14cc76188e908b6050434c412d87a603742bd87fd10f204b42ab857d0ab21794afa86190d2616ea096c0dd0af61ff443c8145025a156c31185e4825b177c06e857b0ca6200c3cc87ff11020f4c10d87fb0eda0b941e787f90f6e1dac050852f0a4a14c4afa865d0d261cfc37183fb0b8616fc2e281bf0872525c0bf9299073204b433c88630fd620d426b84ab097e2f6a21ccdb911fa36a21fdc7fd10f21fe40a280dd076a14bc29a85e510be249c228893087a71fec3b682e5079e03742bd81452a220042172c0dd0af605140298c2b007a0b942be950d00210f3e68680dd0af6194c3ff888110061e643fc80df005239e410d8e75155a37dc31c869905de041cafa4145828a3a6210dc0dd0052040c05086110a5e14c422e92652c66124c919416f804e4b820a2c16f028a126c74a816f028a037405086110afe336c5568ea71bf6364431c8699098657d20b7ce730002014a0a2c3cd07da05bc0a280530e6a0794742821b11fa1c3c0e142eb8a66047c669421b81ba05bc0a280a10c223a146dd841d0aa64a647528d590ed61fe41e341c380764eb20dac05304364e0c0dd416f8e4614cc398853502de32ac33786bd044a0d1c65c8bb9055e31ea0b7c5330a6a014c0f081d3036a01646558a3d1772047c0b38345055a31ea0a2c3f90142184429785330a4a14c421d843903860bac43988af0a3e05141e9874307f605bc95c885110ba1f8c2458ae715c21b241e781e10a661cc418e82bd058e4bf455c448b83e2078429985250e6214c42628cef02e638c4628831d057a0b1c97e8c6e87f72d842628a7487a733ec2628ae882df0c8c29985250a621d0c95c885110ba1fd4ab7816f15ce2b8455f86c906720f3e7678aaa82df07c429985250a6213146778c9902e60ce47188c50828b02840f0852f0a661494398853119e62b8c6758cf516ba1b2439f817303d610f46268145063a0c8c19c8c95072605bc1b886db0fda1a54430414583d614cc298852f19d605cc0508525057a0b1c63683952b6a4bf40a2959085d7014c0f0852f0a66074c175805914aa2f4c1e78167023e333a1e7c52f0a660d141568c94862b0dc49ca42eb80a60164297853305d6237c91482b119a2014c02480a10a66334c3a480cf00fe0c52175c3cd07da014c0f081d3023e059c40f938305ea0baa0e1c1c30496014c391852f0a661cc41e98ad5199e07dc1e785330a5e333c05086110e56074c0ed85310ca619b42918cd52d3e52743a186c9190e214c44686f706d20db4632809b2696519a1e9c0530e461cc433783cf8d7a1ae419e938305d703747538dbb0af64a6494583c28387037402987230a661cc4298824b15c2070c5698ccd0ff219bc3b586bd0d724a6419e93831b75092e050861103c214bc0e987310a6252ec41183490a46046c0b341c38a6614c42978ceb01421c8c39881f7199a19bc35c82250b42189c67641b58a5e14cc29a848b196d059622b8bbc81bb397c0b28e6d119e014c12581c30282015c06e8e5105ca00442b9869d0cb65b3c26640dd879e070c0a0824b02ca39b446787230e620374266883f10721e6444486592dca05040da80a103c214bc29981d30a6233cc67e811f093636240b38323068a04243f48ca081bb06d40b28e6d00a6028430886a11c1e057c2498e5908ba10bc06e8e5511fa10746eb8e6911520baa1e7c0530386016412581b503c214bc0e9853514822ef408f8167068a0ab463f41c384960594391852f0a661cc429a81c3196e2b3c2618cc70d7a08941a38cc52dda2ef20e1ce590496059473688cf00a6028430887230a5e14c41e787391ca20854615803d05ca15f40e180110ae61a744dc865b19fa221c444885f0eda0fec4858e550c3e107473443cf8496059473688cf014218442978533085e395447e841d0aa6375c7348d53042e15dc2e283cf0d26116c0b28e6d119e085c2bb85c5079e1a8470783d30cba1bb417543d38b8a221c445924310f2492c15285e4879f0edc32d8887111e217c41e83cf098d092e0b28e6d119e014c05086110e461cc412586930d720fac7288e5907a611442178e5511fa10746eb8e690aee171438a43d380a61c8c0b287310d720fac72886bd0d2639b446781e503a60cf41a393831b6a))) (q (q (ReplayFast.packedGroup 6 0x1c71041d3800e5aba0dfc00724d106ee0038eae836b001c324417f800e51920b1c00728e1051600393f8825b001c95f4107800e19c2079c00724b503c600380f281bb001c39d40d5800e079a050c2a1054628ba029ca89179213045e240118d061af2004c00f000a020a003c0530022002400383eb01ba009c050861101aa362c66d82f305fe0b9c73a8e791c223a046fb863d12350356008800901aa037401392cb0ffa21e408380f11aee0b841748d8509123692078c10701e20b9c700410781e2041c06e8009004e035496587f901be0044003805303ca07840e981db1ac60c0c9c1812d05e608a46df412d8022365a083c0111b2e02843088cdb1d5503c6096810701ba002401380d525961fe43b580530022001c1f580a10c2203c447c929902c6336c17388d2825b041c06e8009004e03540a292cb0ff2209c92184170142184468b812d02fe336c17c8e871c7623f4a648dde82ff086406e8009004e03540a292cb0ff2105c2bc8011076a36346b88da511fa163431c94e71ae9041e02980110012001c06a85df00fe07940e9803b037e092c06d805a81e300446b882e71b59035602980110012001c1f580a10c221c8c39880f119b603547618eb11cfe126c17982ff1c561af476d85550d420baa06ac0090e6a03c413a81e50e1e0bcc39181d301aa0eb403f80db128503c606a8011001201fc39a81e50e46074c6d0827501b60ebc4a440d580220be413f8da08013035400880dd001215e42bd80f105023682078c28108c10026008800901e2014c0e1873503ca241a078c05307d600440bf80f1020e362a0bfc011020e35c2078c0110b1a0a04139827d01e204b40838da51b4235d46c288a902c504b600880a10c2215fc17f8d9281e309f41398553002204b417482ff1aee36346ba80f11b0904b613e82730502004406e83b5020e36846ba8da51dae3612083c5530e6a1c8c0e982f3050218bc9509627121103560088053014218440f087311a7e336c6ae89bf05e60fac6a582ff05ce35546b6831d1a8e4e0c6a183050c3620b2008c0d501ba041c014812d078a1fe441380e911fe154c029801107d60ba40bf81971a8e358468b8d5482ff035417d82f5020e03a406e8e411252382a06ac0dd0052041c074812d078a200c3cc810b02821e2c3fc855307f203541da80531aca35b438c8063010600ac31d412d81aa014c00883eb025a3a44740817f1d8d04b606e810700a600441f58029078a1fe4401876b104e1e640968e8b1cde276c47c8d171c2636e43208df8825b03740148107078a200c3cc805300220fac09689db02fe0bd4708417f81ba041c01483c50ff2209c402876b028a126c217821b08c904b606e810700520f143fc80df0ed6004402983eb028a39e49b68dbf27060c0c6b182e91c01041e06a805300220fac06e8029028a028430881070af24b2c3fc876b100a06d4096857f1cea3a1c217936d0b86086c2018dbd042e003c9c18dfd062605fc1078e1a825b06d406e8029020e4b2c3fc80d51d223acc096855c836b03740148145020e4b2c401878b01aa0fe42a981b51aca295c6b641b58aa623f406e8029028a041c96588030f160284308857f1bbe295c6ae410781aa028430881b50492041c2bf841d1d6106d606a80dd036a3acc5568e07025a1fe43fb412d81ce051406a805300220fac740842f0ed6037c402936d0436372409682c2836b014c00883eb028a0284308857f1cea10bc0da87f90ed6201410d81bb042e37f210dc55b0ab20c3210bc0e700a600441f58e75028a1dac06f936d058636f4096c3032705041e0508611049215fc74340d581aa03742bd802907921ffc44088030f32194c10d40d581aa03742bd802907921fe4402876b00a600441f58145014218440dd810711d237dc20e88ed074e4db41728dad0ba216542b786352bea1a4c486410781ba15ec01483c90ffe220440187990ff2037c00885a1025a014c024852f0a6614c431c869901ce0b4c69c884f058a57d432e83971c8e07ac39f82ef116e041c2188cea837720143b5805300220fac0a280a10c2214cc29882bd2a7623a473a841d11da0e9c9b682e51b7a17449c18595059615ba06ac0dd0af600a41e487f9100a014c00883eb0a6614c40dd821f01aa085c2e28221074e154ca9e43a7828a14cc29888ed29ca235c217890e844303742bd802907921ffc44087f901be200c00885a1025a0ed431c869901ce34e4afa865d10be0e5c39f822105de041c45a40d5837603742bd802907921ffc44088030f321fe406f80a101aa18e434c80e7109e0b1432e81eb28b9035610f80dd0af600a41e487ff11021fe4402876b00a600441f5814505ca23f447685c301aa19742ac83cf085e0c36201800b07b1035610f86ed01aa177c18688fd04e610a210fc0dd0af600a41e487ff1102200c3cc87f9104e00442d0812d00a60124074863724ca58ccb1b85e108ca57d40f586e7116d06ee0dd83a7043e10e437383d307f510e606e857b00520f243ff88810cba156c53e43fb80fe177c37680d5061a23f4214430d85c2372a10fc21501ba15ec01483c90ffe220440187990ff2037c09685250c721a640738d39109e0c34162865d03d60e5c10f818f06b61734a9287e6874f06ec1d343d381ba15ec01483c910061e643fc88270ffe00442d0812d00a6) (ReplayFast.packedGroup 6 0x69632288cc828717dc04c81a5271a1d8492a81431bb602acb1385050ba523e6651874319511e96330831c834b02640d245fb952a308c60541d3803a02b42fd41a5a78e57c42fb95c3121a1e94b3a84670642535c18e8595047a4ec40d288f9276e0bd42b786f30ca211cc32481d28bc7373c2f1490d81320b6c2fb87a52b860364233862d063e070c01d939704c61b5236dc73f0db510665e68c5317550ad608382b50831242e83482451e251e9604c87a4921331841228d1a920f3c2c122906291fb0b3c1b047a58f4a57c247cc265272d1e963d285f7278e0a149c1934100aa59d492c88f3803210a23d2c7a51b0e23cc346956091ef090c63048f59a0618ba479c5f7278e4e0c3d28619017e16d402a83eb08ce59d495881d3085213d4276836904e20bec17c82e111de16f4208801d01c20b2444a803285933fbc7ba915321de42c483291552292009403185770c720b22477c4f50ade18d432884df083601743ad80330af20f0c40187fd0f1621e493f8f5d004e020a019cf7f1c4e45fc8ad8ffd006643da3adcfef1eea454c87790b120ca45548a4802501ce17142bb82c88d771d6c35d48ed968a0cb459548e9a286094c78548df80020fb246dc2432119236646f88da91af236446b48e197322e241948ba4910f221c56446d18da22a4a46fc2a106e20dac5fe48db85422c641b68b2691b3316c1b8836b174d235e58a8c851609234eae0856e91a3338c633836d19151e96af880590f49233ea758de7263912e632584b88f5b181c3d644e189c2125a3d2c68d0f4a0d32346c5b9278d037634680dc88630dbc218470b8eaa1c2a466c643020122f630585989173119c25d48b5aa0a49fa3a9c7270ea522be089801c912b15e4b2e85e48b0f22f42c3488fa91e2c22444c1d500fa1982443cbb506563112436c5752a8e16b23c8c791175d1ace16386f888db1acc6474139827211b211ec60b0479213e5898b0106522c1241fc31f05b60c820b1c0f102c6124a41ed6a12629122e330813106990936126848a9073159433944e78836139c215418380f2060c20d408181024b2a418c42f08b25b2ca72422da1a2433c828936d085e08b22e4c5c900d210bca80936c905b04c400e80f102cd207e7ec90ab219a1a64875480d912600ca164c3b70591202e8dc918d201e1a6488248098926137cb3147e9972e2ed41948bea89c3138424947df8eaa1c1a3ebc64706391f4e32383668577077415d47c98c9210aa3d9c505277d1ec6214842b0a0a23ea3d6c5dd0add1ea622d881d08db11b425b464d9dce11e43264791950a13045d6478f8dba1b644374789953a308c61747758e921cfc682476989260e0a0edc1db03c2124a0a4c14909fa13dc5b146bd8e5e1c8435e475d8b265aa23a9c5dd0f3d1ce639387388e7713f459f47398bba191a39ac42908561034291440b88164912398c24f04863be2395c64701b91c8e01f823e8a6300542984719863e0b6419046e38dc6272a37cc33b06cd1b8e19389f48da30c9c5cb46c982020072346ce6b0d1a15ba35cc9e7145a292cabf8a508d672d64670957f19d11a5651d845114951a3e36b95ca8cff15a411045118a2223ea338c4df11f5143e47d850f085519660b1847e8c93209421446478d1e1a2c2b7410d94b20432136c26d0add190608084448c7b1b449f744cd84a613322aec2d1060115562ae81510aa917862f0863d236e1a848d5463d8d3e1a948d7463b83fe06e2315c30517e1186e1d483ab039e4fc2308c0cd2bd917868a391430d3a44fa2c0c5811f09175e29a87271061174677b8fbf029a41d22c4cf431f023e3c7b293df265648922c2c7550e9a1c1a2c0c0cb018e3c822bfc7550e8a18aa2aeceed029e3c922aac14b2015154e785962b227d14ee4e291b48a6b19b4299c7530e0d14c600b878c8a5f15e404088988a4b2ecc25f8bac80a303341228050845b202422c41078d06041a028c02d004601443bc877f0f6e200c116854f1131147661684c5153d13362ba9404898f15d4a0e448b805a160ca8744898cfe0d9206ac75d01a9104e0b986c90825078e098927a83a307440f180da88cf1c7c397862e88cb1bc4377920688c328541508a32887f156c2de8467099e106a21dc64b096d10e631196d488331ccc39286bc80231064008407580f201d40df42e58cf20b9220bc2a716f9103e8ed919d21160edc17d827d05f209fc13882e1042a16348fe8fa3205647ec869911b00c600942bb85c501ce18e43ba44038bae106a1fdc11f06010f4e84890730de242321e7c0250aee536a1d6c025060a486a1aec35d04dd0e9e15182ad18050c360c1840f00f90bbe16d82ed2bdd06060c0801c85d7452c0a79012826f04dc08042e5843a0cb444a42df839e4f42169c39f02660352166c11308890b0e3cf945284970b1c1b982de84434c742e88428831f554c199955c8087010c01f80d4806715ec0138639076e039c933869904421fe43ff81eb25c2063c06f888127be0b1432e81270d961cfc37c922b111a1c6401987ac849318dc2324229804623d2110c84f25be489210fc4c50e9255ec92b827883bf01dc06a41d38bee4e4a0dac39b03be074c0da87d284372eec27b8bc2800f001ca0c4217800e1aca107c0070599079e00388cc83cb001c21f4111800e0442035c00700d50786003864683b7)) (q (ReplayFast.packedGroup 6 0x14fe627853f10aa1e743ee889711e61aac5588ae5048e525247acb4d13da114c5b348f3aa2a51da241c3ed092e124c2dd82c30a16159424148ed96222fa45f08431174522ae45582a505622862455cc330546299a28ec51d054a0ac45078a15141255e44e6487f854a0ac450784511429147634d82a30a390c2e1858be68dcb2f2c4fe82ab16f50596aa681650dc91f965838b012af229aa0b2d54d0fca0592246c483091921f6384844c90f71b3c14e47c9866a2f9a3b8c4fd09f22f7a39ad31726cd17363a585cc832b01c439a88df0b7616543b888a70f9202fc13a81950f9b1f348a64195ab6e16ec2ca8d0f2b861d745618a3f18120654a9447c980e2237c2dd85952b6e4c3c3e4477180e2237c2dd85950b2256dc39a831f03ba570c3b8481fa97200eca5b80af0535202691683ec846708cc2b747f780b600ec13a936704f51f263e8827a8eeb0ccc522473580e20d3446f85bb0b22165439a95c3107d1dc614e827a8e6b17c40bc459faa36167c188471595e60434158845a8db3170c44a46cd962e2c94a398a6c837307340dc41498a6e0522315c02d123d173619a887e884f15a4213453991ee2422284c6d911f9117e3a38774889707c496441778d9a05da0a9c33102a50eee0118508813b0e6404e42078b8a081a141c2af2bad08863a18282837f15d465f41b186de51520d5c44b2a3501c62fb8070834f06c40d58006830b41f484995f51f8505e61a68647069a4bd498b848b107d033e19b8a36817b52a405e40718bea18b42da84672cea01c417382f9019e015c0ae815902261be400e96a5030a24e4142807300ee340c49981be819f18b403882f305f2393c17f82e707d616d42dc84670286016c98b8015007200dca0894d728a6494c45380cf04e605e49888771034e06b41dd4179acea0d84233862d0286186409081792d7a05fc0d488ab021a0884599845322ce45a485988a921e108868579145035f171444a41a9a2e245cc89f90f3115242d20bfc53d229a17345994179acd2107c32887ac819f18b403882f905ce050c02d9317006e494c01c82ff0b6a0a1421580cf262206bc0d4817f11e9033e243828508ce59d4328822080e301c40bc80cf16be0ff60a1890e844f192432887350add01c6233862d02f2070c067892f16be015cacc81410b6a16e4b3a8619044e09cc13e845f05ea0ba433483610ade1eb42de87a100e203840f1841f07fa22543158b33124a40f48218539205d18ae8a291ad1252403a1fec53d1666235c2e485cd07fa405c29c90128b9b453c29c914a87fb0ff4476819b048642022e4d14d048641fa29ed189230e44d485d9071230643ec29c82890c55117e1398093127e0072113c62d0b6a1f240bc80cf00ae59d42498227050a117cab1801c88bf03f447942278c5a033c02b959902f2070c1f585b906d20b84176827105764c24214966309ea124c233944d02821864404822700ba006c24186350a0214f422f84ed006622542e290b9214a1a647e7445f800a15e444a83c30b8a200c3c5845f1fa63cf401394d288bf24a407390ad0d4257d2002c81f08be173482580051235117e3fb80291252039c401912108be3dba29ec1430c321d6c2e4853d0b8a21ec35085770e291406206850108fa17147ea90e3214e24ac85a42278c32007420d80e10b7a1404113889509b600cc49485cd9f923d3440f904b20420854031857b006a1732113c1430c320b242e4853d10f615dc3cb85e51e8a089c7e0487b9f32421c8e480cb04860a244f947978d4215dc2f2887d10f61e5c440810b297a00947b3453da09e431c29e8f5e8b9342148e38f970a7b090c06582dc8a03103444a847d889e3ecc90b8ebf22524784406903c881b43248e8907f237a473c7c9910b0a7a0a241db858d0c72310a067c62d02f2070c1f585b908ce59d402481430c32016c00a80172822514c20682db05ea0bb4a6b834d110a4aec9fa86050e06072caf78273019e21cc23e84cf0a02107c2e44501929614042bc83c30ffa21e493f85e721c61bb48604501a35a484490b903d03361bbc280494ba30e43248e891cf1152442a067c07f0c5a050c30c849709ea107c2e488ab08b6043405182a30f12114c06787490e8630da2e4c56b0b9225262bc83c30ffa21e493f928121a1172684c91ed23c247ec2e490e08ad743248e0907f237a17248e1440d828618b423383eb00b60054a298039002e05e40e185b5063e15ac139827d1c9e243cb3a89410cd215bc3d6841f081a32ca4a0c493060235bca9b953a8ad7050c02d8015282215ac3b096bd0c5e18143d9456b8c5a05e40e1814300b600e4233831f07d60054a29802b0b7215ac4398941050a0da41be840f114e45348b88f79216a15e42d14941828609c4727890e8ad718b40a1805b08ce0fac00a9453282216d42b587c985f619a41428221844215ba2b5c05b002e005448685690c7d05e631685b508ce59d40a1856b0c1614c4379805b003604bc4a0938309024aac929856f04e609c40eb81cf05a205e408084730f91250619d86d4927f125c249841f08e61eb249cd5e700d624ce392862e91cb239461e832d191d24c63b1933083cf01cc0f3492f86764eca496d383124f494c489c2cd0575243e318890e922353ac214490f975627f41538b7a89cf139c214490d8852106c466c50b0855) (q (ReplayFast.packedGroup 6 0x19bc1c242b58e5e1ce2137c74f0e3e0eaa01ec005013200f2045c08b061500f602d803d07d908ce22d810d055a0a8c2fd420d90e22a3a0e8c0f72c4902b619c80ac838b0e7c39541b386620c9455a41859212293466f95891891022e0b2808b041905d64628a14828f051ca2f416f9f5e065c81c4137aa76124a056c74f05fa1c7c17083aa81571b44443405384ca08ca01cc6870da900ce2b1867e8033006454787c9176100666568af8800b01c40568137000a237c2c795b70d7a0becb2288c6800b04dc00284d100e204dc00288df00020ec46f280ad00924bd4987931700b61e341be81c514f616ec01c803707560a141d48c7d061616443ae831f089a1c7413781e90396117caf786f505522434173876900320cdc1978b8e8033458429f86e4800b04dc056807100020fb423780bf00aa4964ae196dd00321a4cb3282ef0b6e02ac0e1842903660a0c20d828500660da417d82e1000a103c206847d0c461402002c053056a006c31f8635000a0b240ba954102de1e420bac2431f82421c7a983cf20ad0016002857907861fe43ff87fd2486220443c865b03a2188c0c28fab02ea43620e8d54124fe090c82a400583a2053c00242b5803a243407085bd056a0b241d6862320fa431c175824305122a021d6d54104863f04843814f0f2d0b268ec8f9720364214887814f07590ad649481d1112a15e431190311f8610947f141d19fb23d342f78fc8806713b42148283085613d434982850f9a0da417d82e100a608040e8805d0036104431f868311de18d43ad856b0c4600ca0e8c4ed085613d400e890d01c216f41648033112a188c7bb90b30bde419a055d39d1a1e09949c195a510dd0066000846f2dba570c92c8055017e0fb40388137015a31f499785bb1a1e1d7415a842b0852229c0558ac30f9a074400c40ab8856376c05587b288df01c4133441b84e2233a193d31d05090a0e17c82e705060a120e8c4e511f504de17a813682f33024b1d413785b60bb409b8001067a02b414288df0d624e0c0bc925903a21ca42ea836310de194421481d328be53aa0e8c1d1025a343c3c7891082f304dc19e9383015a0bb414282db00e20d1c000827b02f2016a177c6852d26514cae192f485070a0ca75420d97262f84a398a8e826f02b417682f3050a0b6c00081370852083402a948924b24b3438e8018841b0a1421485db00f60bd416d931700b600dc0bc94eb0312106c22687210e520ebc0e582ee82f300dca2f853110f6074c397820c826f00041a6842900f6176c24581790c8e015492c883f003a58c4193813686db19e40938cf6864f5b740e942b598fa070c323883e855310ac48686488507062447d421b86fa09ea0e9c4290ce210aa0e3c7b3085505fe2b285ba82df0aa45b98327150105265438b8d064e2ea206dcb9b17560db45e740ad815a00041f685b7090602b400083ed0b6e168403881d3038a1a4c10086bd0fee02fcb3292592b865b740e380db2d2615a434095a5056a4e0c687827f04ea379c0a48053081e30245db414984ea09fc4a986350bbe0f9c4a082e70ca2121c0a4817f2ce2235c29e8771236605bc7c5417f94e2090c23788870e763d64840816f213905264a9817f0a3a05242b584510506086a2b5d16902de3dda28ed17902de3dea241c665051511be192833118ae2ac45538a770c4d0f9e285846f0515074e17a81d285af09ec3678267a5ea4c3c3c6827a83a70bcc00080ad068e0cf4191807104ea08b4b328055103e17c42fc83ed26ce570c0e3886f2d26074c0298c0904b908b639a827a80a7302402941d3892e124c239841d03a508363948650832b03fc6b782670039036e2db828a81632cc45ad836d167502b60ca82d709a2065416b820d28d2522405f85df00e201241918339296e09fc17a82f305b609d495d92cd05ee1cf438f872111be16841f580b12b86071c06d84bb015a03841f3844f081e08b4476856b266a147424191868a3b14747b181972c2915ae58787e5162514763668afe881f470c8698fa30bde422a116c22d092e14741528b1d0d9a103c7c4451d8a3a30747b19095033a103a116c44f0bbe13d420e856b090608b4152861b0d9b1b34618836f17f11b3622881f1152e304445b8c148c3723fc5908b2714da035c58f422d845a147499a828918662fcc616821f153d14765b38dc116da2c8c1728b2c8907402c88091af1c7a3e24406919687cf1ea44398af3092e0a9427a878911760f9c31381f10d99103e8c3900b220246bc44991a887cf114445d42d7832a177c0388049261e0f9c1d88de506fa29ec1d583a90e3e1c7439081e9039607340e7800111be16ec2ca875d0aca113430d831f08be0c2c02d827500560d9416b843111da05944389161081e434c88d832f06a22e22218c4310a7e458222fc30b0a3a116a185c8ab061510c6196833714de2aac5578aa3156a12fc21843e7832a4c5c02d82f505e609d49b3848300e2117a045c87101160f9c4fa847f85562dca22fc039007a17e495d930f25ea23cc372930f1156117c23f48f791ee0a941588a1a88ff22ac1f685a10b76159423f876911fa242615282b1142123f666880a7149923ce77393230515120e02d803d0be20bcc17a930f25ea01c4241453f88be21fc47a853f11ee13f447948f794d20a8c61a453f8a7e23ce61682a314c1) (ReplayFast.packedGroup 6 0x2222119c453167108b604d828e844f07b44ea41e583f607c44e441e189f633f20dcc4fd1201004e2fb801283070a9c1948b728027004c31641758ec255f20b9c66b264904f620b8bac8027004ca0587610a8a144c1d883fc823b2f1454484c31799033e08e8331019d04764e7833313b102f605892291e16033489d4013817a004c206811d2b460aa409cc053270d0476a6280bd8b7202f2069c2692c1d02f605e8139027a034c00981690236040c97285b502e624c40a184672766213cb1f87e9056e13f422588530f46047447083771bce205c24440bd827204f47899069005a02f209ec731121504e600981690236047c08981390e5e1c4409e88dd07de4bac1f28607003a11d42918093085504f600981390e5e4ecc388872902d2046c08f893125ca0b9c17c836311ca02c44834139802605a408f811305f204e446e862f0e3e50d409e944c8273004c0b482e726660be4069811b023e24c40b988e5027104f697583e5003a04f40498284827b09cc0e9413992624b94483862f0e3a0d8c05840d380260bfc0b440138b72004a05ed14d22e218448b0404597660a9c5c24013808a02f42d08f1322e2004c12f81430bea45840668a01140a272c4fc8a072afe1d0cac389dd071244fc37886ed0d59004e05e8f13048a41a42da801301a645c47899161019a08b457840d3827a06e430580d30e3e12bc0f040d3827a0a0c13740bd817a011612f88a707de034c2da8467008a099ca8d404586360c7c16580450cc215bc1c6891c81a72644348860b28b608ca05ec0bd0272207443985b504be14e40a184672cea17d41f783dd03ca10a421582f905fe0b9c1428511044d02f612f8139103a14e443985b50286119c2fa83ef07ca0f740f2842902ea182c3028607017a060c326841b050a0e240694175827221cc12f846707de0f94aed8175027a08ccb51417590e60fbc1f28467103a050c30c843b086215e417583c9055a0a843fe88790bca16f423c86f302e907961ee83e50136024c109801d0c9612e436a80fd08f248b424081e483c3078475a813d04ca0d2a09cc39b027109be75a826e8737119c1f7951b050748b4133c0470c1608ce36a801b0de504e61338119073608cc22d813908b604641f783e5003a024c14184288467099c08c839b04be16d417382ff087659d4233823308610e6e30587d08467050c30c88950b7a08cc2b7426784be16d40a1844908b6099c237860b053a12041cd426788b616d430c845f0ade16f4133446f950a272c1538a8088bf19a423584928893117c305844888bf16d422492ab0fa21204138856f0cd21572224c5b5087659d4233843104be050c30c88950b7a15bc213866904671944235823288773c64122906c88633c34122906483c315bc3cf81e10969023663c808c84cf099c44a94868317005c0c541b39e2205347fa40ab910e06cc0554425826a3ad4b54823e881f119c9d9440d839e4df2115c22b1409100e41984ad079a0fd21efc60108950f3e976961c875f191c18f40bb8c2a02ec14f43ad9396281419a89f8873f4fac2b7434b8b2a0d2a1cdc1dd11a50e1624984970a1654ea0c5c0150316010a186c64706350bf6ae292fe85df15d42bc917a85d7008c0148eea85af039c49242c390de17542ec80f28553546c1f7426f8bd612ea133d2c11e1906ae0d59344845b458430c842d0a5e453209cd4110c120f742268139016a007210dc4c113fd07a627d8a5a8373498c91684b5096e16742f5413d932208e4a8d823b027a5aa20d6c49309be125a046c08d18be0dbc65441a9aaea06041af4185885610a42728402816306140588c9106de31620d3c20305510616058837106d631aa0b9c74d07161f7a0b1c38b02c503c659c84532c2d034e215830d0a4503462b1930d05c502b61b88c62811b31e45a2408b8a1e10a2038c17309b101561ef8c92806f07540dc4005806e00140388099007b0e841cd827a806f001404c805500e200dc071866505ad00de002805b006e00ec01e808d00e20fac0248c7d02fe0b0c43e887b05ae0c2c10d92bb01e2022c22f827305ea0ba417b8a7b1bca0ea42e481e9086215e41e187fd10f202b48b08243211502b643f853f24fe090c8284055800a02b4069805500e209cc071822c815b001404c8055000a01c4139948d04590156002808d007a01c41f5804918fa05fc02a81e9039607340e780d3261e016c01d80d1035a4c4417582ef030a1c54109837d050256dc179827305ce02b40b1878d06be06a4185808b0862090c47b90750dda426a0c2c071257655f4390826682c717e4b3d40f1867209ba068c00500aa034c02d803b261e073c01e8071011a0fac02480d104820e0c95d95b7015a11343c6830b0116061443f8af481a3001402a80d3261e00f4038817f18fa02341f582c30c7d015601e800500e203440b180f100aa56dc179827d0752099a0b1c00500e2058c95d86330e4202641334163800a02640b1800501a200f4038817f18fa02341f585a100924c3c02d803b2b6e09f422682670f1a0ebc16180ad06161cf432c808b0ed2061443f88fc82c70014068803d00e205fc04683eb02c6125c2498055034e001c271863f0316514c38f872f284e099a046c08d25e90bbe2248cdd083e1232175d3a1087611a447984871c91015602a867c81a3075c06880068593))))) (q (q (q (ReplayFast.packedGroup 6 0x27da0d5c74d2cfd05ce50c82a1146d043639d8b4681e3079456040ad8c020ee2028c3f10b6a0bcc2498051015a06b40d540ad80a209cc00a842880a30054179849701f2107c00a80f907e20434b3a83450b6a05cc2dc82f30926125c17682db0f5a117c239805103fe02440de4051802a59d43d6856906c2119cacc814109ea18641918093003a504402b83ef0baa546c028828b015a202c22488951e3a08cc06682dc815b03c4599808d0ce212fc22980ad169108ce1198449112a41c41228f1c85170a2c1f9410d85e604340d683f10b6a124c17680152b9e0a140d5c8fb263a504430484730c9504361f885b50b720bcc17682db002a0014b3a83ef085209cc3d6845f021a119c17992bb0ec20d3492a8352821b00141f785b5062206ac00a85b90c32014422d810d054615aa028c94b07d2252479c909921ba014220bcf39048a42621f4d1fb0db24792145c8d7051619c21a9c56908be0d4c1f4813b107d0fce1f990bf0b8a468a1fdc0271db903c60788b3284672ccc33882ad04650fce8c1841723450fc600a862c87cf1144640845708a90e869c387230531057e5a28b41097e2cf205ac15f0009005e00b80b4802b09fc00a429b8546302a0dec01d00ae21da00ac5f9002900c6332886e802b0f9c00a81bd0cca17c443788c705d209d401883f3074219ec11a8de10536244c1f8403180620d0c6f083f087e706f40718942837b17dc00a83fb107216ec6d5867305fe0ba413a83e7084609ec2888de1037a1b0c1f995a300b5108e2fb86590bb50fee00a86690cde0f9c2fb827505d217c42ed80050cb21f4c244867b04f50f9e17a801487c7189c08040158bee00520c0c35f258e06021f0c0a114250a2e599808d097e07ec3a4854110ba1fd438d82a3180505e6368858e802b005437185f102f212b41fd811f070a4cfc36e4225803a098c13d4179802a1b8c25694a70481005600a85ed0d06089200ac17907c616dc2f883e705161a0c25686bd0402005400283fb023e109a00ac28107de00542138300802b0b9c08c865107c2121c2358d27002a24721f1c6410d7d05e62fb84ad0d760f8c0bc842306021afc2db85f12b4e1242211c6bb07c61afc35e85b704ea0b9c211834b0a1e09ea211c6872b8a1e9400d850082f31aec1f185f10d7e21bc211827506020b4435e850102f1108e35d85f10d7e1a0c20e842307c609d417382670d7a0d2c30846bb8bda16e434186ba80231a0c36085b7002107d627d81f4845f091c11746dd81ba56c201cc33d0071034e36e80d28e570164af844bd876e12f20bbc32f02ed1c6e46c8846836b1d7c0da4715876e1f820a9c1ef02a51c463978752882713ec20946f5898649aa0fac1f5101d03d62bd80f48dcb30fcb1f44cd80461332371c0050bb51b0e99786c28d2b2bd4371869487c302d420541e183c22da45b884f716c902d61f080b48d5b0eac38d83a889c703fc32786ac87e300141f8448d91ea123422b88f509c61232371c457119507860f084fd09f23402368c0cd01963ba2133c26706391b360a781511ddd1ace01088b3256a48920f2c1f703c91a2e2b2868b2b891ab622286a78d9e1c3a348c0570e59037638f80dc8d0b4cbc0bf867a866b2a045c2833516ed19fe0fd9594865b0ccc1968a1c8cfb561c0f24671ac2e2784514836b13e112462488240846f2c3c58984bf161506a628481a9046e15ba111c22310d22fa2256c641080b101425695b7265e001402c834504ea1842335c2630f1919665af80048c8319041f640b5816a11322cdc2630b35192e47d840b803a02d4205464180021012228c4511469016602c80048c6723dc5c38be90556281a16ac67b05aa166a313c4851b55186e800814d1e3917be95d827a8bd71e7ca2644058bde02641fb85eb01c61012308c29904f515ae3c486110ad62a82308c789184657e22f7c5ef068e176a2fdc59d0a2111462288a328bdf03642f5c5eb05e609d416d827b0a22167412045ebac72176e20283f68bab0fbc32683108b93012c6a4459d8cf611cc2cdc445052d07860f08d068b030ac42c0459197d62f8c27e8b1288ff11fc5c9458f9f4a031c79a458196460a8c588456b897e131454d455d8e921aa22a2c2b1054630b2020c041053914fe7128cf08a7b002c1dd45399032235c11182b113c1147654e804b1701144614b81d703ba1902287c2990cf60a5c3978729088a03dcb104501888a1c3a272c06507751146228845714550d4e91683532689115622a8c7e817317fc43140b5816a02e20dbc721036d12d625a89dc89c711444f244d980962942268c06307750c8633083208983065c7db44b9911e2f2225bc34d24c621ca25aca0706de27da257cbcf06de2e6a256c3490009123647a89eb08aa2d2a06ec7270e5e1ccc06e40bba8be48b405d448b86760012244d3831011120e16386b30e4e0d820efc1df10ad11f61538afe8833239420c4479947213f44f14475aafe2e1a224c5c50b8642f221dcf0b018e3dca218c749154a1d243534417aa660ff601480231dd90eb63358706873f160406580cd1dc10e6e3aa87450c5d0e3612782431ded0cc6a4c85e683bf0244098930680e701cc0ef4329828a0e7a18fd26d1ef1033e06783ac863755dc8bf86ef22ed0aa637189f8851f27e4500859b140d0a0e013953284d31714a99426783ba) (ReplayFast.packedGroup 6 0x3f6c2e2927f012a21d4921821ba47e0a1c0f4c005036f2d7c11a417da06240741f59023020a412c2bc8623207e05f41398fdb0b8a49fca8e8875248648fc143828903863f2a0bed0312096188c80e85791e9e14cc06593152a3a0204a1287f90aae1714216800b0ed63f6c0e983db093640da0a4c6890d1d04ee0ee831d0e4502ae27e81e880d704ec18c406980d609cc140827d05fe0c6c00282f305ce05240be809b0352086c05581b70a720c1c6f08068843709f413982f305ce052418d817d00d6086c183c1b70445086e13e827305e60b9c0a4809b063605f4035821b0d0e1e94aee827b1d1e0aa6390860f0021086e370827d04e60bcc17381490352026c18d817d00d6006429c806b05e60b9c0a481b104fa0a042d941b1a65e31f418641a9a48e06a41a0417d87660ea42b181cd0fad052618d806b0292038c371414985ce0bcc18d800505fe01ac139828104fa026c05581b704f648b49c2835d0a72088c03481491e5a093c15480cd234905260a4817d1e4e093c15480cd233d05f63758f2b049e0aa406691a282932a0c08184f52cd2052429090fb0c5243fa0a4ca83024658640be82a92a82052415987410a5a17f40518b8b17322c141cb830706121b2c98f8355036105f6127832b02f901a687690af043645142e282191e1644dc20f9669226a44e489e802300d212f221dc47f13e90ece1d586ad05ce1c7cae243ad8046133218dc2f305ce09f4a5382ff00d609cc18d811304f608cc280431b85fe1afc18d435d830202dc2c5431b863609f4a5382ff00d609cc14092e5081a0d7c13d837b0e1e178404d84510a710c6e0498057115d01ae18d82f300d6004a18dc2f305970014009403d8e5600f439b87251cc108d6395827a84370c6c8a391410dd645120e0c0e70336356a090c57b0cb90466165868a822f4aec29140ab836e09ec17382f905e60bfc08184810a1e0c3412b82610382048445386bd0fa2045c08c80aa824309040e0827b05fe143c1308273036e048c00282e705f20bcc09081190a721f441d98f0b0876418cad68245051e086c50040ab8156048c00296190a720e3415484b92a820acc58281b11731070613d82ff0a1e09840db82f309020be41ae837b0482048408c85390fa208cc2f041b784f6070417f82f905ce06dc12082e705f204643e885010de609d413282350e1a0eb42b7848708a906de36781b7193a574a2c5d407115915c64748251049e3ca2035c72b002a05740ac8057115e01ac39287370c5d01ae03580730721152e33684e90bad12ae95d959906990b765028a0105ba1314a2689ca87e31654721932e8213066c084436189164c3218bc02f2d6507263df831681df20d40e480ef0955089e0998360816b0cf43e340a5a2220fc40528f71044e3c240829133016a43e4063824f2bd90fc61138f09014a3dc40829133016a00ac017802d22264184916951b050e448c94690ad05ef098c1de8052844f016417b9131016a43e489586a50d7e089c32c837a85ef02947b8810522660bdc17c9107044e02d402c91110af2009c11983c70ffa152c85680050cb2044c335827a85ef089c0528f71020a44cc05a90f906020bdc89883eb00b209c41be8005222609ec85682870d0a492c1a187c127061ee48308243292d0bde05a8301044e041489980a51ee243e42b8827106fa42b412886210e562ec493f8a03054e0fc2113c619020a44cc0528f71016a089c7f58301004a09c485685c50b15089e17c8619020a44cc0528f71000a0a1408991110af2009ca8e85c3223201ec46a40a58132041489980b521f209cc13e90ad220e0c041d28103014a4184287824305122ddc12f92bb14f62d7c6f282f70c6606b457f82270de256d2052c27304fa02d418085d5014a3c222ead3170076024c45740a5a20e43e41d2824f014a033489145cd80b24a6a052c9f914f6379405284b4816b02d4082c2810ad6036400a40b5816a3c2417982ed1fd6441c2e68f71020a44aa006c021001904160cb8021029a448c006c0c926f61e1c3c187950ef6003408245cda24644cc13990ad0b8a02d478482f31fd60084311858baa664442266c6210ae213342ab951c816b44cc00280b502823fac02b82ed2246444488386230af200a4a9a858b265244640cb80e10f423dc22c7c48b047115ae02c80148a97018c3e1878510f21d94043836f1ae5010e02196a287f70f2444c83fa8a6700a40138f4e871f1d6429a41c1871e026cb4282ff038114867838f030dda3c2204ac61f2a39000e31b800f000602541e4405182860142288c3f90851067e390872f2ae5055626281f7033e0552274c7590a6508ce35e95b6837306e45878be517a611a411941b9837213f427c8bd908d22f7a0dccb0b162a11a40dc44af8eaa59d4383449182860da419183a51c9e27e2239c50308d21f642a587272b0511ae0a18014838314840e0445b8b9a2df222ac71f10d505be22a947f02dd11568058f89033246a2228c7210e521c1a1aec2ff0d06528a0ecc579077505f6791817d1e3901de03b81d90bb20d72224c82f24bd108e2578b0887e7011c00e43f1a46e492a1a9d24706a50fa62bb8d4481fb04d40b3407981fa01e4274890486c34ccc48187d686a714242b7428b8cf2287a119c4fb09fa2f6a113c67d2b0e2a320dec1eb044d06b65d18b750556)) (q (ReplayFast.packedGroup 6 0x2ec08791291e0a1bb426c410f898a05342908ce8817718e49b74021804a0082006c0a501ce23fc8e491d11f320034798407780ce57c40ad85930b760cf417a82db020a1ac435b807705e60bb412080bb245a0e3c114831105320a5c33d845f0292073ca5485d3021e5822120c34704f501de1398033085215bc0c28443028e01dc20d4185885201ec0e981850ca108a608280f9813603e2112c5c50189039630c8323121e502c30583a108da097407286b906760ab455e8b3b12f625e462c80ad192100360a6800c83eb274452881f51491008601080291dc5086612295ec833b067410c82a5142a0f04504421994420f04530419d8a8a0a8c158832a83030294796918f235e039c0a6892482c315dc2bd918c82b70fbc033c65900cd03b66068bb5054628e2057c2ad08f9019e057827300ce0bcc17a849305da001408296790e56014402b82250e56006c000827b04ca517c0ce40af80ce0bcc17a84930e56122c02884890b3a09ea033c067000a05840ad848b020a0bb416d82f3015d03ae7c88197230502be075872b00ae02bc142872b0482243cacc85f504ca098c0a38429104a139c36440af84e6122412092ab121d019e002805705e60bd4027849705da0414395814105b6019c139842a80cf019c07c8181012602bc38680b1124a463c85d880b21f6462404785c50c721bac07641af8dda15dc47341538e560902075c09b0d2103062bd80e70c72392a057c0e1003901e602c805a809f041417980c1009e0d240028078809f0bcc02780c1020a01e6778901b004600d4823902f05ea01942b982ed201e0b6c316825329c603343be824d20423f24916951b14060ce405793b71762162cb17404f809e17dc256404f806a030417a82f300ca411c32c872b207a1a74316837a806b00d42358404806b0bd4179806501820b6c7f482ed201e00d481083eb20363bc4817857b2cce1fe406f804f06060b0469c8fd9001e09cc1148f4c809f40bc1f58ef1203648b43158fc8806b0f3417a80350b72050c06082f305b63fa481e8065203601442bd83ef09164e0c2558fc9078615ec3fc87ff0ed6220494c94bd093212fc4398cff068a039201ac2f505e6019406082db1fd218e401a869306920014778804f203500d617980c105b640f417a806505da05fc99785bb1f9215f42c99021203640bc2bd83c31fd2245481a8035076e019431c82191b3e367480787f90ffe1dac42f888126da0f641ed865d297a409c21684350932128425f86e90d8e1bbc03c886310ca410c3f585cb08f6137c26b825706a20d7c4488c70818303ac0a982f505e6019406086ed0aee185a075c15305ea0bcc03280c10dda15dc075901282a7054c17a82f300ca0304376857705b6156c31c85e91e7e4f9c7f0415385e60b6c0a98fe11fc609cc7e68623035d054e17a82f300ca030437685770c7222a432e888b10f2179c13986231fa503b62bb85e30cb9031631195328183030417682f32002031444a40c181820bb417985c504e63f42060c2f505e601942bb82ed20023d0c01383c90ff21dac060848b05b63f7c31c82190bbe401c0a9900d27060fac7df900b200624540768af72012171421681d31fa1054e17a82f300ca15dc17690011e86009c1e487fb0eda025430f85570b5a1a7480540ed876e0f42060c0c10bbe03e2060c2ed05e63d0c77680c120020bd4179806505da0b6c7ef8577018e03b4272900481db53ac1439007018e18e400f87730aee4b2ca1286230ff2200c005800f00c2037c3c587cf0e0a57b469c937b02a60ae2075c6230cbd030617982ed069e030480040c58c46401a060c2ed05e63d0c776801f05ea019416d8fdf0c7235fc6c185770ee60fec3fc880301be1e2c162800f01d6002407693ed018203149e0432b97060f045f9431392260a7211fc5652b4608fa184c6ed04450c1e2b4864c800715ec001425b80460d5a0fec76124a9076e01d858e837b07c40de41c9847e15943538238834f07f4395867e833b071c0d341838666060a0a4c565029105f635086f6825b119ca26411783d607b40f789ce80cb0c1c082904b00ca0cac8244065820a412c80e831302fa3bcc1848245049e3f2c7ff83f1050e01947a7827306820b6c7ed80a50b8a0d440e4825a80cb0c4c0be8ef30612093c7ff82451f960fc4143932f0d6e16541d9901d020a412c2bc8da3018e0f241dd8781100601947ed878b205209c498e829504c2021480884e903b604b40c6819d0dae411408b80b0861305f4779901d020a412c2bc83091e9e031c1d64309861240c21d9d01d00460c1a184c17d1de60414825901d0c460c2218dc57507590c1e1838ef2862711ac316846b20960c6c7a783071de6031c80e857906260eb629e94fe86270c1c779901d048a093c7e58fff0b2a0bb4808831b1e9e11ac8258579060e3bcc063801f0c320feca8e83bb0ff2200c3fe855b001e037c3c587cf10f202142f3836f06e20b1415c80a5050e0c4c11d43558af222d21a0c24f24990cae1d6901c863711ac82583071de6186480e83098af2008ca8e85c504e63f6a183d01d206205f48248575060e412c13a82811fb6168c7a7430782fa412431285750bbe0c1c7a7853301964c54a8e8081284a1fe42e285c3085a003c02e88271fb640a40e9843f206d0c1e0be85df0c5a4124312857504e6) (ReplayFast.packedGroup 6 0x91a06ec4150586128c24284eb0ace066426d85790c8614b429496d109aa0afc23d80fb2552102406e856f0b2612ea0ccc4150586128c32184eb0a56149c16a85190332121420e94f709aa1a4c35a96c3089e13b412e8814833313ac2b380270a52149c277819909fe213424f42d58ace13ac29485270aea0b5427781991d7a4c5216ac5670aea13ac20e96d109a90b0e275856708c620a4415881310961ffc1e384db0a52149cb6184d5083a5b0427742158e3a0852160c2ff08290ae60a68657099109b6296852b0a4e132441b883b0ed61ffc1364247848e4b2a14ac52d0a56204440288070ff209b657583d684bb053c41d84ca849b1ffc0cc96d2848f4a2c6e3424191822ebc1518c06845f14b429596ba83c7015c36981e2812302440f141ab8356038c48741ab8e56284411781ab03e607ec54c9599183506ae1238c01045e06ac3628a9883572dec0d58b7b028200143958a11009609040068f10835708bc1268c1b0356305c1208c1f0e5628440258d5f27561e6c420825d181e00540fe425d845e091c60088a1085e4e949bb850518422c749d48c18849b06ac60b8141045e307c3958a110e9209342298c0f28222dec05385c90b420f3402d83f4849b06ac60b8129183e0904a63946b108a215402485a1080506ae3958a11035621543ce824d00962dea0d5cc1f045e091c600958d183613143a4872b1422150cb2f8c0f09ea18241ee8447080e306471484f7163a30841c385f303561c2a126c22f048e3004ac68c1b049a091c600822f183e51cc0ab8bee849b091c6008c1f0e56284495d8c1b04f2114c5f79655181d091e39583a3121d090612382411531091e60f833716f5090611782410d8a3002120cc1f06662dea11ec03d0f6908be60e872b14220ac45bd42298b4203a203ac3770d2d00f601e807480e700f40394043807a010a0c5c03d0315086601e882c820f00f40834007807a001a107c03d041d079e01e81e6837700f40dd40f3807a03ca10bc059262d0856a2c84692ca1081e494918883eb00f414a821683d700f416141a9857a194c0c4c10301c9061608d84f283071b34799418184e609f400682c70351051630581450b6a09b4194416183d652120adc2bd0ca603920aac03d00e620b206ac03d03fe035200dc01b0b350526138913e822304cc088413989fa0c5205cc4c50896215444b85ff10b2214427e85270e8e0cbc0c88679024e18f4abd94b5246a02e40aa85830b4e1b1c2d7409d82520272074c8df0272052477d824301d1052612880e88273093c074c00d1de903960068300806b40040728eed11be039477680350002400a01ac3cd01ca3bb401a81c3050e041480785791afe401ca2f862301d23d0c0138dff262a032ca998fd10ff2200c0409425107a155c0e9876b0f161f3c21b800b00c210ac804808505720f6c27a84a70ea2126c93040e9806a039477680050b2a4e0c0e1803b01d208f4747836105760ef409c40e981ca3bb401a938300764cbc0498038806b04148078035201a18847df82470af203a47e893f310ce490c3db822e81d300d48068fbf0b0604148078621048e131c0744035806a3efc7f68243042a03947768105201e15e41da83eb200616340a482870902525c3dd87b91002056c2b786350ac217147e88273262a3d0a0adc0050aca0aec43d414981ca3bb432c872b04f60fac0028fbf1fda090c082846727665134acc85b9201608ac372810f808a060c29240e581ca401a07cc02d04310396082900f004603142e28fd101ca03a61398f4281cb04148078023018a170c80285c51fa203342bc88990ff620843118459085a01ec401878b0ff2209c03f800903a610fc80440db84c20b5205cc39901710306130835c817719e42ae40b18b2a0bf204cc09900d101de12b8284806f031c12280370ede0c5a033c62d1405013e25f965e806f00bc2c682451a9d0036006806707ed0086010819b03323e32010c4c12361003603b814302b6164c0338105009e0bb416d82f505e616e42c28051001a06040b0802104e6024c23380f906a600dc05883390642243c07283f30b3e502c25b881d2bb611dc22e82ad03ea279a058c4ab069a48b41c188850ba2181c18388731e4a46743159186806f0d1419d93b5121e48b414b402185e60bd416d82ed009e019c006818100ee014408285850856008401b81412b324ba431d85230c92133c05891850d3243fa058c0e9089100de027806702b60084082842905e60bd416d82ed001a060403b80510b72050c30c8593006e0d341818589016200cc98e8647030a10b41ee81fd10e63c948ce9187235a032429740b1804202c405d861b029a0f14a9f8f02817743047929187040e46b2058c39f13a100de082842b05da0bd403b80510b0a0b6c95d80b0801b056c17a807700a20bb408285850b72164c033804f05b6003419c8345257648b401b842b016302c4381888481634fdc3244037a5761d8c30c82730126119c9fb862f06a6181c18388730846252c20b8029259654cc3fc88030ffe171406f87991102429c06090e2801b056c17a807700a20bb408285850b26019c02782db05e60034139835301f202c2006c0510b0a10ac214800d03120d4c98e8de706f2072c2a68522801b008402885850b72050c058818d26ee00dc9ed834d0606234406d8713001a))) (q (q (ReplayFast.packedGroup 6 0x4f840d98143028907fe0b18bcc83e3050c502845324aa2f020dfc1bf038e07660068a7a838f1cac1bd41bfa7ee050c50280450bee0034021862c817f17dc1d18143140a01140ba8be30ea207e4116862d28122c4c05f804317d616445d2832300a204e436581710ca6110205fc0bf028b0dec00a8261270e075c1bb964727c60514b3f41bd858e0ddc06041b397ce2ecc15981a58e5628120cbc1c9052d06162da856e807b00f44574183837616ea0b9c38b0a9505ae1c480e482b3546c2cc844c80e7001402b815d02b201cc4574111856a099a062c0c52ccd03e608f80fc81ab074c14240c590061dfc12d40bd9e66060c0d940afa9660352055c23105ed01660eb8445034a02f201bcb5f02a5007e00f8f1311be007c78980370ad645c201bc01f1e2601642d091610c4600dc9c181c3000a165401d81110086000452e945f1bc634f4343848d07ce05941568a612afe208c11140378bbe007c78980590b4245841f58659000a061401b85f501be119c15f95990b7251340578241034e05cc65180c505161aac44d889d10b21fd4b2f9551015611e413e82732a6e1c6a062c0cb055a0a8c2298f7917fe01a415d9308815f007c7898659051e032c0578f7909622dda01bc27b0626120430995b7118e08ca00fc01f006e0a048b84037a29a008c00f8273216a17140629160803f007c0829170803f177c7bc801f00920c7c0b59157229a065c85a80f922c241a43118081085a00da0cbc57909a105ae0df90b504e244fc15c802f00920c7c2ef8f79003e38748a6816b0af216c444c953300ba018402f81410ff2200c2ab85bd0b9a1dac3c583d907b602142168129038e06f40cb8246837f012418f8f7900c605ae7bc81d9229905269978043275903ee28180fa805708ac196802a820700e41a540f7a3461bac8cf40df801a010a05ec2d101c9010e16592b70e3e182c49385950086516c07b836680874adc3b182cb00861f540a48169023e1062021c0df05964adc3aa87630ec21c7c3ea860b0286040c0a4840d02d24b9492993872786010c91681ff289a05ac08f80bc82d709dc1e7811f2451052649682ca82070b2c95b871f0c16516c1b393b30b2a03de07b82bb270e098c132860b28b60ef42b740dfa56e1d8c06f916105961d5430581430626244c2ca861d270e4f0c132856f2b4a4e0c789960b019a19c40a440df8596249c16589130c16037c29892b70e3e4e1c13186d52705037e16592b70eaa1d8c3ea860b0286103492993872786165430e816b03fe05a40348e450ce209942b782712b4a3c94127822a81af138c6f040c9872e0e4c1ca8c38812b378c002402b940a28dc1928a228017057401e821880133fd47f78009020a3ff2004c62300123d0400582731f9d002e0058eeb0ad63ff42bc85c50bca21d4921802b1ff654cc91f82870512070c7de402b8ad63ff42e285790b420254316821a8017008c00582251ff9002e00482811e8100260058eeb0192009c03f80091fe200ac7e782751ffa020407c842d1f7a00de0e9839c805737fc14382892a363ef2004c02b1ffa035c0058eeb00123fec0158ffd019237fc01b8831050e3ef47f985950b9e046411d40d784ea3f3a015c00b1dd600bc064802700fe177c2bc92cb018a16c4215883d0ff21ff42ab84f50ed621e4a6180d70bcd002e0048ffb004e01fc6bc856b1ffa15e406583551f9e4c54a99883d010250943fc88030ffa155c2af85bf0b8210b4005805f0ed61e2c43c83eb03a602142f38ff11fee07c43a183db094a040c253849b00550026013966b0ffa21e418a856b1ffa0c047f6927d2a66179c032855b019659ac401878b0ff2037c0df800906de0b141748fdc862b3bac064825306350c06b3587fd10f21a8c1388fce8333066473d42fd8672379214ad2a10756073c14a42eda4021bb4901427986460b2a10ec3370cf209e4093821d0fb50b6e08f84e085ab047c31f42c3839613c20c2c00d071202460c2811b012105ce022817314090b0600681c300760bdc38742bf881e001215cc62322c10906120846114010a6e1048133067d03de07b86f2852b09c414b4039846200e2136c8bd27ba0d320aac15d02a909761f180e48157238c0558a5f09f22992126c20b05a502be0578241054e0ab423a40ef88d60e6a022c045055a0a6a015c02b01dd091e01587aa845f00ac21e4215805652d20ccc02b0eed061e01587ae821300ac43241038056218a06ec02b10c1016e7d386211f5100ae227802b05ea1052015c05b020600ac0b485670052105417d80dd1a3a348c0a783a5157a042469784632a56276a084c02b00b610542948527090a34dc084819b0f26212c27f40dd80b6159c014852b0a4e0ae2015c05b082a00ac28c82f501ba053c27640dd80b6159c014852b0a4e556ca1c405b8582061a015c02b07d61272015c0dd0a5a14ac2b3844f09b615e40cc8059078609b43fc81410ed60f5c015805a81bb037429685290a5610842b384d5042a15442a783ff24820f5210ac52d0a5214acb64829507ae002c20041998ace146c2bc9491045d03ee239871f0429037620a80dd05fe061a06ec4eb0ace009c29485270332136c06e84ef049a4b2a06ec5670332136c2bc84150586128c32184eb0a5a14a424280dd0a3203ec24e96d109aa0afc23d83dd255103ee2758567004e) (ReplayFast.packedGroup 6 0x470c6f18151041900be9e391c5020a01b40058001002a094c797400b8016041401791c5278e01b400a825304a208a479781db229500be1f7800b0e5600bc32c827a805f00348a5800b07de070c83e8243020a119c00293b30d8a1cac8e1944d2b320904a98810f05b9002e006945f23761cac8a581391f22002c797802f049e031c02682f905ce460c06083a513f229ec6f284b4809b04e47c88f2f018e4acc8a5824f050e1cac8098081009a272c3bc8b5f114a490c0ad89dd218e03ac925827f238d002e005813928be19640ad814b025d056e13a803304e2098c130808b02b3460c10188d6829700140a582cd02b1002e00281392296090c128907d238a00ec9c18105015605642148913001504e68a5872b050209cc034813902b609440ac91c482b705649e3806d0029056600282bb02970a5c35395a3270504e63958069229609f48c183a504e61ab41408f2f0102093c54282df03be4e1c38786a7002a1c84394850900da060c29a88d6825f4f1c00a856b00d904a61f3877502c900860109040822b19dc21840318cca00c40f582e28203003400940a3960a0a8c4f140819e5e052c809405d9e22041478c8f0d014615e476f80270e560f3c0808623284a020429b953300ba10b42de8013121a1a52080cedf0af23c441e78623107903f64418f10814703f420f80a281fb3c447868f0f020a3c642e186232a660bfc17540a39e2a3c342108f190af20bec17f82e91e1600240e08f00813f1a1c97f4037813e00dc56d409f802a1cac0808c8d25761cac00a8101191a29340258141013e03f467380f919ca04e45ab8cdf025e194c0df409f81fa339c07c8ce5002a04e45ab872b149a267c624803715b604046468339049631a41b781710d96027c6689273057a0d643f3885907720ec466f409f82e20e5419b804b0e7e07b433b812909864eac0538d5f0dea06643cd85a50b52195404f80a30fc6085438a85c706b503f607e928702a503f607c80150e562b6c0808c8d070203f462481150e5600540808c8d19ca0f0496c8cde81fb0ce407e41398272076464641398e56040400a411581f233943958a4d0d26032c5af8adb19ca1cac08a93a519be1a543958a4d05fa04e400a411596be2b6c672872b149a339c08a93d514f6337c34a8015067204e60a3804b189208740d5411596ae045432992bb025f2b6c672899f1342337ca8983df077231a442a824b06e61e746248191065e058415e8188822b339439f872b149a2b6c0f9899f1342045466f951307be0ee463488550496225c6248679065e157208ac8a125b214141b4841319b104061568a4c81fb03f46f28c8c81fb0e8c0a940f981c6054a059c9dd140213f45034097825e040201fc239007e056204ac26d01d101d606085388033025413d400783ae073c15d8006802b2f2c03a817917c202cc03b8019098a2a3c1a2801480eb00540bc8be1016601dc00c84c5151e082425f80f917a9006603a8323002a0064547820902f22f840b18be9012e24dc49a83df17460dcc1d44075802a0064547820902f22f840b18be9012e112c42a88970fba02cc03b8937126a0f7c08f8345174603f4125837317aa2e4c6b4815b288d00660bc8be102c62fa404b844b10aa225c3ce8015016601dc3a18937126a0f7c5d1824b06e62e4c33c8191065e08940d486a8802b025c059807702c62fa40bc8be11762005454780191035005608a80b300ee05e45f084bf17aa025c0b18be90e5609ec00a813900ea4ae209cd69502c901d6395827b1762025c059816317d205e45f08937126a217430087f5174655bc03a81812c19045604b816317d22ec40bc8be101661cac49b8935089655fcb06827b0c022e8c1bb8261090502ce05980e3176102ce0b18be90e56280c0bc8be103f60e8c08a8165002a08b410d8b1117ba0dc409c87e70fe6227c13d93850166091a09cc7a70fd636bc9d4807f0a21045608a80979622147c04b41158746058c5f4817917c21cac49b8935027209ec0598757174502ce19183a3016606f4aa040b385524f0c05b82bb016604520bcc51502f206345ea417997d205e427a80fb17ba081427d8b10831b05e427a96ab151e22842b6801900ee2ec45f484c30cee145c58881ff003e0dc42459293077d05e60d1818d02c605e20d1c5171621063639585ee82f3144c3958a03031a01fc0bc418da5762ec45f483710e56280c0f6818d049a095c130946f03462e8a126c5130a8d05e6b55800502f1091e12b946e8477293c516833313f908ce2f9857e82cf015c09887b502cd08c6487804302a508ae2aa8552844b0cbc0b04223a5ca1034126421b8a161b7a10cc32304f2077e08d81de82e705cc99741ff914e0d3400f40f781ee469209bc13701c907c63a888f8837f0cbc1b641b98c12102a0d9c689060d06ae39581aa834b2db44f78b69259e21444208b3727722d920a2c1b9097102ae00680aa817f0e9c1f0407780ee2f8c95d80be80ef06fc58981ff17d614dc2c88145174a02fc0d98be7034a1b2c0b8836f27363ab422b807f0bbe4a7c1be8076836702fc0df8b13028a2e940ff8beb127a24ec30c87630bee07c43ab40bf83fe2fac0a28ba5037e2c4c1b78bb3036602fc5e64145828a08640d98143008a281210cc375028a2e143958a0505562f9c9fa81cb002a22146f38606828b)) (q (ReplayFast.packedGroup 6 0x289a06cc72b1449035e39589f681931cac4ef40c38e56282205ec72b143502d63958a0c81671cac50a40b18e5627ea04fc72b1455024e3958a60810f1cac50040858e56272a041c72b1425020639589cc80ff1cac50c40718e56281a034c72b1439018639589e280bf1cac4f6405b8e56288202ac72b142d013639589ce808f1cac51b403d8e5628e2019c72b146100a600182530059009e99783ae800700cc2ef800d0026000c01e80291e1600541c6932f11d6009c02380e5013203641cf8285146a02ac1928a20808f009c2ca804c8053003401e93c7005100f679086230065009e04f80b080070b9c00181051e560ba4796800d1e1600b434f802d1e42187c01a8f1d07fa57d42ac886c800704147908f2b1e3a0ff400186450c4654cc1f785bd0b2615ba001cf1d07fa00f4023841f1e3a0ff479680351e563c84933804707f2200c3c5803d09ea3484770839f0c460f2c10880852a663bfc030805f032616f42e08055030e212442d80031e46193c0e995a7004e1c242c9969880ab3cac79680351e423c7493387fd10f200f41fe87f9008e188c2f386e72a6617042df85bd1dc20e7c108806107f2209c27a8d21024a009c791824924be12a426e88430211009e32780ff004e569c3ae863e808f3cac7908f1d0c1a3c7a01ecf1d1e563c8479383fd25961ff443c843905d23cb2019c1051e5500b60168105236900b646f85df001a4f1c2d980298ae20052013c4d30851008e1c4809100090076acc8004801f01c400780690bee0404072800508ce00349e3865907d6050ca2683850461003e08093c7001a010c17f8055001e00f4038800503860b0c17485f50126007446d9162803b04c42dc805704ba0072007c00b00d200f403893c70bee008c8d19201205e003c139800d004e00a403f84af21ae097c8b3816d240e12441d283c90136107c5da8b050ff2479c37481ed277a0dfa011c023004f4f1c0068069028601c472780430066001416180550136002c13982e9004e43f401a913b1d424672013c5f72cea0d942fa88d68047002c0348071278e17dc0a18619008e016c3768331004e00a4011802d04e6003477784af04be00240a583a501d9016e03893c70c3200d40078273005209a485f4047a78e1864032800f04e600a413490d8807b002c0068069010200f427a80710bee050c727804700b61c345da8a07179e125413980e5054e138c5c3404780e2393c0348081007a13d49e385f7008e050c32996752d7a010c38582410136069c05984b9091e190c0a2860701e6011425f811480d300f40a18068810300f49e3814304e601a40068081010e093c1218083016a3bbc0a581c2816b01c430c802904d20cc437890be810f186400490b3005209a2041c4f500e217dc30c8fc307a600a41984081807a026c2fb800d04be4f1c0a1806904e601c48d1902f22ce0e940cd824f01463cdc0a58b1a80e34f1c13e800e80b7020407b403da78e003e006800e806705a405e846e801f004c06f85f7085200f400782e1050a00cca7582cf030900f601e8004801f00140e185f708ce24bc2fa800d04be16e41f5805501ca05ac1b4827106ee03242fb842907f210ac27a8141005a002c013805502da050cacc944d048208c446681a703e2124c1e4854108ba200c428885d0f321e2c420800f010e020c02d8b9f00e210cc061818717a204ac085400f801e018c0858fd280b7021c041807105460ab460240558bee0034b3a804305fe0bec1428101000a0ba421482c306c653aa023c5a1278d00b60168fa7020a016c12988df1dc900b600680b5005a16540238217276200ec9c1823f057602ac3534047808e3eac01680b51e8e3b940758fa11eee3e4412786b31f36546c91680ab01ad011e01680b51eee041c39580c51dca05a41278a8907de0414023842908560524242866300aa0e72062c595000a001c9d8803b270608fc36782c0805b02d47a38f771eaa03147d58243005a3b9417d82e9000a19647c28f6926660e941828b8a805b3e447d18029005a165c3bc877f0f6e200c1e4854f0af2353c7d482751ec103167c881071eee02d47a38f552a9e3da40628ee505c23e1407a855b1f0a3e442b58fa90dda0fa207acf910ad63ea43768d6b024103167c88f77018a3e8a075c0b51e8e3e442bd81072c6d02d67bb8fa3016a03d47728f910af6599c35087ff110252f407540f59f220bfc7d582e71f463da435080f509660c0c9c18f5480b718b402d8014820f3e8c0838f7702a23b940a08004820f050408380051dc9041e0a682f31e8d03ae1738f6881b70ddc24140d5823e4c82063c4fd02fa112a01ec057007903061e388991dbd02d617f8faa81031194176406d8c420052026c6af0cca07d409d86a680831cac12c402f863a1f5c05a93fd1af5002e017804d01be002c00085db020a471c026800b005e164c3958041028e51249c2861504ca07d41388107036a47241849182808300bc0058105009a1cac020891d00da02041ce82f900d20352040c01b090206cc437406d801a002c0008f2f2386404c0a6804d0e56452c09c8169049e4bc47c8404180160004797804d07ca011c06d907d048a0034082804d0902006c005802f0b260104188872104e609c4045829502b10136026800d22950136005802f07d63cbc2c9872b0646093c00985bb04f6) (q (ReplayFast.packedGroup 6 0xe401982b1153e012c00182350672092c53d8bfb06de160201cc1b70022051411a803300aa020403380c3157600cc008814500aa06dc0408067018608d401c806d85fa0532033c5ab043e091431e4039819206dc04081f7002205142628033066e01542d58749046a0ee427e885510a203c404487e30e2e19dc06180830672092c939810b057a05c41b78358806700cc5c080f7004a004403b8039009e005422b8b5f02fa531c42887e300ce11fc19c82fd04960eac53d83a902f6060438f8aff039a1b2c0b8836f28620d62033d4c710aa225c3ee84c50e920cbc093830f017606a40d0404f801a393a01cc033170203dc11a8039006100ce07b801100ee009496c823516ee17dc3a581f92b3218b454083350b42003c06688b700a201b2012c02500660df411a804f17022ddc07b801100ee0da4acc8a81001e0334028845a809f0094019837d0716034409082351232245c07b8067009e4fa401cc453002e2de2019c37d009e019c01c8033054e0e2c0764067804a0df41c480d6809f0df40128377016d00e601280330556005415380390d8a248c490804f03224fa422980171751013e012803305560054acc803986fa00cc008802500ee0aac00a82a7124624845428149015a05d40c840338022009403b836906fa0e241bb838b01ae03ac05b80d10e961b2c0198087009e00e404280cf098a0582027c1ef0e9621443f688a3018e33c2019c02507120df406b80eb03de004403b874b071603441bb80b7046a0da401980390fda33c41918199003a56ea01cc01100ee1f8c06e92fd0cea19e415e86f901e900ce012837d046a17dc0fe80b10152180c09080670b420e2406b8377016e05c41c580d10d9603ac0f7801100ee1d2c1b48085019e05e411787f10fe61fb407a889726060374b4e81250cea01b438c951b0b2a09ba012c37d0022010409085f707120ddc1c58033004a0ab40228b1b01da2fd439f804f032218b402885a12b3202fc053803880a31d842fb80110c5a59d4acc862f037618140cf81012a3604fc1a6404f928e25149f48453002e2ffa012c03307160ddc1c4804106d2004406480b5017a042c03f81090e960cccab781ef0d9605c43f887f30fda1fbc3de88590f4e1f8c446835b25fa06ac0ba819109fa0ee49f2844b26b236dc11086db251e1a74012928d00c6039c2e28655243638e412a403387160ddc1c4801105420a8c07680a301b2011c39f86cb02e200cc050867701ba21440958051027206440ac804e80a30a8c15080410bee07f404f85490542045c04e803880670e2415080a306ee0a8c06c838b01da0044023873f008217dc0288117007204ac07f819103fa03ec04f8033015205dc034899105b2161a07fc1170022011c39f84c50772215400682e1011249cc0344051808201440a480f9826a17dc08f8169000222e2028c04105e2014409540e3897e56640c840dd8d960e643f180dd051a0d6a06bcaff160a0a9c07940d1976a2e1c1538070816f2e645ba82a701ad01b609e80fe80231a34068800d002219bc05b4065805a00a4036853a80b3029400a40118d7e1a3407180110592054a008c68d00b2165400880ab261a099434181f5294609d40b9827104c2038c0b280b71192048c08a822b05ce019205bc68d01f10166008826510de0044138826301c61a3433286bd053a077405b805911e2054a008c01105f60b8408186bd0531040e2db81030d0204ec35e870e82071b3c353834b0d0e04ea008c105025a0a140a780110d9e3a3c08140118d1a04b407185690cca039416885010e4200440a9414f852e19ec0ee8058825b0be404c8113820a0a12052c0f305662c12032d6a30316080443786812b5500e602682a3152900c60078234803300e41748039001a001415d800f003205fc997887b03d10066002800f00320d0c9c1803080730034007800b020a05b41e187ff0ffa220443c803922d2459c0d7913b04e20df40a582348073002c082816d000e00e403291fd0cb2053cb1b8ea123ea029432780c5022500e6005800f020a05b41e187ff110200e432d869302fe04b201cc635007204b60078007265e1964089c00f10f608d201cc6530c6a21bc19182010d7a003c08280070072034607182348073099414f85dd01a2104401c4101859617dc080801300ae0fac0ae8507289a17ac0b3823d04d61c42080c5f702d20fac09640178226040400b800d02d1044e0808017278e0fac984800d0575005e00b8101800a040200bc609002e044c0dc40c58e560312051c72b014504a6395812880eb1cac03a40198e560062003c72b000d0666395823a83271cac0d241918e560902076c72b01d9019e3958066822f1cac08b418d8e5606720c4c72b0875061e39582dc81e31cac07841818e5606b205fc72b017d05f6395820c82f71cac319406f8e5601ba0bcc72b0a7d05ae39584b482cb1cac29c41618e560a3a0adc72b03c900ae395802a82b31cac23c40cf8e56033a0a8c72b0ce1053639588f682931cac48741478e5622aa0a2c72b0615028639580a082871cac0f341398e560ada047c72b011d04be395869a82571cac31841238e56048a090c72b02f504563958212821f1cac4eb410b8e56282a084c72b1185041e39588be81ff1cac4ff40f78e5627ca07ac72b13e903ce39589dc81d71cac4fc40df8e56) (ReplayFast.packedGroup 6 0x4401c800900020024174800905ea007c0018217001d000e00482f5000a04140a0822726660d9c3e982ff01560ad4001841101c22352002c01f00120bd4082800b0d26005c17d82ff000e001401d92730026050404882c30536089c99982d302660d9c3e988b10156082c15a841111aa025c00d802f27fa11c400a8b33005a00d4352800c802b1a4c00a8333021a0064352802102bd00660b7920f0b56009200ac015003205bc052401b807a189a00cc6930d4a12fc2928237005a0dac5ce4013842e004a002c00900030bd40008004801f0c64186802703aa07742b1856904d6003c03e401785d20022005c00905d21964005400f882215ba005c00905f60bfc00f82f5020a001404882c30016089c1a181332666568c02987d706ce22c4990811107f2104446a8097001e00f49fe400f81c219cc046803508e209740f0803f040e05ba005c4890015003688082d7230d002e008800905f60bd417f8007003e041403b80e9050a0fac00c803710fa1ec40054009801219640194009801201cc004827101ca001421381d10926125c004827100ae23540ca814304d6098c14d81331322354406a82db008204dc0e2850d0051002600b82e1020a00240068005000e003c02b870f032e1cbc1b34017803e044a004c01f072100065af8017001e244c08280110282015c00d819703c604c446a88af04ae0984011932101c200041899449000600ac01886e500160ac400e838b0f8a1142001c04900122494001400180ae003c489801b11aa0384457813126422d7c0008049020a050421296a30086002400182ef2651010e00b8105002200ac01886e505620acc29295068037006c13181c8808319bc16a403d8cce107c38086ff064e1bf437d803d041e0fb201ec66d0079002e0058128802b002c00a403f8016064a01ec00b030500ee00581b08073002c2ed4037801605fa019c00b02a5005e00580168063002c0c7402980161d9a012c00b1685007e0128163003d0096012827d005209cc0078025003e02642718492805302640724025803e09cc04c82f50cd2009400282bb0d4e003a012c00b0136007c33782e905ea09cc13e82810132003c01285fb0d0a378403240278cc20c62012c00b001e0bd43568074803f09cc13e800d003d008e011800b004a2d0c156805e804b0ac415780608047002c02c401f801600dc00786ad011d00763f4929f11c1004e0358078801700340078043278d000e001800b001e00040a583ec8017002c139801d020a3dd40658271226a10a403d8005001e015c0988013294e5124130808b02a1007601d8217001e000413182930262055406283ec80073c3400181051e31000e00e8003003d007604c801e80070be4001857901821ff443c801d1e361ffc44081ae803f0094011801f00123c3476f83c710061e2c07e402580123c3400e8f1b24ce1ffc3fe888110f206bc13e80028047008c00e8f1a80473bf401280230011009676f8efd00c617147869267050608443fc92430556492a011c2e705f23c044548002803f09c4001401d801a017200bc011038d004e08d80ae801f0034019801305460aac00a85f70c5a0094019801305460aac00a8e4f054e004400b8ba9003a003c0808453032256640ba811d03fd0076019801305460aac00a81190c0e00cc00982a7004a0a8c15580151c9e005c5d480311cc6114c0c84013806600940088029004601dc083801307464b647278a7b294e0ea401f806f002a31f4079817d039a02e40138188802708d42fb8023005200440098005000200740e18467030e4ecc015801e8027004c11a40238066009415080390082008c077803c804700e40208033054200440238025008a008c0ef804d004a008c10c801f098a4ddc0c8404580660a840088039008e0104022804b01c6028407c812a809700cc15080390082005c04f8011008e1cfc022804b0322028c22588510f96007c121802b0522264412b80a101b619dc06e80d8809700e402080330542004402380290b42007495280a101c60b941118068808b00cc15080390022011c0208029009a033c00f84c30202028201cc033054a009400892d91c9e529c0a2812f021e0cdc00f4029804a004401c802900ee051c7278046805301143708039006600940148107278e03ac00a92d9075629eca5383a900de1c7c38e80f302fa07341dc80b910a206243f195e3063a06040b582bd294100a6022873f00660094152804b25b2393c53d94a70126017c0ad8005025e043c1dc802910aa0dbc04480df0496016a025d3c70081011601c8025007e011402082330079011672796b7029900fe0388de501d500e61d193c7046900ce01c93c7002200fc03f8033004a00e40068e4f016a0ccc00f80450202020a022c025007200347278011007e01fc26180e3010100fe01c8025009e00cc01f82ad0072005c5ff8453001d00fe01c85f70c5a00cc1568025007e4b6401c804b0b4200cc1568025007e4b6401c8011008a17d4076873f014e014405f404bab322a5201fc0390066009400881910d8a17d49fb93f51c9e001428e8c311642072c001836f17f2055c6f380d3030a025201cc033004a08d496c80390a8a02ca01cc025046a4b640088145006606dc01c82b1153e012c02a818d17e6114c10f8c13007e08a202ac033046a01b401281b7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34332 : (runProg 6 (evenMask 217) (s34332,get4 s34332 0) p34332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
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
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h86 h88 h90 h98 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z7118 u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z4780 u84 84),(R Z7828 u104 104),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R Z5457 u42 42),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6432 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3823,(R Z7358 u98 98),(R Z268 u22 22)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4922 u84 84),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2134,Z5729,Z2134,Z2134⟩,⟨(R u127 Z3045 127),Z6600,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,(R Z4124 u84 84),(R Z7583 u108 108),Z455⟩,⟨(R u90 Z1337 90),(R Z5060 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5868,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3222,Z6806,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z656 79),Z4536,(R Z7688 u98 98),(R u79 Z656 79)⟩,⟨(R u90 Z1539 90),(R Z5218 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2597 49),Z6126,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z6982 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,Z7143,(R u1 Z37 1)⟩,⟨Z926,Z4835,Z926,Z926⟩,⟨(R u102 Z1960 102),(R Z5493 u42 42),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u24 Z2872 24),(R Z6476 u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7396,(R u15 Z308 15)⟩,⟨(R u24 Z1187 24),Z4964,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2197,Z5748,Z2197,Z2197⟩,⟨Z3087,(R Z6644 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u90 Z504 90),(R Z4209 u84 84),(R Z7616 u104 104),(R u90 Z504 90)⟩,⟨Z1393,Z5098,Z1393,Z1393⟩,⟨(R u102 Z2394 102),Z5985,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3250 127),(R Z6832 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,(R Z4663 u42 42),(R Z7715 u104 104),Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5254 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6164,Z2647,Z2647⟩,⟨Z3451,(R Z7016 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7167,(R u65 Z127 65)⟩,⟨(R Z969 u81 81),Z4879,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2003,Z5605,Z2003,Z2003⟩,⟨(R u113 Z2943 113),(R Z6516 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,(R Z3984 u84 84),(R Z7439 u108 108),Z354⟩,⟨(R Z1257 u26 26),Z5007,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2249,Z5829,Z2249,Z2249⟩,⟨(R Z3122 u108 108),(R Z6682 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z565,(R Z4252 u84 84),Z7639,Z565⟩,⟨Z1427,Z5144,Z1427,Z1427⟩,⟨Z2478,Z6038,Z2478,Z2478⟩,⟨(R u63 Z3266 63),Z6889,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,Z4724,(R (R Z7743 u98 98) u108 108),Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5290 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6280,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3519,(R Z7058 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3767,Z7331,(R u1 Z199 1)⟩,⟨(R u86 Z1051 86),Z4898,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2096,Z5662,Z2096,Z2096⟩,⟨Z2992,(R Z6556 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z406,Z4064,(R Z7481 u108 108),Z406⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5042,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2327,(R Z5848 u42 42),Z2327,Z2327⟩,⟨Z3177,Z6720,Z3177,Z3177⟩⟩,⟨⟨Z608,Z4456,(R (R Z7668 u104 104) u108 108),Z608⟩,⟨Z1495,Z5181,Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z6084 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R Z6939 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4756,(R Z7789 u108 108),(R u79 Z753 79)⟩,⟨(R u100 Z1798 100),(R Z5307 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2774 u38 38),(R Z6330 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R Z7097 u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7122,(R u1 Z7 1)⟩,⟨(R u79 Z790 79),Z4800,(R Z7834 u108 108),(R u79 Z790 79)⟩,⟨(R u102 Z1900 102),Z5461,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),Z6450,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3843,(R Z7372 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1130 24),(R (R Z4930 u42 42) u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2172,(R Z5733 u42 42),Z2172,Z2172⟩,⟨(R u127 Z3056 127),(R Z6610 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4164 u42 42),(R (R Z7590 u98 98) u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨Z1345,(R (R Z5066 u42 42) u84 84),Z1345,Z1345⟩,⟨Z2378,Z5891,Z2378,Z2378⟩,⟨Z3226,Z6817,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),Z4552,(R Z7693 u98 98),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5235 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2608 49),(R Z6132 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,(R Z6987 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z7151,(R u1 Z44 1)⟩,⟨Z937,Z4848,Z937,Z937⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5500,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R Z2906 u104 104),Z6486,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,Z7420,(R u15 Z320 15)⟩,⟨(R u24 Z1191 24),(R Z4984 u42 42),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2205,Z5752,Z2205,Z2205⟩,⟨Z3094,(R Z6654 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z519 15),(R Z4224 u84 84),(R Z7625 u108 108),(R u15 Z519 15)⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5992 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z6836,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,Z4676,(R Z7723 u108 108),Z704⟩,⟨(R Z1653 u88 88),(R Z5260 u84 84),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2662,Z6236,Z2662,Z2662⟩,⟨Z3458,(R Z7020 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7171,Z141⟩,⟨Z978,(R Z4884 u42 42),Z978,Z978⟩,⟨(R Z2025 u104 104),(R Z5635 u42 42),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),Z6528,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,Z4004,(R (R Z7448 u98 98) u108 108),Z366⟩,⟨(R u90 Z1264 90),Z5011,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5835,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3127 63),Z6692,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z578,Z4328,(R Z7643 u98 98),Z578⟩,⟨(R u90 Z1436 90),Z5166,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2503 u108 108),Z6054,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3270 63),(R Z6896 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4733,(R (R Z7753 u98 98) u104 104),(R u15 Z741 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5294 u42 42) u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,Z7066,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,(R Z7338 u108 108),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),Z4902,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2110,(R Z5690 u42 42),Z2110,Z2110⟩,⟨(R u90 Z3001 90),(R Z6564 u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4092,Z7487,(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5046,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2339,(R Z5852 u42 42),Z2339,Z2339⟩,⟨Z3190,Z6727,Z3190,Z3190⟩⟩,⟨⟨(R Z615 u108 108),Z4484,(R Z7672 u104 104),(R Z615 u108 108)⟩,⟨Z1500,Z5188,Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z6964 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4763,(R Z7803 u108 108),Z758⟩,⟨Z1817,(R Z5311 u84 84),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),Z6342,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3596,Z7105,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,Z7127,(R u1 Z13 1)⟩,⟨(R u79 Z794 79),(R Z4806 u42 42),(R Z7844 u108 108),(R u79 Z794 79)⟩,⟨(R u102 Z1907 102),Z5482,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2849 127),Z6460,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3849,(R Z7381 u104 104),(R u86 Z281 86)⟩,⟨Z1155,(R Z4935 u84 84),Z1155,Z1155⟩,⟨(R Z2185 u108 108),(R Z5737 u42 42),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3063 127),Z6628,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,Z4180,(R Z7596 u98 98),Z486⟩,⟨Z1366,(R Z5070 u84 84),Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z5942,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3233 63),(R Z6822 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z677,Z4637,Z7697,Z677⟩,⟨Z1553,(R Z5243 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R Z6144 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,(R (R Z6994 u98 98) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7157 u104 104),(R u1 Z100 1)⟩,⟨Z960,Z4854,Z960,Z960⟩,⟨Z1980,Z5505,Z1980,Z1980⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6494 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R Z7424 u98 98),(R u79 Z335 79)⟩,⟨(R u24 Z1201 24),Z4988,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2230,(R Z5820 u42 42),Z2230,Z2230⟩,⟨Z3106,Z6668,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z543 79),(R Z4237 u84 84),Z7631,(R u79 Z543 79)⟩,⟨Z1411,(R Z5131 u42 42),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6008,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6847 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z712,Z4692,Z7727,Z712⟩,⟨(R Z1657 u88 88),(R Z5265 u84 84),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2671 u36 36),Z6248,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3464,(R Z7028 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3758,(R Z7302 u108 108),(R Z164 u36 36)⟩,⟨(R u24 Z988 24),(R Z4888 u42 42),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2038,Z5641,Z2038,Z2038⟩,⟨Z2961,(R Z6536 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z380,Z4028,(R Z7463 u108 108),Z380⟩,⟨(R u90 Z1271 90),Z5034,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2300,(R Z5840 u42 42),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6705,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,Z4356,(R Z7649 u98 98),Z585⟩,⟨Z1452,(R Z5172 u42 42),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R Z6062 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z6919,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4744 u42 42),(R (R Z7762 u98 98) u108 108),(R u79 Z745 79)⟩,⟨Z1783,(R Z5298 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2733 113),Z6308,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,Z7071,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3800,(R Z7343 u98 98),(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4910,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2116,Z5698,Z2116,Z2116⟩,⟨(R u90 Z3010 90),(R Z6575 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4100,(R Z7571 u104 104),(R u1 Z426 1)⟩,⟨(R u90 Z1327 90),Z5050,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨Z3197,Z6746,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z4500,(R Z7680 u108 108),(R u15 Z621 15)⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,Z6970,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z762 15),Z4767,Z7816,(R u15 Z762 15)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5439,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6408,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3616,Z7109,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R Z7134 u98 98),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4811,Z7852,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1917,(R Z5489 u42 42),Z1917,Z1917⟩,⟨Z2859,Z6470,Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3861,(R Z7390 u108 108),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1177 u88 88),(R Z4959 u42 42),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨Z3081,(R (R Z6636 u104 104) u108 108),Z3081,Z3081⟩⟩,⟨⟨(R u90 Z495 90),(R Z4195 u84 84),Z7611,(R u90 Z495 90)⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨(R u102 Z2388 102),Z5980,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),Z6827,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z689,(R Z4652 u42 42),Z7706,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5247 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6156,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7000 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R Z7163 u108 108),(R u65 Z116 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4858,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1989,Z5587,Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z6510,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3930,Z7433,(R u79 Z344 79)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z4996,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R Z2238 u108 108),Z5825,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),(R Z6678 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4244 u84 84),Z7635,(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),Z5140,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2465,Z6020,Z2465,Z2465⟩,⟨(R u127 Z3262 127),(R Z6876 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z718,Z4715,Z7732,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5286 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2690 100),Z6264,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3500,Z7034,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3762,(R Z7325 u104 104),(R u100 Z185 100)⟩,⟨(R Z1044 u22 22),Z4892,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5656 u42 42),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6544 u98 98) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4044,(R Z7473 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1315 90),(R Z5038 u42 42),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2317,(R Z5844 u42 42),Z2317,Z2317⟩,⟨(R u127 Z3163 127),Z6710,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z593,Z4424,Z7656,Z593⟩,⟨Z1470,(R Z5176 u42 42),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z6076 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z6928,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4749,(R Z7768 u98 98),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R Z5302 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6316,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,Z7080,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3813,Z7352,(R u65 Z238 65)⟩,⟨(R u86 Z1111 86),Z4917,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2125,Z5707,Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z6584 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4116,Z7577,(R u65 Z441 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5054,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2352,Z5861,Z2352,Z2352⟩,⟨Z3201,(R Z6774 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),(R Z4525 u42 42),Z7684,(R u79 Z645 79)⟩,⟨(R u90 Z1532 90),(R Z5214 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z6121,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z6977 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z766 15),(R Z4773 u84 84),(R (R Z7824 u104 104) u108 108),(R u15 Z766 15)⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6420,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3632,(R Z7113 u108 108),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7119,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z4781 u84 84),(R Z7829 u104 104),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),Z5458,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),Z6440,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3829,(R Z7359 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1122 86),(R Z4924 u84 84),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2135,Z5730,Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R Z6603 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4140,Z7585,Z459⟩,⟨Z1341,(R Z5061 u84 84),Z1341,Z1341⟩,⟨Z2375,Z5869,Z2375,Z2375⟩,⟨Z3223,Z6807,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z657 79),Z4540,(R (R Z7690 u98 98) u104 104),(R u79 Z657 79)⟩,⟨(R u86 Z1540 86),(R Z5219 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2598 49),Z6127,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7144,(R u1 Z39 1)⟩,⟨Z934,Z4836,Z934,Z934⟩,⟨(R u102 Z1970 102),Z5495,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u24 Z2875 24),Z6482,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7397,(R u15 Z309 15)⟩,⟨(R u24 Z1188 24),Z4979,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2199,Z5749,Z2199,Z2199⟩,⟨Z3090,(R Z6647 u104 104),Z3090,Z3090⟩⟩,⟨⟨(R Z507 u66 66),(R Z4211 u84 84),(R Z7617 u104 104),(R Z507 u66 66)⟩,⟨Z1394,Z5099,Z1394,Z1394⟩,⟨Z2397,Z5987,Z2397,Z2397⟩,⟨(R u127 Z3251 127),Z6833,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,(R Z4664 u42 42),(R Z7716 u104 104),Z695⟩,⟨Z1606,(R Z5255 u84 84),Z1606,Z1606⟩,⟨Z2652,Z6166,Z2652,Z2652⟩,⟨Z3452,(R (R Z7017 u104 104) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7168,(R u65 Z128 65)⟩,⟨(R u24 Z975 24),Z4880,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2015,Z5606,Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6520,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3991,Z7441,(R u24 Z356 24)⟩,⟨(R Z1259 u26 26),Z5008,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,Z5830,Z2252,Z2252⟩,⟨(R Z3123 u108 108),(R Z6684 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z568,Z4324,Z7640,Z568⟩,⟨Z1430,Z5145,Z1430,Z1430⟩,⟨Z2479,Z6040,Z2479,Z2479⟩,⟨(R u63 Z3267 63),Z6890,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z723,Z4728,(R (R (R Z7749 u98 98) u104 104) u108 108),Z723⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5291 u84 84),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6284,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7061 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3773,Z7332,(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),Z4899,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2105 u42 42),Z5686,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2994,(R Z6558 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),Z4072,(R Z7482 u108 108),(R u1 Z408 1)⟩,⟨(R u90 Z1320 90),Z5043,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2328,(R Z5849 u42 42),Z2328,Z2328⟩,⟨Z3182,(R Z6721 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z612,Z4460,(R Z7669 u104 104),Z612⟩,⟨Z1496,Z5184,Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6088,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z6941 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R Z7790 u108 108),(R u79 Z754 79)⟩,⟨(R u100 Z1799 100),(R Z5308 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2775 u22 22),(R Z6332 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,(R Z7100 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z7123 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),Z4801,(R Z7835 u108 108),(R u79 Z791 79)⟩,⟨(R u102 Z1901 102),Z5462,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),Z6452,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3845,(R (R Z7378 u104 104) u108 108),Z275⟩,⟨(R u24 Z1132 24),(R Z4931 u84 84),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2181,(R Z5734 u42 42),Z2181,Z2181⟩,⟨(R u127 Z3057 127),(R Z6612 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4168,(R (R Z7592 u98 98) u108 108),(R (R Z483 u26 26) u42 42)⟩,⟨Z1350,(R Z5067 u84 84),Z1350,Z1350⟩,⟨(R u102 Z2379 102),(R Z5914 u98 98),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3227,Z6818,Z3227,Z3227⟩⟩,⟨⟨Z669,(R Z4624 u42 42),(R Z7694 u98 98),Z669⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5236 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2609 49),Z6136,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R (R Z7153 u104 104) u108 108),Z88⟩,⟨Z939,Z4851,Z939,Z939⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5502,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R Z2907 u88 88),Z6488,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,Z7421,(R u79 Z328 79)⟩,⟨(R u24 Z1192 24),Z4985,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2212,(R Z5817 u42 42),Z2212,Z2212⟩,⟨Z3096,(R Z6656 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4228 u42 42) u84 84),(R Z7626 u108 108),(R u15 Z525 15)⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5996,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),Z6837,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z706,Z4680,(R Z7724 u108 108),Z706⟩,⟨(R Z1654 u88 88),(R (R Z5261 u42 42) u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,Z6242,Z2665,Z2665⟩,⟨Z3460,(R Z7021 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3745,Z7172,Z158⟩,⟨Z979,(R Z4885 u42 42),Z979,Z979⟩,⟨(R Z2027 u104 104),(R Z5636 u42 42),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),Z6530,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4008,(R Z7450 u98 98),(R u24 Z369 24)⟩,⟨(R u90 Z1265 90),(R Z5029 u42 42),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2265 u42 42),Z5837,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3128 63),Z6696,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4340,(R (R Z7645 u98 98) u104 104),Z579⟩,⟨Z1439,Z5168,Z1439,Z1439⟩,⟨(R Z2504 u104 104),Z6056,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),Z6898,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4734 u84 84),(R (R Z7754 u98 98) u108 108),(R u79 Z742 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5295 u42 42) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2724,Z6300,Z2724,Z2724⟩,⟨Z3536,Z7067,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3795,Z7340,(R u65 Z221 65)⟩,⟨(R u86 Z1059 86),(R Z4904 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2112,(R Z5692 u42 42),Z2112,Z2112⟩,⟨Z3003,(R Z6566 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z420 1),(R Z4093 u42 42),Z7488,(R u1 Z420 1)⟩,⟨(R u90 Z1324 90),Z5047,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2342,Z5853,Z2342,Z2342⟩,⟨Z3194,Z6736,Z3194,Z3194⟩⟩,⟨⟨(R Z616 u108 108),(R Z4488 u42 42),(R Z7673 u108 108),(R Z616 u108 108)⟩,⟨Z1503,Z5189,Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z6966 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),Z4764,(R Z7809 u108 108),(R u15 Z759 15)⟩,⟨(R u100 Z1854 100),(R Z5312 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6346,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3613,Z7106,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R (R Z7130 u98 98) u104 104),(R u1 Z18 1)⟩,⟨Z810,Z4807,(R Z7846 u108 108),Z810⟩,⟨Z1911,Z5485,Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6464,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3854,(R Z7382 u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1167,(R Z4936 u84 84),Z1167,Z1167⟩,⟨(R (R Z2186 u98 98) u108 108),Z5738,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3071,(R Z6631 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z488 90),Z4184,Z7604,(R u90 Z488 90)⟩,⟨Z1369,(R Z5071 u84 84),Z1369,Z1369⟩,⟨(R u102 Z2385 102),Z5954,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3234 63),(R Z6824 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z682,Z4640,(R Z7698 u104 104),Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5244 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6148,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3415,(R (R Z6996 u98 98) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R Z7158 u108 108),(R u1 Z101 1)⟩,⟨Z961,Z4855,Z961,Z961⟩,⟨Z1981,Z5506,Z1981,Z1981⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6496 u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,(R Z7427 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1202 24),Z4989,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2235,(R Z5821 u42 42),Z2235,Z2235⟩,⟨Z3108,Z6672,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z544 79),(R Z4240 u84 84),Z7632,(R u79 Z544 79)⟩,⟨Z1412,Z5134,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6010 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z6864 u104 104) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,Z4696,Z7729,Z715⟩,⟨Z1659,(R Z5266 u84 84),Z1659,Z1659⟩,⟨(R Z2673 u36 36),Z6250,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3465,(R Z7029 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3759,Z7304,(R Z165 u36 36)⟩,⟨(R u24 Z989 24),Z4889,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2039,Z5648,Z2039,Z2039⟩,⟨Z2965,(R Z6538 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z390,Z4032,(R (R Z7469 u104 104) u108 108),Z390⟩,⟨Z1277,Z5035,Z1277,Z1277⟩,⟨Z2312,(R Z5841 u42 42),Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z6706,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4360,(R Z7650 u98 98),Z586⟩,⟨Z1456,(R Z5173 u42 42),Z1456,Z1456⟩,⟨(R u49 Z2511 49),(R Z6064 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R Z6922 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4745,(R Z7763 u98 98),(R u79 Z746 79)⟩,⟨Z1784,(R Z5299 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2738 113),(R Z6309 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R Z7075 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3803,(R Z7346 u104 104),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4914 u42 42),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2119,Z5700,Z2119,Z2119⟩,⟨(R Z3012 u114 114),(R Z6576 u104 104),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),Z4104,(R Z7573 u108 108),(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5051,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2347,Z5858,Z2347,Z2347⟩,⟨Z3198,Z6747,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),Z4504,(R Z7681 u108 108),(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),(R Z5209 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),Z6110,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6971,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),(R Z4769 u84 84),(R (R Z7818 u104 104) u108 108),(R u15 Z763 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5440,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u102 Z2793 102),(R Z6410 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,Z7110,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7135 u98 98),(R u65 Z28 65)⟩,⟨Z917,Z4812,Z917,Z917⟩,⟨Z1923,(R Z5490 u42 42),Z1923,Z1923⟩,⟨Z2860,Z6472,Z2860,Z2860⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3863,(R Z7391 u108 108),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1179 u88 88),Z4960,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,Z5744,Z2191,Z2191⟩,⟨Z3084,(R Z6639 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u90 Z497 90),(R Z4196 u84 84),(R (R Z7613 u104 104) u108 108),(R u90 Z497 90)⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨(R u102 Z2389 102),Z5982,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3247 63),Z6828,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,(R Z4656 u42 42),(R Z7707 u108 108),Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5251 u42 42) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6160,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z7002 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R Z7164 u108 108),(R u65 Z117 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4876 u42 42),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1990,Z5595,Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z6512,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3976,(R Z7434 u98 98),(R u79 Z346 79)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z4997,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R Z2240 u108 108),Z5826,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3119,(R Z6679 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z555 79),(R Z4245 u84 84),(R Z7636 u104 104),(R u79 Z555 79)⟩,⟨(R u90 Z1423 90),(R Z5141 u42 42),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2471,Z6028,Z2471,Z2471⟩,⟨(R u127 Z3263 127),Z6885,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4716,(R (R Z7734 u98 98) u104 104),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5287 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6268 u104 104),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3505,Z7035,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3763,(R Z7327 u108 108),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1045 u22 22),Z4894,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5659,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6546 u98 98),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4048,(R Z7474 u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5039 u42 42),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2318,(R Z5845 u42 42),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6712,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z599,Z4428,Z7658,Z599⟩,⟨Z1471,(R Z5177 u42 42),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6078,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z6931,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4750,(R (R Z7777 u104 104) u108 108),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z5303 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6320,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z7081,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3814,(R Z7354 u98 98),(R u65 Z239 65)⟩,⟨(R u86 Z1112 86),Z4918,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2130,Z5726,Z2130,Z2130⟩,⟨(R u63 Z3031 63),Z6588,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4117,(R Z7578 u98 98),(R u65 Z447 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5055,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2358,Z5862,Z2358,Z2358⟩,⟨Z3209,Z6776,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R Z4527 u42 42),Z7685,(R u79 Z646 79)⟩,⟨(R u90 Z1533 90),(R (R Z5215 u42 42) u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2549 49),Z6122,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),(R Z4776 u84 84),(R (R Z7825 u104 104) u108 108),(R u15 Z767 15)⟩,⟨Z1885,Z5451,Z1885,Z1885⟩,⟨Z2806,(R Z6424 u104 104),Z2806,Z2806⟩,⟨Z3633,Z7115,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7120,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4782 u84 84),(R Z7831 u104 104),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),Z5459,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),Z6444,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3830,(R Z7360 u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4926 u84 84),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2168,Z5731,Z2168,Z2168⟩,⟨(R u127 Z3050 127),(R Z6604 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4148,Z7586,(R Z480 u26 26)⟩,⟨Z1343,(R Z5062 u84 84),Z1343,Z1343⟩,⟨(R u102 Z2376 102),Z5870,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3224,(R Z6813 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),Z4544,(R Z7691 u98 98),(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),(R Z5220 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2606 49),Z6128,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3375,(R Z6985 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R Z7147 u108 108),(R u1 Z40 1)⟩,⟨Z935,Z4838,Z935,Z935⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5496,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u24 Z2878 24),Z6484,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,Z7411,(R u15 Z315 15)⟩,⟨(R u24 Z1189 24),Z4980,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2203,Z5750,Z2203,Z2203⟩,⟨Z3091,(R Z6648 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z512,(R Z4212 u84 84),Z7620,Z512⟩,⟨Z1399,Z5100,Z1399,Z1399⟩,⟨Z2401,Z5988,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z6834 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,(R Z4668 u42 42),(R Z7717 u104 104),Z697⟩,⟨(R u24 Z1617 24),(R Z5256 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2656,Z6168,Z2656,Z2656⟩,⟨Z3454,(R Z7018 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,Z7169,(R u65 Z129 65)⟩,⟨(R u24 Z976 24),Z4881,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2016,Z5607,Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6524,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,Z3992,(R Z7445 u98 98),Z364⟩,⟨(R Z1260 u26 26),Z5009,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2261,Z5832,Z2261,Z2261⟩,⟨Z3124,(R Z6686 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z569,Z4325,Z7641,Z569⟩,⟨(R u90 Z1432 90),Z5146,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6042,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3268 63),(R Z6891 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4731,(R (R Z7751 u98 98) u104 104),(R u15 Z726 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5292 u42 42) u84 84),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),Z6286,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3522,(R Z7063 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R Z7333 u98 98),(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),Z4900,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2107 u42 42),(R Z5687 u42 42),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u90 Z2995 90),(R Z6560 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4076,Z7483,(R u1 Z411 1)⟩,⟨(R u90 Z1321 90),Z5044,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2329,(R Z5850 u42 42),Z2329,Z2329⟩,⟨Z3183,(R Z6724 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z613 u108 108),Z4468,(R Z7670 u104 104),(R Z613 u108 108)⟩,⟨Z1497,Z5185,Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6092,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),Z6960,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4760,(R (R Z7798 u104 104) u108 108),(R u79 Z755 79)⟩,⟨(R u100 Z1800 100),(R Z5309 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6336,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,(R Z7102 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7125,(R u1 Z9 1)⟩,⟨(R u79 Z792 79),Z4802,(R Z7836 u108 108),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z5463,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),(R Z6454 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,(R Z7379 u104 104),(R u86 Z276 86)⟩,⟨(R u24 Z1133 24),(R Z4933 u84 84),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5735 u42 42),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3061 127),Z6616,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4172,(R Z7594 u98 98),(R (R Z484 u26 26) u42 42)⟩,⟨Z1355,(R Z5068 u84 84),Z1355,Z1355⟩,⟨Z2380,Z5918,Z2380,Z2380⟩,⟨Z3228,(R Z6819 u98 98),Z3228,Z3228⟩⟩,⟨⟨Z671,Z4628,(R Z7695 u98 98),Z671⟩,⟨(R u90 Z1545 90),(R Z5239 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2610 49),Z6140,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z6989,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z7155 u104 104),(R u1 Z91 1)⟩,⟨Z940,(R Z4852 u42 42),Z940,Z940⟩,⟨Z1977,Z5503,Z1977,Z1977⟩,⟨(R (R Z2908 u88 88) u104 104),Z6490,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,Z7422,(R u79 Z331 79)⟩,⟨(R u24 Z1199 24),Z4986,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2214,(R Z5818 u42 42),Z2214,Z2214⟩,⟨Z3097,Z6660,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z531 15),(R Z4232 u84 84),Z7627,(R u15 Z531 15)⟩,⟨Z1403,Z5124,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6003 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z6838,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4684,(R Z7725 u108 108),Z708⟩,⟨Z1655,(R Z5262 u84 84),Z1655,Z1655⟩,⟨(R Z2668 u36 36),Z6244,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,(R Z7022 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z162,Z3746,Z7296,Z162⟩,⟨Z980,(R Z4886 u42 42),Z980,Z980⟩,⟨(R Z2028 u104 104),Z5639,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6532,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4020,(R Z7451 u98 98),(R u24 Z372 24)⟩,⟨(R u90 Z1267 90),Z5030,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5838 u42 42),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3140 63),Z6700,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,(R Z4344 u42 42),(R (R Z7647 u98 98) u108 108),Z580⟩,⟨(R Z1445 u84 84),Z5169,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6058,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3272 63),Z6899,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4736,(R (R Z7760 u98 98) u108 108),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5296 u42 42) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6304,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3546,Z7069,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3797,Z7341,(R u65 Z225 65)⟩,⟨Z1064,Z4906,Z1064,Z1064⟩,⟨Z2113,Z5694,Z2113,Z2113⟩,⟨(R u90 Z3004 90),(R Z6568 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4095 u42 42),Z7567,(R u1 Z423 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5048,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2343,Z5854,Z2343,Z2343⟩,⟨Z3195,Z6737,Z3195,Z3195⟩⟩,⟨⟨(R Z617 u108 108),Z4492,Z7674,(R Z617 u108 108)⟩,⟨Z1504,Z5190,Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6100,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6968,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),Z4765,(R Z7810 u108 108),(R u15 Z760 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5431,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u86 Z2783 86),Z6348,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3614,Z7107,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R (R Z7132 u98 98) u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4809,(R Z7847 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,Z5486,Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R Z6467 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3858,(R Z7388 u108 108),(R u86 Z287 86)⟩,⟨Z1168,Z4955,Z1168,Z1168⟩,⟨(R Z2187 u98 98),Z5739,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3074,(R Z6632 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z489,Z4188,(R Z7607 u108 108),Z489⟩,⟨Z1375,(R Z5072 u84 84),Z1375,Z1375⟩,⟨Z2386,Z5960,Z2386,Z2386⟩,⟨(R u63 Z3235 63),Z6825,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z683,Z4644,Z7699,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6150 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z6998 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7161,(R u1 Z104 1)⟩,⟨Z962,Z4856,Z962,Z962⟩,⟨Z1983,Z5507,Z1983,Z1983⟩,⟨Z2912,Z6500,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R Z7429 u108 108),(R u79 Z341 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z4990,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R Z2236 u108 108),Z5823,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3112,(R Z6676 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z545 79),(R Z4241 u84 84),(R Z7633 u98 98),(R u79 Z545 79)⟩,⟨Z1413,Z5135,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6012 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6865 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z716,Z4708,Z7730,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5267 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),(R Z6256 u98 98),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3467,(R Z7030 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3760,Z7306,(R u100 Z174 100)⟩,⟨(R Z994 u18 18),Z4890,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2040,Z5651,Z2040,Z2040⟩,⟨Z2966,(R Z6540 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R Z400 u88 88),Z4036,(R Z7471 u104 104),(R Z400 u88 88)⟩,⟨Z1280,(R Z5036 u42 42),Z1280,Z1280⟩,⟨Z2313,(R Z5842 u42 42),Z2313,Z2313⟩,⟨(R u127 Z3154 127),Z6707,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,Z4364,(R Z7651 u98 98),Z588⟩,⟨Z1464,(R Z5174 u42 42),Z1464,Z1464⟩,⟨(R u49 Z2513 49),Z6068,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3292 127),(R Z6925 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4747,(R Z7766 u98 98),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R Z5300 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6310 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,(R Z7077 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,(R Z7348 u108 108),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4915,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2121,Z5704,Z2121,Z2121⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4108,Z7575,(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5052,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2348,Z5859,Z2348,Z2348⟩,⟨Z3199,Z6767,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z631 15),Z4512,Z7682,(R u15 Z631 15)⟩,⟨(R u86 Z1528 86),(R Z5210 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2544 49),Z6112,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z6972 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),(R Z4771 u84 84),(R Z7822 u104 104),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5443,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u86 Z2794 86),(R Z6412 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3619,(R Z7111 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3688,(R Z7136 u98 98),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨(R u102 Z1958 102),(R Z5491 u42 42),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2870,(R Z6473 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z300,Z3864,Z7394,Z300⟩,⟨(R Z1180 u88 88),Z4962,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2192,Z5746,Z2192,Z2192⟩,⟨Z3085,(R Z6640 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z498,(R Z4204 u84 84),(R Z7614 u104 104),Z498⟩,⟨Z1390,(R Z5095 u42 42),Z1390,Z1390⟩,⟨(R u102 Z2391 102),Z5983,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3248 127),(R Z6829 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,(R Z4660 u42 42),(R (R Z7713 u104 104) u108 108),Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5252 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6161,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7004 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3730,(R Z7165 u108 108),(R u65 Z118 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4877,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2001,(R Z5601 u42 42),Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z6513 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3980,Z7436,Z349⟩,⟨Z1235,(R Z5005 u42 42),Z1235,Z1235⟩,⟨Z2241,Z5827,Z2241,Z2241⟩,⟨(R Z3120 u108 108),(R Z6680 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4247 u84 84),Z7637,(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),Z5142,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2475,Z6030,Z2475,Z2475⟩,⟨Z3264,Z6886,Z3264,Z3264⟩⟩,⟨⟨Z720,Z4720,(R (R Z7736 u98 98) u108 108),Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5288 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6272,Z2700,Z2700⟩,⟨Z3510,Z7056,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z194,Z3764,Z7329,Z194⟩,⟨(R Z1046 u22 22),Z4895,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z5660,Z2083,Z2083⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6548 u98 98),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4052,(R Z7479 u108 108),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1317 90),(R Z5040 u42 42),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2319,(R Z5846 u42 42),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6713,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z602,Z4440,(R Z7662 u108 108),Z602⟩,⟨Z1493,Z5179,Z1493,Z1493⟩,⟨(R u49 Z2519 49),Z6080,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3296 127),Z6934,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4751 u84 84),(R Z7782 u108 108),(R u79 Z751 79)⟩,⟨(R u100 Z1796 100),(R Z5304 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2750,Z6326,Z2750,Z2750⟩,⟨Z3575,Z7095,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z244,Z3816,(R (R Z7355 u98 98) u104 104),Z244⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4919,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2131,Z5727,Z2131,Z2131⟩,⟨(R u63 Z3036 63),Z6592,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4119,(R Z7581 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1333 90),Z5056,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2364,Z5864,Z2364,Z2364⟩,⟨Z3215,Z6781,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R Z4528 u42 42),Z7686,(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5216 u84 84),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2594,Z6124,Z2594,Z2594⟩,⟨Z3357,Z6979,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4777 u42 42) u84 84),(R (R Z7826 u104 104) u108 108),(R u15 Z768 15)⟩,⟨Z1886,Z5453,Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z6428,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,Z7116,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7121 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z4783 u84 84),(R Z7832 u104 104),(R u79 Z789 79)⟩,⟨(R u102 Z1899 102),Z5460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),Z6448,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3842,(R Z7361 u98 98),(R (R Z272 u22 22) u38 38)⟩,⟨Z1129,(R Z4929 u84 84),Z1129,Z1129⟩,⟨Z2169,(R Z5732 u42 42),Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z6608,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4160,Z7587,(R Z481 u42 42)⟩,⟨Z1344,(R Z5065 u84 84),Z1344,Z1344⟩,⟨Z2377,Z5871,Z2377,Z2377⟩,⟨Z3225,Z6816,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z659 79),Z4548,(R (R Z7692 u98 98) u108 108),(R u79 Z659 79)⟩,⟨Z1542,(R Z5221 u84 84),Z1542,Z1542⟩,⟨(R u49 Z2607 49),(R Z6130 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z7150,(R u1 Z42 1)⟩,⟨Z936,Z4846,Z936,Z936⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5497,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2880,Z6485,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R Z7418 u108 108),(R u15 Z318 15)⟩,⟨(R u24 Z1190 24),Z4983,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2204,Z5751,Z2204,Z2204⟩,⟨Z3092,(R Z6652 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z518 15),(R Z4221 u84 84),(R Z7624 u108 108),(R u15 Z518 15)⟩,⟨Z1400,Z5101,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5990 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z6835,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R Z4672 u42 42),(R Z7718 u108 108),Z702⟩,⟨Z1629,(R Z5257 u84 84),Z1629,Z1629⟩,⟨Z2658,Z6234,Z2658,Z2658⟩,⟨Z3456,(R Z7019 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z7170,(R u65 Z130 65)⟩,⟨(R u24 Z977 24),(R Z4883 u42 42),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2024 u104 104),(R Z5632 u42 42),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z6526,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4000,(R (R Z7446 u98 98) u104 104),(R u24 Z365 24)⟩,⟨(R u90 Z1262 90),Z5010,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5833,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3126 63),(R Z6688 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z577,Z4327,Z7642,Z577⟩,⟨(R u90 Z1433 90),Z5147,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6052,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z6894 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R (R Z7752 u98 98) u104 104),(R u15 Z730 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5293 u42 42) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2713 49),Z6290,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3524,Z7065,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3793,(R Z7336 u104 104),(R u1 Z206 1)⟩,⟨(R u86 Z1057 86),Z4901,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2108 u42 42),(R Z5689 u42 42),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z2998 90),(R Z6562 u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4080,Z7486,(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5045,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2330,(R Z5851 u42 42),Z2330,Z2330⟩,⟨Z3188,(R Z6726 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R Z614 u108 108),Z4472,(R Z7671 u104 104),(R Z614 u108 108)⟩,⟨Z1499,Z5187,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6094,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3316,(R Z6961 u98 98),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z757 79),(R Z4761 u42 42),(R Z7801 u104 104),(R u79 Z757 79)⟩,⟨Z1808,(R Z5310 u84 84),Z1808,Z1808⟩,⟨(R (R Z2777 u22 22) u38 38),Z6340,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3595,Z7104,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7126,(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z4805,(R Z7843 u108 108),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),(R Z5481 u42 42),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z6456 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3848,(R Z7380 u104 104),(R u102 Z277 102)⟩,⟨(R u24 Z1136 24),(R Z4934 u84 84),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5736 u42 42),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3062 127),Z6620,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4176,(R Z7595 u98 98),(R (R Z485 u26 26) u42 42)⟩,⟨Z1364,(R Z5069 u84 84),Z1364,Z1364⟩,⟨(R u102 Z2382 102),(R Z5935 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3229,Z6821,Z3229,Z3229⟩⟩,⟨⟨Z676,Z4636,(R Z7696 u98 98),Z676⟩,⟨(R u86 Z1546 86),(R (R Z5240 u42 42) u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),(R Z6143 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z6991,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7156 u104 104),(R u1 Z92 1)⟩,⟨Z941,Z4853,Z941,Z941⟩,⟨Z1978,Z5504,Z1978,Z1978⟩,⟨(R (R Z2909 u88 88) u104 104),Z6492,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,Z7423,(R u79 Z334 79)⟩,⟨(R u24 Z1200 24),Z4987,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2229,(R Z5819 u42 42),Z2229,Z2229⟩,⟨Z3099,Z6664,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z539 79),(R Z4236 u84 84),Z7630,(R u79 Z539 79)⟩,⟨Z1404,Z5127,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6007,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z6841 u98 98) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,Z4688,(R Z7726 u108 108),Z710⟩,⟨(R Z1656 u88 88),(R Z5264 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),Z6246,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,(R Z7027 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z7297 u98 98),(R Z163 u36 36)⟩,⟨(R u24 Z987 24),(R Z4887 u42 42),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2029,Z5640,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6534 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z375,(R Z4024 u42 42),(R Z7456 u108 108),Z375⟩,⟨(R u90 Z1268 90),Z5032,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R Z5839 u42 42),Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6704,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z581,Z4348,(R Z7648 u98 98),Z581⟩,⟨Z1447,Z5170,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6060,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z6900,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4740,(R (R Z7761 u98 98) u108 108),(R u79 Z744 79)⟩,⟨Z1782,(R (R Z5297 u42 42) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2732 113),Z6306,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3551,Z7070,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3799,Z7342,(R u65 Z226 65)⟩,⟨(R Z1075 u81 81),Z4908,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2115,Z5696,Z2115,Z2115⟩,⟨(R u90 Z3007 90),Z6572,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4096 u42 42),(R Z7568 u98 98),(R u1 Z424 1)⟩,⟨(R u90 Z1326 90),Z5049,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨Z3196,(R Z6741 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z618,Z4496,(R Z7679 u108 108),Z618⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6106,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3321,Z6969,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z761 15),Z4766,(R Z7811 u108 108),(R u15 Z761 15)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R Z5436 u42 42),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u86 Z2788 86),Z6404,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3615,(R Z7108 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7133 u98 98),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4810,(R Z7848 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,(R Z5488 u42 42),Z1913,Z1913⟩,⟨Z2855,(R Z6468 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z288 102),Z3860,(R Z7389 u108 108),(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),Z4958,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5740,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3075,(R (R Z6635 u104 104) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u90 Z491 90),(R Z4193 u84 84),Z7609,(R u90 Z491 90)⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨Z2387,Z5968,Z2387,Z2387⟩,⟨(R u63 Z3237 63),Z6826,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4648,(R Z7700 u108 108),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5246 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6152 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R Z6999 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,Z7162,(R u65 Z115 65)⟩,⟨Z963,Z4857,Z963,Z963⟩,⟨Z1984,Z5508,Z1984,Z1984⟩,⟨(R u49 Z2920 49),(R Z6508 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,Z7431,(R u79 Z343 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4995 u42 42),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2237 u108 108),Z5824,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3115,(R Z6677 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),(R Z4243 u84 84),Z7634,(R u79 Z550 79)⟩,⟨Z1414,Z5136,Z1414,Z1414⟩,⟨Z2454,Z6015,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z6867 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z717,Z4712,Z7731,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5285 u42 42) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),Z6260,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3761,(R Z7322 u98 98),(R u100 Z176 100)⟩,⟨Z1023,Z4891,Z1023,Z1023⟩,⟨Z2050,Z5655,Z2050,Z2050⟩,⟨(R Z2986 u42 42),(R (R Z6543 u98 98) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z401 u104 104),Z4040,(R Z7472 u104 104),(R Z401 u104 104)⟩,⟨(R Z1287 u81 81),(R Z5037 u42 42),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2316,(R Z5843 u42 42),Z2316,Z2316⟩,⟨(R u127 Z3162 127),Z6708,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,Z4368,(R Z7655 u108 108),Z590⟩,⟨Z1465,(R Z5175 u42 42),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R Z6075 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z6927 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4748,(R Z7767 u98 98),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R Z5301 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6312 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,Z7079,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3811,Z7350,(R u65 Z237 65)⟩,⟨(R u86 Z1110 86),Z4916,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2122,Z5706,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z6582 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4112,Z7576,(R u65 Z440 65)⟩,⟨(R u90 Z1330 90),Z5053,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2351,Z5860,Z2351,Z2351⟩,⟨Z3200,Z6768,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z4524,Z7683,(R u15 Z634 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5211 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2546 49),Z6120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R Z6975 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z765 15),(R Z4772 u84 84),(R (R Z7823 u104 104) u108 108),(R u15 Z765 15)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R Z5447 u42 42),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6416,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3620,Z7112,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7140 u108 108),(R u1 Z36 1)⟩,⟨Z925,Z4832,Z925,Z925⟩,⟨(R u102 Z1959 102),(R Z5492 u42 42),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2871,(R Z6474 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z305 15),Z3866,Z7395,(R u15 Z305 15)⟩,⟨Z1181,Z4963,Z1181,Z1181⟩,⟨Z2193,Z5747,Z2193,Z2193⟩,⟨Z3086,(R Z6643 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z501 90),(R Z4208 u84 84),(R Z7615 u104 104),(R u90 Z501 90)⟩,⟨Z1392,Z5096,Z1392,Z1392⟩,⟨(R u102 Z2392 102),Z5984,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3249 127),Z6831,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,(R Z4661 u42 42),(R Z7714 u104 104),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5253 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6163,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7011 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,(R Z7166 u108 108),(R u65 Z126 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4878,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2002,Z5604,Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6514 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,(R Z3983 u84 84),(R Z7437 u104 104),Z353⟩,⟨(R Z1256 u26 26),Z5006,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨(R Z3121 u108 108),(R Z6681 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4248 u84 84),(R Z7638 u108 108),(R u79 Z557 79)⟩,⟨Z1426,Z5143,Z1426,Z1426⟩,⟨Z2477,Z6032,Z2477,Z2477⟩,⟨(R u63 Z3265 63),Z6888,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,Z4721,(R (R Z7741 u98 98) u104 104),Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6276 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,Z7057,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3765,Z7330,(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),Z4897,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2095,Z5661,Z2095,Z2095⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6552 u98 98) u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4056 u84 84),(R Z7480 u108 108),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1318 90),(R Z5041 u42 42),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2326,(R Z5847 u42 42),Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6719,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z605,(R Z4444 u42 42),(R Z7667 u104 104),Z605⟩,⟨Z1494,Z5180,Z1494,Z1494⟩,⟨(R u49 Z2520 49),(R Z6082 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3297 127),(R Z6936 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4753,(R Z7787 u108 108),(R u79 Z752 79)⟩,⟨(R u100 Z1797 100),(R Z5306 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2753,Z6328,Z2753,Z2753⟩,⟨Z3578,Z7096,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z247,Z3817,(R (R Z7357 u98 98) u108 108),Z247⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4920,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2133,Z5728,Z2133,Z2133⟩,⟨(R u63 Z3037 63),Z6596,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4120,Z7582,(R u65 Z452 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5058 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5867,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3220,Z6782,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z648 79),Z4532,Z7687,(R u79 Z648 79)⟩,⟨(R u90 Z1538 90),(R Z5217 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2596 49),Z6125,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z785 79),(R Z4778 u84 84),(R Z7827 u104 104),(R u79 Z785 79)⟩,⟨(R Z1892 u38 38),Z5456,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6430 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,Z7117,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34332 ok34332)
