import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s32047 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 6936741465019331723284) (lf 90117)) (node (lf 4362346521) (lf 119859854573658) (lf 8707836083671761879100) (lf 4362346521)) (node (lf 130305886871693) (lf 112162668970042) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 107764958265412) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3408255) (lf 846767993437601828) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 119852807749648) (lf 1062964968565866578) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 1135026966556016730) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 846758097832804360) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 837759151358033948) (lf 7305676356389798494246) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 112160387104792) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 105014500835336) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 1062952873400696840) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 102265521045562) (lf 8707746006181656166450) (lf 10537361547)) (node (lf 5704818693) (lf 8265123215508996046876) (lf 5704818693) (lf 5704818693)) (node (lf 1990885) (lf 81371645861908) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 747674511742386188) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3473755) (lf 7748461254658811691028) (lf 1597575)) (node (lf 1466531) (lf 819738698689216528) (lf 8560199085085080240196) (lf 1466531)) (node (lf 131405532717199) (lf 113263388508224) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 972892981051457618) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 10939121680) (lf 1044932977064558628) (lf 1206973497100812292)) (node (lf 8929061901273685835922) (lf 1008919572671741968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 8265123242996786741326) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 108856349065224) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 8560262118987189125158) (lf 5838675991)) (node (lf 138001260044443) (lf 8043708241229526974488) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 120952655151112) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 945866977925742600) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 10939662400) (lf 8117414170323392626744) (lf 51131384569877)) (node (lf 127008023044231) (lf 123151745286190) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 129755190755364) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 828739305035202572) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 1035927981061849222) (lf 927827290380009488) (lf 1044942873474957380) (lf 1035927981061849222)) (node (lf 7584096273) (lf 136347495596096) (lf 7584096273) (lf 7584096273)) (node (lf 7986896947) (lf 118760074543192) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239495) (lf 117660831105040) (lf 1044938474622779428) (lf 3154239495)) (node (lf 65424633258023) (lf 123152819290128) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288983) (lf 123152819290196) (lf 6510288983) (lf 6510288983)) (node (lf 8255135803) (lf 891806189405683720) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 13087146030) (lf 8560136020396645777450) (lf 13745439023113)) (node (lf 12685107357) (lf 1116976278525575192) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520908) (lf 882782499154460684) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8657969249) (lf 120954064437256) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615939732) (lf 136353133387896) (lf 7748542339243313807416) (lf 8117414157133615939732)) (node (lf 860229) (lf 1135030259721961518) (lf 860229) (lf 860229)) (node (lf 16040927463) (lf 882810541734133802) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 8560199054298754662412) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 8117513229723985657876) (lf 13355901063)) (node (lf 1400973) (lf 138546786975760) (lf 8117513259410799607882) (lf 1400973)) (node (lf 8929206034056095482002) (lf 1117005970976735310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 801717702841434120) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 112161126023192) (lf 972888576092618788) (lf 5570256915)) (node (lf 66524816023577) (lf 963853888912736280) (lf 66524816023577) (lf 66524816023577)) (node (lf 136904298930391) (lf 1135030259722092640) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926889492541) (lf 882806686598234120) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 119309428007061) (lf 107214598438966) (lf 8707809052178392956970) (lf 119309428007061)) (node (lf 11806208975238779568160) (lf 85769423683612) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890961569) (lf 860280997248581652) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 8707529812508821061644) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 123158389325908) (lf 8560172059089269456956) (lf 1319055)) (node (lf 113813212455051) (lf 7896134305132256542774) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 945859282216828988) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 765693303332306964) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3227987) (lf 7969759133148945661972) (lf 548871)) (node (lf 6510092321) (lf 1135026965952036954) (lf 990895279899902012) (lf 6510092321)) (node (lf 130306960629901) (lf 1117004870257147962) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930661) (lf 972886377539240006) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 3539327) (lf 1062940778772611108) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 138546787123216) (lf 8707908156658962727000) (lf 11289668611578869858322)) (node (lf 64327135043605) (lf 138552156323952) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 945837291111350280) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 112163273539612) (lf 6936804525309719674918) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 83570400428056) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 107764957872136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 945863679390810120) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 1135009369000796218) (lf 909824989048946738) (lf 14698111123)) (node (lf 112163408068740) (lf 9298167905236374257692) (lf 112163408068740) (lf 112163408068740)) (node (lf 1990887) (lf 105015708942372) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8560054939110678544396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3277149) (lf 8707691946493453205524) (lf 1335443)) (node (lf 1315106069256880132) (lf 927825091356721168) (lf 8117513256112264724548) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 123158993305664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 1044950575089516626) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 102265520603152) (lf 891813885987192868) (lf 10537246859)) (node (lf 12685090965) (lf 117653516222480) (lf 12685090965) (lf 12685090965)) (node (lf 118211661586583) (lf 9150593980134220103758) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 120952453365768) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838921751) (lf 10939269166) (lf 6936777505910978658346) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 981868287690965016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 129749620613128) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 111058459639816) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 138549404860480) (lf 7305793459875714990136) (lf 85837127663781805736280076)) (node (lf 1035945575395639430) (lf 123158993305646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 860285396503117862) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 8560136003903971360780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 8560172037099036901396) (lf 13221666949)) (node (lf 15570763942) (lf 85769423388688) (lf 909835984165224518) (lf 15570763942)) (node (lf 63227757748243) (lf 1135026961187029056) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 1062970471157170268) (lf 16577880243) (lf 16577880243))) (node (node (lf 113259295359110) (lf 123158389325840) (lf 909834881834975268) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 138546787516432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 138546787516500) (lf 5973401625) (lf 5973401625)) (node (lf 16980598971) (lf 990885382684229640) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945329673) (lf 100066497396790) (lf 8117450191423830261802) (lf 48929945329673)) (node (lf 139100906021021) (lf 1008892084880785436) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 945832893937762316) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 666609713080860684) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 113262784577614) (lf 8560262128882793775160) (lf 270363)) (node (lf 7046995977) (lf 837769590544482358) (lf 7046995977) (lf 7046995977)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 8560235083095773691916) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 8117540251321749930004) (lf 13745036271621)) (node (lf 15906201741) (lf 1008906378532012048) (lf 972888577971781706) (lf 15906201741)) (node (lf 48933972369429) (lf 123158993305684) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 891789696731021320) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 963859940656201752) (lf 1062964968028782628) (lf 10403094675)) (node (lf 1405189058732695576) (lf 1116976278525034520) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 136354476007638) (lf 105014501302310) (lf 136354476007638) (lf 136354476007638)) (node (lf 68726792364093) (lf 972878680487821320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7969822190145161576596) (lf 102265520652346) (lf 8560280135584721895466) (lf 7969822190145161576596)) (node (lf 11806492703664705568800) (lf 1117004868243882012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1013431976714764448) (lf 882810540257738772) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293449) (lf 828739301008506892) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 13087146068) (lf 8560181066288524214332) (lf 1564827)) (node (lf 120410416439435) (lf 1116992771199762486) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 105015977869372) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 909808493555646484) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 765693308298412052) (lf 1106053)) (node (lf 123156108116120) (lf 1117015865977405536) (lf 7748524331441874059332) (lf 123156108116120)) (node (lf 1062970472097464460) (lf 8265105217603160948794) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1639378441399517284) (lf 108859436556358) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624369291) (lf 10939293760) (lf 882798990016725028) (lf 13624369291)) (node (lf 92487031319406406267060242) (lf 119860458373136) (lf 1044956067614490716) (lf 92487031319406406267060242)) (node (lf 48934106587207) (lf 1008919572671791182) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 1062930883167813640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537345173) (lf 963877533110681628) (lf 8707709970787567370278) (lf 10537345173)) (node (lf 94905178124558541550665770) (lf 112160387268632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 111063492804616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 1062957271447273480) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 113262784528448) (lf 990889782341763122) (lf 8043618171440365453450)) (node (lf 5839118407) (lf 100059853537326) (lf 5839118407) (lf 5839118407)) (node (lf 1925315) (lf 108864469516324) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8560090967907697573900) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3408225) (lf 7453331363877431509012) (lf 872488965)) (node (lf 56628540203047) (lf 1008889885857349648) (lf 8117540277710028996676) (lf 56628540203047)) (node (lf 925775) (lf 113255335444544) (lf 925775) (lf 925775)) (node (lf 7584211053) (lf 115461539659858) (lf 7584211053) (lf 7584211053))) (node (node (lf 112710479093893) (lf 13691543568) (lf 1062950674377408548) (lf 112710479093893)) (node (lf 12617924756) (lf 136347495596048) (lf 12617924756) (lf 12617924756)) (node (lf 9076798002144061571222) (lf 981902372551442516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531562716496056) (lf 882796790993436680) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429659287) (lf 113260637044782) (lf 7231952432688632627242) (lf 14429659287)) (node (lf 68723839311931) (lf 8043744270026546003992) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 860268902083624972) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 1062964968028782600) (lf 2105473) (lf 2105473))) (node (node (lf 88521223348365) (lf 117661435715670) (lf 8560172056890246201400) (lf 88521223348365)) (node (lf 4765294601) (lf 7516880942) (lf 4765294601) (lf 4765294601)) (node (lf 15906676933) (lf 909832139229970470) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 7748515293456293724172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 7969885233938512265236) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 102258474074128) (lf 8560262136579375169606) (lf 10994520702000933650442)) (node (lf 102158438020455122562727954) (lf 136347495825472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1126035163082014898) (lf 1062977062656868447) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 2214731789) (lf 136352529055760) (lf 1044942872669356068) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 702645109048705048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 1008923971792142422) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250171) (lf 846774590507466760) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054144109948558278664) (lf 927848737836482614) (lf 7748524317148222898218) (lf 84628054144109948558278664)) (node (lf 1564735) (lf 918834390011133980) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1044912086343737356) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 6936642381429482881036) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 1008919579315667022) (lf 990893080876646456) (lf 221207)) (node (lf 7047159817) (lf 981884780365217846) (lf 7047159817) (lf 7047159817)) (node (lf 15503777959) (lf 1062954527366152242) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 8560262104693537964044) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3219847) (lf 8560280123490093989908) (lf 1138699)) (node (lf 15906349197) (lf 102258876825616) (lf 8117540285406610391122) (lf 15906349197)) (node (lf 64327135158341) (lf 981902380201885782) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 990868890009567240) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1008913529116033048) (lf 118755041148964) (lf 14161207443)) (node (lf 12416639129) (lf 8264961083723387158552) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570648) (lf 120959097626716) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139105067180253) (lf 101162854842376) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 927843788759089210) (lf 1044928579823796266) (lf 1269787)) (node (lf 614467) (lf 8265069172313467502620) (lf 614467) (lf 614467)) (node (lf 876645) (lf 945837291984273428) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 972854491231846412) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 1008923975214694486) (lf 909830486607085628) (lf 1564815)) (node (lf 8634004080183119200394) (lf 1116992771199991862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 945863686705791044) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 1044916484390027284) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 801722105317441556) (lf 1597573)) (node (lf 352291) (lf 138549404860528) (lf 8707755023276515573828) (lf 352291)) (node (lf 5302214727) (lf 1008908578629353530) (lf 5302214727) (lf 5302214727)) (node (lf 16980484325) (lf 1044946171204460618) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559947) (lf 107212584452112) (lf 990885382684229668) (lf 15944059559947)) (node (lf 12550824083) (lf 138552156323856) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 8265105228598277226574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 97859890610184) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 8707745999584586399782) (lf 1237015)) (node (lf 138001394393259) (lf 1117004867975446552) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 118753161895944) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 990900775847247880) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 119857706909760) (lf 7231970454783723536440) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 112162668757038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 118753631862820) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 7453313345080875483148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 8560136008302017871892) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 85764994203664) (lf 8560280149878373056580) (lf 10847144912192639614982)) (node (lf 7583948817) (lf 117653516222528) (lf 7583948817) (lf 7583948817)) (node (lf 13577380161132323242088) (lf 1044953873624399960) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 10939432976) (lf 909830483788398628) (lf 1171471)) (node (lf 31339772796951) (lf 1008926169741606928) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 1008926169741606996) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615707) (lf 91267250044936) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 119857706909742) (lf 7231970447087142141994) (lf 14429642887)) (node (lf 1423205656265465914) (lf 9298140881439586730008) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103322218701) (lf 860280996711710732) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067521) (lf 1062968266563715080) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572181645) (lf 123158993854560) (lf 7969885253729721565240) (lf 121506572181645)) (node (lf 7047159879) (lf 119854284357678) (lf 7047159879) (lf 7047159879)) (node (lf 7047274535) (lf 1044940128051331110) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 8707745985290935238668) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79187223900077411688054791) (lf 3178869) (lf 7969903248337021779988) (lf 79187223900077411688054791)) (node (lf 15772115115) (lf 119852807602192) (lf 990900777458040902) (lf 15772115115)) (node (lf 1089990970954113218) (lf 963883583645859918) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 129755190820972) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422724115) (lf 89620398587928) (lf 990900775847247908) (lf 3422724115)) (node (lf 1515577) (lf 9297861658262689251352) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 9298167939321234718810) (lf 8120967257) (lf 8120967257)) (node (lf 68727732084845) (lf 1044932977064558600) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107194376) (lf 981891933365026870) (lf 8560199070791429079082) (lf 84628054252200188107194376)) (node (lf 516143) (lf 9150422815860589019164) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 105012756643852) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 7748299120674179547148) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 1135020368882270286) (lf 7453367414664683094076) (lf 778263)) (node (lf 12175328513094792527882) (lf 112162400534582) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860044900) (lf 990893079467360312) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 990868891620835340) (lf 3277113) (lf 3277113)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 1062930883705405460) (lf 5033271307)) (node (lf 61026049810447) (lf 102262098051088) (lf 8707854110164899299410) (lf 61026049810447)) (node (lf 64327672078421) (lf 1135024767532761174) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 81366276538376) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 127551134302244) (lf 1220629)) (node (lf 2039993) (lf 918836588765986840) (lf 2039993) (lf 2039993)) (node (lf 104576584825608357357961242) (lf 105013292728328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 945859281344233480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959644179) (lf 981886984287633466) (lf 8707709977384637136946) (lf 3959644179)) (node (lf 1663171) (lf 85769423847452) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1044940126843371540) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 6936723446222775697420) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 1117010368419266646) (lf 8707809062073997606972) (lf 2214830097)) (node (lf 130305886871749) (lf 1008908577555349562) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1044942878508122180) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 6936723450620822208532) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7231889370199221420052) (lf 155653)) (node (lf 6509830169) (lf 1117012565295038554) (lf 972880881390387260) (lf 6509830169)) (node (lf 130306960629957) (lf 963882482926272570) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 107759924928580) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3441023) (lf 882796790993436708) (lf 9597722763)) (node (lf 1466419) (lf 123151745286160) (lf 8560280160873489334360) (lf 1466419)) (node (lf 64327672045637) (lf 123158993436768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 882786895388639240) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980732527781374738436) (lf 89620667170844) (lf 7748398214159633039398) (lf 83418980732527781374738436)) (node (lf 67624059232307) (lf 83568521379864) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139083) (lf 105014769303560) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548160517701820) (lf 103361878130696) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12550643867) (lf 107214866874426) (lf 882803391284674610) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 981870488190664732) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 105014500835364) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 6789167508031340363788) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7969822183543728963604) (lf 1204363)) (node (lf 160531180961796) (lf 837753097467133968) (lf 8707773037675025088580) (lf 160531180961796)) (node (lf 131405532684431) (lf 13690896448) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 972892974609006674) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930122) (lf 13086605328) (lf 97864319909924) (lf 1206980094371930122)) (node (lf 12685090995) (lf 113257214492688) (lf 12685090995) (lf 12685090995)) (node (lf 135804250415303) (lf 9150566958536455831630) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 111055640756232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691175955) (lf 107214597963822) (lf 8707836071577133973542) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 927825093638864920) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 127556167467016) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 972888576092618760) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 13087146048) (lf 8560136028093227171896) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 7516717102) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693637) (lf 12818743332) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 7231970430594467725324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 7748515297854340235284) (lf 4630814725)) (node (lf 1515687) (lf 85767544340496) (lf 1062957271984472132) (lf 1515687)) (node (lf 1728595) (lf 138546787287104) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 118755041206360) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 119857706909712) (lf 1062952873400696868) (lf 5301985295)) (node (lf 65424633258007) (lf 1117015860944044048) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526963769431) (lf 1117015860944044116) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599027) (lf 909820588183601160) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759301641) (lf 138549404860462) (lf 7305793452179133595690) (lf 31337759301641)) (node (lf 16980091067) (lf 1134990677303492632) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 891817738975625228) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 1062977062656868360) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939724) (lf 136353133650040) (lf 7969903268128231079992) (lf 8117414157133615939724)) (node (lf 565257) (lf 136347495825454) (lf 565257) (lf 565257)) (node (lf 16577798375) (lf 972882534281707562) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 909804098328018956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 8560235087493820203028) (lf 13356032135)) (node (lf 1941675) (lf 100059853537296) (lf 8560235117180634153034) (lf 1941675)) (node (lf 51133264076883) (lf 1135020369486250062) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147507) (lf 828739301008310280) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 112163273506840) (lf 1044946171204288548) (lf 5570453523)) (node (lf 1405158271937331224) (lf 981868287690653720) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709622509721) (lf 1135043453861691504) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727329366109) (lf 891813885987192840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119309428072601) (lf 1116999922186387510) (lf 945849388021465130) (lf 119309428072601)) (node (lf 11806492703664705601592) (lf 1116978477548437532) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141302345474209) (lf 828743699524943892) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408135) (lf 666609718449569804) (lf 3408135) (lf 3408135))) (node (node (lf 1564833) (lf 7516880931) (lf 8707746011679214305340) (lf 1564833)) (node (lf 129207314784459) (lf 981884780365381686) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449976939) (lf 972882535489667132) (lf 7449976939) (lf 7449976939)) (node (lf 3277117) (lf 828743699055018004) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 8117333085738890510356) (lf 155659)) (node (lf 10805813401) (lf 123156241973344) (lf 8707908141265799938108) (lf 10805813401)) (node (lf 1062970472097464516) (lf 981886979388637242) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788193594314408036) (lf 990900776048754758) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 13086515216) (lf 91267250044964) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 113263388508176) (lf 1044953868591235160) (lf 11289920815357227327522)) (node (lf 102762089264516544363790356) (lf 1135043459230433400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393833) (lf 972858889278226440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046451145187332) (lf 927831143905607708) (lf 7231970444888118886438) (lf 10182981046451145187332)) (node (lf 67623924949035) (lf 1116976278525181976) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191345281055680184474) (lf 107758515421192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 972885277557686280) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 1135014320964337722) (lf 8560262125584258891826) (lf 12550627467)) (node (lf 1026932878448541828) (lf 1116978477548830748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 105015977410596) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 765688910251900940) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3293533) (lf 828743703081713684) (lf 1597587)) (node (lf 1315106069256880132) (lf 83568521052176) (lf 8560235113882099269700) (lf 1315106069256880132)) (node (lf 1071978770998018190) (lf 13691125824) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093899) (lf 107214866432016) (lf 972878680487821348) (lf 112710479093899)) (node (lf 103366442500244) (lf 119852807913488) (lf 103366442500244) (lf 103366442500244)) (node (lf 135804116066455) (lf 9298167932724164952142) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186392) (lf 127550328438792) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10268893331) (lf 13086752814) (lf 7231925411090868355114) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 1008889885857841176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 7785144328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958111) (lf 972892974139195400) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 138551552344128) (lf 7748515317645549535288) (lf 86322065875085)) (node (lf 581701) (lf 13691125806) (lf 581701) (lf 581701)) (node (lf 6778560549) (lf 860288695038050342) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 846753703544717324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 107762072780933) (lf 3244397) (lf 8707745989688981749780) (lf 107762072780933)) (node (lf 1400875) (lf 1116978477548142608) (lf 8117513257211776352326) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 123152819290176) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 120959097798748) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973581) (lf 10939662352) (lf 945863679390810148) (lf 1140973581)) (node (lf 100617327796375) (lf 1135043453861691408) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 981902374027870294) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 1044928579017981960) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846101) (lf 107214598045750) (lf 8560172049193664806954) (lf 48932092846101)) (node (lf 1548445) (lf 85769423536156) (lf 1548445) (lf 1548445)) (node (lf 794719) (lf 972882532268441612) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 6124985642184786214924) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 963883583041880142) (lf 8707836081472738623544) (lf 270359)) (node (lf 860249) (lf 918836590779252790) (lf 860249) (lf 860249)) (node (lf 16040911015) (lf 972882534818578482) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 8707809035685718540300) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1677795333) (lf 3506553) (lf 8560262109091584475156) (lf 1677795333)) (node (lf 1548429) (lf 100063074762768) (lf 990902976481296458) (lf 1548429)) (node (lf 51132995625029) (lf 13691125844) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896983) (lf 909804095508938760) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 115456506216484) (lf 12013707411)) (node (lf 1515703) (lf 819738699360550936) (lf 1515703) (lf 1515703)) (node (lf 123159866687640) (lf 107764958093380) (lf 123159866687640) (lf 123159866687640)) (node (lf 114852675792889672658419772) (lf 990893079265738760) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878684850667668) (lf 107214866481210) (lf 8707854088174666743850) (lf 972878684850667668)) (node (lf 1597507) (lf 1135019266753396764) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 882786897200971796) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 846753699786424332) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 136352529055828) (lf 891816088097570876) (lf 1826971)) (node (lf 129207314768011) (lf 8265105215404137693238) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449960491) (lf 891820484734795844) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 945837291111481364) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 6789203541226405904404) (lf 1138821)) (node (lf 1335331) (lf 1135030262339436640) (lf 7969885260326791331908) (lf 1335331)) (node (lf 8707854107422429315212) (lf 8265123232001670463546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639378441600868452) (lf 972888583004946506) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624500363) (lf 13691543619) (lf 891806189405683748) (lf 13624500363)) (node (lf 12550856883) (lf 123158993305616) (lf 1062977063193772136) (lf 12550856883)) (node (lf 65426915254343) (lf 113257214541902) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 81371645247496) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268876933) (lf 981874339434151964) (lf 7305793449980110340134) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 963882480644571160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 111057050353672) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 107759924707336) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 13086916672) (lf 8707908135768241799218) (lf 1286173)) (node (lf 6912925767) (lf 1008906378532012078) (lf 6912925767) (lf 6912925767)) (node (lf 1990851) (lf 111063492804644) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 8707664920497642422284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 7748479269057321205780) (lf 1409359877)) (node (lf 56628003266567) (lf 83570400100368) (lf 8560262135479863541828) (lf 56628003266567)) (node (lf 647185) (lf 963883575726948416) (lf 647185) (lf 647185)) (node (lf 70926084186217) (lf 115456506323026) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13758472325) (lf 13691805712) (lf 101162854842404) (lf 13758472325)) (node (lf 12617973908) (lf 138546787287056) (lf 12617973908) (lf 12617973908)) (node (lf 9076798002144061472918) (lf 1008923970718318676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302006923448) (lf 945847186716147720) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282159251) (lf 113262784528430) (lf 7748461266753439596586) (lf 12282159251)) (node (lf 68723570860061) (lf 8265105198911463276568) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766861) (lf 666609717040283660) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067577) (lf 115456506216456) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 117661435977814) (lf 8707746009480191049784) (lf 121506840682645)) (node (lf 729159) (lf 136347495596078) (lf 729159) (lf 729159)) (node (lf 129757943210180) (lf 945860936248999974) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326247) (lf 7969876222341210996748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 8117459186528457113620) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 4295344144) (lf 8707836089169320017990) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 138546787516480) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 127551134302271) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 138549404860432) (lf 1062957271447273508) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 918820096091324440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 9150593984532266614870) (lf 8120901717) (lf 8120901717)) (node (lf 16846119099) (lf 882803388063301640) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210772) (lf 107214598209590) (lf 8117459198623085019178) (lf 84628054252200188107210772)) (node (lf 532543) (lf 837755298235498524) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 1044940126306500620) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 113260637323342) (lf 1044936276405190712) (lf 221199)) (node (lf 1663051) (lf 1008906378532094006) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 882810542673657912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 8707836057283482812428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006739467) (lf 3375485) (lf 990873289667346452) (lf 1006739467)) (node (lf 129754989936780) (lf 112162668757008) (lf 8560262143176444936274) (lf 129754989936780)) (node (lf 46734814781461) (lf 1008923977966157910) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 1044912086343319560) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 89620399128600) (lf 1044956066809085988) (lf 12013756563)) (node (lf 16711622839) (lf 819738702581776408) (lf 16711622839) (lf 16711622839)) (node (lf 136354476007576) (lf 127556167467103) (lf 136354476007576) (lf 136354476007576)) (node (lf 139105067049149) (lf 882808885621522440) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378251) (lf 927848738104918074) (lf 1062942978333311018) (lf 1946378251)) (node (lf 680003) (lf 927827292662120476) (lf 680003) (lf 680003)) (node (lf 942181) (lf 972882532805312532) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 1044912086343516172) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 7969939299124273365052) (lf 8191210140627507527822)) (node (lf 8634058123378647646346) (lf 1135007169977909302) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 945863680263340100) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 1062930883167944724) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 7231952420594004721684) (lf 1138823)) (node (lf 417827) (lf 138551552344176) (lf 891820486144081988) (lf 417827)) (node (lf 100949364644899552838074382) (lf 9298167921729048674362) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 1062960575552520266) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944059559941) (lf 89620666875920) (lf 1062942977795899428) (lf 15944059559941)) (node (lf 16308986035) (lf 113255335444496) (lf 16308986035) (lf 16308986035)) (node (lf 103367511432038939215052822) (lf 963883577471844430) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643491687329514818043960) (lf 101158828146696) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1677910035) (lf 89620667564060) (lf 882796794214907942) (lf 1677910035)) (node (lf 102816351084699) (lf 1135019266484961304) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 118760074313736) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 1044943972181000200) (lf 2105591) (lf 2105591))) (node (node (lf 33537319477261) (lf 119859854393408) (lf 7305757431078695960632) (lf 33537319477261)) (node (lf 127008023109831) (lf 1008908577555300398) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 120959097602084) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 7748461250260765179916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 8707709960891962720276) (lf 2483134469)) (node (lf 12282290311) (lf 837755296490422288) (lf 8707854102468317904964) (lf 12282290311)) (node (lf 925793) (lf 119852807913536) (lf 925793) (lf 925793)) (node (lf 1990771) (lf 1044953867785855064) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 5637693456) (lf 945859281344233508) (lf 3154255887)) (node (lf 31339772698647) (lf 119854284357648) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 119854284357716) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 828755793682972680) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 123156241842222) (lf 7453331375972059414570) (lf 14429905047)) (node (lf 1423205656064114716) (lf 1008889886931681304) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890863261) (lf 860285394758287372) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034801) (lf 118755041148936) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730837) (lf 123158994116704) (lf 8560181064089500958776) (lf 121508719730837)) (node (lf 5973270537) (lf 1117012562409111598) (lf 5973270537) (lf 5973270537)) (node (lf 7449927719) (lf 1062954526560845862) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 882782500563746828) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3228021) (lf 8560199058696801173524) (lf 11208351879)) (node (lf 15771984011) (lf 123151745138704) (lf 8707908146763358076998) (lf 15771984011)) (node (lf 981902380672499858) (lf 981897982155374670) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250681444) (lf 129750157590623) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 878301993096364056) (lf 1044943972181000228) (lf 5570207763)) (node (lf 35737953558553) (lf 819738698689396760) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 1117012562409291866) (lf 6510288921) (lf 6510288921)) (node (lf 68727732019261) (lf 1062947375842476040) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 119307280507029) (lf 1008906383028650038) (lf 7969939289228668715050) (lf 119307280507029)) (node (lf 1564859) (lf 112160655540252) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 76973599350796) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 7969660049559096819724) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 117660831105108) (lf 7748515319844572790844) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 112162400763958) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712016103) (lf 882810542942093372) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 8707908114877520871436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033287691) (lf 3539325) (lf 765703198936973348) (lf 5033287691)) (node (lf 11142112669538808283150) (lf 1135009369000722448) (lf 990907374527807570) (lf 11142112669538808283150)) (node (lf 51133264076821) (lf 1008926176989413466) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 765693303332175880) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 89620667023388) (lf 129750157590564) (lf 15944596496403)) (node (lf 16711622809) (lf 837753101091291160) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 81370235961352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 972880879511109640) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3959644171) (lf 981891933633462330) (lf 7453367409167124955186) (lf 3959644171)) (node (lf 1728707) (lf 1134992876326518812) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1044916484390510612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 7231871351402665394188) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 1135024766928781398) (lf 945859283626115132) (lf 4362346525)) (node (lf 112713566560397) (lf 102262098100282) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1044942872669577284) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 7231871355800711905300) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 7453250299084138692628) (lf 90119)) (node (lf 4362346513) (lf 1117012567442522202) (lf 8560280145480326545468) (lf 4362346513)) (node (lf 121509793800333) (lf 1008918479200059450) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 909835989198389318) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3473791) (lf 891803990382395428) (lf 10403029131)) (node (lf 32439284424723) (lf 7516717072) (lf 8707854113463434182744) (lf 32439284424723)) (node (lf 51132995510293) (lf 1135030265090900064) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 891794094777597960) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046451145187346) (lf 107212853215260) (lf 765703203903062054) (lf 10182981046451145187346)) (node (lf 33539064422427) (lf 963853888912883736) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733373595) (lf 105015708942344) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060608667254972) (lf 891820483057057800) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14698127515) (lf 1116994973108994106) (lf 8560181060790966075442) (lf 14698127515)) (node (lf 125907840311429) (lf 9298140883638609985564) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 105014769303588) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 7231889365801174908940) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3539291) (lf 8117396136133673811988) (lf 1335435)) (node (lf 160535408844834) (lf 83567178874896) (lf 909834884653596740) (lf 160535408844834)) (node (lf 1071978770998051014) (lf 117661435084864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 990907379560972370) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094170578948) (lf 100066497314832) (lf 846777889042399268) (lf 1206980094170578948)) (node (lf 12416606357) (lf 1117005965339246608) (lf 12416606357) (lf 12416606357)) (node (lf 119311441649815) (lf 9298140911126400680014) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 115454224138248) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3691175943) (lf 102265520603182) (lf 1044926380800540710) (lf 3691175943)) (node (lf 9224227824150620029098) (lf 9298086838244058185752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 127550328922120) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 1044946171204288520) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 136350381572160) (lf 8707709980683172020280) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 136347495432238) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693605) (lf 7785406500) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 7969840193544191967244) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 1908903) (lf 981870486713761808) (lf 7748542346939895201862) (lf 1908903)) (node (lf 50033618231379) (lf 981902372551442496) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1044956072647655516) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 119859854393360) (lf 103361878130724) (lf 13892706443)) (node (lf 65424633159703) (lf 1135030259721961488) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 1135030259721961556) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599019) (lf 945849385739436040) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143619751945) (lf 138551552344110) (lf 7453367404769078444074) (lf 18143619751945)) (node (lf 12685107357) (lf 9298275989428408090648) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763637916) (lf 891789698409218060) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657838145) (lf 127551134302216) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414155484147122316) (lf 138552156643452) (lf 8117513249515194957880) (lf 8117414155484147122316)) (node (lf 7047159877) (lf 138546787516462) (lf 7047159877) (lf 7047159877)) (node (lf 15638257863) (lf 1044940128319766570) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 7969939272735994298380) (lf 3522863) (lf 3522863)))) (node (node (node (lf 891803995751956615) (lf 3375481) (lf 8707809040083765051412) (lf 891803995751956615)) (node (lf 12684976269) (lf 112162400288784) (lf 8560262138778398425162) (lf 12684976269)) (node (lf 48933972369477) (lf 117661435084884) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 846753699786227720) (lf 8121147495) (lf 8121147495))) (node (node (lf 82814444134824463330082835) (lf 927848735823216664) (lf 990907372917112868) (lf 82814444134824463330082835)) (node (lf 1405189058732695606) (lf 1008889885857529880) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 136903762043033) (lf 12818571272) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727329366077) (lf 909828284765110280) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828750302635278484) (lf 1135007172595253302) (lf 8707836073776157229098) (lf 828750302635278484)) (node (lf 96718788228421268288241696) (lf 963882480913006620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345441441) (lf 860290892853379092) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457287) (lf 765688905285795852) (lf 3457287) (lf 3457287))) (node (node (lf 1269911) (lf 10939662420) (lf 882808888842813500) (lf 1269911)) (node (lf 120410282221707) (lf 1008906378532257846) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255283307) (lf 1044938474622804028) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 846758097832935444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3293523) (lf 8560054943508725055508) (lf 548883)) (node (lf 15100813469) (lf 123158389456992) (lf 1044938475428446268) (lf 15100813469)) (node (lf 990904631520952460) (lf 102262098264122) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1639371844329750628) (lf 1044943978019749958) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624270987) (lf 10939293712) (lf 828755793682972708) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 13690896400) (lf 1062968267100749912) (lf 11289920813158002606098)) (node (lf 102762974726248130400518164) (lf 963883575726997582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926621122665) (lf 990873288056143880) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876947) (lf 927848736091652124) (lf 7453331373773036159014) (lf 10268876947)) (node (lf 67623924883483) (lf 1134990677303099416) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029675162) (lf 108864469516296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 990899676335603720) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 13691543616) (lf 8707836078174203740210) (lf 14698111115)) (node (lf 125357547602052) (lf 1134992876326748188) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892515) (lf 107764957872164) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 6936777489418304241676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7231970434992514236436) (lf 7158066364012550996100)) (node (lf 1368103) (lf 963853888912556048) (lf 8707809066472044118084) (lf 1368103)) (node (lf 8781650092016033906830) (lf 136353133035584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1062964973599031378) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758472331) (lf 10939269136) (lf 990893079265738788) (lf 13758472331)) (node (lf 12617973938) (lf 123151745450000) (lf 12617973938) (lf 12617973938)) (node (lf 9076798002144061571270) (lf 1117005965339525198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186360) (lf 129749620129800) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893319) (lf 13691543598) (lf 8707664936990316838954) (lf 10268893319)) (node (lf 1548349) (lf 83570400591896) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 12818743304) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958079) (lf 990907372917112840) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 113263389466702) (lf 7969876246530466807864) (lf 121506572230805)) (node (lf 5973270597) (lf 136353133035566) (lf 5973270597) (lf 5973270597)) (node (lf 15906709733) (lf 860290894061338662) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 7305793435686459179020) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3260781) (lf 882786898610257940) (lf 1105927)) (node (lf 32438747488267) (lf 1134992876326060048) (lf 8560235114981610897478) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 1117015860944044096) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 120954064461916) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 13087146000) (lf 972885277557686308) (lf 18143082815497)) (node (lf 135801968418983) (lf 702645107840745496) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 9150566962934502342742) (lf 6510288981) (lf 6510288981)) (node (lf 16846315707) (lf 1062942977795899400) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338296188937) (lf 112162401181750) (lf 8707746001783609655338) (lf 31338296188937)) (node (lf 2072765) (lf 1116978477548290076) (lf 2072765) (lf 2072765)) (node (lf 778331) (lf 990896930777956364) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 6272559594774731063308) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 270351) (lf 981897981551394894) (lf 972878682367131704) (lf 270351)) (node (lf 729097) (lf 112162400370742) (lf 729097) (lf 729097)) (node (lf 16577781959) (lf 990896933328093234) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 945832895347048460) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 8707836061681529323540) (lf 1677860873)) (node (lf 1941693) (lf 1116992771199516688) (lf 8707908148962381332554) (lf 1941693)) (node (lf 64327672045651) (lf 136353133035604) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 945832893064773640) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 981874339165716504) (lf 990910671452045348) (lf 14161191059)) (node (lf 12416639129) (lf 918834389742698520) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570648) (lf 115461539487826) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 114852675792889672658288700) (lf 1044936275599491080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 972878685320454294) (lf 112162669617210) (lf 990885384295252010) (lf 972878685320454294)) (node (lf 565315) (lf 7896134290838605381660) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 891794096455729172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 882782497342259212) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 138551552344148) (lf 8117477222917199183932) (lf 1237135)) (node (lf 8634058124478226456770) (lf 1008906379606097974) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266891) (lf 909834889686761540) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 972858889278357524) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 6936777493816350752788) (lf 1204357)) (node (lf 303139) (lf 1135030264486920288) (lf 8117459212916736180292) (lf 303139)) (node (lf 1062970472097415308) (lf 981886980865081402) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980484331) (lf 972888576562495562) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 10939662403) (lf 909820588183601188) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 13691125776) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1117005965339295822) (lf 65426780905495) (lf 65426780905495)) (node (lf 66527500640313) (lf 91262015537160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 7748515307749944885286) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 981896879154085912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 115461539381256) (lf 53332555817045) (lf 53332555817045)) (node (lf 909407) (lf 945864778902454280) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 117658683621440) (lf 1044932977870307378) (lf 15944730714125)) (node (lf 5839052807) (lf 100063074762798) (lf 5839052807) (lf 5839052807)) (node (lf 8929278100447367282850) (lf 115461539381284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 801717707270930444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 7969840197942238478356) (lf 2483101701)) (node (lf 56628540137479) (lf 1116976278524854288) (lf 8707836088069808390212) (lf 56628540137479)) (node (lf 7584096335) (lf 981897974504865856) (lf 7584096335) (lf 7584096335)) (node (lf 7584194665) (lf 990910678095855704) (lf 7584194665) (lf 7584194665))) (node (node (lf 13758603405) (lf 113260637044752) (lf 882808885621522468) (lf 13758603405)) (node (lf 1499191) (lf 981902372551442448) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 117655261069396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058409375531192) (lf 1044926379994693640) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14429642899) (lf 10939433006) (lf 7969822195638356869162) (lf 14429642899)) (node (lf 68723839311901) (lf 9150548914451132366872) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733389981) (lf 105012755988492) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067569) (lf 990910671452045320) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719763613) (lf 119860458971226) (lf 882806689819557944) (lf 121508719763613)) (node (lf 860231) (lf 1008923970718318638) (lf 860231) (lf 860231)) (node (lf 1892455) (lf 990896932522786854) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 8117450174931155845132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 8560181044298291658772) (lf 2617434119)) (node (lf 10994736881380117200906) (lf 13690585104) (lf 8560280150977884684358) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 1135043453861691456) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 127556167565416) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 138551552344080) (lf 107759924707364) (lf 1204243)) (node (lf 9076653869361651826838) (lf 702645112269930520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 9298167937122211463254) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 891810587452260360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252196339615170568) (lf 963877534855512118) (lf 8560181056392919564330) (lf 84628054252196339615170568)) (node (lf 516155) (lf 8264979100320919928860) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 1044912086343999500) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 113262784806990) (lf 1062950674914705464) (lf 778267)) (node (lf 12175328519692063694914) (lf 100063074844726) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1908841) (lf 972882535221231672) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 972854493111320588) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1812045835) (lf 3391869) (lf 8707908119275567382548) (lf 1812045835)) (node (lf 25841409253391) (lf 102260219002896) (lf 972892976018292818) (lf 25841409253391)) (node (lf 64327135158293) (lf 117661435297878) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 1062926485121237000) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 107212585173016) (lf 120954064437284) (lf 14161240211)) (node (lf 136901614297241) (lf 9150404799263056248856) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 105012755791880) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 891816085010481160) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 963872585778118714) (lf 6936804531906789441586) (lf 3959660571)) (node (lf 1614019) (lf 981870486714220572) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 972858889748545556) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 1062926485121433612) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 117658683834454) (lf 8117513251714218213436) (lf 1318945)) (node (lf 8634058124478159274122) (lf 112162668806202) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 972885278027612228) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 81371645378580) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 7305739396888977145876) (lf 1204359)) (node (lf 1368227) (lf 1135043458626453624) (lf 7748542345840383574084) (lf 1368227)) (node (lf 131405532717255) (lf 1135009369001164858) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484301) (lf 111063493148746) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887580933094851559428) (lf 85766403489808) (lf 93466273333284) (lf 9887580933094851559428)) (node (lf 16308920467) (lf 963883575726948368) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 9150548944137946316878) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 103358119837704) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910023) (lf 1116999920441557020) (lf 7748524314949199642662) (lf 1677910023)) (node (lf 138001260109995) (lf 927825091759816728) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 118753631862792) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 1062958370958917640) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 123156241842240) (lf 7748479288848530505784) (lf 33537050976269)) (node (lf 118211393151111) (lf 102262098051118) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 127556167467044) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 7969822179145682452492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 846758101591228436) (lf 4630618117)) (node (lf 15503646887) (lf 85766202163216) (lf 990899677946413124) (lf 15503646887)) (node (lf 794641) (lf 123151745450048) (lf 794641) (lf 794641)) (node (lf 7852679251) (lf 1062968272133914712) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 13086916624) (lf 972880879511109668) (lf 5301739535)) (node (lf 65424767508519) (lf 1117012562409111568) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882133) (lf 1117012562409111636) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255332411) (lf 846770192460890120) (lf 8255332411) (lf 8255332411))) (node (node (lf 7896026202252887867526) (lf 123158389325870) (lf 7969840210036866383914) (lf 7896026202252887867526)) (node (lf 1423205656265465884) (lf 9150593950447406153752) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103322218653) (lf 860288693293219852) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 1044956066809085960) (lf 8658034785) (lf 8658034785))) (node (node (lf 6936696433977169445004) (lf 13691543664) (lf 8707755016679445807160) (lf 6936696433977169445004)) (node (lf 7047012361) (lf 123152819290158) (lf 7047012361) (lf 7047012361)) (node (lf 7986798631) (lf 105014501474342) (lf 7986798631) (lf 7986798631)) (node (lf 3408175) (lf 7969885229540465754124) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 909808496374530068) (lf 13355835527)) (node (lf 1053944578863022218) (lf 7516569616) (lf 1044943972986585158) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 1008919579919646798) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724918087124272316500) (lf 666609712007053320) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422740499) (lf 89620398735384) (lf 108859436351524) (lf 3422740499)) (node (lf 66524816023607) (lf 83567179055128) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769369) (lf 1135026961187209306) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889558125) (lf 97864319909896) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101715631349909) (lf 1008913531129298998) (lf 8117513241818613563434) (lf 101715631349909)) (node (lf 1564855) (lf 85767544635420) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 105013292859412) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 8117234002149041668108) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 119857706909780) (lf 7969876248729490063420) (lf 1319067)) (node (lf 120410416455883) (lf 1117004869988712502) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 882808887433527356) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 1044912087149379596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885902347) (lf 3359103) (lf 801731996492808228) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 13690732560) (lf 8707908153360427843666) (lf 11142328850567594852390)) (node (lf 64327403610181) (lf 119860458553434) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 801722100888010760) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509587) (lf 819744752848519196) (lf 6936741474914936373286) (lf 46731190509587)) (node (lf 16711622809) (lf 9150422813661565763608) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 12818087944) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606910140) (lf 990895278289027080) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6107389979) (lf 1008908582051905594) (lf 8117450195821876772914) (lf 6107389979)) (node (lf 1613893) (lf 8043744272225569259548) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1062954525352886292) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 7748380185467472363532) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 8117540273311982485564) (lf 6509830173)) (node (lf 130306960629963) (lf 1116994970222854202) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943787) (lf 1062957277017636932) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 7748380189865518874644) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155655) (lf 3162451) (lf 7748398204264028389396) (lf 155655)) (node (lf 6509830161) (lf 1135026963804553306) (lf 8707854098070271393852) (lf 6509830161)) (node (lf 130305886822541) (lf 112162669199418) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3506559) (lf 1044926379994693668) (lf 11476770955)) (node (lf 63225878470707) (lf 136347495432208) (lf 990910673062690904) (lf 63225878470707)) (node (lf 64327672045589) (lf 136353133035632) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 909808493555515400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981044251920580612) (lf 112161126055964) (lf 6936777503711955402790) (lf 10182981044251920580612)) (node (lf 67624059232299) (lf 1008889885857677336) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855819) (lf 105015977410568) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 909834881834975240) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 1135009371618508858) (lf 8560199075189475590194) (lf 12550627475)) (node (lf 125358017388738) (lf 1008892085954936860) (lf 125358017388738) (lf 125358017388738)) (node (lf 1925351) (lf 105015306240036) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 7748398199865981878284) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3244381) (lf 8560117993903508357140) (lf 1597579)) (node (lf 1315106069256880132) (lf 112160386777104) (lf 7969939303522319876164) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 119860458373184) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449960495) (lf 990907373118521426) (lf 7449960495) (lf 7449960495))) (node (node (lf 1206980094371930116) (lf 107214597963792) (lf 882806686598234148) (lf 1206980094371930116)) (node (lf 12685041813) (lf 1135020364117164048) (lf 12685041813) (lf 12685041813)) (node (lf 135804116164807) (lf 1008919573745631310) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956054201) (lf 118753161674760) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838659591) (lf 107214866432046) (lf 1062940779310055462) (lf 5838659591)) (node (lf 9224227824150620029082) (lf 963853888913047576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 129755190755336) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 1062960569982205960) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 136352529055808) (lf 846777892800528440) (lf 85837127663781805736280084)) (node (lf 1035941177349128326) (lf 138546787123246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564549) (lf 860280998456541222) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 8117414146134136815628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 8117450179329202356244) (lf 13221601413)) (node (lf 1908921) (lf 1008892084880637968) (lf 8560199086184591867974) (lf 1908921)) (node (lf 47834460741651) (lf 1117010363385823296) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 1044956066809110620) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 123156241842192) (lf 891820483057057828) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 136347495825424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 136347495825492) (lf 8120901719) (lf 8120901719)) (node (lf 16980599003) (lf 972870983906312200) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 7969876238833885413418) (lf 31337759285257)) (node (lf 16980091067) (lf 819740897712652316) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232406172) (lf 945860934504169484) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050873) (lf 129750157590536) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615890572) (lf 138552156905596) (lf 945857084602859576) (lf 8117414157133615890572)) (node (lf 5973254153) (lf 1135043453861691438) (lf 5973254153) (lf 5973254153)) (node (lf 15638257831) (lf 846774592856358962) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 8117513225325939146764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1677795335) (lf 3424633) (lf 945837293393559572) (lf 1677795335)) (node (lf 15906349227) (lf 100061195714576) (lf 8707836091368343273546) (lf 15906349227)) (node (lf 64327403610195) (lf 119860458373204) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 882782497342062600) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 107212584943640) (lf 1044950569250865188) (lf 10134659219)) (node (lf 1405189058262908952) (lf 83570400280600) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 136904298930329) (lf 105012756471820) (lf 136904298930329) (lf 136904298930329)) (node (lf 68727329235005) (lf 945857082320945160) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972865490711134356) (lf 1135014320695902262) (lf 972870985785737258) (lf 972865490711134356)) (node (lf 11806492703664705601568) (lf 112160655933468) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564942040) (lf 846758100181942292) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 801717702841630732) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 7516880963) (lf 7969885255928744820796) (lf 1269903)) (node (lf 129207314800843) (lf 100063075008566) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 1044940129527726140) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 882786895388770324) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 8707628896098669903892) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 1117015863829921888) (lf 1062952873937961020) (lf 15100813465)) (node (lf 1062962225558880396) (lf 1135009369000935482) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1639378441600868458) (lf 1044943972181205062) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476885643) (lf 89620667195420) (lf 846770192460890148) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 117661435084816) (lf 8707908158857985982556) (lf 11289920815357025861650)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1044916484389896200) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312403) (lf 107212853379100) (lf 8560136018197622521894) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 927853683625541656) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 108858027065352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 1044942872669356040) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 13691805760) (lf 8560280139982768406578) (lf 14698373275)) (node (lf 1026932878448541828) (lf 9298275991627431346204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 107758515421220) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 7231925394598193938444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3375457) (lf 7305757411287486660628) (lf 1089541)) (node (lf 30239724199943) (lf 981868287690473488) (lf 945863681672626244) (lf 30239724199943)) (node (lf 794703) (lf 138552156323904) (lf 794703) (lf 794703)) (node (lf 131407344877774) (lf 1062964968028889170) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10537246853) (lf 13086752784) (lf 1044936275599491108) (lf 10537246853)) (node (lf 12349489300) (lf 7516880912) (lf 12349489300) (lf 12349489300)) (node (lf 8191327264458147414166) (lf 1135020364117442638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315055288) (lf 7784923144) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282175639) (lf 13691805742) (lf 6936804527508742930474) (lf 12282175639)) (node (lf 35738222026781) (lf 1116976278525345816) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 7785406472) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 1044950569250865160) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730843) (lf 13691805780) (lf 8117450199120411656248) (lf 121508719730843)) (node (lf 7047012421) (lf 1117005965339246638) (lf 7047012421) (lf 7047012421)) (node (lf 15638241477) (lf 882810541465698342) (lf 15638241477) (lf 15638241477)) (node (lf 3260711) (lf 7453367388276404027404) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 7748524305053594992660) (lf 1006706695)) (node (lf 58827831894059) (lf 100059182383120) (lf 945864781184254022) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 1135030259721961536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 1062977068226936936) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957193) (lf 136350381572112) (lf 990899676335603748) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 6862891440528599253016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 9298140915524447191126) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250203) (lf 93466273333256) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846089) (lf 112163273752630) (lf 882798993238163498) (lf 48932092846089)) (node (lf 16980091037) (lf 819740898383806492) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 6789068428839538032652) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 1008919577168183374) (lf 8707854095871248138296) (lf 778273)) (node (lf 860169) (lf 100061195796534) (lf 860169) (lf 860169)) (node (lf 16577781927) (lf 1044940128856637490) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 8117540246923703418892) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 972858891157831700) (lf 9739988966106397196292)) (node (lf 1941645) (lf 1135007169977434128) (lf 1044946172009840714) (lf 1941645)) (node (lf 51132995624981) (lf 138552156323924) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 972854491231649800) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1008895936929988632) (lf 1044953867785797668) (lf 12013723795)) (node (lf 16711622839) (lf 819738700702728216) (lf 16711622839) (lf 16711622839)) (node (lf 136354006220952) (lf 118760074371160) (lf 136354006220952) (lf 136354006220952)) (node (lf 114852675792889672121417788) (lf 1062950674377408520) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 972878685320454292) (lf 112163273785402) (lf 8707908131370195288106) (lf 972878685320454292)) (node (lf 581699) (lf 8043708243428550230044) (lf 581699) (lf 581699)) (node (lf 1153045214564909216) (lf 945860935041040404) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260685) (lf 945832893064970252) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 981902379597906006) (lf 8560199080687033729084) (lf 1564823)) (node (lf 8043708269824413548682) (lf 9150593966940080570422) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255266859) (lf 909834883244310596) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 990873288056274964) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8560090972305744085012) (lf 1335429)) (node (lf 319523) (lf 136352529055856) (lf 8560181070686570725444) (lf 319523)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 1044946177043005514) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 89620398407696) (lf 945849385739436068) (lf 1155085)) (node (lf 16308953267) (lf 136353133035536) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 1135020364117213262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943320) (lf 93461307228168) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 702645114753925252) (lf 1008895937198424092) (lf 8560172046994641551398) (lf 702645114753925252)) (node (lf 103916399648923) (lf 112160387498008) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 115455096930312) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 972886377069330440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025421) (lf 117660831105088) (lf 1062947376379822130) (lf 33537051025421)) (node (lf 56630687883271) (lf 1116992771199516718) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876069) (lf 118760074313764) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 7231952416195958210572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8117414150532183326740) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1134990677302771728) (lf 972885279436898372) (lf 10847144907794593103878)) (node (lf 6510206993) (lf 1135020364117164096) (lf 6510206993) (lf 6510206993)) (node (lf 8657969261) (lf 990910671653404760) (lf 8657969261) (lf 8657969261))) (node (node (lf 918820095354028164) (lf 113262784528400) (lf 891816085010481188) (lf 918820095354028164)) (node (lf 31339772796967) (lf 1008923970718318608) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1117010363385823316) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1062940778772611080) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 13086916654) (lf 828755797709619242) (lf 12282159239)) (node (lf 1423172670715281436) (lf 981868289167409176) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 139103053766813) (lf 860278797688422412) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 1044953867785797640) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386137229) (lf 119860459233370) (lf 7748524324844804292664) (lf 103914386137229)) (node (lf 581641) (lf 1008926169741606958) (lf 581641) (lf 581641)) (node (lf 7047274567) (lf 990883183862710310) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 8560172032700990390284) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 891794097865015316) (lf 4765048839)) (node (lf 12550758539) (lf 5637521424) (lf 8707854103567829532742) (lf 12550758539)) (node (lf 120410953375891) (lf 113263388557390) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329300565) (lf 127551134302303) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 972886377069330468) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9150287705672744402968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1008926170815397978) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 909824986230177800) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 981884785264377910) (lf 891806192492920874) (lf 84628054252200188107210760)) (node (lf 516151) (lf 837755300114546716) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 1062954524816015372) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 188431) (lf 1117005970372755534) (lf 7305793462074738245692) (lf 188431)) (node (lf 12175256455500754599946) (lf 1135007169977516086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121098345) (lf 1004421476508172344) (lf 8121098345) (lf 8121098345)) (node (lf 3211577) (lf 8560280119092047478796) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2885787659) (lf 3416479) (lf 1044916485195890708) (lf 2885787659)) (node (lf 61026049810471) (lf 1008908577555300368) (lf 8560280157574954451026) (lf 61026049810471)) (node (lf 51133264076869) (lf 1117010369023246422) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 76973598670856) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 1062977062656868388) (lf 14161436819)) (node (lf 1515673) (lf 837753097870065688) (lf 1515673) (lf 1515673)) (node (lf 51133398278219) (lf 76972189384712) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 909830483788398600) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 963877535123947578) (lf 8560136024794692288562) (lf 6107144219)) (node (lf 1630403) (lf 1008892084881096732) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 990873288258060308) (lf 942183) (lf 942183)) (node (lf 3391763) (lf 76973598867468) (lf 3391763) (lf 3391763))) (node (node (lf 2214830105) (lf 117660831318102) (lf 8560235109484052758588) (lf 2214830105)) (node (lf 121509793849541) (lf 102260219052090) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726091) (lf 990899676537126980) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 6789149498030877360148) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 7453313349478921994260) (lf 1335431)) (node (lf 1400995) (lf 702645106632753168) (lf 8117477227315245695044) (lf 1400995)) (node (lf 113813078204559) (lf 9298276008120105762874) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598604) (lf 111058459811914) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887580933094851559428) (lf 107212852920336) (lf 846774590507466788) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 981897974504865808) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415315) (lf 9298122896727891165262) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 107756703219720) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 891803993469665318) (lf 3691192343)) (node (lf 138001260109979) (lf 7896134288639582126104) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 120959097602056) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 108859436351496) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 123158389325888) (lf 7969840217733447778360) (lf 51129237020685)) (node (lf 127007486173319) (lf 1135009369000722478) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258149) (lf 127550328922148) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 8560117989505461846028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 15503515783) (lf 112160655245328) (lf 8707908145663846449220) (lf 15503515783)) (node (lf 925713) (lf 7516880960) (lf 925713) (lf 925713)) (node (lf 7852679219) (lf 1062968266563772504) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239499) (lf 117658683621392) (lf 990895278289027108) (lf 3154239499)) (node (lf 30239992635415) (lf 1135026961187029008) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 1135026961187029076) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255266875) (lf 882798990016725000) (lf 8255266875) (lf 8255266875))) (node (node (lf 1253401) (lf 10939662382) (lf 8117414162626811232298) (lf 1253401)) (node (lf 1548475) (lf 9298167903037351002136) (lf 1548475) (lf 1548475)) (node (lf 139103053652125) (lf 882810539720867852) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034753) (lf 1062970465587003400) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 13691805808) (lf 891813889074315320) (lf 8117288054694580748428)) (node (lf 729157) (lf 1117015860944044078) (lf 729157) (lf 729157)) (node (lf 6912794663) (lf 860288695306485802) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 8560181039900245147660) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 7969939277134040809492) (lf 11208417415)) (node (lf 1548459) (lf 136347495284752) (lf 7969939306820854759498) (lf 1548459)) (node (lf 1089990970752647314) (lf 113263388786766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936101522781798484) (lf 76968229961736) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422773267) (lf 107212584779800) (lf 945866977925742628) (lf 3422773267)) (node (lf 66524279136281) (lf 83568521232408) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 1117015860944175200) (lf 8120901657) (lf 8120901657)) (node (lf 70926889558077) (lf 846777889042399240) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 119307817394325) (lf 100066497790006) (lf 8560235099588448108586) (lf 119307817394325)) (node (lf 70922862567481) (lf 1008892084880932892) (lf 70922862567481) (lf 70922862567481)) (node (lf 141302345474265) (lf 860278798225293332) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326211) (lf 8559955859918876213260) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 119859854393428) (lf 8117450201319434911804) (lf 1319063)) (node (lf 129206509478091) (lf 1135019268498227254) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093924) (lf 945860937725395004) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506491) (lf 1062926485658894348) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033385995) (lf 3383707) (lf 828753594659684388) (lf 5033385995)) (node (lf 11142328850567594852366) (lf 5637668880) (lf 1044950570056351826) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 1117012568046501978) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 828743699054886920) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 878301993364799516) (lf 7231889380094826070054) (lf 46731190542357)) (node (lf 1531963) (lf 9297996766251510611992) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 6375637000) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 1044938474622779400) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537361555) (lf 1008913531397734458) (lf 8560172053591711318066) (lf 10537361555)) (node (lf 6778691653) (lf 8265105201110486532124) (lf 6778691653) (lf 6778691653)) (node (lf 1925349) (lf 105013293514772) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 8560036924712169029644) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 119857707090010) (lf 8560262131081817030716) (lf 2214797329)) (node (lf 121509793849485) (lf 1135009369000771642) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 6789167512429386874900) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p32047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1e1ba838687eb0de41fa43ef86f20fba1f6c37907d9109e2ac8426884b1564212442b8ab210aa168c35d05a10b561ae82d485af0d7416b445986f61162195c35b06550c961ad832486470d6c1914241843a0902957c21f255d116e1bd845a87530ddc1d444b58aae12d2259c557096512c62ab84b0859f0d7416742d386ba0b4a150c2210541097610f825c874f0ddc1d343a386ee0e8a1d2c37707490fc61bc83f087e70de41f9445f86f6117a256c557095912be2ab84ae8ad7154c2b545118aaa1442286c5550a19142e2aa850a8a1f155428745698aa615a22b3c5530acd15b62a9856ca7530bd49d452e38aae4b8a3fdc35d0ff51e1643487848f2b1e540ed4819906e20623e9c8690fa54a7694e828ca75b1df442f45cf8b9e171c35647cd8b621f329d5c2210d921b0c15053a986ba19ec09782d2a74f152c3a2855ca74b1d14268852301fe4e3c994939e9ffb3ff4233848108fa410a9d1c32f27413ff67fe847508e241127fed05f0912489a22ec37b08b93fee7fd8ffd091244527fdc47508e23fea9d0c52327014e7e0fd832f273b05d40d3539b88ea48a29ccc48908ea48aa9cbc73d0a9e4e54222881d103e21fc43b882f102a4d0c0e584988f231fc43c8538184124e029cac17d0d82111427c53938d920c929c8c35d025e0b3a433c86910cd4e3e2a581fd0a4615729c5d38b271b4e340d081a31cb94e36746819d1ce14e2e7408e65033e3bf29c4d04d246e11a49175387a0e648f4239927a88bb193c22e5385830202a40de5383a07a47ec23991e488bb03dc22e53818a961d142ae931906cd4dfe1bc86030b294ba602392e8864f0d6c193537d83ba07940b2438f87ee0e3a9bdc0ed08bd4de62e785cb0e5d0a3610d828ca6ef082c0b2537586f603b422e53738d920c9a9b8c37b08b91da64168768a6df0ddc2e283a6a6db486c20c9224a6d702ec14053698b7a1904160857b04721d84422432986b60ca29b3c35b0d920ca29b2c18303854d8e10c807704a14d862f485f124454d7e10c807704a94d769ae9233077a484a9aec3c9076249429add35b029e05247a7535b9f3a051c7ad53599d763ffc0a49134a6af1cd43765355826212c23dcc3710be21ee49a9c219010209529a8c5a307051fd641687f4a69f07740f2816ca69b036c01f847525ca4d2e96e81068efb20b43be477f8fca1dfa9a4cf2d1e8211c47865347a68e121c2378f32a68f3cb423a8f40a68b161c2c486d4a687133c2ae53418c4a0d6405d827ea67f1ce41b24705816a02a4382805b00594cf60678a92a67700d4113533980ee4c2299bc5a10dca184299ac5a50bd2086403b930104a61ed43cf5333a64a1d1c397532f829e052480d480182921204083475d8be202042d4803b0eba0dc43b88801265d4cc60408252a65f0f6421c80a08f8f21bc3e3416f82de16a42d2924282df434c2d090d482d705ac0ef816e88c303dc23042c786ae0b1a98bc353262d4cb6220843515154cae3f387bb90fe1eea994c8310f1721dc3c55327826205b2992c6c50d861652991c5fb0c5d4c862ff83f107da00943658594a63f05dc27d531d81120fca98dc34f0e054c663f68835906e20d298bc20906d14c16360817d06250e2e2aa835b0da61cba0e3c049071507160e281dd038d4bbe2bd93050c2108a62cf82288ecf1e8443887668d6b4c548e485af25de46b2358c6b50e361ac298ac3cf1dd14c4e11393118c1e4c3e42587a2a61b01140dc80b6a6171b8c30853098062033c05053078af64c16424886f10754c0e37184870cbd089610a8224a603085401d822aa5ff179c30652fd8bd21832425c86310954bee372865ea5f3212430652f78fea1d763ae92f58f4e089a3acc75910ba197a3fdc68502760b4a3a8c7fb0ea24bce3cf8226a5e318d430652ef87863ba2976c5a7008212241c152eb8b261604974c405071d4b9e23a80db02114b962d4822aa5c71a1409d84b0a5c307f40ed855d0f2621fc41752df82124b763d2877b90a61dea96dc7fb10de1daa96cc04707154b5e0cf80a6a5ab048433392d382ae4b4634e92cf8f0e20dc43547d186ae047c33482c90d3a1f4443f88648adf154c2b752cb8d421a94397461386f24b2a307c6130ae2183a966c5e70c214b2e301809307e14b2607480e703e54a763e3886f10b10e261ba83888e0b06ac0d880a903e6039c94e47038e061c64382529d843a02dc01681ab03624a723d9c12f05da0592214c55908511d863b087b2a58f21bc3fd52c586ea0e3a3fcc7510ff11ed643787b4908f04c40f9480b8eb2202a3e6c403071d1d4e3a988468f931d643e6438d86ea0e323d6c7ad10e21f223dcc3d9257a1ee2961c61125831fec4378848a57f21c43d652bd8eba200295dcfe7214e0aa485a47cb9eda16bc7b947ab90de1eaa3dbc7cb10c61eda95cc135027200b295bc137026600b295ac12d025600b2959c6c7030a1432958c7db10fe21ca1b3c35306cd4abe045825ca55b077c0f281c2a55704bc0b652a983c2079c0e152a7890611ac8e352a5875e0f241e28f16844f085411352a3936e11144d951f186f60de48f891fb241213dc4db52a1a34618d48d2529f80b64a7602f81f2a52f011c94b529b88ca11dc8305299a5324a6c01880351e914a6e94c8e790076397294cc033007200fc72f529787f60e3a94ac20906c9) (ReplayFast.packedGroup 6 0xd5435d883ca86b07840f39434a91f4e243f788448c931934324548d8d761bbaa45c03f0445522633384c70d2d521e3a794858ef2041aa41c1e50a2152060988166a8ff0234041840e8ecf1d9c113547d831e1b4c28653218e6e4c82a3dc74b0d5d51ce3a59472a8f3083ca06c74928191dd63ba8368a8ef05d4a3ac6bb062551ce106856aa8e314940d4546f8242199c24c546d8f521e62a35c283056151a63719204a8cf4adc016829505a5519628f851d1989518e16f811f0cd20b22a30d2051f52067c81c545fa8be2cf42638b32a8bf132426f8cd2a8bb13642668b2ea8b706840d18f5aa8af136ca2b5459827612d2a2bc4d909822cd207ac0f501e207ca60ac6bb0d723052a2ac183068206f2a29c35b030607caa28c5310ad932b60c18328954b2a94219843f19592a9656384311549500e0369402a89f06049dbc0c5276d50be094942ea89b0c54a248366a8970c54a24c7dd0fd150061a49400a6d708249b55447869e187429f8702a88b060c9b95443841a4d92a20c20526821d0c3dd87e706d150fe0288238a87b01b40ab5425a84a069aa1dc7210cfe1a149ba850ca87304cc1675437816a0d149b25435816a06f2a19c13b09654c862ae93210dd950c61bd83790a1550be33982c6a85b0f940c6850ea8570f74a14c7190e3a143ca13c1e7085150963c787dea8471e143b2542180a216e4985541fa7b21bb2a0ec3550fb61d8c189811905060b4aa0dc17709f150660f3850ea82f1b4412c8328a82b4c842ae54138f0a1fac1b454118b9a0ea29dfc6c7277d503e0c285310385503629c856ca817207c418540986ce06a4a03c78f0fd94fc60ba93f0a80b05fc0c0802ca7e30ccc9f85403823e055aa00c18326cd1c0638d87210e014ffe3b98850a7fb097413953fb8cfa1cba324c6490e5d4fe6314827ea7ef180412e53f58e9e4bca9f9c175065e06a29e6c33527994fc635d8314908f155c42353ef8e724fb61b386ef27d721743f4532789c64c9a29ec7490a794fa60238388a7cf07b40b253e5841e15aa9f1c36526a2055a9f0d2b705a94f7e3698510a7bb04bc16953db808a02da9ecc79110f54f5e0be86c106294f560f081ed02cd4f4e09782d4a7a30f7428553cf8b620e1a9e6c73906cd14f6106853d0ad94f2e106853b0ad94da69b48150a793061428753c78ba20ea29e2c1770a3e4f0e35c84faa7831f9443c53bf87ba143a9dec5a527774ec49dcd30f0c214ede1f08094a76b0f749d9c18f0da6143a9cbc0ff034d4e560fd93898e860d9a3bac7750fd94dae3a2836690af1fbc42b53698f161e0a9a8c7870fd94d360bb86b9088a13e29a1c62905014cfe40587f2a6631ae427c532190ba20c298fc415081e0f742a1530b8eb61e5a981c1db10814b9673c84751d5d4b8637685a10ddd1c160228704a5af152c97052d58cce4e5a94ac21726d1222626592d4910f3ff49c4480180662002442c73d2685220e01c92d68fa30b7c3e848818b424c0a43fc5a925f521f62d0930a90ef15349ca47b981021ee21c7c379071d21d61ac936a90e30d4c99f486f842a4d32434c36d26a1218e2f8933090ab153498f4837807e4b92416c5a9044d08a610a822890470de4990428984360a22111c21504450da61a9836884ff0d6413f425584320952129c21904a50b261ab82c88473085c11c4237842e08da140c359050109ee1ac827a87b30dc41ec431186aa0c4213ec35904f9094610c82508523086c148428f84360a3a145c21b05151fc61a9929486cb0d4c1b2436386a60d8a1b0c35306c10e0e1b68382889f0dcc227439986de0e62225c3730895114e1b98452889b0dcc22644fb8a9a13ea3bbc7f10eed1fbe3f887ee8fc31fc43f047c58fe21f120edc83703b51e3e41b878e900b20dc40247e5906e208a3bac8370ee91e1e41b8786801f1f9400747a98fca1ea23b9c7e50ee51f3e3f287ce8eb720b43ad482b905a20aa3b8c82d0ee12036416880c8ebf21543af47c190aa1f02408c8691021205e434881681cb21dc072485d90ee21d240fc877103d1f7643b87dc907b21fc41e476390fe1d8a40ec87f1039204e43f88128fb721fc3ed485390a62172414c85310511f8e42987e28fb3214c3ec482790c6209a3fec8630ff91db6431876c8faf21c43eb479b90de1e6a3a7c86f0e9d201e43788068e2f221438b484591121c5a421c8810e2d21064438716907f220c38b483d90fa1c5a2bdc8410af520ee41f857a8f3b20f42bd479b907615ea3ccc8450af51e5e421857a83b71e6c0ed47938f32076a3bbc79d03b51d963cb81da8ec71e4c0ed40e58eee039202cc76300b11d7e3b28058801f1d7c007475b8eb6003a3abc757001d1d563aa800e8e9f1d3c007422b842a1684115430f86aa0c3a189c35506250c561aa831489fb153427e44f98a9a13e224cc54f0931125e2a784968937153c24d441b8aa2106a1ebc37107ad0f6e1b883da87ab0dc41ea445186e611422aec54b0ab94a6e23f929a8f9b0dd43e653a784124e9a9c9c35b27254ba61ba92e8a6ab155c9aa537f843e4dfa9b9c35b26e54dee1bd937aa62f1d1498b53538be24d4a230c64f08c14c761bc931ca5db0db497653b18b4a4c02982c35526094bae02392ea838f0dd40e352d986ea4b629d7c5af07194ace29b92b2885b1564216529786f24a5a284c5550a11)) (q (ReplayFast.packedGroup 6 0x53e431d94cf2a3e548c1e19520aa4719741e18d2caa3f1a2415294f90b0216242ef951f0605548668a84711a59547e1168248aa3b09bc6be551987825462a8dc015004602da3e6c4010f9954661e78d08aa2f1ea411455158bd221f2a89c4f707b5538e31a85e71abf1834686cdab10a10c0ea7183b529c60c0c6af83cf1a1954461da8d0ca9c7538c69194e30606357c1db8e0caa1f01e41ec550d8bd2179c6e294ed1c2d542ea858037006234faa85cd09007a33d2a84c0110719537601f94dd19f1541e2c7825caa0b036406d8d87299e3652a81c07700f23704a768decaa0309b415654ff8b0e187aa7ec34d0c3d17663a985d8a9f700d468454f986b60d74a7bc0eb054153d69678152a9e71b9c32f4087810e0972a78c077014153be6d58798a9db0d6ca75c60301260972a74c0350451539e3d1884b0c19524ea498880a9cb17a43cd54e3848a0c0aa70c5f107b1537e58c94d9a9b22f72a6ec03500663572a6cc2db05be30b2a59c0d91b7252ae9d688009b73166c6dc54978eb21e926dec5510186076a6ddca2105ba28926dcc63f0fa936d62d48e549b63354c6a183bd19e936be40687a69b071d6c3d34d5f86ba34de2e880630481340600d82408f9b17dc98e43038606357c6808daf1a6e01249628d011b5e34dc3e687250e3e16bc2d88db91b761bec31a8dbd191134de6c194971a0236bc3e68db5296636ec20383f91a6e36c403c94d90f4e1dc405281a3295553661118d82a96734046d78d83296634dc1fd8db11b7a53562d28227261e4b326dec7cd1b6a1b8c6de54b3a966360c3e68db527621e8c425887d1b7952e600d80b6a5ef4bdc1c14dab8f52089a3e6c7cd1a0236ba3e6c3031abe01243e68dbb297236ac6dc86352966071c2cb8d8329a71834a63c851297f1ea411254b98606357c6c18d011b5e01243e683f7080a36ec6d88d370b4a52cc01d93b100f252863cf87a70f464b1c3b8884b07b2028421c860c9a030f0c6804db3a79a36b6a0381a69b5716bc0e34ce980f22f263d3877101490c0e1818dbd091236bc67485b11b7652cc2438db517921e9c3b894d31b721e8c4258d830b524bc26d4c4ff263933a61818dbd091236bc1c383031b7a12246d78d01090e36d49748d3717921e9c3b88ce89b4f02042f883da99d30fdc6d88c0f80f24c225d3c07901490c0ea6a8d83007e2f243cf87a70f4a1f1c3be88530212041c5d38dbd060607eca63865f0cba0cd439c82e11b5a0d946d587eb05461f4c6d4946305192ffe1978335181d2e9e6c18ba71b6a165c2d585a51b5e52846dd4ba79b0600fc6de85a9044e36f4a638d8329aa00fc3d387a50efa214c0848881174d2f26a458d82974f52fc6dd47d58d1e120432e47d1844e1e8c42592f08607360c3e88db90b3e0c0c01f82270f46212c3ea8dbb29664bc23ead4ab1b7a0cb46c187d11b72167c181803f044e1e9442987a70efa03e4a6382b1299e36cc9738475033a21fc69b826f1b750c0e6c187d11b72167c6af94d905b20aa41528dad1b7a36a417b82250f4a1f8ca6e868f0faa0c041818da68fab0d6c1ae8bc915ee0cdca31811f03ee1a2e3ea878702a50c0e6af94d91b7a1f446dc94dd0d1a1a2c6c1859f044a1e8c42582a51b520aa46d68ce90e4a1c7c1a8824b04c636ec37e8bff29661b945d383032972182aa6ecd830fa236e42cf82250f4a214c3d387711abe536417c8dbd298e0a946d482a91b5a0d6c5fe865b06020ccc3728da71b7617e4134825d1a6e01c401d80a4a9b71e945c8c8530cb52b765c882df15b953663e88248a9af1dec3d2948aa97f067c0d094d68fa3360c3e885a91b791f466de8d83297e00fc11387a510a61e9c3be94d5298e1f446da84871102197c0848dbb0dce067ca6bcdad04e234da3e8d4c71b0652fc01f82270f4a214c3d387f50ee21df49768daf29a61f4432f54c78c7e531c6d454d38b5e534c97483f71a6e36c403c93091a011f46a5f94d506ba1f445e754d581b603646d994cf1b51534e2448daf29a316bc1c347d19b0600fc2ea865d020e1ccc3e881491a01533e1ad835d299b03dc32782a0a99717dc30f54c786b60d7431d863d054203dc6d954bf9abe52fca63826b1a6d531e6af94bf299636eca598d831b7a16a41538da9065a4ec4a6387a30dc6212c30694cd04be369aa66d3b10f4e1dc43cf87b500764cd49af8077296a0c2431280a103f221d40d3878f0f85532e13694bf9b060d6c1ae8dad297e36a415280eb1b5636f415085a90c76532ca6882270f4a214ca6694cf0cb95346a4b8d82a9970d6c1ae80eb0542193c6d994cb1b79533e1ad835d0caa2fdc5e7833305be2d740888b02a99b0d6c1ae80eb0542193c6d9863b1b0636f42d4865f299711c46d794c980924ebaa63d4b32776360aa59c5e92966369a5ffcdbb1b5a1c941ad871f1b7a1bf43728bfea98b088ca56d4ad0141530e20392c4a983000400182550f6e0a3aa5fc283297b091c15654bb98a20b7c5ea54b98c4a09f43e28844a96f041c9d6865ca96b01dc05254b386b617842f3825d012636c2a58c301295f17a49af54ad8eda1e8aa55c26d1b5952a60cf8108a94f1834a52c5750bb1528e2d894a188060e1aa4fc03f020e4b7696e8226a93b12749ba549b893a52662e283a8a92f00d46805495844e1974a49c8530f4951be265946ea923) (ReplayFast.packedGroup 6 0x67497354a58d8e1422972c19d25b9474e3d48836a0ab067c973877b0dc31e9441b44fb8c060fca1cac0470092004c008837d0afa165c2bf85b1070a16bc1ca905508de11a423a84fb0dc23d1c9728e7727621e8c42591d30af24bc28e9d3b10f46212c3cf880701b6124479483f309ea114c24783a9224b0ed478f4e5385f213ca370c01100264154237846908ea0f3c27d4665819e029a27dc57f0b2e15f494990f91fba13ec7a2466380f2028227dd3b10f4a1f8c3d3877d0f3e085406d802f06e613ec892805101c21d3c03b807322e2395c729802f0026097417f825f241a067419b8101067608040a081470dc2076c3f6836889f700449d887a50fb21e9c3be879f100e085406d802f06e6090415a824323a6051c171810105ce07ec39f819d032a0d9c3f587ed10ce1f9434b870b0cce198c33284530f36179c27d50558afe529483a90771fe23a3c7af93b10f3e1e9c3b88c0f20b60fcc27a8f5f100e18f42be905481c30dcc07080750e9d4156984800b20aa114aa52c3cf1d2239e47498e5d27621e8c3d0884b0ea618d42cb860f0c1a1954a524e7d8a82151c6f3c1850a2136be279867909d52e9e39f93028f974b1c42484918bce4bc21cac02f00261f2c1ca83cf092121fe2dc8051046d0f6603c85e707b112462bf85971d2239e47498e5d0c7a4ec43cf87a70f4a201c3b888530cbe197443f86d70dc61a447408e8d1cfe0a8c73e8de709ea0fcc2a28e8703262e9a1cac57f0b2e15f40178013002236bc1e783951d5a18d463543958c7a036c1b98215072a39d4248844f08a2123c27a83a907e639a473585b70bce13dc2bd8e7110a61dec32f92e70dae1f560c98544872b0e54248d517101d0e563ea863d01b6113c228848f09ea0ea41f98f1d1e4e124403c8f39072a55623eac63d01b655549d8879f0f4e1e94403877d10a61144973865f0faa220427a81930dae151479a554da5f6067442f954b8efa4b9a941c5b9287d1d863b087989b5f36bc1e78e769b5f036c2cb802f06e636bc87d82151e8e4a0c1134daf8afa00bc00883cf01b63abc9d887a70efa04240cf8f41033a3c0c0c9879f100e08541b98daf069a151427a844d091e0e541d48f1ea5071e9c3be810700ce36be3d3877d02121e7c3a7809915191f2e2be802f00225534aa587cb252643e47ee8f45276236bc06d802f00224ec43d3877d020e04240a3819d23a64834941848f089e19141519194a5070ea41db925c8f97036c2cb802f0c7a1f2c94490ef042a36ac41b84510f4e1e9427a877d10a64b9c32f888103261b5c2a292828f9700bc008863d01b6165c2be95570f9639cc6d5844f091e0ea41db8fbe9b5736ac4075559842a18f406d83730e9e003c3bc8859101e5546083865d089e04fcaa85557aaaa3aac0678a8caaab18f406d821510de20dc09f879f0f4a201c429844f0cba5546247868909dd553683a90771fe23a3c7af954d20ab123c1d483b720a9553631e93b10f3e1e9c4038771089e002c984554baa9a0ea424795552a963d0caa89292aaab3f74739955182925542aa5c0db2aaa0524aa5555581b6554487c9553a6964ec2aa8c0db0c7a113c407954f8efe041aaa6d54d21b6497478d814910dd553606d84910776552e7a28eab0c7a08542278daf106d5526390871b0df951663429458a58701e42f392c307b1551e01d80351ccd54fe12b818b064554f6071828f2a7e089aa60d4c10ae608943cf87b50f8e54f2a60c28b29821f243d28222aa8b089c11c9543a57e1e82a9ec28b051215e40058254aa671cfc1b2952f0d3134c6a998d312a7955062d4863f044e0a34a9fc7c70f3d54f61358d3e9a6354cc6b2826b1a624bdc2448d58aa774f343b187e6a81307eca0452dda5ba04226f3c0e31bcd54e62d595378086089a6f3c64508a1341e6f383c91a0d54d66de8840aa67021c158553180160a3a97bc5ab25ed54be3f7886c9acb35946c64da987fe36a2a96c28f0f9e1e62a93c73f0d3221b43f78368aa3f1cfc1b4551984d60ab26cac5e90c2135961e18cfc97ef12741d448898aee0a32043c889010e368a42dc33317ed021e4448d352a322224a678d951aca34d46c6808729f2547c6ae4087aa32163c0438d850bd2533c6ca84710c7a549c6ae82a71b161b9432f885b10964cdaa93d4cf1b2a547e238863d2a3e217c32f86e504d6362aa8fc7f525d954661378da09c631eac11b4d65911235942d38d8c9acb368c444c8890b5616a47004889aa3e549c6b28d592a4e547ca8c8d651a62533c6a3847301b6339c021863d044e22243d387a50efa214ca964d659aca533c97b8473091238c2a8ec34b05654bde02192f69aff16242c085de9acb533c6b7804304d6359411387a510a635fc238863d10fe5472a96c1070cba0d74a95c2df05c22f3aa93d51f1a7e549c6b44889844e18f423a80db06e60c0c10b83510f3e1e9c3d288070efa214c227845125ce041c32e865f0996199c09086b90a3e05dc0fb87330d3a222443580510fca076c3a7807b09f554a6028814700dd549e1378dfd2a4e09ac6ed5527807e533c6f882270f4a214c70092fb88ea18f497d551fa9f2163c153951f1a7e021c6e082250f46212c6ed8e0104de37f42f49336aa4b0cc432d551f8086547ca91cdab10c1548632e86890bbd2b6e16e82e115b5021e1ad8086aa3f))) (q (q (ReplayFast.packedGroup 6 0x4efe106940ea64f14cc9df52b3841e4c9a41bc215106d1fc63a287f08aab1554959559180ee17a4129558f89fe0fcaac6c3e1018a109aa19c6852865562e2e085c30e5d0b1e33482c6a49b08342b45213a4260f3c1da8f14a42749341db8f2e994f01841d24aa395460f0c1db921295473c5c1d58f0a95432a8c5508433087e329a550caa3154210c456055898be616b42ca4aa3887a10ec2178aa2ab0f14d422f558580ba07caac1d583087a10ec54a5583952610fc641558184760b5220dc0c30c52106a3b3d57b2b021d9c1da8f0eab035604abdc3c32af556063b38f04aaff0edc86d557d87560f0492e557b879e0edc90b476787820eac78d406f8ece01ba475c20102a523a647488eb0b2955e60fd82050402287a413c827101155de2a5854f19a555d630180930a7e14dc1f955738c561652a15c52d07ba50acab8c56d03ba07842878723085155be048850507e555b60fe81a6aad707f40d453f383f64fcaab4c2dd05b62cf2ab3c63f05194b7601f92dc90ab21545bb529d81b218fc94e8db8aacb00fc113556388ea1972a96c2152a5a1e6c00192f2aac3011c1c654e584321664a72555baab62e32aafc1a3014955762928cb8aab7337428c8ce0aaaf1f1c14552e583264b92aa9c2090e8a0da498c93a6aa9f16c41c6554b8b3e4c02a90c30126a5544e34b883f90ce20faa61c63d25be4b9aa50c0470b62530a9fcc7550ffa0f629f6c5b50f354f1e20185b1038d4eb63f992eca61716c4983c04907194bd6aa787f6a5cb1b5c2a152dfa75a197a95ec2d305aa0a5c8e9c23d0b29415606193f89e6b036c31e930a9a5702843b687549a334fac376486381da116a230c37b08c1217e24d83bd0d3921565bd851716e9213e369818f065120ee19a833315ed203639c86b927d9190e32186bb051d1f4603193c68f270d0c9b9439785e20b52133c77d101a041c265844e846701e4a8940598f3601dc10c87b526be094c1b988070e9e11442278127018208cc1cb93050fba01620cac28f0f6e52ba081c02f0886556413381031d5e06549a3840307ee3d1c794875f8b4a1b86113819980f2179ca50419582063abc13380db2ab200bc0ca86e11e51065603c8103005e099c75781950ae615e4aac875f033e3d0420181991e8d1d7e03c802f04ce036c3af41958206099c06d802f0fa23ca403c81951e0606743afc0a5021215ee3bd876e832b040c0ca85b6833352849d8419582061f447948d2b1a5e3abc1339559005e213c7a084031e8e16942f88079042a036c1b993b10af64cd43cf8199032a201c3a7879b1076113c09380c1072e1d7c3c9484f81b6067c27b94b508a2201c3b5483b8be21ed43a7879b0466218a3e8c1031d5e099c06d9559005e1b861fc83f71e8e3d042d292e51e061b843e5c77125e91b860cf94b50b6f097c767457ba5be4ec2081c2672ab200bc31e847502060fe4201857b042a41542d484750c7a036c2db880f10c2113c32e886f0d12123c09f84cb09de3cd22dbc21523a515ee06d8ea31d5201e40cf84f708a2203c40487730ffa209c04f83d7086e14aa081c26708ea18f406d955906e6040c2da85b71d5a1684370844f1012202c40387fd10b2220475483f71d46179c1ec857b0832085c75085d11d291b8623a863d01b600bc008848f0dc2216442f92c70efa4b9c0cf8ea907ee1f2a370c48f0b4200bc00888810dc23aa43bc83f7258e1f2e75183d9082e10641d28ea08dc3123c32e81070d12132c09f87d08b6f16d423a863d01b600bc1b982150b5216dcaaa93b12aa61e7c3d387a5100e1e6c3be8853089e11442f185e70bca4b9c440865f0cba153c42a86dd0996199c3f28d19108116de2d48215005e16dc370410384ce00bc0818ead0b5216dc3d282268b6f11d431e80db10a61dec405865d020e113c34484cb027e123c2778f388207099c23a863d01b6556401785a10b6e040caaa93b12aa61e7c3d287a3100e214c425844f110219742658f371e6a0fdc2488f22820716dc755802f0b42099caac80110c6a1f2c1fb8ea9033e1b8c0818659909a183a081c4750c7a036c429877b1016040c32c844f027e1a24347848f0fa313bc75347cb8b423a8c42787cb07b116de2d082672ab200bc00885b710761f4475483f71d4601e442783d910064b1c3b98849014210fc30647d18fa221f2427c41708320e9c750483b805e099c2db85e91d2e1684aa6825f1d391f460cf954b109d16de2d084750c7a0e549d887a510a65482133d559009200bc00883731cf23a4c10a85a90c7a16dc747826708060fdc7488e870fa21d441ec841708320e9c74247d18bce16d42e2883b1d0a1ff420c83d884cf01247498e792ab2011c0178e8d08da099c74886e30fa217a473d825f0e064e2c0e28b7a8fa316a4686887c84cf0124746846d0c7a39e42d48215008e00bc008837307f23a1c03c84f7260e099c1ed87ff257a202c3cb844b0b6a123c1d483931d0916de0248e930c7a39e42d482152ab2011c017801106e61f4474883f908063a1c746807909ee11b4983826707b61ff4404883b089616d42db848f07523a12133c5f104ce39ea983d38b2aad1f460248e932ab2012473c863d0b52085401783730c6a1f4498385e71d0e0fdc74693138dc64c4a3e8c5a90aea1f42aacc395070d4c1e98392f0aaaf16a45e48226aa2f) (ReplayFast.packedGroup 6 0x193cb3b54c580ee5312b4ac03f1d055a4e2d28226ad23168c0b7568f9e02482c1e491e2acb705d4a04563789d24d3ab10c3c1076a46a2adcc20105c25a1aab4d5b92c6e596a5f7c0f508b52bc6ab48bef05c22bc25c7d621171d58f68308471208d51760bb85192ad92cf6a2e963d1656134c59e56878e860da2b2dd687160d2bb616e82e115d95886b2d82e12c415a365f682db16755a2e0758116ad130f0c8a55139a2720f0c75e5687899e2c0a42bc3dd084d18e63a1863910ae4e22b3dc01700520884b3d52bd85d6584495e51d385d6584409d95d30e0e474ab42c3cf1cdd2d56b428331066a2d52b42cc1b065e2e22b2cc6bb02ea4f669ec86ee983f0a841584befaad22fba5c7d65911ed2d665c78331066a2d625c7cb8f065e307aaf2d5e505655a0e51d8a88aca70ec47d9472b8e5a1cac2fe825d2ca6022c0f953f18caa133c2909320a72f015c11c4a718a4e4e5a51ec0f902a528ee51d8a3d066629c2958d2b127e1313e39f8c4eac5758ac6174a3b86620cd451d568189c605a2b3fc20103ee28f2b3ec33f065159ee08b82aaacf318642ca567781ee117ab3ac52f0df559ce77883b1236959c60889376acdf03e415755e5867e5792b36c34b02220acab1fc7230e4e0cfc149963f064d59ae33482dd24a159a632a91b49b770d2c1564a6d94da36ec17082df14c529b65438a3505b629b2b33c1dd0ad959961ce8064acc708342b7563d89be58f2b30cea7076e435ab2fc017004a02daa5cc011297159761a5810f037957c639187272be1596eb1082dd11b5313e3998c4eacb3269c16d8962a82b1494a0a5657867e0a4ca9f5655852e0ab2b29c08f2c9556be27986b497f31cfc1b24b5f96be2fe41998c4e81db03b408b54bb8e7a1cfc62552518e7e56ba579caf305ba2c225f8cbf129753c5e92883cf076a3c5a928cf37076e4942b28d54728cd593e0cf8158ac2b153cb0a564dac9a0f141e88ef2ac9b47841e38efeab7f47fc8ee83c91df52cd659a84c909be135465b4b35ab7e2cbc25d8b34ac9717f412e545f8b920e8a5fdcc5316c20ccc5fd5457a8ae517ab24c5ad2c09305e0bb8175182d590e39687230e561c74b215647a4aa0ec491c4085810a020c0f9564580ba0e9ab21d3790481587695a961d005959064d58991132e264c482896b0e6619542a886672c1d1e4e14987932c7f0794169563d89b61354661563b879239bab1cc023022d58de26e84d7187958a616f9628ac6b087c11089992b6e25a2b19d6111291217e170885eac471c8c39384552c4558c61709630a5634ac4a46563189ae5862b17c11905ad58b61bd947d141153d6a7a869cac57147c61356298e6607dc26b80ff2c4f1954af656258e461c7437e84090dfd588e14d8650ac43237c16f894aac3f0bdc0b5561d821a059234fc2ed0d3d586e0fd833510e254bcb0053e38b12163c317485f8242199c26f82010e7e0cd443893e30fd6205c433885eab8b07dcae28364ac3303fc10083350a4e21c4ae2c7eb0fda1e143c795c4abdb047c33495ecac2f077c25856158cce5242b09c293064d584610e822105a15716ae28152ac1f524435d83332c1b21cc376560b8a9e4d3435c9609903e210ab03c527284b51441998175284958162e085deaae718b4ab9560385360c9ab00c7330caa1a62967d2cf11d5029e2eb80a6abff011408b55fd8e3a1c9c17c86acabf712c42568139074d57e61bd83770959190e321865eabef08841bd864f0b291c1e14b82d2814f0b74053469f852e4f7234dc69f0e0e1a6aafac71d0e4e0bec35655f38caa1bb2af8c51103ca12d29ecd3d9034d0c4635d8310a82b5054a46557daafa49041da921aabdf0bacaf555eda9ea1a62af5c2930ff557a609d82d6abcf04a424c53558a1e4d52af2c2a1055d2fc617082db17e1578e1498792abc3079416b55df823e0b1a9aad37b26a9577608f8152a6bb14bc28752a5a6ba4a92aedc0430705576633482df0d39508ea118152abaf1ba437291d0abab063c0c3845eaba704ec16a4e319c621e7aae8c035007639d2ae7cf43247e0ec492d55cd83be15baae5c1fb2b930cd443855c7903e1fa20e5c03b0f9653c20acc03b0f96028a0aac15903960552ae2c1d1034d200606c8800ab87122497b55c1998e30fc16e8be6ab7f131c2698b26a7c708049f155bd880a0e22addd5bb079a0efc74f55bb9d4e0f0c86655abab562d0466384d119bd56e65858c4d09a23102adbc18f065556d675395b3879e43baad8d52f06c94b4633492d1280556be1b295adaa5e1a72ad5d5ab1676133c59655ab89ba135c66052a59e6e4a9478555a980c212941d4545d89b65172ad3c669023e4c0aad1d0a72b463a6aad2ceaf07624372ad1c3b1215156860198e9eab3f0ef41e49218a6334e9c98c87f0814f19a434e40a3814e0004051483f907e1a72acec3012325566e31f80d9051d5666084800b0149565e06c95668e0b0874382406f806a01baa61c4752985534e2d294d2aa7b1914a9e44918b4a1242aa6c5a12a9919960188664a5e31664978547183fa51c2a01c1ff28054b5626192d4ab131704ac455178072545aacac03d0705564e2d192ccab0316642484dbd86b236f2a32c51928c94d3628e934c910b152c4425547826e56021cbc12f072d51de0219546a8a30ccca3b540f841a51429e6c1fb2799)) (q (ReplayFast.packedGroup 6 0xe56119844d0b5e16c41ca8e5109230f3c69443958b5e12441ca83999c760f346924395892216bc2c08399105638ac1ca838890570e2400a8d2526e20edc3fcc49d1c1d0e662d784911b3e16042cb85510a9e2fdc1fd83f71aaa391c01d85290dc638ac9d8879f0f4e1e8c3fc87711056212c6ad86110c1e121c2ba843f1af60284a4e80050732383a5fbce19101e200c96387a910922fdc72386e325992fde20293b11aa912461e78bf719fe344c40792c7109212425fbc3cb079e0ed42be8e571c060e240088d0f1a3a2fdc68b4e038afa1604687933f07ba380a99fc3a31a3a127468b4e039a3a380c68b4e5b9c4e127471b4e57879e0e54294838907ee3482726c047016d390e00e81169c67033c6854e1f808a35aa226c44d046538462a78c649c07127422c43d78aa215341eb4dab8c7e0a2a6c0c2b72acd356e2a6854b1b01112e2a6854f0c7a112a226c44d1ab60f0c1e08d249ab711346fd8869879e342a226c869089a209e6f583b71a1514a62a6854f0c7a11b42948827089514a62a6854b0dc611b4294444d90d2363c2cb8d5b1be6380c6b58475089a00fc6d54e0390d2356c6f985ad1bfe363c2cb8d0b006a38446a08e0325e618f42a6854f258e201c407844b1bde11b46fb81b907fe52e2708c0350c7a15342a780cf27621e7c3d388070ee2114c00580a09c0700d431e8597008a4bcc2c285830a9a153c9638807101e114c6f780d5011200b26adc8691ab637d41e68d0a9b4b10fc97e4d5b8b0215f46d2486987860efc1d58d5b1a3a16042be8cff1a1e010c4348d171b4b12741d48d2f803a4dc2434c54d0a9e11c431e8d2f10d1360637185289ab716b46944d2fa67e112a407c5510a9a179c1ea43d780f20f5a404c55f09c25c3a119c2331c060f0c6974233ae7e36042a88d2f079e0edc1e680331cae384472185af0b8a0e3400880470752356c24e80cf1c6608cc226846f29a2393420183f71cb64b6c70f4233ae7e36042d7838d1b4a011c6ad880f10121ea43fe93b129a2396cab2840307f215c472682331c3d11362a6854f01b61132ba1c3f72dd95d062c0838cae7f34bc1e783c31cae5324701573d80a210fc037573b8c8a0a32aabc5e707b5530615b822329821e7c2bc9556ae730d7433d872ea5a3137c96855d989be576227dc09309f55cc60319730ae6f083c2b457358cf21ab2b99cc6b087e2a3294fd29f0481525ea4b8226a987067ca6157318ba20e9ab97c68109655cb622184f8ae571f8418a54958b525252323c64b0c8e1cba865c46d21955ca623890e4a8bb4c74368860306514d0e06193429baf0cd4a2e4dd59bae37540f957278b5a177a33ac6770cea1652a01c20505b6504ca014153a826054ab92c6fd2cf31854b3c42f58cf60bd4a3d57238cce132c34e572185ea4f4aa37c1ed08554b6e33192db07b11a6609086670e7e0da43f58785102e219c475946f08ea1a62a1ec1ff28791bee3a386faae3f12a403083a8ae3b19e4259571b866a5022b8cc34119595c5e02393aeae2b045405881c4ae2717dc1fa545f8746517cb88c5cd0e5d5c3eac585deace71044aa7840ca37f59cc8df570d8e96139c2b5570b88d6120c93f57098afa0e32b82c0b50a765c12b83c20506cd5c161a5811103895c0e9d885a5261e4bf2b80c12f02c95bfe8ed91f707923be2b7ed6ef08495bee2e285deadf35b6492056f78a764932b7ac4bb13d55bce28d8655270d5bc61d196ef8752017421455adab5a0da2aa2c2db2a895bb60248388a89b17fc1f653dd85e24f723dec34d0e0507263a18625039209fc0e681d3289907263de87bb0fba1f9c18a81c927115bae10784e702171d2c2b741058216000c08256e9842a01446c1cd8304455b5e2d884030c3d2d7e1988b8c96ab2d545af5621ac4246c41d591baaa5300cca9452fb8b424beaaa6c0392a994b5628a92d4ad7f095cb6b56b58b565afab48c1b92d6959fe3039690989f1cf462755df83fe59faa5dc73b29754d76363935c8e0f19fc38355d385be577a34fc67f0d3d511634295d286930d24a2247518b4a1d42aaac4752aa9099e06d8266adcf1be415954c580765312b72cc2b180e0cbc5b356e393ee280422289e8adc317ec1f656df811e0c6c07981908b83170431756dd910e3ff423f846520cd4d461e091e882af055c9a88360adb711d47d856d9a4fe11cc83b56d7831659f2b5bd6d72d6e3fd2b6bc47109123faab6ac4d3098e32d2b26c0ff2b8956feb2695beada7120c1c154e181025382b68c46908f649ea830c48108f2119c83056cf860254f2b66c48308d63ccab65d0e51fde11d487a56c98b4e43e2b63c05100a64212b62d01b205611c481056c385665a2c15656c18b3e4a4ab5fc5a30b3a43dab5ec59f0b4a16ac91f56bbad76122423991c6ad7746d423a91aaad735ae47418e8908e23a4ab5cd6b9091211cc79956b99e2611d478456b788e643aab5ac04501d95ace42996b18c7a197ab57d0cb1fce11d486a56ad80a201bab55c4f309d204c425a565b865e596ab54c9b92d4f10ec4de56a5a0920f0c7475689ad123afc1e08ecaad130f3cb4456a3ad463bfc1e08ef2ad470f3c1e191e0ad434a241e78f38ad3f16942cc90ee9fdb3fb40a390aaa64710749915045a08a051c8d6569da56a05b2b4dc46508fa3ccab4cc5e727755a5e31e865aacef) (q (ReplayFast.packedGroup 6 0x37cc236844b100e21641388ddd1b1e209e2d4846d0dce5ac23f9c4010a9e2a3c21f8c748e271b1c1a686fe8cb30f0c5ba4401880219641ee854f0aa22a7421f8c9a8a0f0b845944401880219641ee850709c22a92283c713080219641ee83e307060e5411985510a92152c4e78ca90d4a32443f98cf10a0e389c23884751bee53246bb450786f2141a3f9c5510a9619641ee84011952324438986a5139e0f8c1bc839504661524241846d090e209c6758df30a0f141c22a8ca48e27100432c83dd07060f5c1ca8233186e154427087ff1929100632c83dd070612dc1eb8395046615443898e47186e138c3ff8c31163a10043f94c378aa2152c3ff8c90964b12242438df68e2719641ee8aa10d1219641ee8383096e0f5c1ca82330e2615442a481cf09c62f444d88c9718622c7417092510dce091c6ec49b18a920e543448bd107ae08cc2a88655164a30dc1708b7516520edc4d84b258aa215245928bd1a81a1d2436381e32e1d19661c184b707ae15341f686591816138c4058bd1145e10fc59b4bd18a9a2f4461dccdb087e2af25f1c39b0bbd2f461bc83d7072a15442a68be316ea0b7c1708c3517a20f7c601c68523a52f8e1eb82330a9a0edc03689b116520b845404b298e26073c0ec870929e926c624384751cb6382a405c4e3096e1c4c2a681cf0e1232f45948c3b05c256b23f9ce2b05c212745ba83b71c1d10061eb82330a52112c728880b07f210043f98dfb1aaa169caca486b8e26073c38482e10d3a54bcb43465987da15342a584e10cb22ae2413d4c919f635c41db849d1ad91ffe7238483090e1e1e6fd93071af519662a583ed0a9a138421f8cd687db15342a78ccb0a9a153c3c343838a9a153c1c183ed0cb2332c3c3c43f156919662a8854f0a9614b41ee8c9887db0e0c2a6854f09220fb463844918a9e152c63943ed8a0613fc1f683830a260e54119855f0a5e14c41bc85510a92153c62c89b118ca31e45b283e70caa31dc33a96eb162603fc2489573085607c43974491839e153c32882830536509460143ed870615342a7854b18e631c4282850307060f5c1ca85490ac2157c1c383ed083e107424895a903e632ac67544918a9217142e68cf30e5d0fb62a483a328be1714679438387ae0e542a685490a96124432c83830ffe209c1f683f3002602349628dfb19d621ac21587870ac231ea435c54d0a92152c38e87232e1e138463d482787ee0e0c32c854d0a9620241eb8dfb072a13842ef85c5104d1ffe1c1865909220f5c1ca81e701220fcc1fa83f71bf6302c2708783ac0a177c2e2842a8707196424883d7072a21ac1c181e701220fd465c84e107561e0c21596051c1d1e0e119865919721384248886b070602441f983c307ea0f5c1ca849d07362f8c3c185df0ffd32e632c8c0b8a9a152c4044be388e2345a5bac713039e076438492d290d719642a6854b0ac2202666b843f15710e0e1c1849d07560f0c68743838cb21244119854d07060fb4404847118cd20262a48ced0f0e0eac70343838706196424883d7072a08cc2a685490a960ffc3c184711c5633b46a488091a2e033c55c480986f2138c270853b10d232841fa88290f0e12d40f6960508551e1e252841f03e51e0e07c8513096e1c4c2a681d5039e0764384854b1972138c270853b0a722ca465e8b75197e0f0c0a887830f0e1e2c43581a72bb21a741998be305b257ac60543838466169c32c849110120ffc67284710896202c3f992ed070600f46994ce58786345a404c54d263a0fcc04688091ae2122463348098b4e11c4225880b0fe656542a48ce703e612941d58d448fff0f5c1198e2b1af611c4225880b275919661eb8503101219642af84e10ffe0e542a4970f19570f0c67247ff8786349232cc65907d208cc1ca83d70922202465584ff0ffe12242388d710a964c346a4933d1a2d1ffe1ca8491101208cc1eb8cab0ffd1966119839507ae124440486591957140c27f83790aa215242a583fd0a5a14cc1ee89cf192232ac24484710caa38ac7178ced1ae232a441486e50d4a3784ac582a70ca21652404c50309fe12441bc83d7072a08cc2a885490a9620241fb83fd0a5a14cc1ee8dfb19d637cc6ff89cf192232ac23a86e5105219546b58ddd19520a9c3528651194b562c2ca48098a060f5c1ca8549070e37ec67588092b05328600b8029022d21a600996389053170c33e85948fff152c6344491846612441f183e70cb315442a58c5d0a5e138462b852b98c619546304491846614ac2fd85ff0b0e0e541c384908a5715442a6854b07be32842708539191e127e6518655194912461eb8395046615342a484910abe13842ef8cf31bf61cbc24f8c6708e238aa248c54d0a9631ea226c49d09fe563c2c7845887af113424883d70466166c1ca92e9070e0e341fb802f009214ac1e78d1319f633fc0cc8836892311343ff83cf072a08cc24884872971124611983d70c6a1b8c6ad88290cb10f5e1e083d710d111361e0886887af1134248840708060fe41ca83d704661ffc24383cf29711ffe1e78d2087af0e541eb852b879e33da1ebc52b07ae0f3c689452b8ffe20a41e78d210a9a152c295819f29734c1c67d4e57aae610942158089018e00b270cc74b0acd380e19a93ee9b3f35dc2408e3697ef11e42438d74905700ec416444d872a0f041e783871a15) (ReplayFast.packedGroup 6 0x7b42568563072a08cc3c3839b0852177c1fb85488707054c2a8854d0e361c9c2b781e1070610a4647438382a6112c38d856f03be12bc1bb85672cc61a0433c867d0ac60e54119854d0f0e15144ee83828ac7054c2a687490ace14e42b147098caa32c2367c7e92799141e2a8854d0d9e077c0f0820f041a12ccb8e87270856323c61a8ca316422dbc07f84d70a0d1b3e085856f0e361c743a484b328de1e1a2a4c15307ae1522225c54d0896158e548843f18f9152671d83bf1bf5112e60581530466153422585670e961fe2225c5631816054c2a4856f041e14e429d854d08961c2459b86cf09aa3472384c1530a9a153c21f8abf156a2a045228a2f0cf21354a3d82d92c311b3e55d806d166d158e6058539046615343f94549981614e43ff815307ae0e54119854d0a921c7438f874b0ac61e1c38480f5085610a421f845b073632ec2ef86ce8fff054c119854d03c2042c2b787f98e921fce384843f1976336c32a8cdc8f0f15442a6849f191d1c265558abd0caa2afa367c7ff1c760fdc23e8dfa87070f7c2ca41538a9a152c1c1815310111b2e715847108ea1e1a22bc425084e1c9c1f6c1ed0969054e3f9838302a60e542a7854b08ae1b2c1bd86cf0e12335450983ec8e131fcc0a9838308ae1b2c367837b072a1c24405853309225aa41f6470987061b2c2a7854b093a21aa367c54f0a9610a421281e7093a33549938c728d97054c3f9838308ae1fe42a586cb087e1b3c2998ac48d9f0e0cac146cb82a61fcc1c184570ff2152c6708533190514ae3fc854f0a9633542998c7288af0e0c2a7854b10d6054c4e0878d04660e541eb83830a561fcc4078655096e152c22b83770d9e1b2c00b8a0f12fa0e3427288ef13721c2429a89168d9f0e541c1852b0fe608cc32a83d702a6203c28989c10f1a115c1bb84a30e46379c367843f139d1b3e39181cf0a96337c5058c19170e1394ab986cf1675273e39181cf0a962b0c4638a4714ee1394ab98a310d9f194407f86ce93830e540a983830fe6152c1bd89b1093a11542129573136b231c21f8a0a9363153c2a5886b99a210fc55b480f839e153c2a593b30ffe1fe41bd880b093a1f442e289f109d213ac608971f08021a8417d97212ce2143c9be8beb16fe03e429396071bb20adc6db480b884a109c39194188ff314242858723284d1c2629387088fe70e0c550470981fe1c223c6c18f27bd1c260ea81cf03b21c2419996590f1a069a295c3830a9614a6660843f15590fb622a95728707054c2a8854f07060fb42958529191a50ac632452b8a5615442a7870f993e50ac63c45298a521d2c1f6940f2dd60e0c0a984b707ae0e5411985510a9e1c3c0ee81df03c21584287850b0ffe1c84391845d0d5210a41698b1f16da30cc5f082db2c311c3e1f685292dd61d2c1c1854f0ada14b458983830a521d2c1f6940f0ada14b4387854f16c91c3e1ca83ed0a5a0e1c289838302a612dc2a7870f066a3092387c0ff0e1e07540e781d90e1229c49ec878d8f1a1e140a883c300d637bc40788031b1e1ea4b4943ed87060fb2295c7490fe514a61c182330a9e14a429586598a5a14bc63b8c790caa3192295c54d0a9e3334638853919621954667452987060fb40a98529285255c2294c38307ae0e5411985510a9e316464685510a9e32742a487ff0caa2f4464f438382a612dc1eb83950466138c27083830a5214ac3fc86590ffe202c24f89b11549202e5f184248cb308cc1ca83d7096e054c27184e1070614a4295854d0cb11fe6119839507ae12dc0a984e309c20e0c294852b0a9a58143ff86598a5a30ec1eb82330a9a195459c8cdd10d6312224fc5510a9a127a295c5490a7250343ff81e117a214acb0284288a5715442a68a9f19462c8461a806d05c22dd2294c4e102a60e5429487490a56581432c87f38a5e599c9ae46598aa215342a489b718b626d4212842909460e6c0f893250e5d14ae1c18395070e0f5c1198dfb08e238ac1d587f88a530e541c184e102a60f5c11985510a521c742af87ff0bbe1714212852a8a530e0c27084e302a612dc1eb8395046615442a681cf0a52503c32c8c61163227044e18b69191603fc29386cb0e4e1c8cab9962308aa194460486cf85065092365c425085212741cd81e70802144232cc5510a9219544e38b1b18c62dac07f8b2905be2f7c1ae813b0d0a4af4367862b0e5d14a663f86551901115eaf8842488972aac21f8cba88031b2c3678594870713841eb855110160e0c64a942b18d90e0e1eb84b709c6138440585512e6650ac6188b1d05c22dd40368a9a82a712dc1c184010fe6112c27184e108ae0e541c382332e662c940a9854d162a2c6432a8b1b0e921c4a0a9c37907ae0e542a8854d039e0764384852918fe318461689c107ce20a40a982db23a62f72294c3790aa2153459482df05c230846138bcd07ce300a22bc395070e0f5c11987ff1bf6308c6368b1105c21962225c401072a0e1c1ca83790fe610041c182330896115c2a58401070608cc63484831a9e4cf469044578aa2152c62e854d18f626e4294849d08ae11546348e57164a120c0228d768a53152c63484710906389a225c7f308020e0c1bc8395046637dc4e78d41153a37cc22585291bfd2a762a8854b18ba153463d89b9093a115c22a8c691cae2c9470f49cf8802152c7198a928897))))) (q (q (q (ReplayFast.packedGroup 6 0x2402a86410f3100362bb85bd051a210406e81da800f0d741a8830319d636340708ddb04be09ac136834b069a370469f8dfd2a0617a49d887a31096380400680071ba6091c9788df8800f17a49d8879f0f6a09543d1884b0f4a1f643d387710f8e4cd413a82770b4a00ec003400d9c0236340708ddb04d634fc1368dfd27621e7c2d2825f1b8217a401d95030606085c1ad835d1b9253341538abd1be235a41b9863d08ea5ba402c40078bd20c24185863f056e0a34006800701ba4a5411b809d03f607dc171409d813a08145a7423783b61fb4420823717ae4e2430542378e721ccc17240e19b1a0d6c0708dc129d6098c1308ded1bfa34fc2f385a527761b9470040e19c020cb412580e106023724043809704e6363401d835d06b653346f885a9105a18f43d387a50efa214c3ec95171ad20a94a7c8dd30b1208dc12886890d225c9c6fc4251aa4a0b9211bcd8d01c20c046e4808706ba0d6ca668df1007620b4181879f0f561ed431e85a906e6540c10b82370f3608c41294237860615d4127823700a23422070cd8d06b60d741448dc9299a021c6f8803b01c20a942b88d691c021e9c3be951681c30d741ad82891b9253346f88d8d010e00eca818303042e33ac1a88dd304461e7c3d387a50f6a1dc43f1825104aa09dc13a85750bde2a7c11782bd057603847008af70336076c420835f0dbe0ce257bc33b013a0cdc36f820526052a7e6c6808700760c0c111879f0f5650fc684428985123634a7d857184463632144cd8d06061e7c3e382890ae2374a144c2b72982000c14445718f3e2a7c2b88af6953f1f1c3da825500162a7c1474af78f3e1f1c3da83030af217ac2f785e9051e0a2c005812301be0b0412882751c0237f41378d3f0f4a1f8c6c68ceb06060d6c1a882f705f2342458f8b1d066e0ce45fe8af703361b7cad34b1f94f201b457d4b1d8e8621040ed82012e792c563da879f27612af61ad835d299a0a9c6f880db1ad1190632093029577085c0288147290d2ad62d294e727612a7e31f8e00953b08041028a309503086403b874e8af715ec08349cf819e072a4e0c5a925e526c62d495232d6121ae06d84750c7a114240ac5b12995203e1fd8e4c901338c411347ff830a083429881c08ff3146c43b415180da05423f9c51d28351d4640f88148e1f02d420a4709887e2dca0c6c5c5074506260c681888dd7115437546cb970e10fc5234659acee4b8a2c6c6ed27d62fe21f6c3ed0855158e130884e8a93522c01f80d9269514ae16e961a8923063c3c6845d0921127e0c784918da60c9a22ac87b0fde0d9a1eac1e30ad90e6651f843f16cd0e56059840e87075a3462542338a4e507c53841cf835a045a0a9c3d502a6073c1c185670a5a0e541c38708839f054c384815307060f540e7871b04660e541c3838d0a5a00442b481df09660e641d3423387aa0e0c1ca942b070e0e540a98383039e1c6cafc823307aa1d2c2ef8548846716242c6839b08a9073e1ea83830aa2153c11981cf0e963274a158c76839f0f541c181530ace14b42a78c6507aa054c2b7820f0706159c2969663092207540e7854f184a2d945898335279a501c538449187aa054c1c185670a5e14b42a78c7884670f541c18153072a08cc2a8854f0a56158c32a849f0ace15bc29781e1193e1244214449f8466158c32a83d5070615442a787490e1d124624f84908ac715442a78c8d07060f54a158e108a571a241ea838302a608cc2a7871d0cb2159a24fc3dd258a01245fb8d9f09fe127c24084751c45127e6ba84671ae106260c4802c8923124423e847908ce37dc27f8df2892337d423884831c4613fc71b43d785f605aa1eac15307aa0f5c1d983cd1a1d0f5e70483b71a390f561ea839982a60f5c2e2839887ab152c2a883d50a9e32640a9839504660e9c00884912bf619e4654854b0aa232441c684d31c4611c46fa4491874e00440a9839508860e342b1933f078637d222ad573084a10ac1f381ed2e5e16521eac491070626c422a837b02a60e541ea849f070e0e341ee80172ae6109224fc49f1bea0eac704449f87660efc6f543d589220e0c4d8845506f60e542a5839b07aa0f741f389b90b290f564d8839b09220e0c22a837b02a60e542a8854d093e0e1c1c68017005e55cc2008595085217840f3850f080614ac1e68e151b320f5471f452b8aa215346898cff1a520f563a883d4893f158c0a986ca89230e0c24f852b07ba1242384c5630d9737d41e18d1c8ac70f341df8d0a8a57153c2a5849f0706054c119852b0ac614440f384290e4e1c7465986552aee0be435745638706153c2a5849f13e227cc1eb839504661c8c20084250b8a1b2c659449f8706054c24f85630e4e1c8c20e94830961158e2b1838303da10a41ee95828ac7054c24f839b06ee0e0c1ca84b10e4219f4283842907ce0f742ca8017258a15240a9849f07360e5425886790bbd141e0f3841f0a210e0e2a6854b0706202224fc4af095a07b4393842a88970b7c968438382a615340ea81cf03b2153c2b18383188a333c2258ccd02165bac1068b31156a2df465884d501fe01b419a936914e1112e2a7854d0ac60e0c667870904650e0e2b1844b02a60f5c1ca82330706141c3c3849f0736177c3654787821619e4b0b438387061e1c2a68c668f0f054c22584b103be15bc38e810b0ad2) (ReplayFast.packedGroup 6 0x264240fc993092a267c29281930dae00ac1ba801906ee0dec4cd8543103e265c3e688df022e03fc82983ab208d207e29281fd0e6e12e49a6940b0ab912564c789a3188a265c4c9881f13361254457481f8e9614b460e44958a3e1ae40bb854d03f224ac05d86250e6a0d641bb837906f64d34222960b1042207c63f87950f820ccc24a934108721ee49224ca58a5e323a651c4eb1b5e12d264fc37706f6152c2a7855113a223944e584e318f132761bb837b09c612ba64dc95d28b227ca64cd459129d325e45394591181325664a8a110e82285a64ac73b0e7a2832648c8ff28b22442647c37906f65292646cc8d0a4e14944f04c8d921e148448c4c7f86ea0dec412881d0f2221cc53881a726ae237c07c86551ffa139c4d34c79826212ba63bc6792bf131ce1bb837b0cd2199c4a59459132d31c614982ac98cb13344c94c638a62306a624c20f2e19311633c84e12bf130ee199948c986f14d460d4c3592d61ae43c6899a986749c49188471250d30c61bd84cd09aa134c25d88f114221f344f94c25841e15b260ed6672861306e0c2943098330ef490a4c0b89ba131460589eb0cf2276a608c37706f6047c0908bfa981712dc26295f913b5300e149809c97f7254ca2c89da97ef51249824beb8d724d343998655103a58325f1c17f021e07025f0c64b08b12f5e32a84d72bd92f469f496ed037d2e9e1059452973f0cc49f84b8f8dea1bc43974b7f87fa10a25bec5f30bea1cba5bac61b0c2e16525afc34b03892d5e5fd8b5f16ae0cd460e4b5f865e2d7a5b9c1b924992dbe1a582b096db03dc9714b6b811602343024b65ad7a5ad4869859921a12d3e877869121e12ce68d5846723692cde33c84b0962b083c2b74af78c7e0a3a4c4d0af0d1e42ca234c0a910d1099e2348266905b0c04a9882548fab55641c447cd826219e427284b08bdf1a14af445eb89fe59da2ddc6e50cb5168e2e882430ff60902281c5ff0a060fca2c2c4ff08bd0e3e17682aa86a319ecb904271865e4e520cdc175066606a2004c2711b96533c71080091c6a066c6f18d971c82209c2d494bf10c100261388dcb299e38840f781f103c607a472080091bc60a9c1518d971ae637542d4847501b6527c0a38d1a801339041388dcb299e38840048007071e168c71e86e506a235cc2c28d9686a353e42c083508b0b18f423a85848b470e3c00494a1000d0e3e72082711b96533c7108009000e352c1c78e3d278e35cc01c95170ef61e944168d96871f39041388dcb299e388400480070dca1684aa68d73009253e46cb8581071e5a6470945858b5200fca4b42719b2e066c14182710b460ac46f18dc306020024003837506061c941ad871f278e38f413992e925d616942f4857d0b0a16bcb928e411c7218fc37285b9131254b22d1c5a3006a346a2d1ce3503c61c7c2b5819b1bc609c46e183010e4a0d6c72086ff0c7e20b42d486e70f4a306c42987e30cbe148c19d427184e200ec1308d4a86a310140e3427186b653ac70982631c7a179c138428b80f2557a138c19b1bc6169411387a310964cdc720419b84da38f412f8dc31b2e09ac6a593b10f4e1dc499c8d1a8013365c2d18dcb008616ac0048e3d19de0c0c1a88e410c7e09c43e68de3105a1e7c3d287b50f8e214c3f185bb0dae196c3ea863f06020a2c9af9363051e0cec19c82bf058217ac2f7827501be066c5d345bba5ee002471e85bb0fab098c6e145bb8b56010c41687a70fea16ec71a87a50fc61dc43cf87c70f6a168c6e5863f001238f4677830306a201dc180828b26be4d8c9a9828f057e0b042f585ef04ea384c06f8af707fa2cdc3ea47cd801209b471e45bb89065652138cd97001238f46a585bb04e2378a2ddc0091c7a09a46e185a31b9618fc02185ab105a0c043cf87a52a7a1ed44298e2126a6384c2fb87cd1b522cdca798e348b47533c7108e4108e24bda004c0091c81099658a94b080130d6c6cb8b4f1bc600246e194eb04ca384c1288d4a80132d3c6f18d9700862ce42448d73090638d42388e21299e372c31f85a306da0c0c10b8cef06a217a4113879f0f4e1e8c3e3879b0ee2212c2dd8b652ace36ac06f830b16d6352ca5a80090c212dae0f781e32d220aa40b64b65860607bc0f881e303d20adc1548dd4969f365c0218b3908e23884a678dcb0c7e168c303836d0606085c392835b0e3e0cb4372822b0dfa1e7c3d187c71096564c70994ed1b8617a4180828b0f3608c45cf42358f8e085c31f80d90f361d3c11a956696734bdc6cb4b3788e2120c71084ff1c69155e2ab93fa966319241504b298b02187a187c175061d2c9631e80db296d0c5e18b82a096432fc45a0432783ca0c9a58fc73902ee147ca044b1d865e4e540ba944a96271b34b01428b8c7e0c0414542518b4a094255ed6bb2d89238e4c7898d0059238647188e100592a7e0aa86e18402504a36fc0e32e7519062cf82248c1717dc1f9459d8bb617742ca4571971e263c4e189af138e253c47182010e66589a1afc21f04e50af6206971308290a26b3b82ac84a71674b64425180761b8211bc23704a231dc25f8b1884a312f426b8b12846f2c4463284cb18d903862c3857f0bbd027633d82d280b30a54167400d8e7e04849679722801300ec111879f0f6a564413a85e90b4a1e8c42587c70f561ea410b81cb25fa07e439a800d0472)) (q (ReplayFast.packedGroup 6 0x2fee333866917f510d6468837706f20dec45e92d5118210d422b88b6986318944514c0b937626fc22088b2942f4e8c24a4a1185ba4c5a48ecfb51f8e11c47ec48d1923a284450b844111a128163038a04943b10644e14a05812e103a4e1c37506ee415c238903e92c7327408b491d9386302c48e852d140a14e450e86b90a260dd41bc88d103f2258c20786071c0612524b1cc0b123a14b450281770a7228744b18513012e5c6c24a4c0b86ea0de44e1840b04de103259ccf0d1e320ebc79e4b1f80da229a4fcc3b1244127be0368f24885f10bc21d89d4924f0d541ac89268c470ddc1bd86670c4527ae21d8a1a93b70cfc14982aa927b264449e849311ee175ca8949cb85ee59b24c8c37706f6199c3348c9a92c71cd43998a1692a3153c2a689ee92570ccc9ce491186ee0dec4a894591395236e1bb837b192d19161bb837b0242047c49546238cd224aa2c1c37706f6199c3348c90898b18a4a9a44b9816a2d7a249c4b70c8a12dc25c84c511b626443118583142a124c50645838c4612dc25c84c511b626444f08583123233741ba837b191e27f4222851d245211f493d4493896e12e426288db1322188c47b89e10b060de41bd8c8d0e6a0bec24989fd131e1422249c623096e12e426288db132224f42c1891919ba0ddc1bd84452c16124c92548e98e9615aa46dc4c5097212dcb9b862312c63372311c4c119b9160e25b8583097251cc61884bb096e12e4a3984c113c1160e4f584c5197227ccb8289b2898b12e425b85930b0616442c584c511b623a44f9891128e6188a488c8db122216442c585830b2623a425c802b06ea00641bd89db022e03fc94d904708c6410a4f5c4c72de9239e19a8b1e8c8b0ddc1bd84af03be57e438d856f19cd188e4fc84d713b5130e59c847d08ca471a147c645051d12e631184b718ee12e465c8c790986134467544c39816239a25cc4b9098627aa65cc9db099e27e263bc6230ab612dc63b84c1186330c44ed44c58ab6164c2c185910b1613144ed84d111d1188e3118c3113c1275e1e5921692c7335c508493d86b224f247bc625127923c61078cd48c47188c46d84bb098e5bac4f548db899212ec4734623896e337463b8c790c46236c65e891c91b7236c47b8ccd11e123de26b8cee91b7284466788f68c470ddc25b95f90e4e0de41bd84af03da10b40f287210a22236c63c8c77032632e44b18ce5192a188c50889d7086a285a311c1f706ee0de4216835709ba27f44e88a0d142a15340bb86230d72569c061893c99cb23c4472843511e932e625b8c79005600840138019197214e44708ced135d32e625b8c7918ee339465c8cef98162782676c4b706ee0dec25781e506f257e4390851119721512675c4cf11ed339e25b8c7719ce136c26f8a1099cf12dc63c8c7719cb23c426c88f699bb276c2c985830b22162c66e84d511d1337666e89f313b6134cb7589f899bb13344ed4cdba3f611948f244c599b6278426288e699b712e425f88f0923b247429d89c299af12f44f04cd58e9215ba668cdad2e0d333e2688c0a999b133c4734cbd896e57e438d8c79197a332e0158021004e006446b853b11c132f626b89af2796243a4b1c4b72bf21c6c1bb837b2b9a12ba46dc4b706ee0dec63c8c7728b2236c4b184d712a532e625b8c7709ae13445088539138525de4bb878d13dd32c60fd8177034d32ae35c87390dd932a603c85f104a931e61bb837b18f131fea24945083d707ac3974c73856a1b7a3dbc67b05a10a3e0718301051e1edc9a94c65ad66213261ac183064530766528c9d0a724a8a5f5c215007601e49fa49ab842a16942f394ee934f1e342a249a389ee1f744db499f806a266e2d28d5e932f0dd41bb8aa2864f0a4c16882cf0e420c9a4c9c241049126463a593e4925f1894497498f8e421c64357496b8b7e4e5a4a5d06f08e649d2495c96728b227ea457c533191d125624a89ab06ea0de4457898f120b187420548af934622bc4828441133d241624a89ab0a72263a46fc4b72db912564d18495133e11044574495892a24141ba8379131e207e29d87dd816a103224ac49503f222ba24ac96b092a269c3998c35131e3074495835918e631944cf899110861f74a288283108a05d440f837906f61ddc63f8997024204a446f894b1326266c29685090e424f724c9c92b06b212544d38c730e6630d44c78c1d18ca267c4c8884512d605d440f8777132631fc17f81930dae147cb20499398ca267c63f899712d60ccc24a89a7131e50ac4cd851f17d6264a4c8c54d0aa2266ca15899092d731944cf8cab03ee237c4b58997193b04c464e496b892a269c3998c1d12560d64639837b06f225ac3c68ca9133532ae61a837b06f225ac3c6899b02ee12544d3873318e624ac1ac8c1d0a9a2114632899f103e1ddc63f89971953582c4c94c7f82320ddc1bd9459193a252c08f88de986b0de41bd86bb1869319660e8495134e1ccc639892b06b20de41bd854b03fa1494632855d105e20d4420949118693076495837706f2188431484251321207e49580bb115d125624a899f0a4a07f439b802106ea162c1bc837b1326207c3c6896b02ea0ccc35d8c1d132e12e42ae9321105e20c43ed878b28a229c4ab6828311be03e423a848927520bec8d5824112960adc7fd4c1d86f60de41bb86792be212d40f6842d085e) (ReplayFast.packedGroup 6 0x48f44d1922e8c4323441ba83790caa18822b8c55d11a20dd41bb837906f615c431186450ca61954490962d0a3a48a490a8445083222bc4fd465386ea0dec91e922f09ee2454293962c8c8b07644688375131625ec32a851b2479188e0ec88d106ea0ddc1bc837b0f1a202c4c589730caa4db22b8c1d906f20dec2b889a712dd15c6468837506f615c4917865511aa10fc50d457183b20de41bd85710a861e344bf88ab0882260a2b8c3750ae20de41bb936d11a214b43118653088a191446246539182191621f96e28c470ddc1bc837b091e115c64e891113b22434b1488e48ae315740ec88d1005600641bb837906f6195423a898b0f1a28242a1844513f6115c64e89d9022e28722aec1d911a200ac1ba801906f20dec2b8921d244a195423684751316271c2ae90410f1a282422289fb0b26258c2a145938a7627ac50a45838a6a1e344b7457186ee0de41bd857108e20eac922457186ee0de41d592488abb0dd41bc837b243e4984238926a8aab058415644eda3be11c48fa44358e421bfa0ecc8d10aaa1aec1aa837706f613b42c18c630aba26bc4db854d03b251644d987f90fca27544df41d98aba26bc2aa84ed0b06318c4db843503b22344249837506f6253c3348623136632742c996f301f215c22c9c49318c626dc4a786690c4626cc64e854d0e661aec1aa8ccb05be5804432883d125e26fa2aec4ed0aba160e27688d10aaa1ccc0ec8493121e160c24a83310b26235c17082012b6258022c9c37511a20764487849506f6164c10787b311fe0b7417b8abc8b27155424a833111a2076448786550c8a0aa42c9464586ea0ddc8f591e507623c0a2c9c02b0032045c24a855511a20764487865506ea0ddc15391bf05ba23fc9c882452af913b627681d911a2155448c8781121d13b63c88c1b09da19144f044ed8f22306c2aa88d109261f142c989df0a2e13b4329459391a215542c982ff0056009c2c8837506f20dec32a8521270e13b4150825d232245b41809209036e10323e2cc1b0aaa164c17f88d10056009c2c8837706f626bc4db88850caa4b544d9825d28b245b4150919106020d2c8f847918f2223442aa89af0f0226ea3c8c51311a2155424984ed0f222784329c9530ca612523c8c53511a215543228781892a1aec1048b9e8ca70cc416e93188c8b155446886bb13fa153450686550e6624f2311cc790ea21fe2276c37706f651644e5849309da265a2aac1d9086a23441bb837b13da24842aa945913f6271c2ae8a1525aa30dc504455d86ea0de440f4555886a07644908555183614d44e34555886a259c0ec892113da23442ae8555142918863ee89c68aab28243e2854d0aaa188c1aa89450ca620f43c0854d0aaa188c1aa84931082206463c89fb193a23e432282df287a23522aec43513d515561bc837b0d6e1b046f38a0883b31254468843503b2155450a81fd09261cf44f686210aba20bc41c87ef0f221adc1bc837b0d82282428888310f160cbc9d287f1273e23e416c80f926f91e4639e854b0c460d5441e89450ca7189450d455591a210d42aa81d90f22194c3e2c73b14351e461bc837b0d6e1b04504852d0a11194e4688355086a15540ec89ed0c42188c1bb837906f6194c4ec942b128a286c22b8951141218944a089fa8ca710d40ec8431143518861bc837b0a2614742918a090c4228520ecc19306f20dec0ec8513191a147c29389df0c4350c428484c583ba1c642b641d983b207ec24a41d9898a076464f8873139227dc46887330aaa24dc19986bb02ea0d541ba83790c522114421879110ba06a45028c3a83b3131443989f70666234439986bb0aaa05d41aa836b126e22f44f481f90176189431081d9108a583c3c887c50fc2194c0d4892b26820a04a2880770072035c12782352909131643989f711a21ccc35d855502ea0d540fb8c11126e13144e48621017622f2310c49306ee0de41bd92d713c250ac22b842512a2188498144c58aa21312439c8d110f21ccc19986bb0caa1bb443d87ef10e60b64ae5849490e70ccc32a87330d761bb443987db28a20a0c15748798d76234439983330caa1bb443c878f01f24e7c24a48af88ae27622aac4350aaa1aec4e34555886a15544e38527135d155621a88d1138e26bc39983330caa1bb443d87ef279a125221ac43506f615544578909086a22bc65284931322285c4dd4bfb869a0aca4c8c435115e26ba4a0d60910ed238639d844b8bae112a21ac941086a1d2429e8905132215b424a820f11c1280639f8a0091c3234439f8493005600840138019135e2424470851d065e2806170964c932310d448289bf086a24144c889ae93ef23441bb837b17f5264621a89050a7a24244c8849493ab1cec1bb837b125e21043338669193226ca4c8c8d10e7610d4482894102fa1b0419781fb0a2600ac0108027003222ccb838cd10fda03fc3f288e1183a1fca4a0c435136e24161ba83790a72241247bc7270969221628a89ae886b23441bb837906f6325421a89e9141a280496a89f7110a2504314845713a922161bb837b25aa27dca2c89610cd21b042a5851506aa20f44178885040e233221acc0b086a27f422088c4886b32541aa88d10a9a1b0421a899113c223dc42087e518ee274421c88c898f31114af34c7786ea0ddc1bc837b0c3a115c20589f30a2621da21ac4410869))) (q (q (ReplayFast.packedGroup 6 0x269446e854f0cce0484981444b8c8a268439a88ad05ee0be446e844b134919be45681ff05ee2372329c6b70d721aecb1a464584420ab2311c7e70f761fb41ac80bb040a21d4162c2c503b5188639c9707279a226a30fc4411339164e106853b0b15164605a898c892f0c4c24b83148b171d2c2b64577806a5ba22b8c221043a0bcc3db4523807a52d224dc221043a087c19283230e42578224bc24f25291256b2f827289270c24231c30b057e0b0498144498cc20b5a223c917065e25f21fac8ad11520cbc44d4393840a5a1a1c8c52d07e90dee198970686cb1d4443b414382860d9422488fa86cb050c1bf8925125224fc3a1822103f60cbc1a682b1055a03e416c83650fda1e3c9cf851302861c0c30e892c8287250c494844711f60cd40fd893f0442118cae487ed0f1e0dec15882ad01f20e4449d8393124a050c49c851f19610e4e494939f0a3e24b449c942b126210e4450437b9286111c47d8463067e24941bd839305ee23621c9c92903f657243f6878f066a05d41c9437b925207ecae487ed0f1e088415780f906f64e7a231c44711f6250c11082d9055a0abc19f892502ea03e4494833503f624d42938db2888f088422382d91b75111e4a18463124a1aec4948331127e1d0c110834b088e0ac408888d9126a080443887e910ba1bbc290851b127624b449c80b5277d118e110821f068a30d2224c34f125a0d7e30e80b506bd111e10f860704e602d4496439394e224d20a1c18f02850e4629281fd01f2087c15489292b921fb43c7892b1bae2494427893886ff088410f834327250dee293893486f312743e8437789be029a1bac1b901124f6a1b5cffd110e237c4a543638e7234641b1434195460cae1df83cd07663c1217ac47d08ce48a211cc47908ee118c91741d98a3a149c2918cd8829b07f40fd81f91505050e110821f0da60caa072c1fb03f222b205cc5250ddd01ae2d6861e804f009c77983bd23c1009e1d883af1dfd00660ec806b05f200640ec868906ea0ddc01391bf0c7a0edc8d490a9006e525400c837506ee46fc238802680d7124c4cb801903b20dd41bb87670d523b841d58ee280af139c17a402780320dd41bb837b236e46ac1d88ee68033076424989970032139c0138a0d087a2332013c43b004d00ae3398c78804f124c4cb81d90032139c21f88c88033006447a843f113100863a386ac803300ac1bb837b00420ad401380190b2209741b5837506f201ac12280b91d623c247828f071d7e3a7c789821700ae16fc11c863d0be216a43b040b986ee02e478f8eaf1d72050c4b540b983b21a241bb837b0b4e02e4072865d0aee18f47598f151d4a015c11c8143aa8654e2072c5a706ee0dec23883811d663c5475280570b7e551424a40b990b221843d587a92a6e3a544b58ea080d70ddc1ba876680cf1f5c3d0402b80560dd41bb82452af500ae036801903b20b6401087b70506050c0a68147056a009c2c8825d124e0dac1ba837b1156236c44588a300d6019c24a88cd01ca00ac12780b907620e4c88a90832236088c31e85a928d902e60ec868906ea0ddc1bd911d210a444c05c911e81cb153c2498341049a09d41db80e5287e19bc24d881b0fde1ddc182938881cb153c0ec868906d60dd41bb87b10f5e1eac3ad88530f3e05e4111879501ca431c86e8449088e169c32e434186ea0d044b583b10f5642444e0914e86830764344837506ee0dec8a891432126455c05cc63d08e25252015c37506ee00aa010c021092900ae87f83b12201008616d88a7087e258200cc49505b600644538021087a2572010c49505b600640ec8c4512aa2c7c1bd83790f1a2564010858b04820dd41bb8953088a3acc78a8f0900ae16fc1c0837f2a8a3a9200cc59303b20de416c8377180607b400c963f085a22da00cc59305b2076433d87931806125405c837706f6516400c82d9113e0d04638401982320dec1bc878d12a208041a9801902ee1d9440b802b092627ec4f684450722125a015c201023202f200cc02b027e00640c9811706f60de43c682ff06ee15c44ef80ff0722270c8274593886602e424a82d903b20ddc1bc8c0303da188c0ec82930f6e08b460181e5023219ec3c9837b06f21e341bb945912a208042498933139a276405e890d06820c8c125827b0f7e276c3c280f902a102f61a981772a7502e624a820105b60b640ec85930cf602e43c98620817302e41bb8379017602f431189328c4323542c980b905b20ddc1bc88a3119a30c43108623ac7e10b2310c73903b2074c1bd83790f1a030c4e6891118060a4c0f287b7139208b428d84452662208441287c10fde09f41b3824b065a0c8a2c9c9230176229a2c1c67b05a907660ec84930b0613a44cb458383b20ddc1bc837b08ae2a820ecc1d9120a26fc21f88b28ae30de41bd89768abb1484aa944998932074499841d983b227a421f88bc83b307642ae81d906ee0dec23883ab07863c522aec377085f0eac1e18f1e83b307641bc837b0ae215742c1855d0ae2234421786550b26271a217c55d0ae20dd41bb837906f64db49178623088a10bc4d68457136510be1ba837b245e15c42ae837906ee4db431184450a76188421789d08c430ddc1bc837b08ae230431089f28c470ddc1bc837b136e273429d845713fa2314310c4412dc515762b8855d06ea0de41bd8c1b0c42) (ReplayFast.packedGroup 6 0x30429e807c81870be415640c1844252f4060889b028602ec07280df0442087c03e9393018224041ac80c31206246c47e82050c4a1d0c9c487e702a61eec9a0849310e9039606f80c1111e088410f807d272624040a18359042608746e39129213e441c8bb824f0b3e09dc2dc82250f3e030c3cd89031236226c47e86bd0cda08143a1948e81bf088410f807d27260304480889b1206246c06188fd0e86050c3128205043a092416c9441060e0c140bd40c18286037c46586250182088410f807d272622a40ba83f5115a03943a182710fda1f9c3c781cd01f2069404b82730c3a22c20e6c221043e01f49c988a902ea223415582f7039a225c07f88b8839b1f6c0a183590442087410f90011ace40547fc8fe520723a04185859f00a2125c41e40c1839a050c06f88cb0c4a1754060807d0442009410f88ad01ca18e412386072cf60aac139947927b5073606f8221043e01f49c983f481bf037c21f807d0c3a26f206fc0c100fa087c38185390929030e1108029043a005c17581d48183030406f899c8183037c4d080c10442087c03e93930185037e0608221043e01f49c9844701be030c48d40df8442087c03e939301820cbc2238981018711041fa40c1839a26d4060895f08822292060c9b50182088410f807d27262604110821f00fa4e4c22088a8818326d42a7854b01be050c1ac8221043a08bc88383090182189413c89a126d61fb40ed811f0572442417b88f28183088410e822f220e037c18583090286093c4da854f0a960d6406080c305020a443e187c103b60b0c38b40c380fa030c30e898c818708740a180df0186420403e86d7004a087c13991110b4a18444248851258e1ea4a709539221a203c88540c1844208741179107050a0a1c06f830b0612050c126824f136a152c1ac874526d60aec3f687e7017603043c7883d0ce20c34888821d210216944da854f01be01f436b821325de223c24d8892861b0874840807d042618741378f790076224c69542bba6d608c69958280845f037c0a1824d049e26d42a7854b00fa1b5c1ac8221042609dc13a82310b7a427c1bb874526d61f9c117859102ea0c3430e888f107a45e433685a525dd08be9b587ed0442427c0a1822f0a9e152c03e83590426076c08f8123057645d4322861d04de3e34123803b22ee3b44a74879f11261d3a322c221213e45e42d28ed100de11044cf45bd828609d413b854b06b20c2414884628a9f08240fe890285231d143a089a0839b07344ce89171372088410e85ef13e2153c0fd821f00fa4e4c4be8175028618741398097118e02ec14887ed2e0e0d8439f82d90f6e283a148c07d02860d64110821d0f1e076c0d4811905210736110821f00fa4e4c0e681710b2216f4480889b02fa10dc4899327121516f60b88221043e01f49c9817502ee22a44bc8437264e25c22c8c221043e01f49c9896d02ea241a164c96902ea240a0e6c143059202ec4568143059202ec44d814301be0b249b587ed0f1e09d405f80c10176073424d8143017622c224dc21d21020884883807d0dae084c10f861d04e6444404b85e90b4a0694446861101b200fc4258754859301f4164861d2d4d0b2603e821f04e6025c164844b8a261c0a164c44b0592152c110821d0bde050c1ac81fd03521d8c3c581190fd20b3c9b582f1132a048446e444b8f121f9cab5936b12050a4616b85130e01037e14880df133a245c0a188c714164d04995827081bf0a4406f8377915a11044d040df81be0b2644d84411235037e03e81430442087410f832f02ea43f4894936b0fce1eec3ed83150e1a1b0435f86bd04fe02ec06080bf111a230c06f912f11620adc30e8533114a1c0416842918442087c03e939312fa22a4220898083ab0aac9c8811681bf087c84782212252087487e8213048e450475e85b90b3e00d43cb879d0eb64afc142943e80fb01f450c843f11a501f6322844b00fa081410082f7112d01f6110821f00fa1adc35c86bb064a25e44c088a9087211044b68971285625f203ec64505ee112c39c864505b20da43f3807d01be10fc175895e81bf050c110821d1196229431285ef093615c445f88a92c2a233a03ec44b0e72191416c836900fa1fac43387ed01be05ec465889705f20ddc467417b86d21f9c0a1835902a6188c41e417982a6076a06fc14306b21c5431288cb11e602ec08f81da80fb1fac3e9844b0c8a0b640a18221043e07440b8832300fa1c443128981112a0cc40bc817b05d6257c1648277211e15dc75e407d8442087c0b8832303aa074c3f387bb08961ce4322824702860d64140827f107a16f403e85910ce6199c335829101be19bc1848ed1287e550c329466f928e15c44c240df84423a7484f943f0f5a037a148c33105d6251a06fc30901be0a42329c035044516463f387bb03a6050c13f8221043e05c419188bf12ea16444fa407d8fce1eec0e9814304fe01f41408221043e05c41918653111a22a419881790612427c2bb8ed08ca7088410e85ef0fce1eec0e9814305020d6439c81d5107a087c0b88323087e257c4c088f305820cc40368ed08b230cc41848ed122ee033c31a8f8d04de45e2225c221043e22b44d0844b02e20c8c4b4817502fa240c4cc8591277e187a225c6450cde268439a81430c4a22b405d865306b2088410e844b129217bc2b882f1132a)) (q (ReplayFast.packedGroup 6 0x4aaa3d8c84f2ced1ebe0678f028bf34dfc2fc840e8f5b1c6c2b545bf8a4e16fa3cec20f02625a023cbc5ab2bb51e5602f805b03e51e4601c819f25cd1e26a22845c8f0f1e1c3c490670906410a3c4c46b08da41323c3d63d20e51e0604781f2892b0bac24a47778eee1e040a781491fc51e0674d814b1cf11dde7f68ea68d7f1694112423184621afa329c2310ca516f611885bc8ee708c45be476f84622e9a3b2c231171d1d8611892ca8eb708c4598472f84622fba388c2312e1d021611880848c8f08c432346ed84624a7a360c2312e711abe118958a8c9308c432446298462514a07ac23101e91886118937886ef08c41bb435f84620d7a30fc23125911826118872e83e708c40f945bf8e6657ca2acc2310d7e0e9a2a9c00b000602822a8c63525f915369d8803b2959131e2608cb6892f16fc3cd4449856e25aa189c2b70dbd0b5e11287a50f46214c42582c98cbe15e499b42c5a5da010497a424f833e08d65bb8b790882290a118c5530ab22a82109c4c71965076e5558521157d075662e84391905066e0cd8c7b190a146c634419b8336148428a8c80833731bc28b8c668287133c9c7411987120e1c008857d074d039629d947281af02d40e240bd8e4e1c7435740b990762b3c1988ad080ab015456f84dd1765015626784d115d100a60a38b24803f0a84151884e801f01f4007801f069a234a00fc00f0aa201f41a5833f069a007c4c3891f143205d41028143017601f41968359044208743128743272a1fb43f389c50f761f6c43a93410052281c2a693050d82076c231883d023211244b24029a8561104509401f80fa0d344d4400f80fa0cb40a18221001e22344658735115a0d2c19f889b0c4222a40fd87eb0fda1f9c3f486bb02ea1f4c3c787db10ba2c74189824d049e00a430488b1003e4d5cb2d81a701f200e415794f105f20bdc175876b119e225c452823528c5007e2a885250a3e007c46340298d76154403e832d017230ec463851f1162007ea1588c2801f007c2a8841700fa0cb41a5833f001e268448d8981040a1ce41b381750d761fb43f488350f1e217401489ff2856282c29293a72ada1bb424089e480531ce41b387e910ba1fb43f286bb0a3e239c9e293ef25c24bfc9608230801f01f42a8801f067e0d2c20b832d0286003c4808969272a11043f687e712fa1f943dd942b268225e43dc93c4801f1cd40a1862500fa154419f834b0176105c19683590442087435d8029001e08149c487ed0fce1fbc3dd887500aa244c2a6817d03b620f416281190cc20b5c47e40558286189403e832d040a4e243f387bb10ea02ec02a80bd0a4e277205ec14301760814312807d065a4e243f387bb10ea01540ba86bb0e6a088466880f9055e0bdc17c82eb11da280c4ab815303a901560ba807d065a4e243f4885d0fce1f6c3f687e50d761cd40a1862506b2153428f80bd278a20f4970805506e2125a007c735028602ec03e832d06b20884109821d1122240c164899903f2153428f80e50f1e1f940ed819b12564f1499880d70132026c11888030f9e1ea4007822300aa049436f907c846353841ec92b081cb1aec39a81430c4a0d643e187df108221d4a288661058225241759632805301f42a8801f06960cb4a15871100521fb49c4861e805301f42a8801f069650ac38881430c4a02ec196861f271208c403e8551003e0d2ca1587110d761cd40a1862501760cb41ac93890fde110448b817502a6076c16280e512b5007e0a180bb00fa0cb4014801f004a005c4de834b067e189439a890711c625b40fc939502ea1fb43f387ef0f7621d40a986bb02860d64110821d2922076c31482c5858a21123a8c76b29691c5633c86ae8e23081c0fc89168c471d2c214842503c215bc27083a88aa3188c03e89d313420d2c1a6833f123628644c086bb02ea1542314c6612c5e2532311c43f086222d22a8c8cb123607e40a186290aa201f419683590442087439c86210fda1f9c6de883d0232198431182d712bd1c1606c866a8ddf0c2c0b346bf80c2561235ec18f0da60cfcb09467584164df40de4673818e00b21a1c3430c8a5522338c0af01520c1a2dec3f90bee16c42e292c50022004c1d383a907e610742de84010e5e177c3a3822e8cdf3ce41e192348cdb1c9c38e86ac8cd708546c146538b925c421b2c3650055006600c8b748c8b0064b3c459d803216722f7c0192e49100600c84008b7b00644144189803206222d1c0192809165600c86748b2300649f0454f80325a722a5c0192579126e00c91d2892b0064b28449380325872223c0192ae50fd600c958886f70064a33437780321c121afc01926650c5e00c9324861b006495b430b80324ad2183c019257100b600c802c860b00642ca42f58bae5222161c8830dc61dbc3b9885310a2197c2bc887c857755fc75541fd84420874176939082af08040ab41eb83d207aa0bfc1fd02fd0ae6102836885231ce41bd428788f20bd2142c0630b4509e6079831684a716ac129420984122a72099c089101d0166099805884e313843c3422f87f220520eac3572b4d07362d4955482ff1cdca0a417b83ee29c2053c73f014d037e24096d0818305fcb2e407d80fa22c406f89bd00fb03041af807c81cb088410e85ef13e2046409082cf05da23ba06fc0c1043e01f406f8441137202d430e827281bf) (q (ReplayFast.packedGroup 6 0x16a4949475d9fe241dc8068f5f0eba416a4d0c47d08ce476a4cecc57151a10e46354999a1f21b8c879494d929a3ed40d08f52932f2d645b1494d8346067482341b583ca25320d7c1b5035e07ca4cac1890a212646200850c8d571ca438f86aa928718d43f040ef81de250a4c6c6e921e91e1e8f191e50dc6477a26cc4010c11121626c8787090e12122c2d58f0b1e16122ffc3f3086f17ec2ff41d5886e0752161c4870585116e27f845a886f4cb454a843718bd1cae213842503c207b4395435d86ba19ec3b9498b8afa53fa2cac6190b29261e3a386fe930b3f3c0ce90689307140c304431b86362606a8382a086f719ec1bd45f98b0e15fc2c785f883ab0754549497f89f6127ca75497d8dca4c424bdc7270e4619442234979833a206a1c8c391082925de235927492eb31a4546844118d525ce6258b87167658646704971843e03dca668257005925be51d8aa692db2d4c5bd833116b925a653f95531559259e0f181bc82ff29240bf833314f12596223842a92c714b42af93450c4125866458c2d066a2da24afcb6719120cd4615495d8b1e2ca24adc0d9129d25669019035090e47f24a6c1df0379145e2ad85168aa316642a8402988ea00a24a0c73312991a6610086988e7b16946ca42f58e760bd2006c2e10019126e342849a8d9b1b344a0464d808e56f20a1c73d02850dd61ff8374863f193418f495789fe0fdc2bf83f30046160422f4955801e00b2310c22d0c41254e0fc8cd092a300cc55d423383ee08ca4a7c37117d5253616f8bd68d3312f434c494b89ae2802006c4cb00190deeb08837a929330b4617865518450e461c8840e928f533412c95f684f30abc13c82b2861b0b4cb08830c890b11bc242922e8b1b1ccc2c64945859e0b54110867e8b2358442c8489f95e2227a4a1c0f303e5250614d83248cc7198c9ff92fe8427084c661493f85320c8a49ed64b0036590a49dd4eb16264dfa49cc307096124de2908c2e9197023c12e44d9a70e232c9cd8786898f133426c84c6926b0c1c24e80648aaf155c304493381220fba498d0bd25ee4772497c1fb06d124b60878115005924a677d83cf23fd249e244847523b52496089810d0059248e1db90c692430efc1d991a88c430c0c310491f8ca61bda48dc0492ce524661b889aa922f079404a830c863f0c7c07982a0922b22940f94913856251541504911823e055a487c61f022d243614993dc8d034a941df83b313ad174e34085d2921740348b8848722d1145628a8b84921324241e783c32361242677083c11dd9241e1e78ea0920b0ed41db8eaa9207240c92d83cf1e39240e1da83b71e8500a6019802892033c447a384711e6123fe47f83c3079a451a47fcebf077e3b1a3fbc7f725d923f6a84936e91b3236492983cd1e3923661d988d891f759841e683b31d4123e605c8ad891eb01942d148f38c9a0ab23e2d4df0f8a2bb458047c58f8a5362461c14b029e39ea345c11f0d16518a45cc8c3117123be23a9210858b122416248ed80224dba302c3df0c0923962d385ab2cfe43ea471ce6f2ca63ef228bd55b0a4a145c5c148df8d0a125246ec6cd0da2167246dcb6d0ff523661db8f388cdf19bc1e683bf1e21235e8d98eef076246f246ad17129c249ba2e7c5cf0d5a19ec12048d38da656da452c01b11490f861f0842891a33f443488fd48def08c41d4452b8cd214aa379c6f30ded233e2c49370919b19ec1778020890b12143c348cb8f0e12249c348c994fe28ac16d8a668aaf155c3408304918f0f2c86848c594fe2ac416e8a66913f2f4c44f8c4c83b7076c28a85171565080e1018a2491874d6c72e814b1cdd230627587472e6922fe23984891f9903d607a9370917b3d4c7b184711eb11bde37b860891734d6c73148b79f3a1a3c7cf47c58f8a0b7c5e648b58ac20842459cc3f165a0b6c5f348b19162121424391b4916346bc24491d0915f120c81248ad9562137455648ab8ca60e9a454d02523a211d48e2467f8d0619fc18245ff8bfe1822453cea721de0f2486648a5804604f2451c6a30d4e1822450c8a11dea0eac77948a1876e0f0c8eb489f85be2c1a44dc3c32365226676f91990762466a255c0610955225e75d83c32261222e4458897241a1a4c8ff48978d221a549014895972e0b6c5744109a5be0422449d5cf2b3e3c441d78f1c9123224c4488efe912722441db91e891230ed41e78ef48b2b1654356488f82b6057c0f94027804e4d448eb488d9fa258ec7d9488ba34e468c347919e82ff292453c8ac102fe2b22443ca6b05b62a12442c8730e42008243dc67b0d5921e67638147201121ce3a386fc90e33ab41e790f6908f1c8438c86ac9087210c74f83cf21a1210e1e083c31d55210654b8a8d0caa2a62418d0b91062543a41dc20b108d0d7e2ca835e906b0a6c1564831a172106485b482fa1820f2474e482981d600b2412c3070969208604881f2903f1004284481b80721df43b8959890332f24111481597e22bcc590480f8b060b542e185de901716942d490788f9700ec3e587f890070c1c25747f98076198a3f8c6792bf51daea788a810ed51f86374860e87c70f8c3024321864209722a6c0790a9915ee01c857b0cc50f960c483e50129062e0c587dd830e00b2255c4ab28211f5e77d83b123cd1f3e04883f28f8b0b6c1708bdc8f8707849f347bf841e) (ReplayFast.packedGroup 6 0x2d1419a8ad68ca31874281ca1713810af6032826d00fa098c12382eb05ee13cc2778561156e0a9432882bd035a043c08a853b13161d9c252894d15750af6137826d04c613cc55b855f09de21a44db87670946127428183fd2d465a244219477151a089c3cf87b5258e0af417f9353123a27a61e083c31e490af64b68b570bae10c446a82bd29c211c4931450384c609b4137898b0a8a0e9c42784172d465a24421896d16ae02e4a3b8a8d044e175c3cf92c713d2140c20e8609000e0f0c69149e993d253844f7465189e6157c3788650956f0ac43d889348ca301f430c84ef0c2a2c141528767093a19443228653129b001c1e183c11a4524d6b5c83cf15d924768bd953d243915ae0678cfc857b53848ec917b2d9e4872032c065048e0be417b82bd249a11da15ec2f705d60be4032824704c609b415e8b1f08ee15a42b381dd0e321d24194891c857b098c13682bd08ee15ac2b38749123b216cadf42bd84c609b411c846508ee159c3a482bd138111de59e89c0857b0af41f9c477156d0af605c84d712d90a1e03e8619062e1bfa032c26d04de0fcc0e2816125524ab40c98247048601f413182f9022a0a9461a84f309de08349df81c30302168c032839d126a5c4c29e82bd050e2cc4b51428788d651dc54682270f4e1e943b88853050e25dc14783c915a62c64a5a828b22890a1e9a484ed15fe0f2414344c58d8e2f821f9c24704c609b413782f905d60bdc1f984c5123a5a8c5a8938b078625325a8cb79087e290a4cec19d1fad2476279826304da0a94192899c898b13bc2798b1f064a131448e8977079e0a3a262c49d0ecd0c9619284c506452b4e7d18fbb104e3ec2546c2530b52167c920499d90b65a8a48ecb5915fe2d5c2eb896c87e70bdc17582f9048e09b4131826f0c3a18545a987490dfe1c8c36186c90d8e15b40f0891d05620a8458f802307e610a44ce491d90d24dec1f9842915a624746368b11151a31ac4708bd8923b24742354ad396d22b4c5b38a3f11c22d4248ecb5d0a3a4d2457f83c912392d7662d8c7d08722a4248ed349123a452406794c496a70bdc729446b96a611ac5ae456b864a0c8c38c81dd0ad52d8e0678f6a96b33bf48ef83c924090a3eb858b58850f45f48a49229051e487a11cc239050d2d7686590d496b348ac236924096a743d4b9490ce95ff4a4491c847124ed13b6276920892ef5b34784846d1e2508e611c897709062bfa4bbc23912ee48da598cc6f18460cc46004477966211dc23c91e49663480c24191dc8aaf1c6c2ab4b29987a2ddc19a8cc494ef3f3caa99069033a2d72232c84f2cee29da143cc33050e48f4232927a956f47f4904847d23bd29de19283230c9657521b2ca7714d22ae41b28ab6964b2d5442781d916432e2428d8b808aaf1c843938556963f0a943d8848488d7120c23590ea963352d4052807922752c3e03c9094960b1c8439387290aad1f3e2fb87ce8427131c1094aff88da489a3d8c7b129992bce85f8fe5033e3daa578c093063a0972538c293121a1c84192467594e219d2576d6f92732418c238904895bf100428848bd917a22fe45f96db1f75247e0f381f1123d2b6634986951fb92b3e61e8be505ba330a560d4cd0da659da55ec3170df92aee11881f30ab203140164aa3846207cc045802c953b0c2c0324a938cfe4f4a50cca191a4d29e6088867494e302bc054830b26ed1e06045878094cf183c98786be9247299c4918e9e94cf0eac1e18ea0943b02c4055830a8def0ea437b801b032122364468a1d1ce60f147334a1d878e0f447db4a1b94862aac28f8ab2943327fc6814a03940611c41d58f14942f13542698b18942b0814b354a1397d20b6c62049fb92423ba44fd91ac941f0eac7424a0da5ee3a6a0d7c1af0a8d282e21489a7018e0ea2504cc2f17be0b6c58d4a07abae475437391ce8dd71ce437546d5863a1b52502c49f0a8122c609c88b094070eac78f484d97222132479c8f313b92806a2284ea93ff17a44cd49fd9d16122479d49a5934a2a0a4fdc3b1237122c60639664915f22c480d88af205527de536843d113d245e0f6891693eb02340f949f3995a213ca2649f181b6254236fd5970dbe40824f6d6bf064a0a64194802d03ca079c03249eb815e02a42c840b7810a02da4f4ca3b1531279690191dd08e247ca4f0c2592cf9277e42d8b55099e25b24eec2ad29ee0aca3ebc7d723b92766087837693af00441d449d58b4a4c4a4e9d6ef031927465a48b9b065e2e8230fc0c90c3d23e65aa80b909ba25b205cc0b911f22c341978afe92db2d644b649b9803a26e24e6c2e900ce089a4e4cb17144e10e458746d58c021b524e1d7311385271e3e88326938b171437b49c3a88a0e8c65385cd05a927064e08f3707823c2a4e0c3cf078648ca255c2d109560b3a4dfcea7077a435a4ded6851fa126ee30486530d0d26e600d81910f2926de0088e42936b1e24a6649b381de0a824d7c4bb165522de45b8fa0935b3bac3718eee934f111c21249979eea06747f94521a976337a28ac1d90a4214524b6c99717fa0ccc62a485b934e25b442d8c429357234c12f849e9353480431a91fe934f2ffc4b649a5958a0cc453b4773ad6e5aba26cc55f09b21512265ca7d0872308225fc77300d512f64d284bf097a132c58144bf961612fc62049a5988e2c1426b8c389347)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0a618cf2d020639c2616c9b7074d2a8e5f484a51545302e1dc8c0b1d5530a625284f098433c0c8f283c924192616610945b1309308681a8fa5033e47f260fcc6d09be2c42203c407080a1c0a60eceab02923fc22e4c5c92645306e60d83cf076a3c6260dd255076e3cf2608cc11079e4492608d25d076e3d1209ec06102791536944854d1fa1302e1dd90da8dab192436a86089807096c1394a0586922812600c71d0e461bf2477c48911dd14ae269852a97ff1b243a486fc97fb25fc139454d8a9a43ba300c65307510f161e383c51d5515362a692648643119c78441eb8afa4c1a047c08f03d618041904bf1874a0e8c008970897df01e4aab469b8bae1a6a5ecc45d055d23965ec8c6d05ba308a0b7c8e502dd2fae8ce91a708e246625f4c21d00c600b25ebc22d06065c049be86ec974b51144c3c35109d10c5e03e8317130d2e3648f84b497072234a4c8340965309243e8876696472c8c76c83c11da52c8e1e783c322fd2c8691f83cf1e212c662828932960b067482d49938b1216042ef899295ff1f441244af1937e43dc2d090f8937f167c2cd859921f50b0e2d082c2877326fc1e883b91d41268e1139693134524de0f980ef0635080e104820283ff082449b81ff150524de1048203160d081e61189371851080e1038202951b55e45684a4583da1c1a48ac62104811f7628d8a448eeb533411e95f681a708143ba80d286470c8ca9f87dc91970974465808b122927ce234930c93c30a3c57f461fa0723f948008e811ea2167c4e7411790d2187c08b49a785660124b614911a6ea0aaa443c8871465184e22e82ac8b2b185437a859485af1b9416b41cf8c2627ca074c0e9039d0c6e047831a86f70bbc1bd469985c21a62055c0ab289d174e31685d29053180c57847378ab61cda368c6d113c1118e110882886ff0d5423142d78b420b5a1a1c37f068517be03e85ee90ab0b6c488451590aa1454590429d934e109c14e867294f702d4aff4895912a2e92328c1e503da1942520cf5d1fb211d47e34819807620622d1c5a3038528ee95391b493eb14ec0e24977922e0b4a3e7c6730851182e3e789f50c1523d695492ad11ea070a1bbc22d06060dda48fc71b1609246e4bb93488ebb3bc477084711dcd1c267338e6d08e239da33fc12f0a9719fc2a54329848a51120edcf5b1faa11d47e2406580ca09bc13681db17d20fe4201891b01ad076e17c82f705d609b45f58243048e01942d8826f04c62fa41fc840303b6187419484ef0e12247c51d884f0eb928ee1c6801116b616241d38890923f1874a15875d923e1d749c583cf28c11d765a8875d087e2f5c5c6851b17051d76525865514991c2630e800f12de1b3400c8b190e124e2c1e78a3b0eba2b4a51dc43f086601b4591475d96522a3407f875c8e131c245208431151925be5ab843f0acf5a0c51d8a7b065e2932194c5690ace07740f087190e3a0ca4214824712de24a25f5c06517d2100c1fc826f123524a6127892897d34f3c0324be59e56040c7374be196862b5419a8b0897131094213871d17112f5e7d380cf1df9132e2658c2a96b700540248c1e965328dc5128335143d2c96b158b5a95232a6451f851f152129de0f8872d0851247e90683cf1e05145e0f0891e849f0f2c1e68efe83b701942d8826f04da098c1c384030c3a0e3402480d705f20ac416c82f705d62d4c59e87b1049e2d544278a7703b6145c5924a77955a29dc5944b5596ae10ec5aa424fa3fa40d44ac824f1f492c965928b2897a7060404a47af8f5e3eaa5e6c429084e18b41d44bc98872321a384c4330e1125be4b78b5697672abc2188a9a974f1094213805b2c852e8628e8c80955b41a4943847524e12a365248a85066a2b220edc1db1559094e546825321aa166c8684b9f9b36067c6ae4b9ba3be4bdc85f4b978ce610aa0c4c18915bd24e643480ed12710f86016867307c12a8e0478aa2837b08340de4b91a9b608921d7c3af1da925be21f843112dd25b605c84df12d91d063a083c107863d125c7c2f7022d2e260f0856c951f29f454b800d151d1caea75872a970b022c5c0c05d01912df679d84711e552ae621481d4953b2a740164aad955a2b1428d8ab89343268466d4b7b841a14eca1b4b77854a127a5bac20d03864d9446544b98a7612e24c1c55f13052db6a8d95fe96d300dc0208e7896cf11dc4db49d9845a0c0c4ec4b5d8fa24b8c69b4b31893a1172489c1e703c206f23a0cf13079e4902232c0db06e6119228bc4410a2d030606089128e6f313c39b874119c519ce0628672963f016c2154b19888e174a21ac71b086927060ce8ff092f319a4a9344bb89a612ec66945d38736174a48ec247111b27041e683bf07963c3a23bc1b3035a07ca232c0770aed0af62e1876480cb0194131826d04de0af45988b1f0c3a0ff412382f905ee11dcb7b95bf111a210cb44885b28ee2a3497b822705fe11943cf87a70f6a25e49a98b19054a2472598c2bd00ca098c136826f048e2c7c30e83fd05f20bdc279855f2796210cb51968928ee2a3411392f710b61e7c17f87b526a648841e78f06963f0af4b994b19a0823d4c654900295a729fc559833514850af617c82bc8ca3025418345038b52536c11342bd80ca09b415e824705ee194456985030a7611da1b1c33106c52b4eadf89c1156f134c26a89ef9616) (ReplayFast.packedGroup 6 0x7f60fe867e863716bc47e42038e921b1a0c3c187127d07fe0ff855b040503ce079831a89b313642a3437f80fa27b20bfc6d702fd0c26184837e92ef111c505429d84420a7249cd61112ed1a2e650893887cb006c1f245a380fa168a16fc2df0d15276eb4d8b7c850f0a1c38149d38b8a274a4b1c53912c51b4e0c786d32cf926f617589c328651b1e3639674933f0be41a6888492e719ec24a490785d6276a482c1f703f207ec51242bb8576241448343b5876a46ec1db8eec876b0ed41e78ee28de729043798a9308de3f32379c46d090e3d62317c46d1d1118b6b65862d1fea11bc875462d88da121c7f545f38be618ba2e6ce8f07823a0a1cfc635133d00ce64d82f900650e6e2f383d925b64b1c21f92f8806718b421481e103da059c212839b073e17142c3857d166a2e0c019856f0ad21d24b6b96a12d3e4ba494c95b5044e26f40cc8f23079e499228bc3cf20d500ce31684250b8a0e6c21481e103da059c64d8b350b9a29dc019826b04da5a8419682d92b06104428986f3192a0d2c365851712e610fc31a854c8a2f30f45958cb3198a217c66140338c5a10a40f081ed02ce10942e2839b166a32741308587018a097413196a12d3e162420b82b1063a0a6428b874d0dae4dc44de92c324be3c8c82c90e124d211d40194c9d8afa18b4212839f0736326c5c180652ac209ca64dc62d084a17142e88248993310fc5124c97987e10fc53f4c95887a10ec9c08a84992332443a18739191132466158735185d2f6e21f8bda991f103cac14c8d9856321c16e8bda9907037c5564c7f89c62a82549cc7f1526413263fce93191a31fc1fd8f63019e0fdc83983f91fea202c0e581592022068c12f903c98ff31fc2d78c9120ae23f420b8c8f1d26417464a8f630062033c6408c82992b5c5c63f4c91876e3a4a647c24718fd3236a688c7e99074b6c83c4c7f98fe3a4a640c26d056531fe1e79076971b4ffc97e4a9387863a4a51dc4e12e390af62d696490bbe0af44c54a07a2fe4904acd9048940b4a447ee819f20ed27a62048873810e4c3402281b918ee11a2394c30717191c9691d8f3f0762495a38ed1531d920ec48a44563826e0b3a2a7c54f147647422a7c54f238a11c48d7454fa54e11b48d540878a9e021c6b243d58e3e0f522aac1b90ad9021e2a780072a721e7c3da826104d6155404b80870e3e078c2b68375055a091c683968913d25484591455584d6158c0dc854f000e1c74439847d08e200242aa87251bbd155604b854f010e1554b4847258ac606e4392835b0e3e1ca2439c72506b61c7c6f4872984de1bf45aa471d8a9e35942a792f7000d158e2a78d65000e4bdc1e18d2d0906347a2a7c71f03c6153c38e81610ac615b40dc840516d9158e2a785630e3a0584279471d8e3e078c2b780090ac61c940f48729008a0e3459e8389042616041fd840526a9158e17c854f860608b4a6482488a6f543472744218ada560a1a2ca7b2b050a7e50391a723421b8c8d2420b89aa58620e7c23d152505a61058111039e0bf40b4820b001e0d14a2a9385015e0c2a134c00f0a9d073e0888c8109ca139c0c1820b068a51540e08a0508ba0a7c0e7878d0a821b24a00826910e50a7e007820b068a4e14a2a80af06161dbc2728183038232042738a0508ba19cc14f84210a6e158c2a0453783061d1c29b86c928ba31fa210c71d0e4618b421085ef1cf93206105800f022232043148a1d28a932060888345286931fe28b842498fb00eca784821843a03bc16588210059062e0c59366914b22943c046a38d4613ba63dc63d2ac531e621f8a7c947f28fc63d832f18f229f263dd6e5087e29ca51fca3f18f310fcb724885957a22122abc59d108d0f6e9d887a70ee21e7c963803b0bce01e41ed93bd014a13d497244ad8aae12b263bc15f02b602da635c5a9267500ce01989b098c7318c8ca83cf1db9318e76e8c630786460a631d4c92032318c76e83c3230616bc8c48c6b2ac23e52635d0a318d3033c4044c639dba318c80c90a30786460c2d7929707f20fdc7ca91972322033c2d2964e98c73b741e194d1230520263fc87710f4e522a002c0051011315614287d0956b2764aff409d85de02722ecd3b1156a1e842ba85d89227105427d42d593d64ab416a453f98aa14fc98d434f8c3a560a1a4cc45069e511c48981c70afe0124634827303aa318c04592af0692118c02d82a50491318e1a78c010e06511c6348c6304e52c1e5188b0715ca510459d4913869e3004634944704e6244c3818c63aaea318a634d44727d107561a78c550e0607540dc87cf848e0aca0eac34f18aa1c0c600944700fa14f41399575048e0acc08781150f9e075255ec07d0e8e176c2ee8abc98c714f455c4c5d805a08ec1504c5b987a110453f420984120da2623ccdf189a2b0ca208bbe8a7f14fc6234c558c3a311e29e9582988b18749e7496783d2259a621cb3d2b5d275e1c383890afa275a620ca7d087e30aa47ac07d11e930ee4e19458987300ec6749300986f52d49ff8d9493134bdc918469593121a5434990f8986b045402541098c7e03640844c3382421324a1e42558bd209525e7cc7f27992e462d48b90904b19e441244c7a15a4bdc8d744bba9322bfa109c213098e12ea3c4c7890f6104f6252813c96ef0aa45bb4b1f9a6e2c7c12048e198822f3c61f8a7f11c2)) (q (ReplayFast.packedGroup 6 0x1f9465881a9278613e406d857a86070c0c557843106450c0eb7594792e0a10fc2198b5119263324663942b0e6632ec28f86b902ee07e42198c9706060cd4473880d0fda1fa404d87e510ba4f0c970839a864751e4b828a4315362acca158a1b155605dc35c83231552138c0988b1506061c6c3f684b10fca5cb2191caaf14ae18941ac947915665bac55887332e0a290c0a98667107a1f9c9e68a7e86074f3464b41ef8c7a11d406d955083d30fd433641e3868e2ffa0e5c695169e42aa059c07d04c202cc1914087810e54ac57782dd1605021e5098b2e800f0c0c11681e9000e0922004c7a510a631ea003c0071a5a07a41e78e54800f07bc0f1800903d2021c69180350396393c29b822703c6001c1c487a310961e9c3b881e9000e18443718e45080a0fdc6a98c0f1c2d072e0f4800704c652841ad8dc50396354a1adc1e9000e52840678d52810f07bc0048087079e33d4003835b2a9e349a1adc03b06b6181c31a8251143253ac6884419a60e1604a4e43d585f22a1a184c6e111d507c60a98308810f07bc00480070c9a021c1e78d1e810f07c404394dd000e52841e78d271a221b8ca6a41f1800e0fec1c441ef83d236741e78cfc83c707a42cf8db48013001c0248047005e07a41818217001207bc03281f1299e078c1ea8d3519fa35746d08d931b46367457895051b0e0dc403c85e70c7e50821eac1e3299e001c023802f0606106429183d51a5a356470e8c6300a20dc403c87048a47001c02381e90606355c7278d271ba2386c4df805112b5078e003871f03c60fdc2b643d5906e1e8c42587a510a616a4a678007008e00540f483030a4622041ea8d531a46373c722805101b20fdc4a78e168a47533c2bc863b0c7e184422f86e30a5a37321eac3030b72001c017891907aa0fdc1e78d108833001c02481e91af20f3c67c41f1800e0194024802f002607a4181821706b607c46bc8d6f1aba2a4c6be880b0b7208a41b9863d0f3e1e6ca7285e104ba35820f8c009000e011c0f7806503d21c7c0f1841907ee15bc29181f119ea0f3c6a941f18b5607c463481cd1c39148e0038047005e07a469a8cfd1b42364c6ce8af10d1910661ea800883df002417b81ef000e0e1c2cb87d5279e07a438f81e305f213bc2b685ab0b0a1274291872d0d560f3c70684191c2d1cb60f489028d5707a40038047005e36c429183cf0736385a2d5c1e91c520f3c68a41ef8e3e078c2b7400996a6001c02481e903de078c00481670d562cf20f8c72d000d07a62d5800703d21e4453b81f119ea349c4b383f704a23442396c1031a2907c63c880070ad620242d580070b5e1cb40f88429076e23f46a1480983d220242d287910b56227494c80070b5e1cb40f893b112ce06641fb83b7071a10a44768e04901329dc2d588091aad29de3c894a3000d20260f48791113a001c067896708060fdc6be88091c35259ea6880068f23001ca6885ab03c6227438f856d03d24a6400385af06b61cb40f88aa1048e10a43c194eb07f21a2411182af0f4e1e8ca67877d0ed21dc442587910b4a29dc67a8cf91a0a4d1c4b34a7794ee4ce439e8d4d0dc635623c8ce591c5a39246ab87911af929de1818d391ac236fc520c0cf2a51259e40d819f1a3e38940148e4a913b5324003456b87ee53420f4c89d0b56001c1ad81e303d234d46d0856b04da362c622856712ce4f1c0e1489d8b56001c2d78303042e1cb40f894c9071a22746ae92991a6a33f400884291b265414028936f129a10646c8494d86e201e49fc489d86b653ac2d580070b5e0c0c0f181e9260e534469a856b19fa36146ae929907ee0144a8281bf173e22743b545abae2e001a291d5111a450db648295df151903f61fb8584800f25346b280fd048e29dc0038d2d25ee11c468a94cf055906ee06c810081fb001c6b285ab008603f412382270f46212c3d288530f4e1dc43cf87c706da290412f8523037629dc6818da529e129de1e1800683770a9c00383031ab233d469d8d3d078e18fc18983b10012197c6a38d431a9a526c0dd89b68a4704fc00385ab0606148c53b96ad0396340a53bc5ab0086089c3d1884b087e0f0c97e8d028a47001c1e18cf486db001c13683c31a4d03f607e8247000e357467e95051b12051c1628da281fb09b40038d311482542c07e825f14ed03f697b85ab26021e9c3b8879f06da072c29180fd087e5c0a07ec3031a4e35f402880fd150129de00383c31a05290604b80871a6124be3a1892e907f19cc213444d86ae19a441f4145893a11320a0c14502824c0a22dc6e31911113622d80230899283e8f18405240d213677e83f71ded1a3631a80cf0cc5166e2cd86330d1a21343074a0b893a13ba4f6d20525221b94947499d933a06840cf8fa8933b2674902497f9df63cec3728f38924f249c9c14973a46a1b9491b40df9906037c243846f24e925660fd951e85931b942d082c888f72564240847b24111736b5283cf0b9920b61e18a0e892f1ed43e3863f10590dbe1b7849692af0fdc4bf493f9436293428e8abe8cbf168424186e30cbd1b1e31282808c730f3c31c42ef85de160a33fc2f90d6116164ab92c5002600542c243f1811a19cc1f840038006089a233c0db29564bea1f2c4672d61099e3d288530f4e00fc31e826718f5009601283e48ae315c44b9418b80fa062a2e0c5fd0b81) (ReplayFast.packedGroup 6 0x1a2412f91cd215616942dd919e8ff33e7485580cf23861fe43b887a7267616a48e64841998e30fc16c95c105c22cb40e7882319825c9c122939105263034141839713962de427c82a7179e55246644823887a2aba072c4e101c91f7e0218b688f23010401f95a087df208c49983ef2dc22dac0f94597a68a1a32250c6a50d4226ea22fc73f0e72338a1b5cb4100da2b1a080c03929ae040404c866a8587524c41b4203a9a2027c1c488fd070e4f3c60880150b024dc422f84a12b0628ec10182c32e661954420843f190d0b0e420843f191106be237927f090e418a08cd20f240e1f7c1ad409fa7d253440d78119013e1f54a5184a6813f4f3cb7681af02320b0c3ea92811e6243a42d48fcb00764194243819f106e4b743d3800b0ee2033c04f42c3835e04643ea9278835f12744eb407b809e01ec3354119871200441c3857d07521274b7693e9253253443ea886b05861f54a68838900220e1c2be83a9093a21ac25195a90232004c2cb96ed27d24a640d78fc920c63cbc06789cf02b2457c12f836a835f105c1e786351cda3ccc1cd8a671e421b5c372841d083e1e440d78ef890d73a941e790e6858721ac7e4906324ee3cbc93f80cf058521ae1e786351e5a275479944a7a4fa0f3c798438b8f1a129c1c547dd943624fc29387dc90bf29b421f88148fbf430c42f91f88ebf237437646df8f561f1c444943e862b05d40bc87df0629191e2078398873f0e7c80d86df0b5e191cab08f4e8dbf191c7a7839f203652847f19027205218d43238f4f1cfe098401a89ff1ffd191e73f839f20360f3c81385af019e358c43590290ebe407c7f185a5048a4ec44e781591fee0f341db879f0f4e3ffcb569023203a1f1c3b881f70b8a4c249bf85df00ea01cc549831b0d4a268c20e8649023e191c36f90128ebf21ac8148fe300621d7a435cfe3152616a44e782631ffd0e7e1e18e7e839f003c2be8587039d00f62f8839e806f00f401b80431cbd10be217886a8ac708ec2b14895912a2b6c56e48d38a4e2c42430cc6118ae1a6462c485998da149c645462382ee05d46138bf50526234a27bc429018e188a228c73f09be2a7a1b5d1f7033a3f22001c5a90c7a209c27b885910c2201c3d4800308a103d607a836a938b0814a99472d8d821cb448a8248918f0cfc14d82b0878b0f1446349c1879a0ecc73449bf942e307a4ddc609080217fa2a4c1490a911d663d285790eb126c601a9694889f00fc227886e90d7486c1db8f1290bf00fc42f446f88da11bc549485f906e1e9c3be879f100e26c4435851f25cd113e41b87a510a61e9c3be879f100e16a406d863d1362113c973885f18f51c7e274871f0a85246602d89189373011407583772d1526ce24d81fd09dd169e2d396d28ec3128c3b0444d803a1b820a9c153089905060a98140935f054c98149a382a6508a4c1c1532921259e0a9941c8ec7054c3b1471782a61c5a422c15310890c36231830c92b71044ac14937828e036c237949e925f14c40c2820d037d099e2d482668e2b13843a5871489b7482cace916e8983136c2608b26886b165421a80209233017c11d87b2921f569486a447b88f60d6a47ec7670faa484a476cf41077a4962473c1112c3d233634f83431219232e118936e91572ec421f8a56914b1b1c995892e910316949dc82268a7314e445140df9102037c8308a92845308a44d148a38c3a1ef2447c5a5111d22761918bb2911f1684859462fa68e2a4c3178e8c814f134c053488181be2ab4549846d20bd20f67b989c12181001e00389b29077001c4874821800e2292406c00710410af600382bc9017001c63b4781800e1e02256c0070959180600386009013001c55146d5800e1b523d9c007126d045e00381168c17001c305479b800e232a05bc007016d1e560038b668f23001c4c141af800e06ba23bc00708ed1bde00386f68ecb001c55d44bf800e12fa3b0c00713751d6e00389c48ea3001c4dc44d9800e13622ffc0070bfd03be00380ee81eb001c07a4437800e10da399c007111d1cbe00388aa8e5b001c451471f800e20ea1afc00706bd1c4600387948ab3001c2ac4231800e08c2329c0070ca51c1600387648ddb001c3b046e1800e1d6a357c0070e5d1aae0038710810b001c0424647800e191a34ac0070dd91a3600386ae8c93001c3244609800e18220f9c00703e5132634684d5099232ca346c9af1665187e00381ab125a06c41184515add6150a0ecc51528ca0764aae8cbe8c23001c3c0825c8b7b058444645ab83ee57722c2d46b2ba515ee14195d28adf07e40fd8a7c8a6f10fc2188a8a8a4728fc1ad44f9841e1eca247ca810ea111fe48396571249114e17c833f18e10eee23e847f15250eb63eb845307760eb47794453a3ae0f1c77a435b8a4640e427c902d2e2e3d447408fe506b640ec9d887a70ee20d6c81d933920023f942d2803b033240c406785530cca1e7c40384f9205a148c81c85af079a40d41db902f0b8a4dfc31d95090a4640e427c902d2932526c2479033089e114c28e94d107ee40da291c3cf1d010d6e1ad826304de187a1adc35b205a13e61e18e80845f3114117435b9d023f945498c6b0f3e4b1c1ad83b7205d0d6e003807d0b7a40c418d841704c65384800434780fa1d1c4668abd06ba1672191c433087e324a0d4c51f0d7205dc0fd87ed0f1e))) (q (q (ReplayFast.packedGroup 6 0x570241ac33f106920fe9cf9329274d20eea62882f887e27fa405cbdb14c9202624e8d2f29351fe63eb843d087e2cea3ebca33087628c23dbc9a113c91e4e0ba86bb135d1d7e30a840e8e8b1694b6045c18b822d821d1c3a3074a1624697471d8b8a5c9a353c5c32e4d0d8e35d83628ceb138c4784329848e0ca20eac6fd03aa1bfa254c4210d223d0c0a3907488432a4c0a38f46868b4f34ae393c4836b044433a41b1869604440da84a880fb01f40878b7302220d1203ec2f900fa0444277407d836e01f40dc81b1015219c435384210c3e12d438d856c8843044427980b508411a9e05a849d27d2091c3b34421836206e435384208467276c119470584be0aca37cc8ed25211bd60078b9715411bc6b3995828d6b4d3c34a45ef8bde3e9215bc2b70dbd1a0e37194c28c17182c48644a985ee59c222fc12d02c90dbe10b836e804b004c01240f181e212a2178c74308bd010e02189b0839f0bc40e74117936e045a1bfc33f06fd08861108c5c843b08744044679896e302a1e2c3c5114d1986022880a8c571d7c47986ec859f0a4c16744a98952233cb8f4623a46e4bdc878460b8d062332104c745271e20e43f7855b041112861cc84a1174231ba21ad3cd066a501c0bd4317933e186421a85db062d0d0e1a696550f261a0c1a144cb962e10fc51344bd8caa11521aed5c7279905260a4839e864f012441d432188762a0a168ca69087629aa119cf0b06423c4a0ffc43d1895005e106853b26c900360248045186a07fc00b8013002224943e2800d06ba004400b8013124a0c9c0ff804501f2091416c82cf03da0b4434187270cc251141b685d5073228fc11b84bd04be0d3464882330bfe1fac3f388670c16132c643460b85c21a5c58d86551621132e5d68c8b181218944c144bd8baa1484a7584291392132c1708a8f17922182006c2d906ba0914a228011002e004c49285d503fe03e414182a7097a30ac63a8c87001a2c5a25ec045009207fc1ae8011002e004c4928327147e182c139824b07320db425e93890fce1f6c1878c0905c22be2305c2bd09de0fce1f99732897b28fc25e80490022526427787d6864f0cfc1934521ae4e09ca193c35d048a07fc16c80170026004449283270f890d76089852106ba012400b8013002224b430586bd147e5a8a305c011002e004c0ff892d0a420d7416c80490c1628fc31585450c462d62315c249047a0124022802f002e004c36b868d27fa5a3c2f08881105e42d2305c1ff06ba0b64af584ef0c15188e1cc84a110b22c941708b1a8c17012433c868089f7182c27d82728a430d7416c8249045a07fc07c801700260044196825f069a2494496833f06da14822ffc3672712117a2e0cb8b05c22b52290cc91073208cc290885905c2234c58d423392922c046118bf5185e188c35d82328a430d9c3f687e70f1e1eec0d3939f03a6301c3638b9889ef0d9c9c4852086bb00440ff8017002624943e241ff85b201240ff835d0492136669b876686bb0d74ac144a18a4e147c633435d80221ad4270949909ce1a8435285dd0bb607fc25b868905b20124022802f002e0054009892d062e0d7425084f6862f267c1a6831686bb0b6407c84bf06ba0cb412f833f054e14dc1b6897b088e18ac221863b0b8228241cc8923085e5254293871d0e4a13642f48c7913351706221836d0a26563c3238a09124610bca4a8c4109b34f343f587ed10221e3c245892b07862be442a8bca86bb0ab413989810b820a6c22341ff8d6a0b6402280170026004433d81ff048a176c2ee86a5101e51141a887b703be07b4ad484eb0ada0a9c2ff82970b3a0d1c4b2835d09b2170413945ff8a7e503c25f85ff04e62f342e086d483ff19ec16c81ff0d5913de27b8536840f097c5ba41ff80921ad4129874b0e8e1cc415a868901f200bc00b801300222494496845303fe151c378820705ca1f643d2822721e60f0486746f1896e28fc1b387ed073225d43c793a1190a3014293892a8d6b0b6402480112b061c545c146ab8e9621ea346d6550c8919e6af5833f138d0c5e0f4831685a71c8415382d28123003c41f4037806e51dc74f80311ed900b6339802d012210a230ad47f012302440f945378a6e317c2198a9488ab1ce422a8caa860f0c1c0168673073a23dc21645d98b4a1762301d4692419002600488368bdf3ea41e88e648b2b064c61c4501893a218c280949d0b1256a4a4d805d0e661e52281c5c52b510d7e0ef81ed255a20ea0f4cbfb03aa07a437c807d06be165442f435fa78e14fc30c86150c3a1be403e86f50de21b5c355859d0d1218ec4db96c3005e140c1af949883d3187437c86f50de207a415e82492caa18842f741e98df201f437a86f10d8259540f445039246140c21743838c060e0c21e88868c0710fc21d8a6915060b6c51845bb89e62cf410f41d58dea1bc40ea85bb0b5a1aaa0eac5bb0c3a07541afc7152b0507561af81d5017a180ca4c8bfb136e139cac146038df201f41af81e90c76528c34486d7237e2e44ad1435fa9461bd4378868d0b5a1be403e87050dda0d7c33c821f0bee274c49045bba946242210fc21f1dd108beb758aa0843f087c98a91c92e2e0f0c8d6421f843e1fe41e1822f2359087e8558f9d00624c548e486b5239616949d887a510a6273c0cc83b7226a470c8dc821f0c06171418285df0c76) (ReplayFast.packedGroup 6 0xbe017804905f603ac00794c90d6257d4272822f15fe2e5a017c2fd03d6003c0b2937d005e06fc50e8bd0805f059409681eb07ae13940338c49001e12ecac1822f2b1a0c2c1c2802e80cf059409687c301de5c041eb84e503d61d1c21693ab279e0fe43008427045d00262d48008805f0f5c1c6802f070e5584159832d02ca04b427284bb2e021f0c22e84b703d631240078689045e259442b829b03b230c41b2862d05d2019c1114365804210ec29442e9827e1bcc45480cf05d24e041b2442d8e061bec151970127550eee2d4874483d70bf40f586b103d616bc983816a83d713940f594c90f864ebc00894d107ee2f3411741eb89ca08bc1dd87c30cda07ac21583f7013d0eee98396ed0afa0fdc33696fc83d710a4b7e81eb0f850ee6493835a86a70d4c7898e8309023c2a1c7c741091217321a9c3bb13f90d1ea22845d28724dc2197c4cb01fe0e62020c0410fed0c8e2ed86b0863319eca3d4317877219e487742c782b6057c3c0891909250ae63e6835f166d0a062d785c70bbd09ee2d785de849b17a424b41d7863a0c6415641d58d26053c17341b58402047c51e858483230abc16595e482fb4f04655417984de3e5c8538263226205f43d3877102f105f641591b482f331f40678ee082d30f7c2164157918621e20aac34b04e504be26684c882530f3410f41279cf2397474382511d21049674c8edb1cc2094476b4123a14a4bdc8cc412187ba2a82071c7911fcd0376399810d0321035e081838c81a7087c2808ee2813310fc010cc3f0132049c0948099024e2abc01088b28137177435840998242331c07196d50242331c39f80d70fd6219c0718cb50cce1a742ea87d30136034c5bc82f701320374664942f069a1dfa090c1290137026c66382f90136331c00781210e8e0d342ab81d48243034c59680e3196a2de45578cc92b961fac3c28c3281372cb41a980d316f2035c3f587ed0fa6026c09081231991038e1a980d316f2038c596812f198e035c3f587ed0fa6049404d8122824b04bc66380d70fd61f4c3f680e3165a0d4c664812101372abc0698b7903f2026c175812482432cb455780d316f207e404d834d024204965f3811f024a05e2097c2f910461c54660412990465bac66040e381c6083c09440e38252138c09882f702d9035e069895916f1034e5578845187e272c596812f19921ce40c98aaf064601b4b9985930a76331c17088ab01760ae422880d30fd61fb43f380f90f0a1f943ed80d704da038a097c53d0253208c660411d89461a8a071cb790a7a3324106809713ce2dec29d942b181a30542b4841119760cc425b83d302fa13f49eb947502ae0554071811d0072123a090cc3f11560d640078aaf040a02ec0978b2d062e331c170951f0fda14fc5bc8129024205e2097c1cf187e0bb436b800f0c161a34606899f024e06d45bc832f234a299c852412982e205d4af18c0c8243331c170820103ae07440908cb5288a57ac342822d115630341978bf90fce1eec4b3870d0501049642c8aae81332abcae58123165a216404c41238fd61f4c3f68335155e08141a9809b02462f9c42c8179024232d4af5868511123032091c7e7040a0d4c08f88590ec5026e0ba8177181a32ec19f86bd093e15ec5f34099ab961fac3e9873f01ba02640e8817502ee0b1c6068cbb050626aa04cc73f01ba572c3f6878f066a2abc102835302f204940918129196a02640d2947101f21e746604099827e278c4f3809b01321d5c335877b020e069c29281cb09c63302092c11d024a2cb406ec0dd17cd049e0b48b7905b2331c42095c105c20b7439f8b2d01bb04bc55788ab0c8a332406e9391059e0a0c1a340dd99924f343f387bb0fda1e3c19a80bb039e08141a989e313ce08b411d827b0502092c3868627071e0cfc6068bcf02ea09344b381790d0a037465a81270e02026c540875710921f2414695670ae618343754701ae6605d419a9471060633021c7ccc90d3e003c5388c0d179e0a0cb99838f0032249405682728c8b02ec34f81cf040a003c1a6860b0c8a303419781752e0e1fb43f3878f0f760924116827b0502092c386827312ce025c380851327e50d1e5e78c0c8043008442c834680430b64097967100422de21a3c2d911662cb41708cc70cf605a42298b79181a05d4197888919920d34b2a83469113081435d829112ce1f9a010c4530cf60d449d48c0d048a0a0c5e78021199105a661f8169139622ca0b4c34b155e22ac05d8169181a081400782d9036a2cb429f82e11992331c44482910d7619ec3f3954712ce02bc0be8cbb277e21120b4c34b02d12226196833506622de46068169911204440b489072b81222616c8c711165211621e8cc08b6352842d894a310890e8e24e83a2910f13bc59a8f16908b4c1c0e246c58b5e5bea2abc6c50d86155a027c04f0d8d1dfe14182ac878b18c436c8844820b083c27194808083221c3d4953900820df41e24041910e01043bf8105037622221d7c8a7075e3b62453c3b107924612444c473091203e463188892db20f24799488986fa117424e957c910f1ea4a9c80410efe041423984890376221a404c64f1011221e1be95bb06fa318c875864f1012243a43dc11f134502be05780a906f510d60ba843490c32ac451582e114fd216605d88aa810f216456780870606239242cc8c50882)) (q (ReplayFast.packedGroup 6 0x560c2798b3d0c36185c05c849b0df502e61a780b92b06019413686170c3605fc12282b3260e06fc058966d09d604bc1098019099a170c3a686fb0b2e595c2c8421380ca06fcb3684eb2b06186c13682b3260e02e40ae8461042608e41b2421382fe01940df966d09d635fc05e85892b06186c13682b3260e02c40ae83fd2de20a7455041bfab06186c136806502fe0acc98380b9069e0574230861704c6150c0ec81bf099a1b343758b5509d906fe1a780b903b2150c2748213047205320bfc2ab00ca2ca2058c0b1186902e605c958300ca098c137826d0c2e186c427817f0492048419081e50a9606fc284877502b906feac1831f037e1032190c50f0a16192c3ba891082430484ac1417fab06185c30d817f0172176c0ae95f7024215a20bfd58304c609b4427861b0c2e01940bf82451afe27744a281ed0d3905feac1861b04da019412487d109d20acc9838680829b262487640b98172560c1fe826d092102e603295830a660ff405c826d0c36185c0fe8321027e14d420484030a26057415988f313ba117407c851102e24d3c25b814d0ace2d5c5c3938116c1053631d8689006e01940a6856716ae00840bf81c7034e2fac3d78b630f162e4432b86cf1399159e5aa8606864358dc30988f30a2102e6ac18535080614cc13684eb025e0c8431c80b900da159a31cc3c323b90c861368b5509d604bc77d41ff83fe10fc19046078c0e10fc21d8a83148e053452d826d0c4a18e40e3473f88ba1dca219c729159210cc6574729887e10c4553470d915e4dd42a741e980ca07a2251c4a31f051c0611e80188df701944fb821e8def08e4377c1d90dd7216c5cd442b88562a822fac95d131601ac29083f50bea1bb2368c8b715b22342354c5850a851a8e21e8a4882ff181c0bf8ac88d3b1e0c550468d806242d2342cb130da20c1233cd5cb147107fe0ff8a848c2b496486c905310de492a0b4c305088e05a22a0c8ad145514165218ab314fe0d1455540dd8e66057c0ad8111081e105430a850501b90fc6ab783f10e65038e2a281bd0a81010e3ef804301c5003e0078990858f003c1634557801e155a315c00f0c5519ce0078a9c860f003c183402d801e00b2338c00f1259187e007861e87e3003c1f84659801e1ca2328c00f124912b600784ac8c8b003c4124611801e1942306c00f11bd152e007854a8c07003c4ca45cd801e2e5a1f0c00f07c1062600781888b8f003c33945b5801e247a2cec00f0ec916160078ade8af7003c4bb4573801e200a2b5c00f122d15a6007881e8a63003c37744fd801e19c200cc00f00311336007859c8803003c2004495801e1252223c00f088d0fd600783f4860b003c18244c99a1a1cf2260c1fb0bfd01e603c81c6894753847cc449f808a5b0a197c32f2e65125e308827289273a341e7907087470c0cb9941c79d3a071c77984971e06570c97b835b077e228424184711df63bf42808ef8838f128c78183a3092e127c2d781c71e060d6c41b84930f4d0e8e24f8e650b4a00ec260835b106e1e9c0cc83a310991306a648496893f5c5c24bc49f04c205ccb5182ab1e0218d42cf8e65007624a4101849703323bdc1fb8efd13aa3c0a24fd6a3093e128e1558f00893f05cc75e85e90c6a534a24bc59f29d24c04732449386b639941288ef7074615ac77e43a39cca067c40d84871e0507062798658830b0d2c10681850a620b54a1d81c085ab0d2c0e181c117c60ddc16a435785561d9a0cbc19705030d5c43d41f7918213ca027d6ad009e01ba04bc635294d0106a639336806300c485e83cd1d3900c60188f6b00825c5c0b94079879e05ca018c03100a705cc020c3cf1d3900c6a6894c9012e3a740188403008100c686294c9012e3a74861803107ee2d8c85f81c515e61c0c3718a4c8063431486185a129920d6c2d78e9d0062025c85c805306e201e42f390bb03ee177c14086c50b6a4204b6382171e6907de86286890d5200a48524053a18642e42f38f6b00a60f6420b83a31061014e0298f6b217201e407c80310ffa07dc06c909f08ba127485b83bd0f9e05ca029c05100a642041bc90b683ef42e41b88755042e42041bc90b7077a09140b9404195e6019415590b506b642940a38041218905ce0b9920b05565a8a0b9d0c11dfe00d430385a52d46124c7d48173019e4ec40ac8199125207dc1014493ad46124c1fd93e8892743042d28eff006a089c3d1884b2d4647bc966864d0c0507de1ad899d07ee47ba0b9d0c1241616947d481732282273c77f4173a4163ea48608493221e125c16c93b10f4e1dc42d2803b01f2379477f80cf0cca4c24b56855302e601cc1e681f7054a268c9069177023e5502249d0c1241616947d4803b276206648f78093092601244488c5501d62fa224bcfa92182482c9d887a70ee21694887849300923bfc06786652d5a064c09f96c2892747841e18efe891f13d4aab412f899204bc260447f8d7616fa167c2cf0ded114626788aa885b0a4c2b18427801e11fa1fcd6b9019e22f21ebcba5010d0c2e59c82fbac8e0f2460c42e9aa72088c320803b1f6d0b46168843d087e2fb2155d30b00ca32020dfd30b037d0a160328248837f09b403282aa82bb0194a8040efadfa0a142124067805e05740af94c90d6100be17e8067009200bc1574067a75e00bc9d4838d0afa19b41178b1f0491) (q (ReplayFast.packedGroup 6 0x101401e8539294202e421982b3055a03ac53d84e317e20fae1f5890281734fa420283fb008e00f45c480ad0492018c2e882410c1a1f4201ec26b007a53243e7403da7d20fec550826b016a528405c83f1015a0984023803d12de061c4aa80910b8e0e7421484eb2bea13a21f8c15d064214942938528807b0fec20294a106fa00c40e38173227e47b401e8a0e87d730443718c1a87d30b8426541098b4204221f3c4e70bbd0efea28892b050659ba1d5c1af20e24a440e6927687530baca224321864210f421f8ce0874b24bc13587fe85bf2d0c67182df17e50c86564843b158904a6094800085a7108c0ef42cf887e10ec56142bd8dca05ca066c0cd28490ae620b94e080133a347548f2d00123d02134c4010a1a0fdc2c241e384be3f820e7c3ff0d51069e33781a70dca073c1e183bf12fd073e4b983cd1e25069e0e383cd0c7104260cf86e3021105c65c6933882cf27e4923408d811a2e0201cc6e30071034e23a802080071664a7140018006097c0004039890e04ba001c0031cc609ac00040039d36034c77082ab1dde3aec2f481671de226b49de40019de2034c77082ab1dde00e477285e702ce3bac0e386e91d364cdc00194d510923b9c00092c7091e0a2201cc1c702ce3bac0698ee105563bbc01c839f02e20fec73181a71dda166431a87e110a21ea49808e9a834f034ca648ee082e3059c77580d31dc20aac7778ef10e06116c31a94c91dd900e60698ee102e23bb4b8b81c71de2034c77082ab1dde16840b38eeb034203e43748e63007230dc3828eba82e3071c0b38eeb0342034c77082ab1dde1ba431a817107f6398c3f088510f52552c74d417187320d24644416781a63b84326816701a63b8474d82ab1dde398c12897431dc9059e0b38e63073e3bc40698ee105563bbc74d82511dca0fdc07e8ee708ea5cca0b3c0d30c9a3b82069c1671d363bc41be92f72b8611f43ae89090756034c1cf41679de23bac2418a0c81eb0bdc02740c98e86254a027d2b3041e272c089810d01ea139c0ad804f0abe059c0b883f10b0e15fc2c784370d0e069c58c82b90e660fac064805b0491069e2c385fb0b9a0f9c3e882ce82e3059c08681130a6e4acc57f809082cf043495980f509ce013c6bf93710642272cb7682bd022603841f886470baa144c0ad84b701f2083c6208171147e069c1d482a7069a0b4c2b18166834f27741a684c10fda1e3c9cf8a7317962854604417193961e340f18544809f03d4273826901c2013c2d6972700d635fca7e87490dfe073c36489dc809f03d413481a702e20c84273820f074a0fa419696ed09ce021c235816f0f7a272c09f891b0732310464684c10fce1eec21f804f14a90fa607a84e7041e0c8413483a502b60ab413987810ca21ecc0638536874b056c1d283a981c231c424b43a5854e09149c84341855a09cc163824884d35bb43b392b315fd069e07a84e72dda4acc9ba85890b02177c594417181ea139cb7692b302e24dd42c485810bbe24220b8d6ed0a9e5cca07ad73713964acc47880f50a8905b62e3853682cf180c2a240f581ea5bb41a040f582da0ea40b385890afa083cb99838727aa03d20b3c16d075216240b38b150e324dd42838bcd07d219420b6cb150e62272c1cc856f041e3104008801b046209a42988171031e0b6407c8a3f06d21fb43c781a70a265cda0b3c20f13960e946538011003a05b45c78166881b176c33b86b282a313540a844098022006c4db820f04d1100e1a683fd85f21d1c442855701561bfcb7581e887df17f43cd4209827e08220abc15726b10fb619f868486670ccc23f416382c622d21aac06504e50d3e03296e686430444330431f8e3e13ca18ac6ed0e5906a619a81a885e702ac98f407b806a01ea15cc5f707dd08262688208840f0984103429d808e2f92109c3550629077e3b0860882ff1b742cd400388da000a059c26b016504ee1798c708263051ca4f412f8b4a4ec43ac93bc8173193438140ab869e04ec2d68263026209b4ac18617025e1c7426686cd01720194122944509ca1274159930701562d541b2838317d504be098813b0b5a01941a7826d05664c1c05c95830c2e16d4122944504c602ac55088b12b1a19440978ca307da0794391967d16aa22820aec6cb08761a8a09dd58301720a1430d8617093634dc1ab413996ba12ba098c0ab069e02e4ac1806502ba07940ef81ed026204ec131826d0c2e186c09c89a7025e12b4465871d0b8a02f45bf93d10d0a1bda09cc0b902ba04ec09c81ed050a09042e885cb0855057605c958302ba5cbc259867d003105760ae958302fe1744031806500321c1c4c9417f82ba1c74142415d8172019459b86b10b5a09144078263025f09b43d8815c81570194097817f01561ac2058c61107fa4ab2055c17f050a04bcac1861b0c2e098c032815d108e5c643ba958304c609b413785b1016205fc14280652a3a043c055812f108e5c6453c80b90c8a5164651818113ba077c0dfc5890d2902ae5f480ab2e6105fe097958304da09bc2d880b100ca29e405c86170c3616d413182452a3a0574a22878902fe06fc1fe92ad1946172431541bfab0602e4131826f04da185c30d85b50b6202c409780652a3a0574122878902fe043ca228a790c22328c2e2862b0be602ac183417f857212c41fe8610825f09b4137806514f2) (ReplayFast.packedGroup 6 0xbe41758065009a144c25b80f9081e0df403c80e786da0b64073810505e20da43f58785022e10fc5f0940317e5045e0158a4d0b5629ba082cc53087e2a22073c36d05b2039c470810517c231444a08bd4820b10fc64c83d51282298a073c36d05e20da419a87eb16a220442468655171610fc525404d807a06e4439804d02c20a9412389b701660176b518b53019225ba026c045055a03ac0dc96c306ea01340228091045e0042026c873015a011402682ad08c606e4b61837500ba039c2148c7f13a5039e02681b9008a5b0c09f8873048a27a4130803d2c4a039c36985150021039e0b7896f060e071a026c1b904c2092408295ff030e06e4aff80e7136e0114b45969106ea21cc62a8ca30ac2258c08b804d08ae13ba082c24910e602b4022803d021a2fa43b340e5872e2802063c53b18810316b22841f081d01be12e93f72c961bb4070405989ce13843a582f900b226dc030805d041a1e542c54059a932211c300404d90d201141bd8240802301bc008804d020a03d417b92b309765634328404d85ee560c0ff81770156004403780c5009a0b74168869f00b21d9c1248c550b660a540fe844707be0e541f04059848a1f3c1cb805902261c9c1f0404dab0602ac00880c5025224243e7815f02b602e432840118022560c0ff80ab00de031c062804d016a057417b82b301ca0c840d383350e6622841ce963681cb1c0c60083ff0851013603780c7025a0044ac180ab018a103c13994eb0ede0f740ff817705ee02ac15982ad2dbe1ccc0d3812906420b741a182d0802301bc063812d003a004406280c91396083c08282ed12de07cc0c78b8f25662ca40f082ad009a5b7c139406f81ca2a82026c0c525662ca40b782ed0192272c4b782ff020a03d41d182ad1afe0394a158863082e09840228a71015a118c026806f07fe06340d48303228a42448a685e700810c0e9b087b92192010491141a9a44a1ee48a7418d82de0f0c1c08901035211c43728ec509923a92037d2b3027e01bc38683a280df05bc043846b1236089403783c3006a1e943d1843f10a6212c0c687e1245a209c921418da476011c91e40e5818a041407282470b7903969598b2901ea03240c6842f0606039421942ed820a03141768247048a0ab495988a1038e03d410789cb027e06343ad871d28565b7c0b78307a2720f0c885868d2d5a00d41e1843f13fe478a176c0272b7e05842718afe820b1f3c062810505ee2ca2062c05301890b3e0ae83cf2719031617b82b280a75324155804900a6058401e834080a74c1c2be94c900a6083c17b87bf0d6a0922029c0ab00924c1cb76857f00a61c0c2038c0107ee2a8421481e7018a031c9fe846326e5014e17b94c9022209241768d3700c6109c02989df049d014ea648249055a012405596ed01d60bb45f480ad04e60b1c0318d37084e04441678b5700a605cc2f7888b0bb24802176d4c90156224460889030dca0c82167c049055a03aca6482492dda02ac0888d3700c62fa421380ad04e60b1c4b789a8850b11d4277827192061274253421b850a21920d4cf290f723b3a02ad5ab2ad2510402a418191de493c239921a82fb014406c821b129905de1678cdf087a2b1a0a1c2f31541039632a8aa4811b107c046402b80561fe40648a37144a03940c0817d145e287c0bb835d266100ae3fc8a2b005605f45178443088a09c4516402b946a28940be8a2f01ca287c0d48a37019228c45158143099e20cc40b93a305da288c516802b14420bac1a142ed819228c40728a1f099e050c41c87ef2746288c50895ef144106a651280e502fa28bc50f82ed03524f32176c0e5143e289419a817d145e28d41b684bd030305f451780e5143e146428f8a31019228da0bec7f9099628cca158431145103963fc834b099602d45158a250192083429d8017277e28dc0e19715144628bc0be81810a36039451a865506c61834536417d85da288c1838a25145a132c05a8325146a19540be8a2f06964efa0bec51b02fa21da192c59309950bb617687f8860f1f5c512833114460bb65bd84ca836f01f40db82ac8587110458442878caa0082142c445050907e60fc8792850b204c40e849884573a3c78784891e8907a6b3b87fb0d5e291422c41e18b5a1e0a064c7490192019430e81e1184a013c1a741e1819207a4064861d0e9215b40f085370c32100c1a680650f060a1414382b3055a1bfc11e80eb2755032629c87bd2e6614f41cc8403069a144c1158bff0586132c07f8c41147e252c6438a97182e0322161c2c3069a1d2437e8bff0a725ccc29e8675147e131407a83b885870d343a486fd0d862ffc29c82ed2dda0b0c15942ed8a7a1ef41a685390e921bf435b8bff2e660e64201851309960bb4139824b188228fc4a58c87163a3022176c3992e66132c07f89f30a450b0e1768b5b071108ae3a4852f0e2506be2098a3f07e502e6056875e808f25f4115403f8dc600fc1618579110100f61358047275e4fa401e804707f6101405c81af04c202b405a8079285614e44b782f705f20c940c39677060e13ba1f8c6e90dce3d1a1d3c3f113d906be1d393e9007a06bc05c43f182e61b9c3749292835f0ac429c8433080a528413082eb0f62227431783cf035e27b21d3d3e9007a14e405c840502c24c1c03e8261054a26dc2be8325074e25bc44840b9a7d2))))) (q (q (q (ReplayFast.packedGroup 6 0xaa0cfca391156082c16d8a4f08a610d40b8418f880605ee5308157887e05460a88bc501922ef406480ab069a267c0ab8149029d05460a88b4b069606a40a88b4b031e2b9c52e8205115605ec5e182e109ae19540cf81a702e21aec198858d138a146c3348bb9030a2e520d3cb7b1755067e0c78ae702f622ac5e1865509ae0b8452e820505d625e45ca417b9156063c5738a5d02f62e542298171066201b40e3417b831e2b9c39c8a5d09aa500a0a8ca5d034e4f343f6878f0fd61e1419a8a5d040a05ec0a88bc2831f067c4e5818f1695067e0cf8b9514ba015c0d3419f83622f0c0cf88aa83635bac0d4ca5d034f10f45de419f8a56272c5a5418f978605ee45593cd0fd2217452e820500660ccc2958bb9173a1af45ca415181922f1452e96eb15ce22ac07f817b03a205420c6d6311155062e106853b2e2a168a0b8cb9d087e29420b0c0331155055e1fe8128829b004c00d8257031504a6094814c829f05342208bc315ce2eac5d182e1288e2d2c10488aa829304dc0a68441174611444e58b4b05ee156c055834d05661ef407c8513107e2e743058149172904de0a6813708822f120a6ca5f026e29842288a530a7e28e41a68149149e0bac1a18a51274622aa0a4c55b01560b742259552826f10f452f8a53026e00ac17084dd0aba22aa09bc43d14aa04dc51c80b5036104de21e8a5f14a60cd445584cf274104a62208bc2820f1c6c38c82d52e322772081c02b02ae22e4a62877682032c2c56b8b45179e2bf203bc0f307da2602019d3cd0fda1f943c783350a4e1ae422a8cb108ea1fca014c029048a53242d78247055e040403b816b02522a84ac1838307ee511414b80330af501de03b8029048e02f44c794c9055e1d2c9d786490d820054af2410180ee00a470c94c90052091c159833f00ee0abc08094cd01be0d92080c029017a09142c1944503da04dca4c842a81af053c0a4407780ee0f3408086c5048e5324159826d04d601dc12f80d713824a641d9883b1d810406362802911f5035e01488d880ef532412382b304da1b1401488d90d8a00a403b88fb048e00a4a6482b304d64a6412f80d71d8e3cec0b08e6e81af091c014821f29920acc135816b0d8a051c01580cf076e3ef203bd4c900523a2c1db9050805353241238705055e00f412282b325320cfc13689b500522a4c08180771f163ddc7d08f811cee3f342d2893700a20dcc06d8fd90cd653441fb80811f8501de122803d2992091c38282b3055e0cfc4da802915264a6406b8eaf21164274875821700a201dc1b980db0eaa1db499c40d7848a00f4a6482470e0a0acc157833f136a00a454992990b5e088c3d3877101ae3ccc99c916281af088c3d387710ed21e7c06b810126724412080c0db06e601445409137028e0404a9441039e8e3f7c87d9173250211948934029a99200f494c8245048e0abc159833f136a00a42d482270f4a214c3d387690efa1e7c4038705050616bc1c694d1020e053408181ef02c244cc8818a411d8905862d482270f4e1dc44ff843f18f9040e01e929902063a240669006820716a411387a70ee2040c066816120161b8c237812e82c30fdc6079004819b16a411387a310961e9c3b8879f0f6a1324a6294af296a5454066414d820e5344a64803d2532091412382af05660cfc4da80290b52089c3cf92c70e0a05347a58f4d1eb213242f4863d0dc60dbc7ae8f5507ee0c6c15c8f56829b16a411387a510a61e9c3b4877d0f3e201c01e81ef1efa3e6c7368f87105e54a2083d4c9007a4a641228247055e0acc19f89b5005216a411387a510a61e9c3be879f100e09b40838f6103de3f2a083c24729920acc1368245055e0cfc4da80290b521c140838e91139e403a083c24729920acc1368245007a4a64157833f136a00a42d482270f4a214c3d3877d0f3e201c38281ef1e62273c8b04029848e5324159826d0e0a00f4122802921623ab47ba90891fe6426c874807706e611d44f84029807a16bc0148e5f01ae3a92014c5a1299200f494c82470e0a05347b48f491eca3dbc0148147043217a41b984750c7a036c344810704f64fb43bc414d8b42532401e9299048e0acc3828245029a078c7f581611fde18b43718c652a29058601e929929a20fdc0b88fe8829b16840a68161212e4394a6883f721be05c60b88431073505861b9847501b6058410c8077031a41fc02880cf0ed5063606d847506e600a40a38689020e1b143bc96c70e9d0586846907b21322544a6883f7161d05362d086e3033e1a0c61b9096825b42cc4479137139e3e82030c2450652160c03084ba822f05343718622821f0084662809188822aca047c0370492023c08b8aa0811f06b40d987110ce20454087804d0b8e023c9db8bd32b060324139898b055a2034120408f8b8e024c048821d179900de01b8b53011e045e29d8536811f019401b8b530a765bb42d982f902c213bc0d68115021e090c02685d30b8e0fb423b8273094a1caa02ecc4f05e21cdc6264037806e03245a9403782c2019416c804d0a2612dc07c80370a8a2ddc02e96ed0c8e28fc62084cb1922571202ec037054a01940268bfc806f090c17c82a502c20194026811707ee2d9401b85b316a613bc2af805d086609cc3b385d3083a0474047893a80bb01944218b232d461d0402e86e505fe54f4138411782c2) (ReplayFast.packedGroup 6 0x92469b83570032092469b8147019a009c02b8261009a127c0af815b010a194411f806f0297139c008406f8e0616cc1298b550d9a213c18281d90bc21be4020872480af09240a380cd04e6015c08982c680af00640a382491a6e015c037814a824721a44c0406f908e19b43a589b70629015e00c82491a6e0e0cb104027819a009a00cc167028e033414b801918e2091402b80c9063201bc38e896f075901be3df806f093e09cca75818080af00646388245056a02ac0b782250f4a1f6409183972a920d1c5aa87b700ad048e00c8245093e02ac638806f16aa100c43480e127f901be0b782250f4a1f6415a8057068e1eda02bc1c725ee048c49881d523c900660bd801900ae004200cc17b019231c4037826f0b5a098c2fa80190c2e176c4d9406f893e01ba0c0c40f147d01be139886900dd05ee1948245130e0ca42754167911a051c14b8249059608ec066816702f619440af804f010a1e04380827282f703341248c7110d25b0c24f829702f6003451f81c702e60f248cc417b8e0209cc2fc93fc82cf092411d823d015616cc18285e102ce19440af80851805059e638816703ee2d520b3c1c7006a05cc055849f04e653acb4783c911023e8c8ec83db0f0d052e42f9620828f033415941458192560a066c2a704d6033209bc2cd092904c631a8f0e825f2cc457640db96625ae2066c2a304da033406d83c306a64bda06dc0cd02d60a0c06d812f00560f340678fb2825f4cbc82240db808605bc113879f0f6a1e9c0008e671e223a0c78983531e16052c349812f103627345e7825f295e3afa066c26d019a010c0b782270f4e1fd40b380db105a20240c092f681b71e5cae1842f10120602066c283028a04c40668145026204dc021816f044e1e9c3b8832d0506560c064825f067e0d2c6208c9101b60e640fd8367299a1f9c27c87db0996067c0a38f96828b0a0c0a28e83019b412c38280cc828b04dcac18561008605bc11387a70ee21e7c3da8167050605ec0c683b72b060324289832d04be0cfc1a58c4119220e640fd83670fce1f6c0cf8f851f5a596c0c7814526a63eba0cfc0cf26722a641888a72831f3ec47dd88bf089d06360218e6710761c1475f417ba3663ee478880cf076e051c01592190a06059209bc137082904c67338f111d063c4c01c8f0c81b7010c0b782270f4a214c3d3877d0f3e201c242817b031a033406d91b51f2e00e426340cd8086033206dc13101b648bc7d88039245106360c68e82826f010c0b782270f4e1fd409b8797081e17ac0c0c3c32d7104de289804302de089c3d288530f4e1df43cf880702ce12dc141840f07a61c1409b852d0a761584b3b817b03023a0c066ca931ea603348014181808606341db8181028e46d40f791aa8303063c0c083f90a060594015418f819205420c6cf13039a3c220bdd243209607bc916413787a60cb4090833f06960d340ff9381026d059e1368167071e4bda0b3c2e90f3e4b1c0bd9241247e3edc78791b1209200e40a3923910de48acb3b8bd909ea13fc24e8bef02cd05ee59089090e8218d41e786910bb2399a0b0c0f52b05055e1f48c4082a3008421f8504829f19b43a586ab0dc105260438000826f05741908bcf068a304a094c8472bca181411e8304814f1f9c3dd87ed100a41549a18da712d6106a019c033174610fc529406985fa4d3c04d832307d900ce0ab818f025201a40a48151115600cc09b814f02c227443058b9314b60b741c987eb10ce029a0b0c8ab02ae063c0948069029200cc09b834d029e2d2452d820505ee13dc3f6878f02c22edc28e8cb101f20aca0b8c5d702e505860c78157025201a40a48ba9006604dc29988a28067055c0c7812900d205240a78b4914b6081417b93cd066a1fa442e8161115600cc2938333176e05c435e833f17260b748d0416182ae063c09480690292296c0a78b49279a1fb43c782050fce1f6c17b8513077e05c436b88ab0a861af42958b92829f272c034c15700d2063c0a78ae482af055c034818f15d2272c0b04157915605ec32a806902a2055c269843f0d3600ac43689cb0fde19e20abc8ab09a60b74455817b031e05440ab88951396175c0c68b4682af0b64455817b0caa01a40a881570056175c0c68acd030a2b8c28d81a715c2199c10d82f4831b1d0c9e683350319055e16c88ab02f6272c0ab418d8caa1fac3f4886710ba1a5c38585be82af055c51c93cd0fd22174199842d02e105ee064817a80d305440c68069019210fc5304069831e04fc0a78a5b02a204a4adc87e70fb61fac3e98785031a04dc1a682e1015622ac26b8699036a2ed45c982eb2bde14fc3fd800102e227445a4828300d24694852830f0b4a13220c6c18f027e053c0cf8129035206345a441a9831e04fc0a7819f1752296c0a881292b721fac3e9878505c202ac1a580b51156055426b8699036a2ed45c981a72bde2edca7585350821067e0a8843f033d069e17595ef0ff605c4141833117ee0a420cfc201031e297c17088ab2c62195451c819f14b21ae428d858d066229445bd8a54833f0d2c3ff93bf01f201f44a08185149d0586064818f02a2297c5a68bc7040a2eb421c8baf285605845dd412982522efa09bc1371781053e0a78136831f054421d8151087e063a085c2f90e96103404d83ed03ba042a0c7c18f14b629542c9819f2dd6)) (q (ReplayFast.packedGroup 6 0x1e7c96387ab065a1a2433688470d561ab43988203076a13d415a82e705ca0d9c3f580a710220b2c14b8295005a50b4110838507c6152a016c44306fa144c07e93810916109407f8b70804f0a0c04c8a7f148629d45e78ab28033003c01482a304920b2c14b8295056a00cc153826b25320d2c1a6833f04be0eec11287a510a61e9c3be879f100e4b1c00c802709de516461d809f082e010428983f7005a00041cf84a300ae0a140f783d92381015e09691d4805b003c01482a304920eec11287a310961e943ec879f258e08b4153832d050600b402b806b0caa183c2548b4280d71704080836b01fe049a02bc36d00ae1954082843f05c200aa02bc62505ca1d0c2ff87e70f761b1c43a827d03a6292ca629408805b2a4c01685c101fe0b8c57d8bcf1685010631783cf075500b646a85d7020218d421040278052092411d866d0d5608442758ca31876027c09483850059006600782a300660a9c1a5834d0032009ca2c84ee804f00a4124822d013e5cc4279942b004202640158a7f10c222ec521850500020e7c45280fb00f5006601486ab06c9003e0078247111a0064007824705ee0be415284f309725ccc3b3812f079e036a00cc019123a003a00cc0190192003c03282a50086091c11487a510a61e9c3be879f100e0bac17b82f902de0334277804100ae09843d88027126a01a6010843f15a5015e14c800f00ca0a9412385b305d60334025835501e6095c1f6895507421d9a020d4cd12de009e1ad8c2103de5bfa00ccb53001f003c0a3804100ae2dcc00781470082006402b806b004e045408880cd277e59dc0378069001e083408880cd0296060c12b8463046215ca037cb3510be087a035c20d01d6026c19180bd11d21d2c0d683ed0dc1009e013824880af0064020800f028e033402b81b904c202d43d882392e65015e0a380410032003c08880b70156033413980f3001e03ac04d8323017a01dc4a3893b0116015c21487f080af02ac0888821036608e43879732803301040078147022a04440668c7100ae0c640c2820d03d24b8c00c824500d606e43d689ea80d7083429f806f0e3a038447a853b00d501be0c9806f2dee08da00cc20d030a0a5c08a811101d60334124801913720b2c09b82630e0213ec0b68bd280af0a5c066814718e2010400781110a7e045407581930156015c00c824506520d1ca2b806f037227ac05a81ab047250ec0cd810f022e4a12037c0e127fa01c400d88192932238a00cc115019a006412440578cfe02f403086f48083003c0a38111022a03e40668057008203a408380b1037209840d5820d1afe01ba058c00f0a7e03349df9677018e098c38e86a709de17d405884b4818f003c066820d096e14fc13980f3038614ec06382f10f8a132cb9980010612047c1e18bdd2cd22f7a083c14700ae003c08884f281d3003c088853f022a0334124808f137234dc074820d277e4d942d1967713ba006c2c785810cb213ba074c0eb01561d342d9827301e6024c0eb862107d9024e49e86e080830444020832909dd01be083856c8083045408880cd0492023c4dc823b0b4608340204057801e051c29f80cd00ae01bc12286a50d42176c2ee862b01261c5402c820d0aaa083408a811111ea03a429d83ed097e0fbc1394093819a003c037814700ae0444275809304c211a427e87b10c3e328a049c0ab019a17742ed827301e624ec647406f801e051c02b8115022203ac0668249011e26e41af806f2886053a037c0cd015616cc139806f003608fc03b406f9a6e25c46514057822a0a5c2b8867b0152015c12286a5099a0bbc21b825b0ad5015e08a80cd04921aac020c0ab003316cc00c40279a6e1a0200cc2cd059612542a580a91805003e0a38019004e010402b800f019a0042034cd7f13b9003e08980cd269e03ac04d83fd0bb602f403486e113ba53343a5858f00de560c0e78239001e1bba037c0ab27fa09cc00d80930312150c0d74057828e033424f810b00ae01040138019019a052c131885f043e26fc000806f078e130c8da828908f214b48d7414b8a42217c2e289fa8217015c00c80b793ee16ea037c00102de08943d1884b0f4a214c1e391b323320b248da40578082051c00c80eb017a015c3a5810b0dc1015e0a380cd093e0064055816f044a1e9442980270bb603341fe804101361a2413980f3128e0fb44ee8b550c761edc32e92f723c90106066804100ae052c0554057828e01040ad8113003203340af8027048a03ac02b8261009a021400880cd0c561c8c037837f0ce627742e393e280af056c08980cd02be03ac13987810f6626042e3825915420e440274041804e006406680570082098c38e8d7f13ba217c42791bf000205e4b3b83b125ee11c48db4041828e033424f80b70192033401382730496051c00c816f00ae12dc0198d7f13ba0bfc0eb885f02ce46fca3b82250f4a1f8c2ea88d711321b940208339008e15e42f185e505e251045c8817b82a629ba0b3c85f1afe032425b8b310a061714616812328fa0a7c2a789130826131c5ef8c4109962a446489402824715842af82d30f6502de2798057804e051c00c80cd07fa18ac02b80ab07ea016441a896f1141015e0668147093e015a037c5030b92102c05b4057804e17742ed8147003203ac066827301e60fb409140278492006469b86810032) (q (ReplayFast.packedGroup 6 0x3c01e82a500ca00a4203840501be008403480df02e618d408c401d9d9e39ec1338ec4803309549a98f2707a249b200ac01522ce456c8b2900925f644f200ac25526a6499a009c0070066002415282f905ee0bac00a8019003a01943de8b5f06aa092c032800f00520eec11287a50fc60b641c38389004e15fc009847b005a4ff200ec019002a0024175800706aa03cc17b82f9054a0194003814501c600741d29582803b001c0078029008203f400e89288083003c3ea8389137e00a414e83cf24e5006600a800905d6001c1aa82f705f2092c032800f00520eec11287a50fc60a9416c8033000e00643de8b5f004e037c23d94cd005b0bfc032802d130a0cec1d383cf12fd009e01088e128822ac45698170803303cc12582a500ca0b640198007001e00a428983f7003203dc32794cd2cee117456095870a6614b4108874d167a3c5c078823107161ecc211872e8033003c01483bb0032064c1a481bd00ba2cf401381db02b21fe4168940303fd006694c800f00520eec11287a70ee20db400c80c9167a24a401381db004a05743fc82d1033a065a013c021087e25a200cc00f0052006417f8027005b24a455b8068804f0db494c83bb044a1e943f187a70ee21e7c963892900d2076c012802d0f761f9c0138339066e25fc0ce8516805b415413f86250c4e534ca879266804f0bc41b44025817602fc050401d8996257c4b0843f0bae137c2a64019801e00a44b78928802b0024175800706aa03cc1528019000e00241aa800f00ca005417582f705f20a9400e87bd004a4ecc20884a100520cbc2494025801e080c03287bd05320a9418e806509e6009494c800f0052240c60888910dca0b5c02380412cee4ed43944025827a04742e4808d0c12008e2b287b2803b001c0048355001e019400a831d05320a6c17582f705f2058c00e8203001e00a427984ef019214b4b3b802308ae240c60888910dca10ca011c55f01e604f409186530ab10076007802907ee03f404f88fc803306f45a9401585d6005400980232e820a8200ac35505d601944c093fd002a15fc1c64009801e0aac00780290492001c00e80250cfe002402989b88013003c014824900120074012867f01d60124003827301e6006412b941712aa014c014824900be016c33f89a70f2a081c05b4009803a003c014802500920024124800704760b34165830d004e02b423487bf2b05009e014867f04e601ac12d854b00a6310a00ec00f0012000401a82230f4a1f8c0148249045a001c25b803d04e6009407c804901d60b1c4d381930692023c95492ad053e007401387b303ea083416f874d01260bfc19d92a0803b003c014824900920b1c4d3808f007a4ab495480eb2bfa00b469b801d0f6500b60078029108e1a2414f819307760124000803504461e944298249052608ec166830d29d601c49e4828910323e84b4b8f9a8013003c0038009056600b4029885e805b003c0148007001200b415980eb00920924149823b059a0b2c18680570f7e2ad4035c7bf04e61e0410689a680af0124014824904760c3415a83bb044a1e943ec805713b2020c04280ad0112084409f82e711162d546008ab880af0124014824904760c3413994eb01161e0402b847700921bc202bc053042100b6004800f00520924003803d04e6009402482c72d86023c95492ad004e205453687b30882083444f4027801e00a401e824904e6012416396c3011e08ec2d1820d09e5009600382b28013003c01486b1000e003c0148249007a57f4159804901d6019cb61808f25524ab40048c710c5234dc00ec20d00921bd2004c00f007a09cca758008803327744c085891a010026007802901d600f40a7806700925b0c047895a800f09b4007802905460a9c135833f069a0d2c00386b102d60064004885e803305ac00780290d620a0c00c400984d6097c003800905460a9c00e967708ba26f4a15816b001e00a43588103087e055c643401d801e00a412482cb02d61ac45ae8139110d002615182a702d6003c01486b106960d3419f828300120066000821f01ae00ac08080cf0da1002615182a702d6003c01486b10ff207fc1708176800f0a9c135834b069a0cfc00780290546092400c8d37003a001c10780090049001e3e18bd70b12001a004c2a3054e53340078029049234dc19680090e9a5aac3908727089a2452004d37d027e12dc94c802907761a240f58847139a14340ec80090c2a4e041de83ab0a51007600c82a3003a003c01482491a6e009601483b4803b006419f800f00520a8c124802510be053c3a5801d0b9d009619f8019299a003c01482a3049234dc1a582a7042213ac65181e5026a06fc0c84019801e00a41518249047a0a5c14a834b069a0cfc12f826b054e00643e184f906ca009c1bc967704060094110838502d22a82013c2a709f20a8c9be87c3027e003c0148249047a0b2c1668297052a0ad41dd82250f4a1f643cf92c7004e13a4b558c3b013e105c9db8221070a152c13485e107be076418f86f311520eaca8782e70d2249aa013c02903d6010200cc03306960d3419f825f001e00a41518249054e0db400c8379004e00b41da800f09e659dc014824906f2080c01483bb044a1e8c425852d28562a9460889030d2219546ca890a805b003cb3b8029054609241bc82cd096e0eec11287a50fb2) (ReplayFast.packedGroup 6 0x1e9c3fa879f0f560014154800305ee0be416c83c925ee05cc1e38019079200dc4f08a0b05f6169cabe4009848e000c00282a9001200dc4464009800a001c00481b7008a000c15482f7079e05cc920923905ae03b41474009848e00141548003079e00247db83cd0029002601b83cd2465001600e826b000e0ac40018247000a0024787822b25ed00261e182470012000c02196930f3e1f1c0038a0722fe4904acb824700064904003917f0486445c7db96930f4e1dc42d282f700ca097c0aa803322960db401284c90dba007a004c00307864122002c3cf0006010cb4987a310960f042a8825f1d7d000e01482f700ca001c0078003000a00240e3801d04c206dc1dd8133044a1e7c3d187b5109600e401680128073001c76d8f272a423b32016c133038e56040038f291dae09347614009800e0bdc0078003000a00a40328035079e05cc0168261036e0eec11481330f3e1e8c3da884b002645bc26d80088027001c009918f252209348b440138dd21cf49669158800b10144f982b08007003c121802905ee019416c8013038e000c75a8f431ce6169435f87a510a600b40248f450dca001401b8f3707ca3cbc07e80ed0b2a3c92002cf450dca1afc3d1884b0f4a1f8c3d38771007616940038ed904ca3cf40d1887d0072028c052833d0aea5104002400380ca003c0098029000e19043d387a50ee21f8c00195d11cea3b6c016803f006e0f2c79c403f838e3cfc0d1828b07e23c9c19d82ff060253ac7664003801e004c32087a31096010400181c7007600fa001c0410076000c00780130c82167c003819907960d544ab8f228083000c00983cb1cdd000e003800f0052000c01b82b08007003c001803b002619043d1884b038e00fe31a8039808e1f847a0402d801e007600382b08007003c0098029003a00dc94c800304060fdc735401d801e004c32087a31096071c4a18e708027003c0148065006a0f3c11187a70ee2004c00e83cd2511007603280291fb605cc00e803720ea0674332401d80ca00a47ed8173251e068c332401380520f3c0078173006a088c3d2885300261e8c425879f0f56090c16c83cd0033448400c928a802700a400783cf02e6090c00980370b4a00d4111801d0f4e1dc40148203033219941fb8b04803b169401a82230f46212c3d3877d0f3e00a417b80071f223dfc6a88f5f01b2080c36f83f705820afc7e0837125fe4b3403d85770e6a18c436d807f028226bc48281ba802712dc014800f079e005400940198b4a00d499b80470dca15d42bc85e30bca50fc00c865a802b0194381803504461e8c42582eb05f20b641d3860f277a178c2f2801480331cec0a94015819e18dc0bd8aca8027169401a82230f46212c3d287e3005205cc0038fd71f221ba4966873d1f823e24a7582ff067654f41db81a11f923efc20c8f5e801f09ac032802905524a6411487a510a6003c00a8013000e3d1c7a18e911db636e479c4013802a003c014806505524a6411480131d1e39cc79b8f450072099c79e8f2f01fa09447924015801e00a403282a9253208a43cf87c707760cb417b8007096e00647478ed91e8639cc7a280392b2e3cf40cc801507ee3c9200cc4b7001e00a403282a9253208a43d3877d0f3e1f1c3d483bb065a090c17b8007042a004c7a38eb71cea3a4476d85b901b2565cacd863f005a0afc79f801507ee3c9c1b887cb18721e6406880cb0be217b41094015988221542654013801e00a403282a9253208a43d1884b002615442db401380ca0aa401483bb253208a43d087530f46212c31a8097050e299a007c02900ca0aa494c82290f4e1df40038013002a003c944919320ea2004949400f802a004c014806505524a6411487a70ee21df43cf87c70f560eec12182f7001e0f44946400fa532001c00783d122463f4c8c68051250621fc06c959b129e0094016926704be4a141fb834b069a45941b68c91003d0056009802900ca0aa494c82290f4e1dc41dd832d05ee0b641e78015007e0f3406789cf26121994945801d0aa600ac03a80730ade006201fcfd11ebe3f742408548802b001c1e6918a802700a40098014805b121ca54401580ca0eec1e78fdb139e097c8b74013802612dc014806505524a64114879f0f8e0cb417b82d9000e005462084cb04020d843f58785005a2dbc197402d952623ac31f811f02360a3200ac013096e007400a401f84ee07c200ec02900ca0aa494c82290f4e1dc41dd832d05ee0b641e78199019e273c98486650aa600ac03a8073120a006493783f7140900663d288530f3e1f1c31f8af72ace047c140821301fe190a00ac01300520194154929904521e8c425879f0f8e0eec1968243253200a41e78f7f1ebe3f746a880512b2e566c01f80d905823f5c1fb8fc106e24bfc966866b0e6a1b641e2808100fe5caa009c02900ca0eec00380131f26097c4e7912c8027080c014806505524a6411487a70ee20eec009801507ee001c1e78199230d00560148007079e033c80b8883231d004e0148007079e3e42007c3d120d900269a9926c800f004c003800f016a4fa2003c01304c2001c00482eb0f62003c01e806500520eec11287a510a61e7c3da82a5026600b496c8e4d2a36160403882a1003e0bfc0a685450942005400c915d003a44fc805916d08ce45aa016c01304c2001c00482eb0f62)))) (q (q (ReplayFast.packedGroup 6 0x210c00282eb007a2d4c10689f5018216041c3401980060be400480070016210c01e81c52dda4c1c5a980178afe062c00b801b27f9002e17c834b0013000c0038009007a210a004c0031086000c438800300160bdc1758007001200140b182b116a613bc064855f0576027c08e84a504e614b436a87b308462e12004c003001600c41be82f705d6001c25b82d90e06007413982bb0066092c04f896f0012104400c80f916ee041407382f1153e01b43ee401980060aec2e4808d04e61c0c15888c7003e20a414c82cf03be04f4011400b80060bdc121800705460aa4438800315e2002c15d809f14160fdc00c83cf10d618d475780d31cf1006600192991ee63aac8718025019e10c4331400ba53200641e7800a804b000c7b98eab1fe2421c850817d21c5007e0018eab107a01b4526401d80061b944c6400b80064a647578e791cbe3a640058ea88033000c7b98ff121f2428400590f2801f000c75786e31d51003600189988017121c0844007801a001c154800b00f2003c17c813f0552006403e8045003a007c47c95490d16515a00fc07d054a26dc059401d80fa2db200cc03305f204fc15482d904e6092cad595692882150426b84d1188d003e00382a900f2002c09f82eb05f20a9416c80c90032098403e896d001e061c53d4019827e0064b7b89be803309cc12580c9006604fc26a8026801f01f49ed953f147d002e00582f70ff1002e15480c9001e01f417b800b00f1003e06482a905b209cc125803305f20bdc004800f099601e4b7b8be10bae27ba007c00321ee0af487c400980562d0ca208b0c800f0034007800711ce0be416c8009016a132a004c8e700560d2c0aa8b5f0496144c00489f5160e0154aa982c28013239c265400780060bdc17c800704d6002400795b48013000c00c90bd0012002a00cc24f0016032459e400b805610fc5f0400785ee001c005800f001b000cada400b84e6092c01982eb05f20b64494800d001303243fc400780060bdc01982eb05f2090c1b682d905460d3412f833f000e002400c800b1d4d00660018c1d07a2000c7568e791d5e3a5c74a8e9901b218fc94e8275032a05fc00f4009800e00cc0158019019e002200cc02b01760d6456b810116822bd45a28b0b15fa2294312873505820afc0fc400f80060f2c60e400d80060d64015800d13de2f8441e89970c661894a209341161a2bac3e086db0cd21c5a006c02b15a2510456a400b800656cc00183cf183900260018008800f000c0038e5e80133aac753868f1d5d001e0018f491eee3d9c7b994b31ee1000e001800b0012001c0019500801300640018007001e091400684ab055e00240009583009e132c62082db101500660038003001e0ab419f834b005200342e280c5048a12ac15780090002105400c852d003a0094204823329321c540a4402580b2037442f4019801e00a42078415000e000c156834d069604842a140138052105428180dd0f2a0bcc9b7400d800600240008007001e0abc009800d055a0d3419f834b00520914a3b816f044e1e7c3d580190f4e1fd407c832d192231041cc92f70ade10bc1958a0306ce169c9c080ed0fda03d43c7939f1809006600180090002001c7588ed308923c12009c00f0052103c1e984150006001c15780130a5a00740038003055a097c1a6834b0032054200ed37b10c61c546bf4019801e00a4a3b800914061c24480883b1d7d005601484150ac2044c0ad810d07ce037405c857f0b8e0e42009c003000e0ab41a6834b001e00a40a1400f800609240038c5506ae000c1248013001e002478b83b307963c6a007c767001e001c00196ed055d003e0018007055e4c1c2be800f1206160412483bb044a1e8c425879f0f8e0ab4004834b067e097c00a83eb07ee14b42b081250ea24dec1208c732425005639e860f0c6a3b2a007c003000e0abc02482ad04922a841a6825f06420fac1fb80ef174e1c9c49c40098006001ca808003000e5464004400b800e5462004c00b001e09140038003001205bc01a82270f3e1e9c00a877111360f0c06791812232154c15b401587863ee2007c00f00060924009c00718a9003e0058009006a000c003800f048a05bc113879f0f560f0c8d991812432112488c400f8012224a005c003005209240038c55120600260038003055a09ac0048013006a5a4c3d3877104be002c99c88fe80170f0c1e68fb280130d3419f834b04be00cc007832d001600242d280f902c2132c1b68c4119220e640368367152a2a6453987ed0d7607240ba878f139e0692005c00904d6004c20a8245006a5a4c3d387710f3e1f1c001800707860edc00a93092672002c8a790ff112e360489540159ef63e5c7c78fad062614047d8400f8026000c003800f0491004e00980290006092400383cd18aa3c5a009c3cf007a001c00182ad005200d41db80030492001c12f8c551f7e20ec8aa400f98aa1d9a004c003000e0aba002c247006d000e00180050012019412383c11e8500261e18003800601940028f11048e0f3c91f4005848e003c00282a900121afc3d2885300060bdc17c92f7111a001c01b84ef123612741d7830b2afa18fc32f400f800a0aa400481c70d7e1e7c00180071da63c4c1268ebf04c2000c00480050552071c7899477008e091c0984009848e090c00480352d261e8c42587a510a6) (ReplayFast.packedGroup 5 0xd2c1a6833f04d60034002802d006a35fc055821109e20ca44fb9583007217146148013018a09e40f9402d80120034279888c801b0034028867e8023092469b8002801b002400280110052003401680330c560ab415985dd0bb600a4281803b007e02a430f403f8b922cc407580ab04e6013c20781b3007e5cca01dc50301d617742ed80ab0422013c24f8272805b1a8412280e4801b004405580290bb6267c135833f0696560c0068033002700a405580c50025003625b8011015600a4002802d06960cfc4cf82af299a00ec006402d805200760308032802300141248053002201e400282490156267c09d823b16aa02bc13994eb056600dcb768049011e59ca00ac0ab0876001c4d2801d00da2cfa008c0050492014c004834b042200441538037013a07b41934011800a0924336823b04be02ac1578297052a00dc021809f2e620f841c2812880130044201800900ce04340888005005a02ac02582450bb617741a880550186013425b815f02b6139400a800c80ab012c00885db0012019c01680ab0806044c086811104d60cfc019805502be056c2ce81e70026560a02ac009002201360338034809700440048067006d00b6b758010802b184c026401180220024089810d02220014136826b067e0d340258029048a35fc028815f02b6005401683d7006652742e2803f0b3a151c0f38012805b00a419680f900020f0c0164015805200cc07a85c5002901460148034809700241538005049231540214019849231540014009800a0acc002834b069a0064004402f8fa2010a00cc01902d6139c272800f06c900661578029005e07ac358820f096e139422e804500190026002961f00a200241228ba5001200a46bf8005055e0cfc09f94cd2bca00ec06a8087073e0064162802a8013001415787c326fa587c1a680510e9a0cfc1a5826b04be09b41248009009616cc26c82cd026e07f421b809480130924157937d00a608f434f82950086001c4e18379013e4edc1108321070a0024134854280a734dc0214051800a083c22f84f902ca264c09595e4800b01941238004809b00fc0268273009f1e0403b400d801a0084294844115a5000e00183168063000c01840478006072a022c0030c59010e00182ba8083000c578403f800611aa01dc0030ee500e600195a2806f000c4214035800656ea019c003124500b600192ba8057000c853402780063dca012c0031d4d008e0018e5e803f000c871401b80063a8a00cc0032165003e001873f055d003629482350042316c9c085250121002e0018777055e0a0c0804009801a0f3c0074007800621c2002c00300160be400480070032)) (q (ReplayFast.packedGroup 3 0xa40218001007a4a641a5826d00520014124800d01920de404f9731082e50ac020800700260f4c1fb804502a1004e00983cf004e0e6c00f401380360e6c011400f800200a40028249001a1c540174001806a003c0048005006e091427783a910be0002007c005001e000600083c30055003e006800f00b200ca007c005001a1c545948009001e008400e843f119100360068009000a004c0168029055a00c412484f3000600443e88293134e14fc1598b3d0382011cb7680250a6a00541b5402d801a00242798034802700340048005067e0d2c1a68013005200b400c82a70017011c005402d8012003427940138012) (q (ReplayFast.packedGroup 2 0x18c3e8829311b625bc159837703165bb2004c005001a0004003802900120cfc1a5800b054e0062005c00f00520324005400f80520c640084007800200340048005007a001c15682b32dda0124983968b2616005a003c00f000200a4002824900120d2c0038049260e26dc43484ef0afa183412040078002) (ReplayFast.packedGroup 0 0x4014800d019200140038009055a00c400182490022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32047 : (runProg 6 (evenMask 217) (s32047,get4 s32047 0) p32047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h68 h84 h86 h88 h90 h104 h106 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32047 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7071,(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4700 u120 120),Z7725,(R u15 Z764 15)⟩,⟨Z1960,(R (R Z5673 u38 38) u106 106),Z1960,Z1960⟩,⟨(R u113 Z2744 113),(R Z6566 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R Z7177 u82 82),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R (R Z4854 u72 72) u96 96),(R Z7842 u122 122),(R Z1154 u24 24)⟩,⟨Z2152,(R Z5810 u38 38),Z2152,Z2152⟩,⟨(R u127 Z3061 127),(R Z6737 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4142,Z7298,(R Z480 u26 26)⟩,⟨Z1452,(R (R Z5003 u38 38) u96 96),Z1452,Z1452⟩,⟨Z2328,(R Z5966 u68 68),Z2328,Z2328⟩,⟨Z3227,(R Z6837 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),(R Z4502 u120 120),Z7595,(R u79 Z646 79)⟩,⟨(R u36 Z1727 36),Z5183,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2527 113),(R Z6167 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R Z6931 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7112,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u72 72),Z7745,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R (R Z5717 u38 38) u96 96),Z2019,Z2019⟩,⟨Z2806,Z6654,Z2806,Z2806⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z3990 u72 72) u87 87),(R Z7224 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1287,(R Z4879 u72 72),Z1287,Z1287⟩,⟨Z2219,Z5828,Z2219,Z2219⟩,⟨Z3105,(R (R Z6755 u68 68) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z519 15),Z4188,Z7389,(R u15 Z519 15)⟩,⟨Z1493,Z5031,Z1493,Z1493⟩,⟨Z2360,(R Z6015 u68 68),Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R Z6857 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R (R Z4542 u96 96) u120 120),Z7639,Z690⟩,⟨Z1811,(R (R Z5460 u87 87) u96 96),Z1811,Z1811⟩,⟨(R u49 Z2546 49),(R Z6226 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z6981 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,Z7129,(R u1 Z44 1)⟩,⟨(R Z969 u87 87),(R Z4760 u72 72),(R Z7767 u122 122),(R Z969 u87 87)⟩,⟨(R u40 Z2050 40),(R (R Z5736 u96 96) u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2927 49),(R Z6686 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4028 u72 72),(R Z7245 u82 82),(R u15 Z317 15)⟩,⟨Z1356,(R (R Z4898 u72 72) u120 120),Z1356,Z1356⟩,⟨(R u36 Z2247 36),(R (R Z5847 u106 106) u120 120),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3140 63),(R Z6784 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,(R (R Z4360 u87 87) u120 120),Z7441,Z567⟩,⟨(R u90 Z1532 90),(R Z5054 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2395 u106 106),Z6063,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3272 63),(R (R Z6880 u68 68) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z720,(R Z4614 u38 38),Z7661,Z720⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5505 u87 87),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2621 113),Z6310,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,Z7013,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,Z7159,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4812 u72 72) u87 87),Z7804,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2135,(R Z5794 u38 38),Z2135,Z2135⟩,⟨Z3018,(R Z6718 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z424 1),(R Z4086 u38 38),(R Z7267 u82 82),(R u1 Z424 1)⟩,⟨Z1413,(R Z4960 u87 87),Z1413,Z1413⟩,⟨Z2274,(R Z5870 u120 120),Z2274,Z2274⟩,⟨Z3192,(R Z6819 u68 68),Z3192,Z3192⟩⟩,⟨⟨Z607,(R Z4460 u120 120),Z7477,Z607⟩,⟨(R Z1627 u24 24),(R (R Z5145 u96 96) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2493,Z6110,Z2493,Z2493⟩,⟨Z3328,Z6899,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R Z4660 u106 106),Z7694,(R u79 Z744 79)⟩,⟨Z1901,Z5626,Z1901,Z1901⟩,⟨Z2700,Z6511,Z2700,Z2700⟩,⟨Z3596,(R Z7038 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3701,Z7077,(R u1 Z11 1)⟩,⟨(R u15 Z768 15),Z4708,(R Z7729 u122 122),(R u15 Z768 15)⟩,⟨Z1970,(R Z5678 u38 38),Z1970,Z1970⟩,⟨Z2764,Z6583,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R Z7186 u82 82),(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),(R (R Z4858 u72 72) u96 96),Z7846,(R Z1256 u26 26)⟩,⟨Z2156,(R (R Z5815 u38 38) u120 120),Z2156,Z2156⟩,⟨Z3071,(R Z6742 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),(R Z4156 u38 38),Z7332,(R Z484 u26 26)⟩,⟨Z1464,(R (R Z5009 u96 96) u120 120),Z1464,Z1464⟩,⟨Z2342,(R Z5990 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R Z6842 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4511,(R Z7611 u122 122),(R u79 Z657 79)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5189,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2531 113),(R Z6186 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z6943,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,Z7116,(R u65 Z31 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4743 u72 72),Z7755,(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z5721 u38 38) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2826 63),Z6662,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4002 u72 72),(R Z7229 u82 82),(R u86 Z281 86)⟩,⟨(R u90 Z1326 90),(R (R Z4883 u72 72) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨Z3117,(R (R Z6760 u68 68) u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4326 u87 87) u96 96),Z7412,(R u15 Z531 15)⟩,⟨Z1497,(R Z5037 u106 106),Z1497,Z1497⟩,⟨(R Z2369 u38 38),(R Z6023 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),(R (R Z6862 u68 68) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z4550 u96 96),Z7643,Z695⟩,⟨(R Z1815 u100 100),(R (R Z5477 u38 38) u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2550 49),Z6242,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z6989,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,Z7134,(R u65 Z70 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z4765 u72 72) u120 120),(R Z7775 u122 122),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2099,(R Z5746 u96 96),Z2099,Z2099⟩,⟨(R u113 Z2953 113),Z6694,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4036 u72 72),(R Z7249 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1366,(R (R Z4902 u72 72) u120 120),Z1366,Z1366⟩,⟨(R u36 Z2251 36),(R (R Z5851 u106 106) u120 120),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3154 127),(R Z6789 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z580,(R Z4426 u96 96),Z7449,Z580⟩,⟨Z1536,(R Z5098 u87 87),Z1536,Z1536⟩,⟨Z2401,Z6079,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R Z6884 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4624 u106 106),Z7679,(R u15 Z726 15)⟩,⟨(R u36 Z1834 36),(R Z5587 u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,Z7024,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z152,Z3861,Z7163,Z152⟩,⟨(R u86 Z1112 86),(R Z4834 u72 72),(R Z7811 u122 122),(R u86 Z1112 86)⟩,⟨Z2140,(R (R Z5798 u38 38) u106 106),Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R Z6722 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4098,(R Z7281 u82 82),(R u65 Z437 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4964 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5891,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3197,(R Z6824 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z614,(R Z4470 u96 96),Z7483,Z614⟩,⟨(R Z1631 u24 24),(R Z5163 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2502 u104 104),Z6130,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3357,(R Z6905 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4664 u106 106) u120 120),Z7702,(R u79 Z749 79)⟩,⟨Z1912,(R Z5636 u106 106),Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z6530 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7045 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z7081 u122 122),(R u65 Z19 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z4716,Z7735,(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1974 u104 104),Z5694,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6599 u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3931 u96 96),(R Z7192 u82 82),(R u65 Z238 65)⟩,⟨Z1261,(R (R Z4871 u38 38) u72 72),(R Z7850 u122 122),Z1261⟩,⟨Z2191,(R Z5819 u106 106),Z2191,Z2191⟩,⟨Z3086,(R Z6746 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z497 90),Z4168,Z7351,(R u90 Z497 90)⟩,⟨Z1469,(R (R Z5022 u38 38) u106 106),Z1469,Z1469⟩,⟨Z2347,(R Z5998 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z6846 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R Z4524 u96 96),(R Z7629 u122 122),Z669⟩,⟨(R u36 Z1770 36),(R (R Z5432 u87 87) u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2535 113),(R Z6198 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z6968,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,Z7120,(R u1 Z36 1)⟩,⟨Z935,(R Z4747 u72 72),Z7759,Z935⟩,⟨(R u40 (R u36 Z2036 36) 40),(R (R Z5725 u96 96) u106 106),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u40 Z2862 40),(R Z6670 u122 122),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z291,(R (R Z4014 u38 38) u72 72),(R Z7236 u82 82),Z291⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R Z4887 u72 72) u106 106),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2238,(R Z5838 u106 106),Z2238,Z2238⟩,⟨(R Z3121 u122 122),(R Z6769 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4338 u87 87),Z7424,(R u79 Z545 79)⟩,⟨Z1504,Z5042,Z1504,Z1504⟩,⟨Z2378,Z6030,Z2378,Z2378⟩,⟨Z3264,(R Z6872 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z708,(R Z4598 u38 38),Z7649,Z708⟩,⟨(R u36 Z1822 36),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2573 113),Z6262,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,Z6995,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,Z7140,(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),(R (R Z4801 u72 72) u87 87),Z7788,(R Z1044 u22 22)⟩,⟨Z2108,(R (R Z5750 u96 96) u120 120),Z2108,Z2108⟩,⟨(R Z2961 u122 122),Z6703,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4044 u72 72),(R Z7254 u82 82),(R u40 Z368 40)⟩,⟨Z1389,(R Z4910 u96 96),Z1389,Z1389⟩,⟨Z2255,(R Z5857 u120 120),Z2255,Z2255⟩,⟨(R u127 Z3165 127),(R Z6807 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z587,Z4440,Z7455,Z587⟩,⟨Z1553,(R Z5118 u38 38),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6089,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4636,(R Z7684 u122 122),(R u15 Z731 15)⟩,⟨(R u36 Z1838 36),(R Z5603 u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2636 113),Z6442,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,Z7028,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3868,Z7167,Z194⟩,⟨(R u86 Z1122 86),(R (R Z4838 u72 72) u96 96),Z7833,(R u86 Z1122 86)⟩,⟨Z2144,(R Z5802 u38 38),Z2144,Z2144⟩,⟨(R u63 Z3036 63),(R Z6727 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4108,(R (R Z7286 u82 82) u122 122),(R u65 Z447 65)⟩,⟨(R u84 Z1428 84),Z4987,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2293 u100 100),Z5939,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3211,(R (R Z6828 u68 68) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4482,(R Z7487 u122 122),Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z6147,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z6912 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4678,(R Z7711 u122 122),(R u79 Z754 79)⟩,⟨Z1920,(R Z5650 u120 120),Z1920,Z1920⟩,⟨(R u49 Z2719 49),Z6546,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7050 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7106 u122 122),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4726 u120 120),Z7739,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),(R Z5702 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u86 Z2797 86),Z6619,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z249,(R Z3976 u72 72),(R Z7198 u82 82),Z249⟩,⟨(R u90 Z1267 90),(R (R Z4875 u38 38) u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2212,Z5824,Z2212,Z2212⟩,⟨Z3094,(R (R Z6751 u68 68) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z512,Z4176,Z7360,Z512⟩,⟨Z1482,(R Z5027 u38 38),Z1482,Z1482⟩,⟨Z2352,(R Z6009 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z6852 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,(R Z4534 u96 96),Z7633,Z682⟩,⟨Z1791,(R (R Z5445 u38 38) u87 87),Z1791,Z1791⟩,⟨(R u49 Z2542 49),(R Z6215 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,Z6974,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z7125,(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z4753 u72 72) u87 87),Z7763,(R Z941 u20 20)⟩,⟨(R u40 Z2040 40),(R (R Z5732 u96 96) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2881 u24 24),Z6678,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,(R (R Z4022 u72 72) u106 106),(R Z7240 u82 82),Z300⟩,⟨Z1344,(R Z4894 u72 72),Z1344,Z1344⟩,⟨Z2243,(R Z5843 u106 106),Z2243,Z2243⟩,⟨(R u63 Z3127 63),(R (R Z6778 u68 68) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4350 u87 87),Z7434,(R u79 Z556 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5050,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2388,Z6042,Z2388,Z2388⟩,⟨(R u63 Z3268 63),(R Z6876 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z715,(R Z4606 u38 38),Z7655,Z715⟩,⟨(R u36 Z1826 36),(R (R Z5500 u87 87) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2598 49),Z6282,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,Z6999,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z113,Z3842,Z7147,Z113⟩,⟨(R u86 Z1058 86),(R (R Z4808 u72 72) u87 87),(R Z7793 u122 122),(R u86 Z1058 86)⟩,⟨(R Z2130 u106 106),(R Z5790 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,(R Z6710 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R Z4062 u87 87),(R Z7261 u82 82),(R u1 Z414 1)⟩,⟨Z1394,Z4920,Z1394,Z1394⟩,⟨(R u36 Z2259 36),Z5865,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3182,(R Z6815 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z591,Z4452,Z7465,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6098 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z6895,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),Z4648,Z7689,(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),(R (R Z5618 u38 38) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2669 u20 20),Z6479,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3585,(R Z7033 u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R Z7172 u122 122),(R u1 Z201 1)⟩,⟨Z1145,(R (R Z4846 u72 72) u120 120),Z7838,Z1145⟩,⟨Z2148,(R Z5806 u38 38),Z2148,Z2148⟩,⟨(R u127 Z3050 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4120,(R (R Z7291 u82 82) u122 122),Z459⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z4993 u38 38),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2318,(R Z5958 u68 68),Z2318,Z2318⟩,⟨Z3223,(R Z6833 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z630 15),Z4494,Z7586,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5175 u106 106) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),Z6158,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z6921,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4688,Z7721,(R u15 Z760 15)⟩,⟨Z1956,(R Z5659 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2733 113),Z6558,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,Z7057,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7072,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4702,(R Z7726 u122 122),(R u15 Z765 15)⟩,⟨Z1967,(R Z5674 u38 38),Z1967,Z1967⟩,⟨(R u113 Z2745 113),(R Z6567 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7178 u82 82),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z4855 u72 72) u96 96),Z7843,Z1235⟩,⟨Z2153,(R (R Z5811 u38 38) u120 120),Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R Z6738 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z481,(R Z4146 u96 96),Z7301,Z481⟩,⟨Z1454,(R (R Z5005 u96 96) u106 106),Z1454,Z1454⟩,⟨Z2329,(R Z5970 u68 68),Z2329,Z2329⟩,⟨(R Z3228 u122 122),(R (R Z6838 u68 68) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4504 u120 120),(R Z7596 u122 122),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),(R Z5184 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2528 113),(R Z6170 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,Z6934,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7113,(R u65 Z28 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4739 u72 72),Z7746,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2022,(R (R (R Z5718 u38 38) u96 96) u106 106),Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z6655,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z3992 u72 72) u87 87),(R (R Z7226 u82 82) u122 122),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1315 90),(R (R Z4880 u72 72) u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2223,Z5830,Z2223,Z2223⟩,⟨Z3107,(R (R Z6756 u68 68) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z524 15),(R Z4320 u87 87),Z7390,(R u15 Z524 15)⟩,⟨Z1494,(R Z5033 u120 120),Z1494,Z1494⟩,⟨Z2361,(R Z6018 u68 68),Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z6858 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R (R Z4544 u96 96) u120 120),Z7640,Z691⟩,⟨(R Z1812 u100 100),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2547 49),(R (R Z6230 u82 82) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,Z6982,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,Z7131,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4761 u72 72) u106 106),(R Z7768 u122 122),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,(R (R Z5737 u96 96) u106 106),Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z6687 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4030 u72 72),(R Z7246 u82 82),(R u15 Z320 15)⟩,⟨Z1357,(R Z4899 u72 72),Z1357,Z1357⟩,⟨Z2248,(R Z5848 u106 106),Z2248,Z2248⟩,⟨(R u127 Z3151 127),(R Z6785 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z573,(R Z4366 u87 87),Z7444,Z573⟩,⟨(R u90 Z1533 90),(R Z5055 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2397 u106 106),Z6066,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),(R Z6881 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z721,(R Z4616 u38 38),Z7662,Z721⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5506 u87 87) u120 120),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2622 113),Z6330,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R Z7015 u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z7160,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4827 u72 72) u96 96),Z7805,(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2137,(R Z5795 u38 38),Z2137,Z2137⟩,⟨(R u63 Z3019 63),(R Z6719 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4088 u38 38),(R Z7269 u82 82),(R u1 Z426 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4961 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2275,(R Z5872 u120 120),Z2275,Z2275⟩,⟨Z3194,(R Z6820 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z610,Z4464,(R Z7478 u122 122),Z610⟩,⟨(R Z1628 u24 24),(R Z5146 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2496,Z6121,Z2496,Z2496⟩,⟨Z3342,(R Z6900 u122 122),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4661 u106 106) u120 120),Z7695,(R u79 Z745 79)⟩,⟨Z1905,(R Z5633 u106 106),Z1905,Z1905⟩,⟨(R u49 Z2701 49),Z6514,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3602,(R Z7041 u82 82),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,Z7078,(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R Z4710 u120 120),Z7730,(R u79 Z785 79)⟩,⟨(R Z1971 u104 104),(R Z5688 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2775 u22 22),Z6587,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3894 u72 72),(R (R Z7187 u82 82) u122 122),(R u65 Z232 65)⟩,⟨(R Z1257 u26 26),(R (R Z4868 u38 38) u72 72),(R Z7847 u122 122),(R Z1257 u26 26)⟩,⟨Z2158,(R Z5816 u38 38),Z2158,Z2158⟩,⟨Z3073,(R Z6743 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R Z485 u26 26),Z4158,Z7343,(R Z485 u26 26)⟩,⟨Z1465,(R Z5010 u96 96),Z1465,Z1465⟩,⟨Z2343,(R Z5991 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z6843 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4512,Z7624,(R u79 Z658 79)⟩,⟨(R Z1761 u100 100),(R Z5190 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2532 113),(R Z6190 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z6945 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,(R Z7117 u122 122),(R u65 Z32 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4744 u72 72) u106 106),Z7756,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R (R (R Z5722 u38 38) u96 96) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z282,(R Z4004 u72 72),(R Z7233 u82 82),Z282⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z4884 u72 72) u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2235,Z5834,Z2235,Z2235⟩,⟨(R Z3118 u122 122),(R (R Z6761 u68 68) u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4328 u87 87) u96 96),Z7413,(R u79 Z539 79)⟩,⟨Z1499,(R Z5038 u106 106),Z1499,Z1499⟩,⟨(R Z2370 u38 38),(R (R Z6025 u68 68) u122 122),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3260 127),(R Z6869 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R Z4552 u96 96),Z7646,Z702⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R (R Z5478 u38 38) u87 87) u120 120),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2551 49),Z6246,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z6991 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3813,Z7135,(R (R Z87 u68 68) u82 82)⟩,⟨Z1023,(R Z4766 u72 72),Z7783,Z1023⟩,⟨Z2104,(R (R Z5747 u96 96) u120 120),Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R Z6698 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4038 u72 72) u120 120),(R Z7251 u82 82),(R u40 Z357 40)⟩,⟨Z1381,(R Z4903 u72 72),Z1381,Z1381⟩,⟨Z2252,(R Z5854 u120 120),Z2252,Z2252⟩,⟨(R u127 Z3162 127),(R Z6790 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z581,(R Z4428 u96 96),Z7450,Z581⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5099 u87 87) u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6082,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z6885,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4628,Z7680,(R u15 Z727 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5589 u38 38),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2633 113),Z6430,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7025,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3863,Z7164,(R u36 Z156 36)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4835 u72 72) u120 120),(R Z7814 u122 122),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2141,(R (R (R Z5799 u38 38) u106 106) u120 120),Z2141,Z2141⟩,⟨(R u63 Z3030 63),(R Z6723 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R (R Z7282 u82 82) u122 122),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z4980 u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2290 u100 100) u106 106),Z5915,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3199,(R Z6825 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R Z615 u68 68),(R Z4472 u96 96),Z7484,(R Z615 u68 68)⟩,⟨Z1659,(R Z5164 u38 38),Z1659,Z1659⟩,⟨Z2503,Z6131,Z2503,Z2503⟩,⟨Z3372,(R Z6906 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R Z7704 u122 122),(R u79 Z750 79)⟩,⟨Z1917,Z5639,Z1917,Z1917⟩,⟨(R u49 Z2713 49),Z6535,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R Z7047 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7095,(R u65 Z20 65)⟩,⟨Z811,Z4718,Z7736,Z811⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,⟨(R (R Z2779 u22 22) u38 38),Z6610,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3939 u38 38),(R Z7193 u82 82),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),(R (R Z4872 u38 38) u72 72),(R Z7852 u122 122),(R u90 Z1262 90)⟩,⟨Z2197,(R (R Z5820 u106 106) u120 120),Z2197,Z2197⟩,⟨Z3087,(R (R Z6747 u68 68) u122 122),Z3087,Z3087⟩⟩,⟨⟨(R u90 Z499 90),Z4170,Z7353,(R u90 Z499 90)⟩,⟨Z1470,(R Z5023 u38 38),Z1470,Z1470⟩,⟨Z2348,(R Z5999 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3242 63),(R (R Z6847 u68 68) u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,(R (R Z4528 u96 96) u106 106),Z7630,Z671⟩,⟨(R u36 Z1773 36),(R Z5439 u87 87),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2537 113),(R Z6202 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z6969,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7122,(R u1 Z37 1)⟩,⟨Z936,(R (R Z4748 u72 72) u120 120),Z7760,Z936⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5726 u96 96),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2870,(R Z6671 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4016 u38 38) u72 72),(R (R Z7237 u82 82) u122 122),(R u86 Z292 86)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R Z4888 u72 72) u106 106),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2240,(R Z5839 u106 106),Z2240,Z2240⟩,⟨Z3122,(R Z6773 u68 68),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z550 79),(R Z4340 u87 87),Z7428,(R u79 Z550 79)⟩,⟨Z1510,Z5043,Z1510,Z1510⟩,⟨Z2382,Z6031,Z2382,Z2382⟩,⟨(R u63 Z3265 63),(R (R Z6873 u68 68) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R Z4600 u38 38),Z7650,Z710⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5492 u87 87) u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6270,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3506,Z6996,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7141,(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7789,(R Z1046 u22 22)⟩,⟨Z2109,(R (R Z5751 u96 96) u120 120),Z2109,Z2109⟩,⟨Z2976,(R Z6705 u122 122),Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),(R Z4046 u72 72),(R Z7255 u82 82),(R Z374 u24 24)⟩,⟨Z1390,(R Z4912 u38 38),Z1390,Z1390⟩,⟨(R u36 Z2256 36),Z5858,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3166 127),(R Z6808 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z588,(R Z4444 u106 106),Z7457,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5131 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6090,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,Z6891,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),(R Z4638 u120 120),(R Z7686 u122 122),(R u15 Z732 15)⟩,⟨Z1871,(R Z5604 u96 96),Z1871,Z1871⟩,⟨Z2645,Z6454,Z2645,Z2645⟩,⟨Z3575,Z7029,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3873,(R Z7169 u122 122),(R u1 Z195 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4840 u38 38) u72 72),Z7834,(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2145,(R Z5803 u38 38),Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R Z6728 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4110 u120 120),(R Z7287 u82 82),(R u65 Z449 65)⟩,⟨(R u84 Z1429 84),(R Z4988 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2294 u100 100) u106 106),Z5943,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3213,(R Z6829 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z620 15),Z4484,(R Z7488 u122 122),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5169 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z6150,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z6914 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),Z4680,Z7718,(R u79 Z757 79)⟩,⟨Z1922,(R Z5651 u120 120),Z1922,Z1922⟩,⟨(R u113 Z2727 113),Z6547,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,(R Z7051 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,Z7108,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4728 u120 120),(R Z7740 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,Z5704,Z2003,Z2003⟩,⟨(R u86 Z2798 86),Z6622,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z258,(R Z3978 u72 72),(R Z7200 u82 82),Z258⟩,⟨(R u90 Z1268 90),(R (R Z4876 u72 72) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2214,(R Z5825 u120 120),Z2214,Z2214⟩,⟨Z3095,(R (R Z6752 u68 68) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z513 15),(R Z4178 u120 120),(R Z7361 u122 122),(R u15 Z513 15)⟩,⟨Z1490,(R Z5028 u38 38),Z1490,Z1490⟩,⟨Z2354,(R Z6010 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z6853 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z685,(R Z4536 u96 96),Z7634,Z685⟩,⟨Z1808,(R Z5450 u87 87),Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R Z6218 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z6976,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,Z7126,(R u1 Z41 1)⟩,⟨(R u84 Z951 84),(R Z4756 u72 72),Z7764,(R u84 Z951 84)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z5733 u96 96) u106 106),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2912,Z6679,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4023 u72 72) u106 106),(R Z7242 u82 82),(R u15 Z308 15)⟩,⟨Z1349,(R (R Z4895 u72 72) u120 120),Z1349,Z1349⟩,⟨(R u36 Z2244 36),(R (R Z5844 u106 106) u120 120),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3128 63),(R Z6781 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4354 u87 87),Z7436,(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5051 u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2389,Z6050,Z2389,Z2389⟩,⟨(R u63 Z3269 63),(R (R Z6877 u68 68) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z716,(R Z4608 u38 38),Z7657,Z716⟩,⟨(R u36 Z1827 36),(R Z5501 u87 87),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2607 49),Z6286,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3536,(R Z7000 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,Z7149,(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R (R Z4809 u72 72) u87 87),Z7794,(R u86 Z1059 86)⟩,⟨(R Z2131 u106 106),(R Z5791 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2987 u26 26),(R Z6711 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4072,(R Z7262 u82 82),(R u1 Z415 1)⟩,⟨Z1400,(R Z4953 u87 87),Z1400,Z1400⟩,⟨(R u36 Z2260 36),(R Z5866 u120 120),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3186,(R Z6816 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z595,Z4454,Z7474,Z595⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5139 u38 38) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R Z6099 u122 122),Z2454,Z2454⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4652 u106 106),Z7691,(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R (R Z5622 u38 38) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u84 Z2682 84),Z6494,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3589,Z7034,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3879,(R Z7173 u82 82),(R u1 Z207 1)⟩,⟨(R Z1150 u24 24),(R Z4848 u72 72),(R Z7839 u122 122),(R Z1150 u24 24)⟩,⟨Z2149,(R Z5807 u38 38),Z2149,Z2149⟩,⟨(R u127 Z3051 127),(R Z6733 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,(R Z4130 u87 87),(R (R Z7292 u82 82) u122 122),Z460⟩,⟨(R u90 Z1436 90),(R Z4999 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2319,(R Z5959 u68 68),Z2319,Z2319⟩,⟨(R Z3224 u122 122),(R Z6834 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z632 15),Z4496,Z7589,(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6159,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z6922,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4692,(R Z7722 u122 122),(R u15 Z761 15)⟩,⟨Z1957,(R (R Z5660 u96 96) u120 120),Z1957,Z1957⟩,⟨(R u113 Z2738 113),Z6559,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7058,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,Z7074,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4704,Z7727,(R u15 Z766 15)⟩,⟨Z1968,(R Z5676 u38 38),Z1968,Z1968⟩,⟨Z2750,Z6570,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R Z7179 u82 82),(R u65 Z225 65)⟩,⟨Z1247,(R (R (R Z4856 u72 72) u96 96) u120 120),Z7844,Z1247⟩,⟨Z2154,(R Z5813 u38 38),Z2154,Z2154⟩,⟨(R u127 Z3063 127),(R Z6739 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4148 u96 96),(R Z7306 u122 122),(R Z482 u26 26)⟩,⟨Z1455,(R Z5006 u96 96),Z1455,Z1455⟩,⟨Z2330,(R Z5982 u68 68),Z2330,Z2330⟩,⟨(R Z3229 u122 122),(R Z6839 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4506,Z7602,(R u79 Z648 79)⟩,⟨Z1757,Z5186,Z1757,Z1757⟩,⟨(R u113 Z2529 113),(R Z6174 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z6936,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7114,(R u65 Z29 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4740 u72 72) u96 96),(R Z7747 u122 122),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2024 u104 104),(R (R Z5719 u38 38) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2815 63),Z6658,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3998 u72 72),(R Z7227 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1317 90),(R Z4881 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,⟨Z3114,(R (R Z6758 u68 68) u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z529 15),(R Z4322 u87 87),(R Z7396 u122 122),(R u15 Z529 15)⟩,⟨Z1495,Z5035,Z1495,Z1495⟩,⟨Z2364,(R Z6019 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6860 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z4546 u96 96),Z7641,Z692⟩,⟨(R Z1813 u100 100),(R (R Z5462 u87 87) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2548 49),(R (R Z6231 u82 82) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,Z6987,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7132,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4763 u72 72),Z7770,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2084,(R Z5738 u96 96),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6690,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4032 u72 72),(R (R Z7247 u82 82) u122 122),(R u79 Z341 79)⟩,⟨Z1361,(R Z4900 u72 72),Z1361,Z1361⟩,⟨Z2249,(R Z5849 u106 106),Z2249,Z2249⟩,⟨(R u127 Z3152 127),(R Z6787 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z576,(R Z4368 u87 87),Z7445,Z576⟩,⟨(R u86 Z1534 86),Z5056,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2399 u106 106),Z6067,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3274 63),(R (R Z6882 u68 68) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z722,(R Z4618 u38 38),Z7674,Z722⟩,⟨(R u36 Z1832 36),(R (R Z5507 u87 87) u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2623 113),Z6338,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,Z7022,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3858,Z7161,(R Z139 u68 68)⟩,⟨(R u86 Z1110 86),(R (R Z4829 u38 38) u72 72),Z7809,(R u86 Z1110 86)⟩,⟨Z2138,(R (R Z5796 u38 38) u106 106),Z2138,Z2138⟩,⟨(R u63 Z3023 63),(R Z6720 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z429,Z4092,(R Z7279 u82 82),Z429⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4962 u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2278,(R Z5875 u68 68),Z2278,Z2278⟩,⟨Z3195,(R Z6821 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R Z612 u68 68),Z4466,Z7481,(R Z612 u68 68)⟩,⟨Z1629,(R Z5159 u38 38),Z1629,Z1629⟩,⟨Z2499,Z6126,Z2499,Z2499⟩,⟨Z3345,(R Z6902 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4662 u106 106) u120 120),(R Z7696 u122 122),(R u79 Z747 79)⟩,⟨Z1906,(R Z5634 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2705 49),Z6521,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,(R Z7042 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3704,Z7079,(R u1 Z16 1)⟩,⟨(R u79 Z788 79),(R Z4712 u120 120),(R Z7731 u122 122),(R u79 Z788 79)⟩,⟨(R Z1972 u104 104),(R (R Z5690 u106 106) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6590,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3895 u72 72),(R Z7190 u82 82),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z4869 u38 38) u72 72) u106 106),(R Z7848 u122 122),(R Z1259 u26 26)⟩,⟨Z2162,(R Z5817 u106 106),Z2162,Z2162⟩,⟨Z3082,(R Z6744 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z488 90),Z4160,Z7345,(R u90 Z488 90)⟩,⟨Z1467,(R Z5011 u96 96),Z1467,Z1467⟩,⟨Z2344,(R Z5994 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R Z6844 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4518 u38 38) u96 96),Z7625,(R u79 Z659 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5191 u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2533 113),(R Z6194 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,Z6960,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7118,(R u65 Z34 65)⟩,⟨Z917,(R Z4745 u72 72),Z7757,Z917⟩,⟨Z2029,(R (R Z5723 u38 38) u96 96),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6666,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4006 u72 72) u96 96),(R Z7234 u82 82),(R u86 Z283 86)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R Z4885 u72 72) u106 106),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2236,(R Z5835 u120 120),Z2236,Z2236⟩,⟨(R Z3119 u122 122),(R (R Z6762 u68 68) u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4334 u38 38) u87 87),Z7421,(R u79 Z543 79)⟩,⟨Z1500,(R (R Z5039 u106 106) u120 120),Z1500,Z1500⟩,⟨Z2376,(R (R Z6026 u68 68) u122 122),Z2376,Z2376⟩,⟨(R u127 Z3261 127),(R Z6870 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R Z4592 u38 38),Z7647,Z704⟩,⟨(R u36 Z1820 36),(R (R Z5479 u38 38) u87 87),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2568 113),Z6250,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3500,Z6992,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3814,(R Z7136 u122 122),Z88⟩,⟨Z1037,(R Z4767 u72 72),Z7784,Z1037⟩,⟨Z2105,(R Z5748 u96 96),Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R Z6699 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,(R (R Z4040 u72 72) u120 120),(R Z7252 u82 82),Z364⟩,⟨Z1382,(R Z4906 u87 87),Z1382,Z1382⟩,⟨(R u36 Z2253 36),Z5855,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3163 127),(R Z6791 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z582,(R Z4434 u38 38),Z7451,Z582⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5100 u87 87),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6086,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6886,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z728 15),Z4632,(R Z7681 u122 122),(R u15 Z728 15)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R (R Z5599 u38 38) u96 96),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2634 113),Z6434,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,(R Z7026 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3864,Z7165,(R u36 Z159 36)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4836 u72 72),Z7815,(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2142,(R (R Z5800 u38 38) u106 106),Z2142,Z2142⟩,⟨(R u63 Z3031 63),(R Z6725 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4102,(R Z7283 u82 82),(R u65 Z441 65)⟩,⟨(R u90 Z1423 90),(R Z4982 u38 38),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2291 u106 106),Z5931,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3200,(R Z6826 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R Z616 u68 68),(R Z4478 u38 38),(R Z7485 u122 122),(R Z616 u68 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5166,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u104 104),Z6135,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3375,(R Z6907 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z4672 u106 106),Z7708,(R u79 Z751 79)⟩,⟨Z1918,(R Z5647 u120 120),Z1918,Z1918⟩,⟨(R u49 Z2717 49),Z6538,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3618,(R Z7048 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7096,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4720,Z7737,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1976 u104 104),(R Z5699 u120 120),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u86 Z2788 86),Z6611,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z244,(R Z3963 u120 120),(R Z7194 u82 82),Z244⟩,⟨(R u90 Z1264 90),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2209,(R Z5821 u106 106),Z2209,Z2209⟩,⟨Z3091,(R (R Z6748 u68 68) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u90 Z502 90),Z4172,Z7356,(R u90 Z502 90)⟩,⟨Z1471,(R Z5024 u38 38),Z1471,Z1471⟩,⟨Z2349,(R Z6006 u68 68),Z2349,Z2349⟩,⟨(R u63 Z3244 63),(R Z6850 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,(R Z4530 u96 96),(R Z7631 u122 122),Z676⟩,⟨(R u36 Z1774 36),(R (R Z5440 u87 87) u120 120),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2540 113),(R Z6210 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3462,(R Z6970 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,Z7123,(R u1 Z38 1)⟩,⟨Z937,(R Z4749 u72 72),Z7761,Z937⟩,⟨(R u40 Z2038 40),(R Z5727 u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2871 40),Z6674,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4018 u72 72),(R Z7238 u82 82),(R u86 Z293 86)⟩,⟨Z1341,(R Z4889 u72 72),Z1341,Z1341⟩,⟨Z2241,(R (R Z5840 u106 106) u120 120),Z2241,Z2241⟩,⟨(R Z3123 u122 122),(R Z6776 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4342 u87 87) u106 106),Z7429,(R u79 Z551 79)⟩,⟨Z1516,Z5045,Z1516,Z1516⟩,⟨Z2383,(R Z6034 u82 82),Z2383,Z2383⟩,⟨(R u63 Z3266 63),(R Z6874 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z713,(R Z4602 u38 38),(R Z7651 u122 122),Z713⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5495 u87 87),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2594,Z6278,Z2594,Z2594⟩,⟨Z3517,Z6997,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,Z7142,(R u1 Z102 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z4804 u38 38) u72 72) u87 87),Z7791,(R Z1048 u22 22)⟩,⟨Z2121,(R Z5752 u96 96),Z2121,Z2121⟩,⟨Z2977,(R Z6706 u122 122),Z2977,Z2977⟩⟩,⟨⟨Z406,(R Z4048 u72 72),(R (R Z7256 u82 82) u122 122),Z406⟩,⟨Z1392,(R Z4918 u120 120),Z1392,Z1392⟩,⟨(R u36 Z2257 36),Z5859,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3175,(R Z6809 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z589,Z4448,Z7458,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5134,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6091,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),(R Z4640 u120 120),(R Z7687 u122 122),(R u15 Z734 15)⟩,⟨(R Z1892 u38 38),(R (R Z5605 u96 96) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2647,Z6474,Z2647,Z2647⟩,⟨Z3578,(R Z7030 u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3874,Z7170,(R u1 Z199 1)⟩,⟨Z1141,(R (R Z4842 u72 72) u106 106),(R Z7836 u122 122),Z1141⟩,⟨Z2146,(R (R Z5804 u38 38) u120 120),Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z6729 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4112 u120 120),(R (R Z7289 u82 82) u122 122),(R u65 Z450 65)⟩,⟨Z1430,Z4989,Z1430,Z1430⟩,⟨Z2295,(R Z5954 u68 68),Z2295,Z2295⟩,⟨Z3217,(R Z6830 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4490,Z7567,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6151,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R Z6915 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z758,(R Z4682 u120 120),Z7719,Z758⟩,⟨Z1923,(R (R Z5654 u38 38) u96 96),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6551,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,(R (R Z7052 u82 82) u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7109,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4732,Z7742,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R Z5706 u120 120),Z2015,Z2015⟩,⟨(R u86 Z2799 86),(R Z6626 u122 122),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3979 u72 72),(R (R Z7201 u82 82) u122 122),(R Z268 u22 22)⟩,⟨(R u90 Z1271 90),(R Z4877 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2217,Z5826,Z2217,Z2217⟩,⟨Z3096,(R (R Z6753 u68 68) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z517 15),Z4184,Z7364,(R u15 Z517 15)⟩,⟨Z1491,(R Z5029 u106 106),Z1491,Z1491⟩,⟨Z2355,(R Z6011 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z6854 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R Z4538 u96 96),Z7637,Z688⟩,⟨Z1809,(R (R Z5451 u87 87) u120 120),Z1809,Z1809⟩,⟨(R u49 Z2544 49),(R Z6222 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z6977,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R Z7127 u122 122),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),(R (R Z4757 u72 72) u96 96),(R Z7765 u122 122),(R u84 Z952 84)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z5734 u96 96) u106 106),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u49 Z2920 49),Z6682,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4024 u72 72) u106 106),(R Z7243 u82 82),(R u15 Z309 15)⟩,⟨Z1350,(R Z4896 u72 72),Z1350,Z1350⟩,⟨Z2245,(R Z5845 u106 106),Z2245,Z2245⟩,⟨(R u63 Z3137 63),(R Z6782 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z562,(R Z4356 u87 87),Z7439,Z562⟩,⟨(R (R Z1526 u22 22) u26 26),Z5052,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2390,Z6054,Z2390,Z2390⟩,⟨(R u63 Z3270 63),(R Z6878 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z718,(R (R Z4610 u38 38) u120 120),Z7658,Z718⟩,⟨(R u36 Z1828 36),(R (R Z5503 u87 87) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2609 49),(R Z6290 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3538,Z7004,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7151 u122 122),(R u65 Z127 65)⟩,⟨(R Z1075 u87 87),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7795 u122 122),(R Z1075 u87 87)⟩,⟨(R Z2133 u106 106),(R Z5792 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2989 u26 26),(R Z6713 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4078 u96 96),(R (R Z7264 u82 82) u122 122),(R u1 Z420 1)⟩,⟨Z1401,(R (R Z4955 u87 87) u96 96),Z1401,Z1401⟩,⟨Z2261,(R Z5867 u120 120),Z2261,Z2261⟩,⟨Z3188,(R (R Z6817 u68 68) u122 122),Z3188,Z3188⟩⟩,⟨⟨Z603,Z4456,Z7475,Z603⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5141 u96 96) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R Z6102 u82 82),Z2477,Z2477⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4654 u106 106),Z7692,(R u79 Z742 79)⟩,⟨Z1899,(R Z5623 u38 38),Z1899,Z1899⟩,⟨(R u84 Z2688 84),Z6495,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3591,(R Z7035 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R Z7175 u82 82),(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z4850 u38 38) u72 72) u96 96),Z7840,(R Z1151 u24 24)⟩,⟨Z2150,(R (R Z5808 u38 38) u120 120),Z2150,Z2150⟩,⟨(R u127 Z3056 127),(R Z6735 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z466,Z4138,Z7296,Z466⟩,⟨(R u84 Z1440 84),Z5000,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2321,(R (R Z5962 u68 68) u82 82),Z2321,Z2321⟩,⟨(R Z3225 u122 122),(R Z6835 u68 68),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4498,Z7593,(R u15 Z634 15)⟩,⟨Z1712,Z5178,Z1712,Z1712⟩,⟨(R u113 Z2525 113),Z6162,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z6926,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4696,Z7723,(R u15 Z762 15)⟩,⟨Z1958,(R Z5661 u96 96),Z1958,Z1958⟩,⟨(R u113 Z2739 113),Z6562,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,Z7062,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3697,Z7076,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4706,Z7728,(R u15 Z767 15)⟩,⟨Z1969,(R (R Z5677 u38 38) u120 120),Z1969,Z1969⟩,⟨Z2753,Z6579,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z7185 u82 82),(R u65 Z226 65)⟩,⟨Z1248,(R (R Z4857 u72 72) u96 96),(R Z7845 u122 122),Z1248⟩,⟨Z2155,(R (R Z5814 u38 38) u120 120),Z2155,Z2155⟩,⟨Z3068,(R Z6740 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u26 26),(R Z4154 u38 38),Z7321,(R Z483 u26 26)⟩,⟨Z1456,(R Z5008 u96 96),Z1456,Z1456⟩,⟨Z2338,(R Z5986 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z6840 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4510,Z7609,(R u79 Z656 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5187 u120 120),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2530 113),(R Z6182 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,Z6940,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,Z7115,(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4742 u38 38) u72 72),Z7754,(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2025 u104 104),(R (R Z5720 u38 38) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2821 63),Z6659,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4000 u72 72),(R Z7228 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1320 90),(R Z4882 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2229,(R Z5832 u120 120),Z2229,Z2229⟩,⟨Z3116,(R (R Z6759 u68 68) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z530 15),(R Z4324 u87 87),(R Z7397 u122 122),(R u15 Z530 15)⟩,⟨Z1496,(R Z5036 u106 106),Z1496,Z1496⟩,⟨Z2367,(R Z6022 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z6861 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4548 u96 96),(R Z7642 u122 122),Z694⟩,⟨(R Z1814 u100 100),(R (R Z5463 u87 87) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2549 49),Z6234,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z6988,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7133,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4764 u72 72),Z7773,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2087,(R Z5741 u96 96),Z2087,Z2087⟩,⟨(R u113 Z2952 113),Z6691,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4034 u72 72),(R Z7248 u82 82),(R u79 Z344 79)⟩,⟨Z1364,(R (R Z4901 u72 72) u120 120),Z1364,Z1364⟩,⟨(R u36 Z2250 36),(R (R Z5850 u106 106) u120 120),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3153 127),(R Z6788 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,Z4422,Z7448,Z579⟩,⟨(R u86 Z1535 86),(R Z5089 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2400 u106 106),Z6078,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3291 127),(R (R Z6883 u68 68) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z723,(R Z4620 u38 38),(R Z7677 u122 122),Z723⟩,⟨(R u36 Z1833 36),(R Z5508 u87 87),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2624 113),Z6407,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,Z7023,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3860,(R Z7162 u122 122),(R u36 Z150 36)⟩,⟨(R u86 Z1111 86),(R (R Z4831 u72 72) u106 106),Z7810,(R u86 Z1111 86)⟩,⟨Z2139,(R (R Z5797 u38 38) u106 106),Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R Z6721 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u106 106),(R Z7280 u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4963 u87 87) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2287,Z5879,Z2287,Z2287⟩,⟨Z3196,(R Z6823 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R Z613 u68 68),Z4468,(R Z7482 u122 122),(R Z613 u68 68)⟩,⟨(R Z1630 u24 24),(R (R Z5162 u38 38) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2501 u104 104),Z6127,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3352,(R Z6904 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4663 u106 106) u120 120),Z7700,(R u79 Z748 79)⟩,⟨Z1911,(R (R Z5635 u106 106) u120 120),Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6522,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7043 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,Z7080,(R u1 Z18 1)⟩,⟨(R u79 Z791 79),Z4714,(R Z7732 u122 122),(R u79 Z791 79)⟩,⟨(R Z1973 u104 104),(R Z5692 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6591,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3903,(R Z7191 u82 82),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),(R (R Z4870 u38 38) u72 72),Z7849,(R Z1260 u26 26)⟩,⟨Z2189,(R Z5818 u106 106),Z2189,Z2189⟩,⟨Z3085,(R Z6745 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u90 Z491 90),(R Z4164 u106 106),Z7350,(R u90 Z491 90)⟩,⟨Z1468,(R Z5021 u38 38),Z1468,Z1468⟩,⟨Z2345,(R Z5995 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R Z6845 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4520 u38 38) u96 96),Z7627,(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),Z5192,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2534 113),(R Z6195 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,Z6961,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7119,Z35⟩,⟨Z934,(R Z4746 u72 72),(R Z7758 u122 122),Z934⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z5724 u38 38) u96 96),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6667,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4008 u72 72) u96 96),(R Z7235 u82 82),(R u86 Z290 86)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R (R Z4886 u72 72) u106 106) u120 120),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2237,(R Z5836 u120 120),Z2237,Z2237⟩,⟨(R Z3120 u122 122),(R (R (R Z6763 u68 68) u82 82) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4336 u38 38) u87 87),Z7423,(R u79 Z544 79)⟩,⟨Z1503,(R Z5040 u106 106),Z1503,Z1503⟩,⟨Z2377,(R (R Z6027 u68 68) u122 122),Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z6871 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z707,(R (R Z4596 u38 38) u106 106),Z7648,Z707⟩,⟨(R u36 Z1821 36),(R Z5486 u87 87),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2570 113),Z6254,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3503,Z6993,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,Z7139,(R u1 Z89 1)⟩,⟨Z1038,(R (R Z4800 u72 72) u87 87),(R Z7786 u122 122),Z1038⟩,⟨Z2107,(R Z5749 u96 96),Z2107,Z2107⟩,⟨(R u113 Z2958 113),Z6702,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4042 u72 72),(R Z7253 u82 82),(R u40 Z366 40)⟩,⟨Z1388,Z4909,Z1388,Z1388⟩,⟨Z2254,Z5856,Z2254,Z2254⟩,⟨(R u127 Z3164 127),(R (R Z6792 u68 68) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z585,(R Z4436 u38 38),(R Z7452 u122 122),Z585⟩,⟨(R u86 Z1546 86),(R Z5116 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z4634,Z7683,(R u15 Z730 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5601 u96 96) u106 106),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u113 Z2635 113),Z6438,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,Z7027,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z7166 u122 122),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4837 u72 72),(R Z7816 u122 122),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2143,(R (R Z5801 u38 38) u106 106),Z2143,Z2143⟩,⟨(R u63 Z3035 63),(R Z6726 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4106,(R Z7284 u82 82),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R Z4984 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2292 u100 100) u106 106),Z5935,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3201,(R Z6827 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R Z617 u68 68),(R Z4480 u38 38),Z7486,(R Z617 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5167,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u104 104),Z6146,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3376,(R Z6911 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z752 79),Z4676,Z7709,(R u79 Z752 79)⟩,⟨Z1919,Z5648,Z1919,Z1919⟩,⟨(R u49 Z2718 49),Z6539,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,(R Z7049 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7104,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4724 u120 120),Z7738,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u86 Z2789 86),Z6618,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z247,(R Z3974 u72 72),(R Z7196 u82 82),Z247⟩,⟨(R u90 Z1265 90),(R (R Z4874 u38 38) u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2211,(R Z5822 u106 106),Z2211,Z2211⟩,⟨Z3092,(R (R Z6749 u68 68) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R Z507 u106 106),Z4174,Z7359,(R Z507 u106 106)⟩,⟨Z1479,(R (R Z5026 u38 38) u120 120),Z1479,Z1479⟩,⟨Z2351,(R Z6007 u68 68),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6851 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z679,(R Z4532 u96 96),(R Z7632 u122 122),Z679⟩,⟨Z1785,(R Z5441 u87 87),Z1785,Z1785⟩,⟨Z2541,(R Z6214 u82 82),Z2541,Z2541⟩,⟨Z3463,Z6972,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7124,(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z4750 u72 72),(R Z7762 u122 122),(R Z940 u20 20)⟩,⟨(R u40 Z2039 40),(R Z5731 u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2873 40),Z6675,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4020 u72 72),(R Z7239 u82 82),(R Z295 u72 72)⟩,⟨Z1343,(R Z4890 u72 72),Z1343,Z1343⟩,⟨Z2242,(R Z5841 u106 106),Z2242,Z2242⟩,⟨Z3124,(R Z6777 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4344 u87 87) u106 106),(R Z7433 u122 122),(R u79 Z555 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5048 u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2384,Z6038,Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R Z6875 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z714,(R Z4604 u38 38),Z7654,Z714⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5499 u87 87),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u49 Z2597 49),Z6279,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,Z6998,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R Z7144 u122 122),(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z4806 u72 72) u87 87) u106 106),Z7792,(R u86 Z1057 86)⟩,⟨Z2122,(R (R Z5789 u38 38) u106 106),Z2122,Z2122⟩,⟨Z2982,(R Z6707 u122 122),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R Z7260 u82 82),(R u1 Z408 1)⟩,⟨Z1393,Z4919,Z1393,Z1393⟩,⟨Z2258,(R Z5863 u120 120),Z2258,Z2258⟩,⟨Z3177,(R Z6810 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z590,Z4450,(R Z7460 u122 122),Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5135 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6094,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,Z6893,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z735 15),Z4644,Z7688,(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),(R Z5607 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2664 36),Z6476,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3582,Z7031,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,(R Z7171 u122 122),(R u1 Z200 1)⟩,⟨Z1142,(R Z4845 u72 72),Z7837,Z1142⟩,⟨Z2147,(R Z5805 u38 38),Z2147,Z2147⟩,⟨(R u127 Z3049 127),(R (R Z6730 u68 68) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4116,(R Z7290 u82 82),(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z4991 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2300,(R Z5955 u68 68),Z2300,Z2300⟩,⟨Z3219,(R Z6831 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),Z4492,Z7585,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),Z6155,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3403,(R (R Z6916 u82 82) u122 122),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z759 15),(R Z4684 u120 120),Z7720,(R u15 Z759 15)⟩,⟨Z1955,(R (R Z5656 u96 96) u106 106),Z1955,Z1955⟩,⟨(R u113 Z2732 113),Z6555,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,Z7056,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7110,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u72 72),Z7744,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z5707,Z2016,Z2016⟩,⟨(R Z2800 u120 120),(R Z6627 u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3980 u72 72),(R Z7216 u82 82),(R Z269 u38 38)⟩,⟨Z1280,(R Z4878 u72 72),Z1280,Z1280⟩,⟨Z2218,Z5827,Z2218,Z2218⟩,⟨Z3097,(R (R Z6754 u68 68) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R Z7369 u122 122),(R u15 Z518 15)⟩,⟨Z1492,Z5030,Z1492,Z1492⟩,⟨Z2358,(R Z6014 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R (R Z6855 u68 68) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z4540 u96 96),Z7638,Z689⟩,⟨Z1810,(R Z5453 u87 87),Z1810,Z1810⟩,⟨(R u49 Z2545 49),(R Z6223 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z6979,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,Z7128,(R u1 Z43 1)⟩,⟨(R u84 Z953 84),(R (R Z4759 u38 38) u72 72),Z7766,(R u84 Z953 84)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u49 Z2921 49),Z6683,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4026 u72 72),(R Z7244 u82 82),(R u15 Z314 15)⟩,⟨Z1355,(R Z4897 u72 72),Z1355,Z1355⟩,⟨Z2246,(R Z5846 u106 106),Z2246,Z2246⟩,⟨(R u63 Z3139 63),(R Z6783 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z565,(R (R Z4358 u87 87) u120 120),Z7440,Z565⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5053,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2394,Z6062,Z2394,Z2394⟩,⟨(R u63 Z3271 63),(R Z6879 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R (R Z4612 u38 38) u120 120),(R Z7659 u122 122),Z719⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5504 u87 87),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u49 Z2610 49),Z6302,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,Z7006,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,Z7158,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4811 u72 72) u87 87),Z7803,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2134 u106 106),(R (R Z5793 u38 38) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2990 u26 26),(R (R Z6714 u68 68) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4080 u96 96),(R Z7266 u82 82),(R u1 Z423 1)⟩,⟨Z1404,(R (R Z4959 u87 87) u106 106),Z1404,Z1404⟩,⟨(R u36 Z2262 36),(R Z5869 u120 120),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3190,(R Z6818 u68 68),Z3190,Z3190⟩⟩,⟨⟨Z604,(R Z4458 u120 120),Z7476,Z604⟩,⟨Z1619,(R Z5144 u96 96),Z1619,Z1619⟩,⟨Z2492,Z6106,Z2492,Z2492⟩,⟨Z3327,Z6898,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R Z4656 u106 106),Z7693,(R u79 Z743 79)⟩,⟨Z1900,(R Z5624 u38 38),Z1900,Z1900⟩,⟨(R (R Z2694 u100 100) u120 120),Z6510,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3595,(R Z7036 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R Z7176 u82 82),(R u1 Z212 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z7841 u122 122),(R Z1153 u24 24)⟩,⟨Z2151,(R Z5809 u38 38),Z2151,Z2151⟩,⟨(R u127 Z3057 127),(R Z6736 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,Z4140,Z7297,Z472⟩,⟨Z1447,Z5001,Z1447,Z1447⟩,⟨Z2326,(R (R Z5963 u68 68) u82 82),Z2326,Z2326⟩,⟨(R Z3226 u122 122),(R Z6836 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4500,Z7594,(R u79 Z645 79)⟩,⟨(R u36 Z1726 36),Z5179,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2526 113),(R Z6166 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z6929,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),(R Z4698 u120 120),Z7724,(R u15 Z763 15)⟩,⟨Z1959,(R Z5662 u96 96),Z1959,Z1959⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,Z7070,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32047 ok32047)
