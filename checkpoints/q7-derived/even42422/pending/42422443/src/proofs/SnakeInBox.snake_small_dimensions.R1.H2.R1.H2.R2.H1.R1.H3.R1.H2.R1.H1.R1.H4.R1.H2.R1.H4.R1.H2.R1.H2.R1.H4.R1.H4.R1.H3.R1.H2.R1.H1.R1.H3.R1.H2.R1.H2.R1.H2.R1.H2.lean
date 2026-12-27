import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s31535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 9002947947960004640806) (lf 57349)) (node (lf 1319055) (lf 117660831105100) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 8264979109117012951084) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3309929) (lf 1098986073835339836) (lf 5033271307)) (node (lf 3288670247) (lf 7600842263873569800208) (lf 3288670247) (lf 3288670247)) (node (lf 101553310987325458780586000) (lf 622664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1990771) (lf 8559955859918876213260) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233932) (lf 89620398833688) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 61026184060971) (lf 10201169944) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101255893) (lf 963886874261880908) (lf 15101255893) (lf 15101255893)) (node (lf 8389615707) (lf 8560280119092047478796) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393367) (lf 1008913530458210348) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 6862963506918730334248) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 1004411578487455764) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326217) (lf 828752495148138532) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3244363) (lf 1098986072627380266) (lf 1204363)) (node (lf 10805813401) (lf 1135023667417153620) (lf 10805813401) (lf 10805813401)) (node (lf 58829979607051) (lf 9150512896649229615148) (lf 58829979607051) (lf 58829979607051)) (node (lf 1908841) (lf 115461875032146) (lf 1908841) (lf 1908841))) (node (node (lf 42334217674763) (lf 3187075) (lf 945870284111102032) (lf 42334217674763)) (node (lf 128105521160357) (lf 927820693310603280) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410953392339) (lf 117661569302606) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 8560036924712169029644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879528) (lf 8043708241229526974488) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51133398278219) (lf 8043744299713359953998) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 846758097833033748) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627475) (lf 1135014320159031342) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486385306) (lf 113260972589096) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827023) (lf 107763146154020) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 7305757420083579682852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3227987) (lf 115461874925616) (lf 11074183301)) (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 51132727140365) (lf 117659421818926) (lf 51132727140365) (lf 51132727140365)) (node (lf 13355992209000575352874) (lf 1004417079669555274) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 6346382602072256233604) (lf 878287698908119056) (lf 8117513262709334491216) (lf 6346382602072256233604)) (node (lf 102816082649227) (lf 8043744265628499492880) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 138555109113976) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748884) (lf 945832893065068556) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117108525670547) (lf 878297596123529256) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 9297933718055750565916) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 666609717040283660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 936856484565352468) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1008898681950765096) (lf 516155) (lf 516155)) (node (lf 942187) (lf 122608701194278) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 7748542328248197529636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751668231) (lf 3277149) (lf 1098999263142838320) (lf 2751668231)) (node (lf 88859811084653856798556166) (lf 756683907336044560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8191291231262545068174) (lf 12214435894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 1044950569250971730) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 11745222791) (lf 11745222791)) (node (lf 33538393350157) (lf 7600815246673852039192) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206597) (lf 1008919572671742024) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926621122665) (lf 909834886264209420) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 878297596391964716) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 963856087936204828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057741) (lf 945832893937762316) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 6789149506826970382372) (lf 8658067577) (lf 8658067577))) (node (node (lf 6936696433977169445004) (lf 107214866546746) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 9297942734051098345516) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 13154115632) (lf 1597603) (lf 1597603)) (node (lf 3408175) (lf 828753594659766310) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 846770192460939306) (lf 155659)) (node (lf 1826971) (lf 123158389325900) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1008900880974020652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1098979471933562936) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3482023) (lf 9003056046445689634876) (lf 9597722763)) (node (lf 31339370061861) (lf 9664266256) (lf 31339370061861) (lf 31339370061861)) (node (lf 15101206735) (lf 14630469704) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 738667307924226060) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 963859940656201752) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 123155503644696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101255833) (lf 981902372551442508) (lf 15101255833) (lf 15101255833)) (node (lf 8255135803) (lf 6936714443421567451156) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416458905) (lf 11678277678) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 7822194198753371848744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 1004417076045676564) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3260685) (lf 936838887815643172) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3391821) (lf 107764085309488) (lf 1597587)) (node (lf 10805780625) (lf 1135024766928781398) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 8265105209906579554348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004680) (lf 127556503011423) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217805837) (lf 3416479) (lf 990907379896516690) (lf 42334217805837)) (node (lf 1044936279962468516) (lf 1134986279256653840) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120410819158163) (lf 138552290541646) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 882798994848563212) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369121227708629008) (lf 756690504137375772) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 121510733439179) (lf 8265123242996786741326) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 990873288056373268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 13087752250) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 123156577386536) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 936838888822538276) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3391773) (lf 8117414159328276348964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3391829) (lf 936857579513495600) (lf 1105927)) (node (lf 10773348923201055662114) (lf 85771570872336) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535523139655) (lf 138550143057966) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925291) (lf 1044957722653294666) (lf 1925291) (lf 1925291))) (node (node (lf 774704907278172292) (lf 878297594512916496) (lf 9003002015344788996178) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 8265123208911926280208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916741) (lf 102259682246714) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 882803392895139852) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 837761900606865448) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 100066027552796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 1004393985764278284) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 1098986071150985236) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 16644333688) (lf 103914386186389) (lf 103914386186389)) (node (lf 12617973920) (lf 954855485617045544) (lf 12617973920) (lf 12617973920)) (node (lf 1990885) (lf 1004418176765280294) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 7748569349845961801764) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751668241) (lf 3440993) (lf 945863685833375794) (lf 2751668241)) (node (lf 127005338443943) (lf 9297915697060171284496) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712209) (lf 119858981978166) (lf 1712209) (lf 1712209)) (node (lf 1958095) (lf 1044957723861254236) (lf 1958095) (lf 1958095))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 9297915701458217795608) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 1008922871206674504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130805) (lf 1044942875085570060) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159251) (lf 878301994438541356) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 927827290380402716) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 1044957718492545036) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 7674593222366639472676) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1008913531397734458) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 11543347244) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 122609103093808) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 1044926379994775590) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1044928579018031146) (lf 1138821)) (node (lf 999887088542466190) (lf 981897981551394894) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047094345) (lf 954857684640301100) (lf 7047094345) (lf 7047094345)) (node (lf 15638257863) (lf 1004423675799896124) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3309941) (lf 990900782826750022) (lf 11476787339)) (node (lf 57728185999397) (lf 117657408552976) (lf 57728185999397) (lf 57728185999397)) (node (lf 123159329751184) (lf 13825065036) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 1135014318682636312) (lf 3422773267) (lf 3422773267)) (node (lf 96218677297294) (lf 83567984574488) (lf 96218677297294) (lf 96218677297294)) (node (lf 16711950489) (lf 1008926169741606988) (lf 16711950489) (lf 16711950489)) (node (lf 16980598971) (lf 7748371182666264117268) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 878304193596047406) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 9297933724652820332584) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1044916484390510612) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 1098968476816900132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3440975) (lf 936849882931986480) (lf 172037)) (node (lf 15100813457) (lf 1135030264486920288) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 9298167914032467279916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712016103) (lf 936857580520210502) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 1098999268511744092) (lf 81000834017453136196747268)) (node (lf 32438747504683) (lf 1008885487811264528) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056162730178) (lf 123159664394326) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 8560054939110678544396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182728842672787832836) (lf 981891931620196380) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 133603213631667) (lf 8264898035527627112476) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139035) (lf 8265105231896812109908) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 7305757411287486660628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025429) (lf 1597512) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 7896026211044618059816) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 1044925280483532836) (lf 15101304993) (lf 15101304993)) (node (lf 3359007) (lf 909834887874822180) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 1098989367538040880) (lf 4765048839)) (node (lf 774711505958748292) (lf 8264843985735028801552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405666967755) (lf 963865983540854830) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 990906273606893648) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 26941055131685) (lf 6346382606463792283672) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704470319301) (lf 117653516157000) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 7748461250260765179916) (lf 16712130743) (lf 16712130743))) (node (node (lf 954846693886673028) (lf 927848736896958504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 113260167282716) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 107761535541260) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 7748569341049868779540) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 107214598111286) (lf 88521223348365) (lf 88521223348365)) (node (lf 1507488) (lf 8265069178910537269288) (lf 1507488) (lf 1507488)) (node (lf 1990887) (lf 1099000915765919782) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 8117513238520078680100) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061028098951397380) (lf 3539297) (lf 936856486981271608) (lf 9740061028098951397380)) (node (lf 6715398561535624495238) (lf 774698305845559312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750412361) (lf 12482838586) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1099005867393450088) (lf 16040911055) (lf 16040911055))) (node (node (lf 26940249612301) (lf 774708756306296856) (lf 26940249612301) (lf 26940249612301)) (node (lf 11611234445) (lf 8043555118842196099096) (lf 11611234445) (lf 11611234445)) (node (lf 12618104422856248573974) (lf 1135024762163740744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 7748542315054057996300) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 107213927055404) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 1134992876326453276) (lf 12416639129) (lf 12416639129)) (node (lf 123709890978005) (lf 1004393986301149204) (lf 123709890978005) (lf 123709890978005)) (node (lf 3285391) (lf 765702099828031524) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 116559171977288) (lf 778273) (lf 778273)) (node (lf 47834057990151) (lf 119858310889516) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 122610311200816) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 936856485773312038) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 882808892466626602) (lf 1138823)) (node (lf 6509830173) (lf 981901280086278228) (lf 6509830173) (lf 6509830173)) (node (lf 43435877294091) (lf 7822347323339725979692) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577781959) (lf 111063828521034) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3408249) (lf 945866985576218698) (lf 13624500363)) (node (lf 7046897705) (lf 138548129792016) (lf 7046897705) (lf 7046897705)) (node (lf 102157552558725185994768402) (lf 15033172044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 8560027917512914272268) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 981868287690899480) (lf 26941189365801) (lf 26941189365801)) (node (lf 136353804877976) (lf 1135043453861691468) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250171) (lf 8560036929110215540756) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 963877534318641198) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001260109979) (lf 100066832859176) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 1004393987374891044) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 7674674287159932289060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 990895278289027120) (lf 2483200005)) (node (lf 352291) (lf 83572547584016) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 11677532206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016041) (lf 1044957722384859206) (lf 16712016041) (lf 16712016041))) (node (node (lf 95118293049483) (lf 3473791) (lf 8117513257211776352326) (lf 95118293049483)) (node (lf 96218878664843) (lf 8265069165716397735952) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 136354072559706) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 846753699786522636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046450943836164) (lf 774711497837576227) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1089973376620322978) (lf 6715389547731715719196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407790235) (lf 9298167937122211463254) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549853) (lf 8117414150532183326740) (lf 16980549853) (lf 16980549853))) (node (node (lf 51131384569877) (lf 14227767331) (lf 51131384569877) (lf 51131384569877)) (node (lf 12684992669) (lf 92364077596712) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 1004400584578973734) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 1098986072224727076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 1098992666072973360) (lf 13355901063)) (node (lf 1026915284114751620) (lf 92368640737296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813078204559) (lf 1008901980485681198) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072805) (lf 1098992666073096272) (lf 2072805) (lf 2072805))) (node (node (lf 11745239183) (lf 107212048007184) (lf 11745239183) (lf 11745239183)) (node (lf 24741897609229) (lf 6346436649659320827928) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 138546787221576) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 8117414146134136815628) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 1008913530189774888) (lf 3691192343) (lf 3691192343)) (node (lf 828762948696850582) (lf 136349911810076) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 909804096918732812) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 8560280123490093989908) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 963877534855512118) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 9298167911833444024360) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 990885382885965866) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 9003001990056021557284) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205152083657228292) (lf 3309923) (lf 8117513249515194957880) (lf 9740205152083657228292)) (node (lf 8486322024707295297670) (lf 9150359758868735950864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388905489) (lf 119859250413626) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958097) (lf 882786900220477452) (lf 1958097) (lf 1958097))) (node (node (lf 114908697059469) (lf 13087473688) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684992653) (lf 9297942723055982067736) (lf 12684992653) (lf 12684992653)) (node (lf 16577650887) (lf 963883575726948428) (lf 16577650887) (lf 16577650887)) (node (lf 1121531563521933496) (lf 9002947933666353479692) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214797333) (lf 963864889196724268) (lf 2214797333) (lf 2214797333)) (node (lf 12416524441) (lf 9298140883638609985564) (lf 12416524441) (lf 12416524441)) (node (lf 121510733455517) (lf 1004403881905946644) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178761) (lf 7305676355290286866468) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 123156241842248) (lf 778263) (lf 778263)) (node (lf 98531217821732469624815622) (lf 819749695282135084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876133) (lf 107764085678130) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 8560181054193896308774) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 8117513239619590307878) (lf 90117)) (node (lf 1826977) (lf 119857706909772) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 94563100852268) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449944167) (lf 107764488331320) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3342697) (lf 8117513251714218213436) (lf 5033287691)) (node (lf 57727649128487) (lf 8264925050528321617936) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396576851988690042896) (lf 13825065032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679251) (lf 9002677717688710758412) (lf 7852679251) (lf 7852679251))) (node (node (lf 114359947894926) (lf 107212584878104) (lf 114359947894926) (lf 114359947894926)) (node (lf 26941189316623) (lf 113259898847256) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711868629) (lf 981901273039798348) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 9003001976861882023948) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 1135001675037114412) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064487979) (lf 774711499716657192) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 909808494965243924) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178765) (lf 846766893926055972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3260747) (lf 8117477213021594533930) (lf 1335435)) (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 9298086849239174463532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 122609640964178) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957921293) (lf 3219847) (lf 990906280384888912) (lf 24740957921293)) (node (lf 101166412513444) (lf 954842291477479440) (lf 101166412513444) (lf 101166412513444)) (node (lf 133605092925651) (lf 119860592590926) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 765688905688498188) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 6346436651858344083484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 67626072694859) (lf 8265105228598277226574) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558109) (lf 107762072027156) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111123) (lf 12215148598) (lf 14698111123) (lf 14698111123)) (node (lf 1126002723126591642) (lf 116559507521576) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 122608701177892) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 7453331372673524531236) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 120959433146416) (lf 13221666949)) (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 12249052440094493458444) (lf 119858445107246) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958123) (lf 945866978798223434) (lf 1958123) (lf 1958123))) (node (node (lf 702640716170477700) (lf 878294295977984016) (lf 8560235120479169036368) (lf 702640716170477700)) (node (lf 129205167055019) (lf 8265105194513416765456) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 963870381587365942) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 990868890009862156) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 11275624488) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258007) (lf 95667980976156) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 1004384090159480844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 945863683820109844) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 15033172003) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 1116985074618269736) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1004411579695415334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 8117477209723059650596) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151879) (lf 3318163) (lf 1099005860212703280) (lf 4899151879)) (node (lf 88859811120682653817520134) (lf 7600815242275805528080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297806) (lf 113261912113206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1044957723190165586) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 981891930814890000) (lf 13892706439) (lf 13892706439)) (node (lf 33538124849165) (lf 7822176175558769311768) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330671253) (lf 1135020364117164104) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 936856484028481548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 11544059948) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 981870486714122268) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 990868890009985036) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067553) (lf 6936723459416915230756) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 927848738104918074) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125358554259650) (lf 100067101294636) (lf 125358554259650) (lf 125358554259650)) (node (lf 8929278100447367282850) (lf 14966882352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440943) (lf 107763279986726) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3277117) (lf 107763548422186) (lf 286739)) (node (lf 1237135) (lf 138551552344140) (lf 1237135) (lf 1237135)) (node (lf 57729796874311) (lf 1116987273641525292) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 107764756766780) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3178869) (lf 909835989533933638) (lf 10403029131)) (node (lf 3288670245) (lf 9664299024) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573265) (lf 15033172040) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332147) (lf 6789140486433576091660) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 963877532842246168) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 136349643374616) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868569) (lf 1008923970718318668) (lf 16711868569) (lf 16711868569)) (node (lf 16980599027) (lf 7305649324896429572116) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278484) (lf 11677491246) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 7895981175048344272936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 1004418175557320724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293453) (lf 945846087204601892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 936846584397054000) (lf 7158066364012550996100)) (node (lf 1319065) (lf 1008926176385433690) (lf 1319065) (lf 1319065)) (node (lf 129207314800843) (lf 9298122878036193493036) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196222757368004648) (lf 127558315704424) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 1044950575425060946) (lf 80999653353768227677749252)) (node (lf 127555698237606) (lf 927820693310636048) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361377491) (lf 123159530176596) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 7305676342096147333132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 756690504405811228) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 9150566958536455831630) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227422780) (lf 1098959680723877908) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8043618171440365453450) (lf 589859) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 136350717116456) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095471648) (lf 1004418176631062564) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473693) (lf 8560136017098110894116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 122887) (lf 3539285) (lf 990900775847247920) (lf 122887)) (node (lf 88255274378863047984037892) (lf 702640711539064848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465358) (lf 819750794525327406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1098989367538212938) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 9663963152) (lf 9003056058540317540434) (lf 774704907479523460)) (node (lf 8633913990596238000266) (lf 9150566924451595370512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443416787) (lf 8265105217603160948794) (lf 16443416787) (lf 16443416787)) (node (lf 16712130803) (lf 7748434228663000907788) (lf 16712130803) (lf 16712130803))) (node (node (lf 702645114753925252) (lf 92369916067880) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957927) (lf 102265050841116) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 765688908842614796) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 9002902902068126203924) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (node (lf 1540280) (lf 981877083783921704) (lf 1540280) (lf 1540280)) (node (lf 1876163) (lf 990883183862710310) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 8117504231320823922724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899151889) (lf 3473761) (lf 8117513246216660074546) (lf 4899151889)) (node (lf 100616656707719) (lf 94567664025616) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523156041) (lf 123157516910646) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958063) (lf 1098999263142862940) (lf 1958063) (lf 1958063))) (node (node (lf 3288473615) (lf 1135014318145765392) (lf 3288473615) (lf 3288473615)) (node (lf 11611234469) (lf 94568200896536) (lf 11611234469) (lf 11611234469)) (node (lf 1761367) (lf 981902372551442504) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 1098986070614114316) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 878304193461829676) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 963856087936237596) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 1098955282677751820) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 7748380198661611896868) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 1135014320964337722) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 113261241024556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 114355585286192) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 8560118003799113007142) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1098971775351783466) (lf 1204357)) (node (lf 1318945) (lf 1008919577168183374) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 981879282807177260) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1098981670956818492) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3342709) (lf 1044943978355294278) (lf 13624270987)) (node (lf 7046766629) (lf 119856431841296) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 14227767372) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 7674584201973245181964) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 756694358065217564) (lf 5570256915) (lf 5570256915)) (node (lf 130853629149350) (lf 963853888912949272) (lf 130853629149350) (lf 130853629149350)) (node (lf 136354475983060) (lf 1117012562409111628) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846315739) (lf 8117306064141126238228) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 107214061240366) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 95668786282536) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 1044957719029415956) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 6936777502612443775012) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3457359) (lf 1044936275599491120) (lf 303109)) (node (lf 1843361) (lf 5756068777307456864272) (lf 1843361) (lf 1843361)) (node (lf 981897982089117834) (lf 9298276000423524368428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257833) (lf 1004417079401119814) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 1099005865581510760) (lf 81000834017453136398098436)) (node (lf 90068884478223274941366282) (lf 1134986279256686608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 136353804124246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 9002776796880513089548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 83418980732527781374738436) (lf 1008895937198424092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 133602945163411) (lf 9297915703657241051164) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 8265123246295321624660) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 7453331363877431509012) (lf 16980599005) (lf 16980599005))) (node (node (lf 33537319477269) (lf 1597516) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091067) (lf 8264961092519480180776) (lf 16980091067) (lf 16980091067)) (node (lf 15101206689) (lf 1044957720103157796) (lf 15101206689) (lf 15101206689)) (node (lf 3408159) (lf 936856485639094308) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 945870276460675120) (lf 11208351879)) (node (lf 1026915284316102818) (lf 9297861653864642740240) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 131405666967751) (lf 1008901980485648430) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 1004423677142073424) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 878301992559493136) (lf 5301985295) (lf 5301985295)) (node (lf 33538393350187) (lf 85772107743256) (lf 33538393350187) (lf 33538393350187)) (node (lf 117112149942421) (lf 119852807848008) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 882808890453360652) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 954870334661230632) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 117658213859356) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 122608700981260) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 8117504222524730900500) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638229) (lf 107214598144054) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 9298086847040151207976) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 107763548807210) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 8560235096289913225252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083120275460) (lf 3162467) (lf 990899682509815864) (lf 9740205152083120275460)) (node (lf 8486322024707362447522) (lf 7600833256674315042832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523123217) (lf 12482871354) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 878296495538143256) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915460010125) (lf 8264916047727113371672) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134471) (lf 1008926169741606984) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 8117477196528920117260) (lf 16712114409) (lf 16712114409))) (node (node (lf 7896026202252887867526) (lf 927836092177694764) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 7896134290838605381660) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1004396185324437524) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 6789167521225479897124) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 116561319460936) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 123156845821996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241445) (lf 127550328922160) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 990899681301856294) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 891820489767960618) (lf 1204359)) (node (lf 2214797329) (lf 1008922875703066708) (lf 2214797329) (lf 2214797329)) (node (lf 58829979623499) (lf 7896134299634698403884) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 122609104093258) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 990902981850005578) (lf 7453250302387237781643)) (node (lf 101716168335525) (lf 819734301850910736) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 16643981388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 9002749775282748817420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 10469269532) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365777) (lf 1008889885857775640) (lf 26941189365777) (lf 26941189365777)) (node (lf 136354475983000) (lf 7896161339924160348238) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 9002758786880050085908) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 981891932828155950) (lf 10537361547) (lf 10537361547)) (node (lf 846779546229620890) (lf 102265856147496) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843423) (lf 765702102982148132) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 7748461263454904713252) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 108864805060656) (lf 10000375941)) (node (lf 417827) (lf 684626313029550096) (lf 417827) (lf 417827)) (node (lf 51132727140427) (lf 11677564974) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117020816129425576) (lf 1098987168514957382) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720901) (lf 3506559) (lf 8117513259410799607882) (lf 86321394720901)) (node (lf 129204361732267) (lf 7896161305839299887120) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 138553095848026) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 107761535156236) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10182981046451145187332) (lf 774711505823563816) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1089971177395601554) (lf 774704902646890524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675210) (lf 122606687084582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549821) (lf 8560136008302017871892) (lf 16980549821) (lf 16980549821))) (node (node (lf 51131384569869) (lf 14227767363) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091053) (lf 927833887450136616) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 1004403883113906214) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 7748524313849688014884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 990907372917112880) (lf 13356032135)) (node (lf 1368103) (lf 6715371526736136437776) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 8265069182209072152622) (lf 131405532717199) (lf 131405532717199)) (node (lf 1876141) (lf 990907372917112895) (lf 1876141) (lf 1876141))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 13892722831) (lf 13892722831)) (node (lf 33538124898317) (lf 92369177608216) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416773) (lf 954876376337989704) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 8560136003903971360780) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 1134999476013858856) (lf 5838675991) (lf 5838675991)) (node (lf 1107986675685277862) (lf 138548935098396) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555767885) (lf 1004413776973873164) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 9003056024455457079316) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 981891933365026870) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1004423674591936554) (lf 1925283) (lf 1925283)) (node (lf 3440941) (lf 9003056033251550101540) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138699) (lf 3342691) (lf 909834889485434940) (lf 1138699)) (node (lf 1384489) (lf 9297933711458680799248) (lf 1384489) (lf 1384489)) (node (lf 53331750395921) (lf 123157785346106) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040927441) (lf 7674512144379207122956) (lf 16040927441) (lf 16040927441))) (node (node (lf 114909770817677) (lf 878301993096364056) (lf 114909770817677) (lf 114909770817677)) (node (lf 846771849111306380) (lf 100065759117336) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430036119) (lf 981897974504865868) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 8117513225325939146764) (lf 2056315) (lf 2056315))) (node (node (lf 3825410069) (lf 963877534184423468) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 6420241649148895789096) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766813) (lf 1004406080929234964) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 7674611236765148987428) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 123158389325896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 7600878308063751618604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 122608701292594) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 7674755353052736733222) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 8560280133385698639910) (lf 155653)) (node (lf 1269911) (lf 119859854393420) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 927836086473392172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986815079) (lf 122608701341752) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033385995) (lf 3457387) (lf 8560280145480326545468) (lf 5033385995)) (node (lf 3825541159) (lf 100065222246416) (lf 3825541159) (lf 3825541159)) (node (lf 12396644407632502292496) (lf 14227767368) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7852679219) (lf 6125057699778824273932) (lf 7852679219) (lf 7852679219))) (node (node (lf 114359947894924) (lf 927848735823216664) (lf 114359947894924) (lf 114359947894924)) (node (lf 61026184060967) (lf 116558433779736) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150809) (lf 1008922871206674508) (lf 14430150809) (lf 14430150809)) (node (lf 8255332411) (lf 9003056020057410568204) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805780629) (lf 1135014320024813612) (lf 10805780629) (lf 10805780629)) (node (lf 67623924949035) (lf 774711499985092648) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232520916) (lf 1004413777510744084) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3195149) (lf 107763145768996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3293515) (lf 9002947950159027896362) (lf 1597579)) (node (lf 1319069) (lf 1008923975214694486) (lf 1319069) (lf 1319069)) (node (lf 99740291179273090748661770) (lf 8265096202707324796972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738633) (lf 120959433171036) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143965709) (lf 3375485) (lf 1044949475913433168) (lf 42333143965709)) (node (lf 1044936279962468516) (lf 1008885487811231760) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118211795902611) (lf 123159127523406) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681444) (lf 6789167508031340363788) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 107212853280796) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 6420223628153316507676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 936830091722620948) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 13087719478) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 117659019165736) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695248) (lf 1004411579561197604) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326235) (lf 7674692301558441803812) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221798021) (lf 3293523) (lf 127556503011376) (lf 13221798021)) (node (lf 1351717) (lf 6346382602065745772560) (lf 1351717) (lf 1351717)) (node (lf 1495245659191222284) (lf 123156980039726) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2056427) (lf 1004423676739420234) (lf 2056427) (lf 2056427))) (node (node (lf 774698310208405636) (lf 774708755769425936) (lf 9003002014245277368400) (lf 774698310208405636)) (node (lf 6862972516324592599178) (lf 9150548910053085855760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308438262509879316) (lf 1008906378532159542) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147479) (lf 1044912086343614476) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525703317) (lf 13087604776) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 783712101901647900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 738667311078342668) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 990899680093896724) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 15033172035) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 1134999473396187176) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1004413778718703654) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 8560199067492894195748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677860869) (lf 3375457) (lf 882808893003497522) (lf 1677860869)) (node (lf 100617059377319) (lf 8264898028930557345808) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125265038) (lf 116560447045686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958123) (lf 1098993765584724050) (lf 1958123) (lf 1958123))) (node (node (lf 13892968591) (lf 1008895936393117712) (lf 13892968591) (lf 13892968591)) (node (lf 11068316686594672508940) (lf 8043537104443686584344) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 134705007206549) (lf 963886874261880904) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515448) (lf 945863683283238924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 13087637548) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 1008892084880998428) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057693) (lf 1004423672578670604) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 882796797435887652) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 963877535123947578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561454579844) (lf 102266124582956) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 108858027065392) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 891803990382477350) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 936842186350526506) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 954876383787122766) (lf 1826967) (lf 1826967)) (node (lf 5436416071) (lf 1135001672419442732) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 122608701374524) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3195253) (lf 936857587298205766) (lf 11476770955)) (node (lf 57727649128485) (lf 113259361976336) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448465) (lf 16643981384) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 6936714439023520940044) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 981891931351760920) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971431) (lf 138548666662936) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950549) (lf 1117010363385823308) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 7453223277486374420500) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 8043555127638289121320) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 990873288258060308) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326221) (lf 990882084149395492) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3359055) (lf 990889780730806320) (lf 1089541)) (node (lf 15100813465) (lf 1135026965952036954) (lf 15100813465) (lf 15100813465)) (node (lf 120410416439435) (lf 8265123224305089069100) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282128667113555558440) (lf 134153572876383) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 1098993770953605202) (lf 81000834017446539126980612)) (node (lf 127555698237604) (lf 954842291477512208) (lf 127555698237604) (lf 127555698237604)) (node (lf 133605092909203) (lf 136353669906516) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 7674611223571009454092) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15944596496403) (lf 963877533110681628) (lf 15944596496403) (lf 15944596496403)) (node (lf 11289920813158002606098) (lf 7822176177757792567324) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 9298140911126400680014) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025498824769596) (lf 9002839851673342902292) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1286173) (lf 1335368) (lf 1286173) (lf 1286173)) (node (lf 1423171021246398492) (lf 138549740404776) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 12987084341976450596896) (lf 990882084351082532) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490077) (lf 9002857874867945439268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3359063) (lf 936859778536783920) (lf 319495)) (node (lf 10773348921001831055364) (lf 702640711807500304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929432590) (lf 95662612480046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 945870277333106768) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 10939924496) (lf 9003056064037875679324) (lf 1171471)) (node (lf 8633913991695749628042) (lf 9150593946049359642640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 113254932774984) (lf 14295916693) (lf 14295916693)) (node (lf 16712130791) (lf 882806691430072332) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822122132367603810436) (lf 107213658587176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 10469572636) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 76972189679628) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 7748542319452104507412) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 16912769148) (lf 103914386186381) (lf 103914386186381)) (node (lf 12617973920) (lf 1008898681950797864) (lf 12617973920) (lf 12617973920)) (node (lf 1876131) (lf 1004423674323501094) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 8560226089090658467876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899282961) (lf 3490145) (lf 8560136028093227171896) (lf 4899282961)) (node (lf 127005875314855) (lf 6715389541134645952528) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412365) (lf 136351656640566) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 1099000919389798492) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473613) (lf 878287699444989976) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 774702703623634968) (lf 103915460059277) (lf 103915460059277)) (node (lf 47834326425623) (lf 1008923970718318664) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 8117459182130410602508) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 94568939323436) (lf 12282159239) (lf 12282159239)) (node (lf 11511308765289750265880) (lf 981870486714155036) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718491165) (lf 738671709124853780) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227907) (lf 8117315080136474017828) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 13086851144) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 116559775957036) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 115455096930352) (lf 1908965) (lf 1908965)) (node (lf 3309873) (lf 8560136018197622521894) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 882803394908405802) (lf 1335429)) (node (lf 2214830105) (lf 1008919579315667022) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 1008900880974053420) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 108864805265478) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3252619) (lf 1098987173883838534) (lf 11476885643)) (node (lf 3825606697) (lf 123154966773776) (lf 3825606697) (lf 3825606697)) (node (lf 50033618231379) (lf 14362001484) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 7748371178268217606156) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 878296495806578716) (lf 5570453523) (lf 5570453523)) (node (lf 130853629149326) (lf 927825091357147160) (lf 130853629149326) (lf 130853629149326)) (node (lf 123159665344664) (lf 1135026961187029068) (lf 123159665344664) (lf 123159665344664)) (node (lf 16846315707) (lf 8560027921910960783380) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644171) (lf 107214061273134) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393243) (lf 783718698971414568) (lf 138001394393243) (lf 138001394393243)) (node (lf 778331) (lf 1098959680724000788) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 7748434241857140441124) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 107764756480048) (lf 1409392645)) (node (lf 303139) (lf 6198790635077291409424) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 100067235512366) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712016101) (lf 1004418178912763974) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321394720907) (lf 3408255) (lf 7674755370644922777670) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 7822347307946563190800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 138552827412566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 801717702841729036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046451145187346) (lf 1008913529384468508) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 133603213598867) (lf 6420241642551826022428) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598973) (lf 7674692292762348781588) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537050976269) (lf 13825761358) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399599773) (lf 837761894499958824) (lf 103916399599773) (lf 103916399599773)) (node (lf 1013431976714698912) (lf 1098968476817285156) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440927) (lf 990899681167638564) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 990906273405468720) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 6346436645261274316816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858267791) (lf 1116988373153153070) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072811) (lf 1044949469739343952) (lf 2072811) (lf 2072811))) (node (node (lf 9731956875) (lf 878304191582781456) (lf 9731956875) (lf 9731956875)) (node (lf 26941055131661) (lf 702645109585575960) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804037) (lf 123151745384520) (lf 14832804037) (lf 14832804037)) (node (lf 16577880247) (lf 7305757406889440149516) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848893111279748) (lf 963877533915988008) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 135801968418983) (lf 119857237147676) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 891789698409218060) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 9002947938064399990804) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638221) (lf 927848737836482614) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 8265105207707556298792) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 122608701227050) (lf 1892515) (lf 1892515)) (node (lf 3195179) (lf 9002956954059747770404) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083657146372) (lf 3195235) (lf 1044942878038360120) (lf 9740205152083657146372)) (node (lf 8486285992611741450374) (lf 7822194185559232315408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412305) (lf 113262180548666) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 666609713886167052) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 878297595049787416) (lf 5436219409) (lf 5436219409)) (node (lf 12684992677) (lf 9150359763266782461976) (lf 12684992677) (lf 12684992677)) (node (lf 16577650899) (lf 1117012562409111624) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 7748569336651822268428) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 927848737165393964) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 8043708243428550230044) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709890977949) (lf 81370236190740) (lf 123709890977949) (lf 123709890977949)) (node (lf 3318163) (lf 6936741473815424745508) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 117660831105096) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 136350985551916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 127558314950704) (lf 2007269) (lf 2007269)) (node (lf 3326259) (lf 1044942876830400550) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 936856486041747498) (lf 1335431)) (node (lf 6509830169) (lf 1008922877850550356) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 8043708252224643252268) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 114362363404368) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3449251) (lf 1044946177378549834) (lf 1155085)) (node (lf 128104447402149) (lf 8264979093723850162192) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020455122562727954) (lf 16912449612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 6272640659568023879692) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (node (lf 26941189333009) (lf 1134990677303197720) (lf 26941189333009) (lf 26941189333009)) (node (lf 136354475966616) (lf 8043735292514105196622) (lf 136354475966616) (lf 136354475966616)) (node (lf 9298289549712696230074) (lf 765693303735009300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 1008901984982138926) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450858) (lf 11274879016) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827035) (lf 90166329212964) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 8560118002699601379364) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3162451) (lf 111063828348976) (lf 11074117765)) (node (lf 1351843) (lf 684626313297985552) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 113261375242286) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 1099000917913403462) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3539327) (lf 8560235117180634153034) (lf 95117487743109)) (node (lf 102815948431499) (lf 8043735258429244735504) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045651) (lf 136354475212896) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498644) (lf 909804095509233676) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86321931657363) (lf 774711499381112872) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089973376418857106) (lf 8043555121041219354652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191345281055680184474) (lf 14966882367) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 891820488291565588) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85835946946058649289785356) (lf 14228676692) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 963862685005971496) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1004406082137194534) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 8117459195324550135844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 891803995751956615) (lf 3490139) (lf 1044950569250865200) (lf 891803995751956615)) (node (lf 30239724216359) (lf 6862945479326081286160) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 102266795671606) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072749) (lf 990907373118521426) (lf 2072749) (lf 2072749))) (node (node (lf 11745222795) (lf 954852740864573456) (lf 11745222795) (lf 11745222795)) (node (lf 33538393350181) (lf 756688305114120216) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295802005) (lf 963883575726948424) (lf 14295802005) (lf 14295802005)) (node (lf 9150697582724241866934) (lf 9002857861673805905932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 1135014319756378152) (lf 5838659603) (lf 5838659603)) (node (lf 1107986675685277846) (lf 85767007830044) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057749) (lf 936825694683004940) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 6272640672762163413028) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730837) (lf 1008913531129298998) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 783720897994670124) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1098971775352168490) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 765703199339659302) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1812045835) (lf 3178857) (lf 936856487249707068) (lf 1812045835)) (node (lf 26940786663461) (lf 95667175669776) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 136351925076026) (lf 53331750363153) (lf 53331750363153)) (node (lf 1908945) (lf 7748299120674179547148) (lf 1908945) (lf 1908945))) (node (node (lf 87970662170764) (lf 878304192119652376) (lf 87970662170764) (lf 87970662170764)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 1008919572671742028) (lf 16577650839) (lf 16577650839)) (node (lf 8389615731) (lf 8560235083095773691916) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345598996) (lf 981891932693938220) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 94569274638376) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 107762072412180) (lf 139103322218709) (lf 139103322218709)) (node (lf 3260681) (lf 8560054952304818077732) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 113262784528460) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 8264961094718503436332) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 1004411580500721714) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 8117504232420335550502) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 9003056034351061729318) (lf 155655)) (node (lf 1269903) (lf 123156241842252) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 981879282807144492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 1004411580903374904) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3285391) (lf 9003002003250161090620) (lf 5033517067)) (node (lf 7046766631) (lf 102264245534736) (lf 7046766631) (lf 7046766631)) (node (lf 12396644407632502259728) (lf 14362001480) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7718199347) (lf 6272631652368769122316) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 954852741401444376) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 117657945423896) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711950551) (lf 1135023662652096588) (lf 16711950551) (lf 16711950551)) (node (lf 8255266875) (lf 738671705970737172) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416393365) (lf 11677319203) (lf 12416393365) (lf 12416393365)) (node (lf 94902964506261946789871642) (lf 7600833269868454576168) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1008927827197329564) (lf 936830092729516052) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244301) (lf 891802890870849572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3342667) (lf 9003001993354556440618) (lf 1335443)) (node (lf 15100813469) (lf 1008923977362178134) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233316286277107722) (lf 9298113870836938735660) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500509225) (lf 122610312052828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217707533) (lf 3391869) (lf 1098992671441977424) (lf 42334217707533)) (node (lf 127554691580068) (lf 1116971880478736400) (lf 127554691580068) (lf 127554691580068)) (node (lf 133605361361107) (lf 136353267253326) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724918087124272316500) (lf 6936741460621285212172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161436819) (lf 107212853313564) (lf 14161436819) (lf 14161436819)) (node (lf 1369121227842846736) (lf 92369446043676) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 104576584825608357357895706) (lf 9298122896727891165262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 945837291111579668) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111115) (lf 12483584058) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 119858042454056) (lf 33539064438813) (lf 33539064438813)) (node (lf 12986944728738600452128) (lf 909817291058266148) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375389) (lf 7748479277853414228004) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882795696851353733) (lf 3342675) (lf 134153572876336) (lf 882795696851353733)) (node (lf 10773096719422698307588) (lf 6420169578360718196752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 136351119769646) (lf 1695823) (lf 1695823)) (node (lf 1925323) (lf 1044946171204460618) (lf 1925323) (lf 1925323))) (node (node (lf 774704907479523466) (lf 878296495001272336) (lf 8560280157574954451026) (lf 774704907479523466)) (node (lf 8633913991695816810658) (lf 9298122862643030704144) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832804051) (lf 1116992771199664182) (lf 14832804051) (lf 14832804051)) (node (lf 8121147447) (lf 1098955282677366796) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235077) (lf 878301994170105896) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 783712102170083356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 1004392886252634124) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 1044942875622440980) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 15033983072) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685090977) (lf 927833887450169384) (lf 12685090977) (lf 12685090977)) (node (lf 1925349) (lf 1004417077253636134) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 9002920925262728740900) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899151877) (lf 3408225) (lf 936856486578618418) (lf 4899151877)) (node (lf 96218610196615) (lf 9150341744470226436112) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092016033906830) (lf 117659958689846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958119) (lf 1044956066809110620) (lf 1958119) (lf 1958119))) (node (node (lf 7600842263877932630150) (lf 1008885487811190800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11068316684945203691532) (lf 9150341748868272947224) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 134704470204565) (lf 981901273039798344) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259417144) (lf 990899679557025804) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429659287) (lf 819749701120606252) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136297) (lf 1134992876326420508) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 1044912086343999500) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 981891933633462330) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125357547602052) (lf 11543314476) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852597349) (lf 111057050353712) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 936839987327270950) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 945849385739485226) (lf 1106053)) (node (lf 1826959) (lf 963883583041880142) (lf 1826959) (lf 1826959)) (node (lf 7047028807) (lf 927836086473424940) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 1004411581171810364) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3277173) (lf 945864786552963142) (lf 13624254603)) (node (lf 3825541157) (lf 116557896908816) (lf 3825541157) (lf 3825541157)) (node (lf 15101206673) (lf 16912449608) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 882795696313630732) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 1008913529116033048) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 819738699897421848) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239449) (lf 1135024762163740748) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 7674584206371291693076) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378251) (lf 878301994572759086) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393267) (lf 8264916056523206393896) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232471708) (lf 1004423673115541524) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3457297) (lf 1044925280483147812) (lf 3457297) (lf 3457297)))) (node (node (node (lf 106501) (lf 3408207) (lf 107764488011824) (lf 106501)) (node (lf 1319057) (lf 1135030262339436640) (lf 1319057) (lf 1319057)) (node (lf 129206509461643) (lf 9298140892434703007788) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751456828358694338600) (lf 134155385471092) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017453136398098442) (lf 3539325) (lf 1044956072983199836) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 981863889644388368) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 138552693194836) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 7748398199865981878284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190542357) (lf 981870486713819164) (lf 46731190542357) (lf 46731190542357)) (node (lf 11289920815357025861650) (lf 8043537106642709839900) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 9298167932724164952142) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 882808890990231572) (lf 16980599029) (lf 16980599029))) (node (node (lf 15944730714125) (lf 589891) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 819747495990444072) (lf 12685107373) (lf 12685107373)) (node (lf 15101305041) (lf 1004423674189283364) (lf 15101305041) (lf 15101305041)) (node (lf 3522845) (lf 891820489365307428) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3408215) (lf 945866977925742640) (lf 581639)) (node (lf 10773348923200854310916) (lf 7895909104260166680592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912858300615) (lf 927837185985019950) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 990906273405468735) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 9664225296) (lf 3154255887) (lf 3154255887)) (node (lf 1417261) (lf 9298167898639304491024) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 116553870311496) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 7674674273965792755724) (lf 16712130775) (lf 16712130775))) (node (node (lf 954848893111279762) (lf 107213658619944) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669491) (lf 10469605404) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294605) (lf 1004403881369075724) (lf 51133398294605) (lf 51133398294605)) (node (lf 974943) (lf 9002920916466635718676) (lf 974943) (lf 974943))) (node (node (lf 121508719730843) (lf 16913031292) (lf 121508719730843) (lf 121508719730843)) (node (lf 1540256) (lf 1134999473396219944) (lf 1540256) (lf 1540256)) (node (lf 1925351) (lf 1098969576328912934) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 9002947946860493013028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282969) (lf 3514795) (lf 891820490707484728) (lf 4899282969)) (node (lf 100617059360903) (lf 774698305577123856) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523155985) (lf 138550679928886) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943791) (lf 1099005860212703327) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 878294296514854936) (lf 5435957261) (lf 5435957261)) (node (lf 12684992683) (lf 7600833261072361553944) (lf 12684992683) (lf 12684992683)) (node (lf 12618104422856248672278) (lf 1117010363385823304) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456441) (lf 7674755338759085572108) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 107213927022636) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 1008892084881031196) (lf 12416639145) (lf 12416639145)) (node (lf 105180088500219139439820828) (lf 1004392886789505044) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 113262784528456) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 117659287601196) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 120952655151152) (lf 16443580645) (lf 16443580645)) (node (lf 3326257) (lf 891820489499525158) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 882806693443338282) (lf 1597573)) (node (lf 2214830097) (lf 1135020368882270286) (lf 2214830097) (lf 2214830097)) (node (lf 58829174317131) (lf 1135001672419475500) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 122608835657798) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3375481) (lf 936859786321461322) (lf 13624369291)) (node (lf 7046832169) (lf 136349106503696) (lf 7046832169) (lf 7046832169)) (node (lf 102158438020456222141603906) (lf 14630469708) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 8117306059743079727116) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 10134659219) (lf 10134659219)) (node (lf 130853629116558) (lf 963853888912982040) (lf 130853629116558) (lf 130853629116558)) (node (lf 1117015867253227672) (lf 1135030259721961548) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846250203) (lf 9002749779680795328532) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 8264925063722461151272) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 1098959680724262932) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 6936804524210208047140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 936852081955274800) (lf 2483134469)) (node (lf 319523) (lf 6346364587667236257808) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 102266258800686) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638241449) (lf 1004423676470984774) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743115) (lf 3441023) (lf 8117504250012521594950) (lf 95117487743115)) (node (lf 102816082665643) (lf 7896134284241535614992) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 123159932829786) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 828739301008605196) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981044251920580612) (lf 1135014318951071772) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 837769598262853778) (lf 94568469331996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855771) (lf 9150566962934502342742) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067049149) (lf 7748479269057321205780) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 13826023502) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 837761894768394280) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1099000915631702052) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 1044942876696182820) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 1044949469739221040) (lf 11208417415)) (node (lf 1026913085091496068) (lf 6420223621556246741008) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405532717255) (lf 1135002771931070510) (lf 131405532717255) (lf 131405532717255)) (node (lf 1925293) (lf 1044957723055947856) (lf 1925293) (lf 1925293))) (node (node (lf 9731956871) (lf 107212047974416) (lf 9731956871) (lf 9731956871)) (node (lf 33538124898341) (lf 702645109854011416) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443482325) (lf 136347495530568) (lf 16443482325) (lf 16443482325)) (node (lf 16577781975) (lf 7748479264659274694668) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 123155772080156) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398229021) (lf 1004411577950584844) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 121508719763613) (lf 954863187500105782) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 8265123222106065813544) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1004413778987139114) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 8560280132286187012132) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205152083657228294) (lf 3260771) (lf 8117504242315940200504) (lf 9740205152083657228294)) (node (lf 8486322021408760414342) (lf 8264916043329066860560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395977) (lf 117660227125306) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958121) (lf 6936642381429482881036) (lf 1958121) (lf 1958121))) (node (node (lf 82209907429036952849072140) (lf 10939990040) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11611185293) (lf 95667712540696) (lf 11611185293) (lf 11611185293)) (node (lf 14430134423) (lf 1135030259721961544) (lf 14430134423) (lf 14430134423)) (node (lf 16712016057) (lf 8117504218126684389388) (lf 16712016057) (lf 16712016057))) (node (node (lf 1677910037) (lf 954870334929666092) (lf 1677910037) (lf 1677910037)) (node (lf 136901614297257) (lf 8265105201110486532124) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 122605479002132) (lf 139103053766869) (lf 139103053766869)) (node (lf 3350935) (lf 882798996459175972) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 119859854393416) (lf 778267) (lf 778267)) (node (lf 98531217785703672605851654) (lf 138550008840236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876165) (lf 134148203995184) (lf 1876165) (lf 1876165)) (node (lf 3359031) (lf 1098986072358944806) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1044942877098836010) (lf 1597575)) (node (lf 6509830161) (lf 1117009266760155220) (lf 6509830161) (lf 6509830161)) (node (lf 58829174300683) (lf 8265069181109560524844) (lf 58829174300683) (lf 58829174300683)) (node (lf 9076870068535266164902) (lf 122609506746448) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42332338626571) (lf 3506553) (lf 1098989372907094090) (lf 42332338626571)) (node (lf 128105521160359) (lf 79169938063376) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 116562057658446) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 7748380185467472363532) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (node (lf 26941055115281) (lf 7896134288639582126104) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 8265096221399022469198) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 9002776801278559600660) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 1008913530592428078) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450842) (lf 11274911784) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827031) (lf 846766896274964516) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 882808892063973412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 114362363281456) (lf 13221601413)) (node (lf 1368227) (lf 7895891089861657165840) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 116559910174766) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 936859779543466058) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293082253) (lf 878285499884830736) (lf 9003056054142271029322) (lf 95118293082253)) (node (lf 129205167038635) (lf 8265096187314162008080) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995624981) (lf 138553498501216) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 936825693676109836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235091) (lf 878296496611885096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 122608834625599) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 909834886801080340) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127537679366701088780) (lf 14362894422) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135011022429847708) (lf 981877083783888936) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942183) (lf 107763280371750) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 7674755351953225105444) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677860871) (lf 3539291) (lf 1044956066809086000) (lf 1677860871)) (node (lf 56628540203047) (lf 756683907067609104) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297862) (lf 12214403126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554170441900) (lf 1004423677276291154) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 13892706443) (lf 954870333050617872) (lf 13892706443) (lf 13892706443)) (node (lf 26941055082509) (lf 756688305382555672) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416725) (lf 981897974504865864) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 891820487754694668) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685179542) (lf 927827290380369948) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555767837) (lf 1004417075508805644) (lf 53332555767837) (lf 53332555767837)) (node (lf 137455464202462) (lf 747687701318516772) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 121508719730829) (lf 1135014320695902262) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 122607894986800) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 6936741474914936373286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 990899682778251324) (lf 2885787659)) (node (lf 2751782949) (lf 783705504831881232) (lf 2751782949) (lf 2751782949)) (node (lf 12396644407632502292552) (lf 138550948364346) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15973810384) (lf 8117234002149041668108) (lf 15973810384) (lf 15973810384))) (node (node (lf 114358941237388) (lf 107212584845336) (lf 114358941237388) (lf 114358941237388)) (node (lf 26941189349415) (lf 10201137176) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 1135020364117164108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 9002956940865608237068) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715094462613) (lf 1008900885470511148) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116994424628641944) (lf 6715389554328785485864) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709890928797) (lf 122608701046804) (lf 123709890928797) (lf 123709890928797)) (node (lf 3293449) (lf 9002776810074652622884) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 116561319460940) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 9297978762848117375020) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 1004418177570586674) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 8560226090190170095654) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p31535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117a232c5a108c912c61f084b084ef08fc13b4273847e09ca13cc23f04f10b2e12082ca866f090c19b433b84860cea25cc3e1097112ce1f084b284e308fc138440787ba101a27fc59f09fd0ce61218338867b090c19e42cd84820b32204c3dd081110161ee840488030f74200440387ba100a21ac3df086910de1ef8436896f0f8425b45438b3a150a29fc59d0a7d14f62ce853c8a8316742a050dd87be43722dac59b0b6947061ee91e2a37f17e48e051b787c246da8d1c241234517862f091bea31b08f48c65173844a45ca8a0c2432281482601f87d4a21308fc88443e980860fa2903c5ef0d71481618c8c47240719ac33f5171821a0cb48b88138a403040c02982748f53164c2d4886711521ea41e081912242070c066809d01f947fe62380d9042147f62b38c9aa3f7158464d51f982fa21a43cfc89d0f3d47de13882770c2e0c528fac66b06291ece3d981faa3e71fec42ac86f10a91fe644e87f8a3e3014c10851ef8452040a8f6c27104e6003c2e28256a3d713640a751e984560f3a8f3c7971121479632a86590bc5443e0d3910e861f1d7c1878210a3c7016c30e8408a3c3038406e802a8197005c2e580caa3bf174c00f8274a3bb05941ae50399e5240e40da8ec2896b0f8425a51db81b2444a8ecc4c1215142ae26090aaa3af069c06a8210a3a31d942cb91d1092a216442d88b31152219442785a903de13ba8eac5ed0c75474e3b2855f238a086443881c10f5f203c3d751d1832e1c2424a8524a39f1c441ce45ad8b2616b28e6c59f0b36144a8e5c6130c75472633386650bc5471e434889b913a226a8e2c5930432157c2d4517d8bfe45f225ac699024e12d28a3d147236a178a8e1c3df0ca6178a8e0c03d05ee032a8dfc5d3003e09da8dec1fd040a062a3ebc80d0fad46ee101820d03150fae02283eaa373167c2cd8516a36f16742cf84b0a36b186c30b875e865b08ec19651b38442062a8d8c3e1023a12d28d7c711073d46b61f084b4910322043bfc8630efd46ae1ee8611080946a684a909f0892429a8d3c23f0c2609ca8d2c7110741468e32980990595468611180bf0201467e11283c884b308f42fe8258a33b0c4c337c6730cde178a8cdca9f16ba028c6015199847a0a6c1ae8278a32f110421e909aa32b03d40778eb6a3270a5c1408ea0a3233f8c1439044a31f1a2c34783a2856b08e404382b4a31b17fc0228256a31717f435c5189821e00e42609123223604da3cbc8630f2d461e01e8250a30b00f412c51838bea1cec35c51818e7a45fe26b86ba8f3320343cc517d808a032a8bdc5cf0ba21c728bcc5c70b921c72872c61d21c9122e2f686130e19118e2cd848b01b6118a8bbc233079945d611983cea2e70ef41e750d5845e0f3a05cc0bf01724354029802aa2e31fc43c8516f8e1a1d7a8b6c2311fcd45ae377875ea2d3021c15947f191421fc28b3c23d0082095a7b2c28b05023d928b2cf8504fe3f8a8b1c12709710d1e1e18346a2c317cc065515f869643928aec03d0195456e04784328fbf22cc3ef515990ce455e45487a88e1b1c3438585e2a2ab15346095153845e3f9e06c810284ab3e2413f8fe6819708f412a40c7818e00440654275847e09d28a8c08f0869439611f90e4a29f0dcc1e841f583ea03da082c22f020944062d080e5220145360478436a2971c4c253853e81ff036407f486d90de21b28a4c719228f19943af51458b3a1c6c3af43e780860f9a8a1c23307a1450634c8127067544fe06c81eb845e03f20f4c1e903fa07aa89ec5e9049944ee305805107f144e603991378f7e1dee451877aa26b1c443af51338526092a898c28d05a2092a897c5cb0b8a1012896c1dd0b191dc63b8888f0d5144ae36d817106b9207640e88a10f7944a6012801107cd449e33b875ea24b13040878138a24717ac1275121843207ec2d487b11166219288fc3d90d06043c24e511d8272446e3e18795910e1e5288cc81d11421e0a3d0c7a110de227a88bc4df029d445610081ff062e1d641af51138cd60c5a888c3c302b21b1c1a486e70fee22cc44b510f8e1e14fa0aac5f304a5053e0aa8013029d443604680c0a2171bb43af510587be4412884c613053e0d4402b8276a20f441c0c1814aa20f43ec108817f0295441632980990869440e38c839ca1f7046408b82108f9343ec3e451018cea118a87fc5a10cea119a86ac1c703a202e41088117047e030c01581c703a2435286fc24321bd43f62d084628fa317cc2fe90b28eef1ddc3e8481990c62062408c8a110391da63b48810a1f7228443e43e987b60fa23e9c8a10fa521fe0b3821090871dc4421476b8ed621fa3f9c7710fe5204e3b58812a1f30f6c26e83e4904b0f6c2ff83e687d317ec1f447d587b617c41f343e989ce0fa23bac77510491f2e3e588a30fa943de26e90f587b60fa2879c8a10f9143c61ed83e6a1df08f412c478f91121e3a0b7c16b02de00aa876c16d02d200aa875c59d01b6035c01584a90a7e14f4327843482c3058c0b0802aa1d31c3c0cf853ea1cf17b433f50e580b609da871c3b121c308941e746c182360cea15cc2b906291aee36085c90d75437e08d868f067543760cd819f086d436e11f801f0ba609e2125c235049542061ed9080a1b311dc23c846b1571435e02990d580ae0842869c03f07d5434601d8152a19f00c401780331ce5) (ReplayFast.packedGroup 6 0xb9c1458baaa46f2eac2478caca46b089c2c085b4a46748cc64d5205975622e418c92052396311c33590e6a46711a4646847908d62a5c65392218cd2036c33f90e724421192918c19f0a8148be30e8406901b2034456522d844205140f1522ba43a2fd2914c1a90e361502913c12f0381489690e85aaa4470ef45ac48bd87160abc18a42e785ce0ef445e521581b20c52909d1590385451e62390eb81b247d245ecb59117a32f464690eb117a32f45ac914705cd47fe2f7863aa33306440e151478432451c91185a6a28f08641d2886722ae0eec1d98bf518fa06440e180a9193543ae2b18c9a9fbb023c0644f87838645642d548bda42a2eac45e8cad995a2a5a7b3c70f0a8132b60368c8c917b08b445e873f05cd272e11888bd891e16d2173c2e7198243ac1738c8d1982484c2879146868717e412942e799820d0c65e876305ce0ec463e8703191a0e9445e8a9708fa087c4e4d1fd0b5522f690a82e704420f441b883b1077222f41dc8bf504422eac4e589c9039a02ec0ef80b502c2461c6d78f8d063247fa45ecc6d18fa2fd45d5913f01fa311c06b80d506320ac412e8271058a3f721a1c2e707722fd490a8c8d175632b45d588bd230e0d0a656c31f06322a5c62387d9891e454a173d21505ce44c23d4c67506290d0e1168f8685cf2d64660921505ce15942b58cbd0a1e32b2173d21506e231b41e38b59191a33045d58f67197a1d8c10c82e7242e0d0c90688650fbe1ea40368a968f5344fc07e8c47019a036c12e8ca7060f198c1834343a42e086466087630b260dc463683c3078e2eac1d29199152e483489f80fd10ca311c06d88010632329c5fa8663075e31f40c887030f520e241a1887485cf2d647b38cbd043233043b18bab074a4834433921d0fb22fd41738f8d0b1e13547c242e7863e0c6454b8c4701b244fc3358315013a0abc173522388ee326a910c6110c75487e2e285cf0cbd4876433888f074a0ebc63e921b8e061caa7b3d215191a2eac7b39217117b01b445e806d091e2a5a90cc48f0209485e17991869ecf0f1c6468f671f0f3e345d5806d152e14242d78f890206103406d80d708063e1a7b3c371078e3d9a8b6c5f107c53d9e6468bab050201b454b848f22da040c28480db01ae32cc653840304e20fbc7b35215991a484e5d5806f161546665d5831f23311496380852490f7223c43d5211a41a47f639591fb911e219a8fbc2871f1d475e447872aa3a3129419e519985ea2fd28c4c87510c945a63b98864a2cb08941e85147a3fa32b289ec00d0f6d44c611583d0a24707ec43c51218cd211922e1c8870b854446334867ea1d747ec65e4f658aca483245ec105152d22ee335831291730c6418f8c4723b62a5a45bc1270d320cf23d4c2190f5122d611f9146817300ec05c48b381aa43aa458d19904e922a62c99120914f08fc8fb48a38d8a4742450cf6522c916a63b285a8913b0da488848958b3a475a245c23f0915222611a918890df18fc8b448638072448a42ec2352279203e2f49130848f08d412342b384720aca214c3d7085116ae2c985aa87e70f541f943f987aa0fe21a4c3c30691098e11b826284c308dc1304307878a0c1a212c3d708490d161e1834486130f14184424d846a0932124c2350491093e11a824e865f08ec197449b87b2126a1fac3d507e90fde1ea83f687f70f541fd449787b2125a24fc3d9093d12661ec84988a4f1654293444b8b32112a3d8c80f0f61202640788088ffb203c3fe47a3901e1e8a0fdc86f03f51eb643787ac905721bc415483590de20d2406c86f10b9066640681988fdf20343f747c7901a1f1a3c6c80d0f191e0640687808feb20343fa400d90c600323c5c8630f15211643188448c8322243204833911220ca428c89d10a1223e45488a690b722a442d484991522122414c8a91051200e45488028fb322a43ec4875916621d23b9c8b30ee521664598858909b22cc426482d916620b2400c8b310011fde45987f6910f221c4474861910e2182405c88710151ffe44387fe9073225441c4821912a20823f5c8950fd51e1e44a8786906f228c41b47e991461fa23ddc8a10f751d9e4508766907b228441e475191721d42442c8bd0ea121ee45a875090f322ec3a84877916e1d4243ac8b10ea1190644286408b8721dc2e1487390ea170a3ddc8730b851ee643d85c28f6f21e42e141fb8f7207ea3dac7b703f51ec63dd81fa8f4b1ed40fd47738f6207ea0ccc7a5033100363b9800c8edf1dbc006476d8eda00323b3c7670019483e02184e321e90e1e1e0838687130f041c4438b87820e2a292c5950a4913be2cb84ee89e3165c278444d8b321132211c3d70845109e1eb8426893b0f6424e520d8b2616a22d2c5930b49169e2c985a6a21f167488750d387b6434a1f5c3db07d5470e12091c2a2bf18748af5185847a46128c3c23d230d0ad631f82b4a2b70f7c8ad51638d32458a8a6c3df2299055611e8154a2a30f7c8a8513b87aa44ea1f3c3db07cd452e2ce914aa41700fc87850f78be243da874c57b21d11f462ff87d0a1f3010c87c4257847a095a128c23d04a1094e11e825288cf168423342c584820b12164c24105910b1e12082c6a3c70f7c869453b8b3a14ea1f2c3db07c90f8e1ed83e288730f7c21c443387be10ca218c3df08611b0612186c088c31684230445f8b42)) (q (ReplayFast.packedGroup 6 0x56c36284ee900b1fe440252c18ada48aa95fc28f1f1d48ae1d4922aa57b152c6894f9da57a3e741459032a57b0a5c1498f80a57716b495a87fd8ffa21c295cc03d05594ade10c81930a9a484e909920ca56b0da40ac86c706914ace2a5856516794ac60b884fea55f1c044e452ad8d8a1b92090c12502420842955c4a10a352de62b085630a922de2954c00f00320322953c36f22854a960ce8210a5471c5438c90e70bc5402633a80e508c93e0e7c18eb905b24022940c15f25014a86046929f8c920b2294ec2c90122023408051a5876e469294dc46d08f611dc5505299833a46ba8b4c68f0d7904fe09f81470055216e42d80f6837b164c0ad91690b5903ae0c883c1042e03ac07681bc81d71e9c0758772a5234a440d18336a52f17d435c4263809a098a941c67525054a468a0929106714a5632882caa5271c0439552918d2e14fa0b4c16906b14a3e225928d906621aa8fdd20d23f61ca2945c7fd110927263b189c8a5130c5c133826f06fd4a1e8f08316a50b0f841ef853ca507039418b52818d920d1a93fd10123461ea2418c01b02950b9e1738830a4fb081c87e527b86de0f42401d22303851f8640187e0a4570644381922b038549e60c3814ea27b0134304913ca4ef488c394527580760302939c3c110021dcc1c4815706560d72938c2070a8121ce3b58872952f0ebc54b47a981ca1ea2937c25b0c420aaa936c2270b6949ae8fd920ca4d3081c081526780b213ec30c840689cf139c87a52658bf243ba931c12f037d2a5e15b83cf03fa080454b526184020f3a92fc84d175721942d640ff975603fc86a47f38fe61dba3d5c1910f55497605f913e8f570ea43d5485b8f1e1ed2417c85b105d46960ce91a4a4b71b4c3af5259882a495e331844aa4ab1c541cf92538d261d7a928c04121dd49363b587bea48b410c21f903c997b1c641d04cad8ece1ef41274bab997a32b45d55205842e326c660c3a9249932f665c92451615326e2b287630b552a5e91b875507411eae381838a8513150c8a0839e81ff0a2454b822301fe11a464d87ab03be32f464d920501fd32f62da8cbc98fb192416340ffa4a20a2454b822301fe0e941de83b11972330463e8b0b0e06326c92981df0b6a490465e5253952e49440824ead85be3ab243fc59f10fd494654b8c9b091e32f407f8289074a0ef41d88cb9198231f458592438e06490610e9146a44b050c09e802a90ef21dc173c85109e10a261448a9705ce32f45fac231091e49025acc03f07c90b9e912828916b208641738bf5074a0ecc63e81911936158c0548cb2a43b158c0548f86952f2a5c90e80fea4831cfc2da521d9972490c5854cb38386455c43385a698db082c0c545278e1210542934c4781a61132173c3bb051333045ac80ff074a490465e8cb3077e32e45859243152e08bc1e8836306de31b40ac8c470512326c23682e6991b1c6c2a14c4796b2330465e85650ec608642348c8d0b56326c6238869228e03643fc874b2226096c1a44cb984560de41e84cb39982490465e921d16b1329e32d85e2816f02f405b802a991b11a42468c8d194e2d646608cbd0aca08643b185ab10ca20b464d866301a6112c2268413082a0fbc65c8cb30e3606a4927c5430a8212842c7521d8aca1d8c10c921d2419493638185650ec647f2924c22901f9490607f9241077e08cc8a1837906de2c2c922848f0206081c06c80d501ae492433286670cee197c13c85f9054d492e7498ead05a23afa924d0e70cbe175c38c8649020a0e8c06480130675491e01d80c2866b1c540d083350745490607f914306f22c2c9209245952e490e0358c8ca483123c91fc2f9020948f606c9237856e0c52919d1570f6548ae39592238f5e22ba173c2e7194d1eae234810101b6329c2358c8c85cf036c08140ff81fe326c9119237197a158c10c923301fe0b9c1d283bb07662fd463e80a90322070c3d387ab22ae20043c788670b561d0c1c582af05a20ac4623866b062a033406c80f7152d489664d920588ee32320f6c16506bd03fe66081ed246648ac1dc9237197a03fc5fa8c9b0ac2481482a40ff876231f438183b9044a48dc65e8bab074a077c07f8a97043e489207fcc7d17ea03fc0808c4701aa0c6415882c5201948ae91b8cbd198248cc5ac82190ec615942d5921d05132fd464d81f58ec608642b285ab10ce20a445c41eda46e32f466083a508d20a240f68a97043e07d45ac83b118fa1c0c912cc9b228f1d8c2b089c883eb48dc65e821f0ec60e942b285ab10ce21ac8ab878f03ea028c91541f583ea070a0f6c469246e32f43b183a5193615849128b5907720ec45fa8c7d0e061cac45688a510da20042d581ed07160abc1589146a44b48dc65e85610ec608642d58867243a20a45fa88b981521112144c469246e32f4660876317560a2454b821f063e2fd41dc8b590aca4892144c46905ce48dc65e8cc10ec60e9411783d11936158414483b907622fd463e82d10e061cac45688a510da20042d581ed07150a2691b8cbd198215845d582e704fa0a243b183a516b208642d5886910ce48743fc9157111e2fd41df80a911720c640e18c470e5607cc0c9866b0e9632e48a2834906a631b291dc61304e948e62fb83e2a46f2eac6569237046648cc17383d1191a48e41228bab00de0a4c8a982551616415c1b891a6a473) (ReplayFast.packedGroup 6 0x1146bf4e499ade0b7c6bb4e398a424daa715c73b27211e263c493dd27f135a62ce85a122b51e263c48e2a925f1a0c8f391248f131e245b48e568f131e244978d69087a4f3a497c7890b3a16848ad8e490876364c73447899c561e246c98e6927f213247318b691cae16742d0915b1c9214844974d93807e4c325b4c59b0b422d769e68490925f16742d08cfb0b3634442388cd28f1338ac3c48e4927b613547348d690406082426e8d9303c606dc2cf85a116d22dac9e98b5d07de38e23c4cd69005e38ac9fd8e710f1205d410182090b3a0f5c04093e31cd24fdc26484dd1cc6364c0f186830a42043c0db892f16c61274031876f90861dba9fec59b0b3e135428a53fb89764fe63c4817527ef166c2cf8514a7eb1be428d53f3a38e1b9a9f8c6850d514fbe26c91b8a7db13349de51cd830e1be48e653eb899216742cf93e9896646dc9f3c5c926494f968dd93df8dea47329eec4db1c554f462fb920aa78332645a7854d192d1e263c485f71c554c862cd859d27811e263c48d69241638aa3c4c7891c56136c9e885f527623924734843f013a167c10182090b3a43d41f480131b26078c25981b72642398a9e8c73909ae4f7a272c7390b36167427285848f131e2473493dd27a238aa9eed3dd013a4eb62cd8203041216742c393ad03c14f8e7158df58bee36ce26a83e28f1339c49d88e49010210fc9f28db31bea364c0db80b10f121e549f153e5806a364c6face2b276239c46fa8e6309ba12f47248757272537d626993bc9b670b3c71585f727ca37d46d953e5808a43ba9f1c035036e130c09d53e18bae12e29efc59b0b3a16129eec4d51c554d1e9a3851a904b011441253db8b3a168421984310022171c87a53d991361b9a9ebd3b5260a078a9eac59b0b3e1b7c28d53bb8b3e16749dd53d38b3e16742d084010806173c00c84389beb0b7c6fa51e7a3ce1aa29e8c5f7241d4f3e9d88e48a79b083c10185f7241603f29e5d1c70b494f262018401278f003c2e290f0a78b0bfc13053c38bf2459a9e0c7390b094ef62cf859d27794efe34691b6a77b047425953bb87c2458a9dcc2f506854ede304862c9aaf355c8e08d48a76b0bd49d9c5f924a14ec62ce85a1275f191c21853ad8b36167439f85849827305c60a854b18254eae3b1872ca7531c6c0d483a0a74f0be406353a5a48a3aea9d1c22b06fa0f429d0c23f047a0a92917c05b245d16a62c9855d0d4216a48e386e4a73f01441305355810210fc9aa539b8b8212729c6c64927354ca6171938c904f04e424e883d0f211f5e1469328884f18fc03f82d9084e209c3eb878d0f8e0acc056831d04954e4e249854527254e76171824ea7370e3416553998e7e4e429cbc1b522494e56387853aa72714ec290843f1a054e4632482ef0cbd4e3e36b85e2a71b06d488e824ea717191c21a46538ca610da926d24d0495044e02f80aa80fb0f64089807d0ecd4e269c2875e831306240c08210a70f16140cf858ea70b14743678514a7070a4c995532d85261a0c08a932d26554e061c6833c87ef181c207804f07ed4dfe1a5827684c71824131537d86960cea9bdc8470f3204da958c6db25614de62e385c5089e10149bbc01908694dd615e81a507354db608a832f26da093a9b9c26106461f363f587cca6e30084064536f804203129b6c7f10f79460637a9180a6d70454343849ca6d34c7c43c53678bea1afa9b2c6470cbd4d8e37a86bca6c3136493c535f8a4212729aec01901894d6e009802101854d6639f865ea6af1b8c35353558a42109a9a9c40f26714d4603988810c594d3e303862ca69b1a348d6534b821e4494354855909394d260ec80c8a68f1b7c353534585f61924166534384f24d0600790ee90a720cc429533f82b64ab43d0c7a102f94cf63239150a67717d439c86b6a673013c03a53378df21b8c07f52d9807205ec14792d8a66b013c0bd8074a6670ce419b85d1003609e2998c07f01594cbe329809905994cb6422849aa65700cc42e5329a49a18b2993c00f21e14c9600990f4a647173c21a485590aa13c2990c52116d91dc63b887c2a63f166406981faa63b043497f4845908a1f1294dc00d0f89338694d90d919c211bc552531b8c3a016c13c5319807205ec97f53178c8e453298ac01901854c4e2f8920ea623113c88243f38c0e0fca987c5fb07c513862fd84e0a61b13541f2530b8f86221c35244e189c2434a87bc04321ed4c262468102a60f01142ff90f4a60b17e417b9184a60716bc2c747878f0e1f02978d2f104994c062f786bca1a3076c86852ff826e446c42e52fd881e181c02783f8a5f700e497cc137223609328d8c4f323614bde3088406a5eb1a1c08a849aa5e7093c978c6a725df221c3e152ed8b92004c12b52eb891a4482974c3c10e0621d2973cb4d191e0ea463844ad8ba2101425652e5848208fc18944ad895a13fa929c69724a54b8e2d78490857300ac8f082b8a5c300e412352df814a085c0e152dd8bf6482a15dc315062e0aec96dc2690bc5495e0699256a51f1b140ad84f0909b087c068928f0b591d1e0688853109a20cc432844d0e8e4b2a1e4c22b07914b6603a92d7a26e093296ac1a90e3614fa8fdc76323f54b4e06a80d700554b460c8870307114b3e11985b4a59b0ee41e752cb843e11f42d652c98d92057c1a452c7845e4b161bd83d0a587))) (q (q (ReplayFast.packedGroup 6 0x34fa1f5c2930bd212ec0248175049a1efc3b586a70c5d0bce99284b282bb12ec1f541338b36167c3ad91bb0df2145a03ac62100ea22346a1815d0bfe04cc0bd8dbb0e4237f2099cd3b02ba132439184d507b60bcc6e884270976188403a888d1a8600c4095875b231a04cc14d8dbb23761be43718b0a826701142ff85bd1b86373409993d30f22371441e935e85e7057426d8d3a826716f409981b9036e43bc43b82f31aad34ee03a888d260e0572446c59f0b422232353c6df237101d669d86a71ba201d43918033052617a42cd859f0c42145472481751ce216f426092f89a7701d439186a71ba21a0c01982930bd2166c2cf86210976057426e8e710b7a093497c87c302ea221c9a346a7852618843538e711a76091426f9167055a2e8a353c12b0d4e12ec26846a7852616f498c8dbb0dea166c2cf8e07052616f401992fe80eb01d46d28dd080eb167c2ce83e122c601d469e86a7097612cc8db93e702b91a9e149932b0f86221c01986850bd2166c2cf86a7263a1b7c703c1750a3534f631093ed1ce105762cf85a102b934ee2cf85a11a76470470b86210016355c73884bb277a1c8c2d0859f1a7647041f48dd1097a38dc6c98e169a77188473884bb1c9218840058d571b8212ec448c5fb21a516f6087810d0b7a1c8c34c807490ef167c2d088908c0b0a4c2f49319000e4b62301c38d114d16f62cf859d020e043c25c87228b6f076493a44278b3e167434186850e46458c03a41e789821a9a03ac59f0b4201d2024c6210092079c2138e7122ce16f2213c6070c12381c6e881e71a76181430185b70b7e167c2c8859d006238cc69e8d3f0f7a1f143e1883d0f2e221c43b84270e4521de08784c1093604dc24e86a70d52056c370870110ed38ce30486070092079c30092b31bfb37f46e14e0f83721c944974e0783ce012426d93de9bfb0a6c8c64d3f8526093269dc59f0b4234fc8e08d3a9b7b4bbc1264db9807204da448ce0f238236f203acdfd238236e2024c6090c0e36ec2cd859f00924eec03a812b006246ec391810f11211c8e2cf85a11b92470471a407580ea18243038dbb053201242db86211a8639c469e8e0721be00cc0ba833f049a1f0c3ff836d0c46220a03ac6090c0e36ec3ad8621266e3742024c0490e4600c402491bb0e46181c3048dbb00ea37f4086859b0b3e224628a817b0c0e18242db85bf097604dc0f3879709b622449ab8dd080eb18049594049841a1d6c1ae86090c0e36ec2db86010c4204ac6a18d3d0522381c0ba8033049a1f143bf92b31b8601242088e3303cd012603a8049055a09da959c59f0b421002703c59b0b3e381c26f85149c672da47194e078c42166c2cf875b27e936ee2cf85a11c0e47046dd4d578b3e16846ab4779a1e61de28f3c5d70b92197a69ec59f0b4234f2441ce711a86220c1f48da2a39b023416451678dea459a8adc7811035220e738878922b61b7c2f485f507d2079c6f1828d0c5e220c3e3824905ba0b447068e2b1ba9459e0c39166a2b7456c738516789be46e28adc59b0b3e137c289513387d239c66bf8b690eba19fa734c1db0b36167426c85869caf0cec1d14d438016395c9828d429caf4c1487c8d529b4b132c9df48858f5e2212360c2ff26e5002e9d8800b1b4a1b0271ec3a5079d38e61718e569b4b13642728e489b33046c0a54d8b806e17a416f828d0495362639f858a9b0b04541974d818c12013414382609aef17a48994d718c920b2a69ec6090c0e22366cc91c11b491dd60c393ee8d8336143608d7f16d21dd23dbc4d527591dd63c48d89087a112420585a119991b066c086c11afd1c862cf85a1264e100a005c00b1b1e36143908d7e8e47167c2d086090c0e35c48e08d808e4310fc2cf859d0b424fac6c585210d8236046848cfb07de334a360c59f0b424f22213c4c927d1002e213800b0b7b1374724400b9cd2109c3c4859b0b3e386c717800b0dbe1b8c8ad8e0483cf167c2d086090c0e05766e091c11c2d002e71793ed1c4612f434187890bce34f42c881e70016368c11a815d0b7a1a9c446876b0c5e1a8e1468de282bb12f429086830bce0f5c9aa88230eea221c42187b70d46125c24e86030c0a181c390872302ba21da005c5e7097a148434183d71a7a16443608497093a002c0ae8d7726aa208c3ba88870f6e1a8c30186050c0e1c8439188769aef18fc6bb8dd48d8320f444586a30e4a4ed470641e79c5e4fb471184bd0f121d6c07f86f903ce103c70b41e7830e4fb47118521010202742cf8203041216742d091c10802100c6e085c50ba2003c024801b046e00bc1438e391bf60cf4360814b06ee079c1da9167071a2e346d182d91ba938e61eb8e39022a1dba6e8c59f0b4237448e08e3c9cd339c4734515b830e146a738c4dd1c4d39a67138e6380860f92724c75b239a4fda6bdc2df1be135de2fc82eb24a12cf66e691c11c6d109e21384d107d2389c70d843f277e02743ab859b040608242ce8e230a424e4c688855d0abe345459e8b6c9ae70b7c6f14b3d8e76079a268d3e527ed109e3c484df1b0a392421384d11afd109e6c7809d040608240f1843f0b3a362c2908b3d1cc635bc2f484271af606ec5b64427806e0bbc6b984271aed2cf62cd859d167a30b40dd92b31af61cec6174e6384060bd41e74e578bd200dc1274e4989be17d41678e4921de) (ReplayFast.packedGroup 6 0x50561458fcca8271d94439541187de1b14278540f85a20b7c7554899911e2262439c21d2575105e20b8872a81b15a40978f448b87170c354540b8ae615027d7c40f1f5d4b5e96b80709103013c440934ea1f743ec0b954098d8e0da4373472d8ace1cb2608cc270ac23042a03c10d25354aae955851c90df21bc1255405806635dc207804f2271500e0b8835ea80300cc758c32104953aae755840f1d610c863e087eb06414ffe8b986baa6531364994486f90de1ef29cfc60b273d1f3619d839e84c31f3413053fb8fee0d229fcc19310064a4a9fad3bf0a814fce4569292a7df07cc0e053ed814a2e129f5c7f9068d07162b28c9b22b207129f4c40501c20c429f3d3cf00b619d46dd53e589d6146a9f1c51d0a36131c27f53df81fe28e41b48a84a7bb03fc54a8a93084e29227f5c29705023faa69ecd3d0f9b1f34193537381164dca9edc40f1d214f4e0d483a2a79f016c13a536380ae4d8a9e6c6091b021f263e4862ca77f06a40cf83bea77b016427d84068ef300c43bc51238d8e05648915109a21208429cdc765272f08742d6539383b2031a9b9c1cd01814bbe01d92eea6db1b1c5f14819801e4d5a3e5c7cb04c11f3e3e7881922754dae17f8b7aa6c70d4413b535f80b610129abc08b039a03229aac7f925914d1e26492b0a66f0e4416553358eca4b6a995c0ed1e094ca60ee814ea64f086496d532589261062990d1f90b594c7e1d9833c90df1f4c437531da1f6052a98cc583018d4bfe10580fc9103220403952f9845e0f428c4c70923114bbe0ec814b00420302976c1df018d4bae09084b8a5b74fcc2d652d989ae1472057c0af0b5902ce36386e6815f21a436393d8800702cc00180aea5a3036418852cd83fa081c07e4779809a36043bc8072a57f1a14086832e816304e400480b0a56f088c07e432d821a0cb2959c8970dc94abe00c82c8a547025416440b9847e02e2459c207116524be260892ea5431a1c9b642b9a5ca0ae215dc66f05754a263aa92a2837b08740de525f81c24a22707c4bf1c1d496601b93288b531d842d451ed8a964aba3a3c4730e8d213623a884c963b048c58e48bd843222f22dec54d0b79470601c824c826712fc09951b9806a4e5a8d8c3c5263d462e06992588a4f065c2935163847a47b2899c765113936ae0b68daa9aef00cc6bb4263850e098a88ec3a925a143a626691b09937086464d486f847221ba431c23510c5437e17892a0a1b3036c9754e358b3a43a249dc31d063624ea719c015002e47225e3cbc708ea2f32703c529086d044e1eb808102261d9a6fec1dd02a51836306860f0ebd377e11292cc9b8b15e46e243478d8e0d1a6e8c2a30be60aaa6e6c57524d9372604680890629371e2d5928d089937162508dc3833e14fa6e0c7590eaa1a6c8e444ad840a07fc0f1416b803605ac2564dbb8c2a10126dbc05504212aae86c8aab156211cc67e4aab88fa11c45554dab84d60d7a6d2cf9d1aaf0a5414c92be9a93088c06b82109a8735242078d429a93350c208908c9a872da48524d3f821a107269ec60904c134ee5358beb08ea2fca5b4c411081a424a5acd1b504ee058c8f84b1d84122c2e929833c9217168406d8210921308fc1ee861d0e1922f62a6920c9163242448585e2911b19fc15388838cce09e243bc3bb21a91df633685e28e4716d40fe82010a821d5487e46a7812e14bc21b46a3811a0b2a317c231091e0402301c18d040e22f22dec19309a308640e1441f85364ee2196c685065910663b2821d24be4b0a174c521087e2db20aec54b163904ce087935e820f01d43108107081e220a083c2e90266368c2f48da51c46107c083810f007205746a993291c1a1cec20c841d8072447412644198b3616740d681b71c4e135c2c4415d82660ba46d18da51c4617d420f8039021e041c2f4823500ea0124207815d10fa18b20aec075009e167498b8e1b02ba08fc1ea8769107a0fdc3b38087083a10646ea849d140a2f2c17892a10c921a0496d42e989b60ba409584d085d3188489941338c42350c09582e90c42350c083841f1b4a057403a8e23021e103c01881331c0a05ec99a877d0f2a04da099cd430dea16f414d803d0266354c0958203041238340f081b51651107e20f8603052e378a301c27b2319107e14c841f02560ba43518da2883f18847389167083d0ba626d84d0826704cc3ae820f041a1d6c2fe85bd04a6003c17483bb062a462c2e888b082671a3c1a5833b0672006c09945bd8bfa0a6c12b44278eca4ada20fc2971bbd0576310815d1ce2002c6a48dc109ba2d620aec15d1b810fae290939b26a905765b4815d1b920fac26a8dcd00ea371c20f93b11b89107e2ce85a10892148421d8cfa87d7041c03a85a116d2371c20593db1b8a112466d415da7d63702099c34b041e180a083c4bb020e4efc0ae8e23097e0faa083c1330072057425d80750092167c2ce85a11c5e130471184b3236e041c01086810bae10e470d85e9046a0f540278d3f0f7a1da43b387bb083e0fda099c15d0c42109c2de8da3026612ec2cf859d1b82388c14d84b325da46da099c4bb025604ca2dec42702ba12ec9df8e22884f057425d84bf098238bc1f5d3211c4d0bce2fe936282bb17dc25d80750b3e16740ae90d305e604ac86784bb07d636ac26084d11b6d0fae20785e905260fac99c877b0f7e)) (q (ReplayFast.packedGroup 6 0x16f46e28c9d197615242d38865105a462c65445bd843a32745ad85630152169c4328867105a455c2de81c3195232ec0c686fd24ad30ae3aa86610eb2305c6198c3118461d9410e85ad10d22194428882d2822462c6239257185630bc1f68413094230362a18ae7840a13fa571c31917592b8660683191789261e6298c4f08da3132419c6230cd61964624482b843a0564a1746239066261ca2583190c4618dc56d46238c460714247944b130e272c2a288330cd2198486a92f9074a2b8c28685010ae220ac1b78ae095cb057ca2d4ae195fe2c0c5808b0715f611ac56fc0d305cf057c173482b863219a45708adf15ba2b9c572882b0ec24fca571c1c51066512c18c898715c64b1c56d4ae3838a188c4c3883328964be424785f90bea08c4334866b0b8e1714446831924022b8456f8ae315ba2b9c350846b1df1512e4c3944aa8bb3ecc16882df28ba4072911c7290383488c0e0545da39a3b8aa2cc46b2849513ea2780fe930f071431188330cd2198497c8987258e0dcc283945906322e745d0945517322e94069815905cd516e23582e6a8b319a43358b9328a650924c3c677038a4be4311848f0cd617e44468986a8af324c2358c9e930f261c41986690cd6514c18c9455973a2e7c2358ba0a8a730e461e846b187551463508ba2a89f1a8461f4987838a188c24785f925f219ac4c3888d86de22324c3c1c50c46123c2fb85f925f2272c86a9181046220cc334866b0b8e17149009425130e3be4a2780fe9df33f3c80082df239a3be2a27c6a1173a2e8c28084011a8551363358b928c4719e43118637038a4be4335836f0bf22232a25c66b15ed188e311944a911b0414446874b18b3003c00c8223019120ae235882b289d262e12d82a48c4719e441981c50c464b1c4c58c5906322ea262cc6690cd6316c5cb8c59284a11ac629498b8c6a17dc96386690cc21d8c10e898b06322e845cf80d308da15846e383ed1a862e724c5c6690cd62e4c61d8c3d08da5092311c1c525f208bc33c88330cd6188ca26831913162ea2a26c66b1889188e0e292f9045e19e4419866b0c4651344c58561063208743b18669174211b42d588671052513ea2785f90bee3ecaa27c2df088949ae935921aa89b20cc18c81c5045e4be43358b9f131718dc1b785f90e97040c06b888c8c47071497c836321aa0e9407486690cd617943a58c3d08da262c13d86231871262e3358669187a11b44c3c66b284a2e4a3a5c66b18751bf625084130a85188e10e87630b5a21a444d83270fce30ec8a3874b0dfa1bfc07f898713161b9c31187baa89720cc335944595b60c6457b42e787de1b241734fff898e150a62acbc306323152605cb9d063230e2419c1c51ffe512ca22848f258e18dc2fb85f90cd217144198c0aa88b19a4a22942516f9512e7ff81c52896171433581c50cf208bc9008fff0cd203fc31a85f9286a3dbc5be544ba58e03faa24d1cd0592024407e5447a6ae03f2a1ec10f0839490e26484fe9fff3ffc13d81c501d219a4921848f287a51165f3944397d211ac5f5543d8bee17e419487e90f7e17941248fb2a48719a4a1a9242a87342cc2059094a86b4f745f952439ffe071497c836306de19a4335866117ce1d845f98be917b62bac5f58be3043a158406986c71b8e103c96d4fff838a08bc9214f6f9ede3ffaa15c6a117d902be10c80aea7bb2fac2388be6a6bf2e1c2388b829fff3f3413e8ffea48719e42fb85f90bda19a433585c50206035c13a8dbb114a350c5c14f6f851a0a0c7b448a5852e0a041458f6e9067350c9af82a68e5b1d84350872c8ea315ec91841c58cd250e40e28a8b151a11ac544441995162a342368a94838b50aca1a80ff287a0f14a1c942b0cd21d5433081c5254e45d41d28a8b151a2a142cc86c70832438c8b98a8715321c0c3b088750ea22294419921b24ae462c2a2841327ea2a4a20cd4391516510c0638a49015217dc33c8ee2838b50e40e290e121c645cc1d28a8715322a2c51c924315290716a21943d287250ac51c94350cd21d5454581c50cb22a620e2c761151a2a54524821d0ac2326c05483ab245621949ee81c5150e20b40d4812f24ae2a3c20985430926128420c8a908f431e843725443a87229aa939c1910e0649caa1ac6372869510610e943b10d2226c3b2836306de2a1420780b2a87f1b1c974543da87219ac53e5439a8720c6c335943d15ed2d1e05380a3168d50f60359439063619ac61c543b8eca16b259dc0a51675303e2398479181d50e6a1b8aeaa5674ba4959543780d62f9aa1ad28b06f617f41565433804250c600d80e6a85f47e42d3542d94fe0c6452f542ba84e19ac812542982e20d82a13c66b284550962f685f90cf25052812d025063e0c6453e502594b20c6c5c94bc78b4611ec5e35001a04a0bfc80053aba4d64eaaa11ca6b16fa0c745ed4b35948a0c7459a52c994f60c745f052c3966e04bc5f647798ef24c828adc3730df13dfe7bf82d51d3545668ac920c9ee7013c97e915b00e53a961b782ac9d173dcc74582d11d493dce16f82d51ee54ad616a8e8ea5171d641bd86f88f9f1f3c9cf51f387861b2494592c8990f321c62f92c323e64ad2a10c6c518cd0b9e173844ca83f1054779541d8ad23b9aa08c15b2821506e1458fb6a82b0a5ca0a541982b20d1aa0bc32b068d466610c83a72331) (q (ReplayFast.packedGroup 6 0xe1660f8bfd186230042cc86c70ec24aca1a2c0eb17da32e411583d10cd60f3c3348661166e0dc41b18bf317b62fac5be8be30b261d948e28219078a034c12e86c710d221942d487f90fbe21d4911834506120e145f240eb95d603fc0758665015e1e768b9865e8b7b1d845ed8beb17ca2f8c1e285990e061b1c43d872881d726140758347098b15f433c92ce868f1994057865e81d72cdc4c29175068e2fd44c29143098a0dbc8ba834725860ecc33483a517d62f8c5f28a6b0b32056407544c5930a0d1c335917517ea508a1a3c9850466199c334866522ea19ac057814f25861aec80083bf068e0e04074848f253a3c7c262827b06521f9c3e982b51e9e454408244c5a402094c5ee936b1e350d1e4c29175077e400435d92c3029e450c1b1866b015e16f41b78347148a2d0459c821b0f450d1e6ca8d970cca1d543ac82151066212c53d8be1184e2ffc067815902fa1e6c3ce87f70ee621241a3818d03260cac1d18c2f0d360b2404c854109261514262484b842a1d843118be29067199c332898312ce1e8e3b0862382b21b1c3d045bd930a45d41df90010d764b0c1d2914306c619ac3aa875906fe20cc31185bd042a1d842b5933f254624ec198869b0926131442587af0f4634ba49dc6670cca19ac05788c512764722956c57722954a8e1f083dd256225ea591c46d231522d63aa875d0eb2472445a824104862c8a93dc331239105b61ae835b02da09d2937c331073a4a8c1cf51c7834a0b224c2caeb130a03fa3d2d3eb0f4944561058102930b26145f94bdd9e2e09f478d4b8982e2128c1b093cf256126164c28669286926168fc89851711259e4b4896723912e2697c86670cd219941b180e90cd602bc1bf827b06521f9c3b4821d28762194416886911361d943308bdb17ba2fac5f184ef188e4bf40594985930a19a49ee4b23a22a0d824c2d1f925f2313c3b2821d06c619ac05786612876219441686650cd2199c5f58b7d17b62f745c48c4716462fba4c1c983130a178a591c3ed16464ac2479c21d2876471c479522387662fda479c76511e547e6575943714d5257e0fe83ce927724ec4af4bdf8ad6488a311c62317bd4736097940d0b5e3d0288ac2050745401e09787a0a00350ac5fb4ffb8076052a77cc23f04860d6a6e1c64d23991e7e10a920d10d2219c3cf91571a5f4fbc0be4d17a5a60842671c4052561313e1b792f88efb19c43be4bab86620d723a3ccb90a391d162d684ef10d113c606883ef0e8e1134278882d0e8a2eaa619c7cf089930ae3b086a10dc9305e00b802501912fee11992c497f3129c6e144ef913613bc34e92ac97bb25944b185e29303129c34d47798ef202ca4bfc24307c21a642f14337866e1a6a4b9c36f24f6099488a48f390e649bc05948f191e223cc2f1485192e625d42f146c992fe26042f144ef8d92057c3aa875910a21fe42774bd3852e1b9a5c4c6c5043a16b4434829727b12cd610e812f23f24712591c4a30a390fc610e943b10d221443cf86c502b613c40be83f1006201ca57cd2c315d513be277928109260cac34d4ae98e7a1aea462c8c7118a178a571c2951f39215600782788fa31d8c57141c5833e078a057c659038a4e8c07f87d1015e071411583d106e20d8c334866b15d20c6461e8c351892311461c86c70ec2189c28480b310aa3102574c7d1015e19ac2e281c5197208ac1e8837104e64e8c33485c7204a2ea45c98bad1396123c287917f253a5144a2a900090ab227c1f7815f10a91f460e293a301fe164c05781c504560f441b883630cd219ac33087650fa20c6461c8c3d186a312431384710d8e02cc96d889704324ba45a190e3186d1f463b28593038a08ac1e8837106c632e43348661289a2e745d08bad1732034c23886c70fa22c9c8718b9b25d22e7c4328ae38ac216923e8c4710eca19842b282190b52371c5d183ef0a0a2e92057c66b0cd202bc3e881c50456171465c83d106e209cc2e38ae128462f9c5f98bdb17d62f8c4e5848f04ba15cc5f4944308622fc420a8ffa95c332e45be47d1838a4e8c07f81c5015e1f442878bf28fa319ac0e28cb9274608ac1e88371015e1aec3e88be717e62fdc5be942b063a19ac2e281c5197208ac1e8837104e619a42e3862715c2097480385f11fed2b865368bf917f6123c235929d20011f462e2827316f62f84a278bdd0c4e1f4445285f1114102be0e28cb904560f441b88363274619a4570917301fe168ca1a876517ce2df45f18b370c4e02ba570c1c5274603fc33485a3286a071411583d106e20d8c65c876517ce2fa45fb8b7d17c6189c2b093cb016529d63b29326911b156c2ae8c1690672cd4591462394ea0c745c445bda5922e420e2c8330b7a188c0e2866b0bda17e432c867915f20c64574888d25f120ce2de8aea905f024416445bd8cb219ac0e292f90b7a123c2f685f9111a19a43118833105e2b84615831917a611ac5714c2b8cd2308ca2c8b9095c7188ca128ae3172116f641981c50c4619a433585c70cf216f496385f90bee19644178c33284a51745c845bd8cb2188c33485bd185633dc697846b1a2d30ae615847708e233fa615ccd908da338a2dec623197e19a43118833038a323c28e8c2b0b7a4352619cc3306322f642368bd2986730c42368c22905f2f3c18c8c168dfb149c417918a8b7b146c1d28755043a) (ReplayFast.packedGroup 6 0x1d743ac91270cf21d0c3a547e583fa49a23f0c6650cce19a43aa8759040e082c06b884b07451ece01d80c90f3700840a64743a30a0412383c6690eba1d648e4816f02d6345a382c4d7098e37022d6c3690c450d1e2b989ca82fb03fc19b90d502fa272c39f8346898b15f44e54337866e03ac262831b14711316335833715ed0e1e44787b2866f0e1c19b80fe870f0e1c07f438ba25622dc27f4387a2e619ac07580af02fa19a4262814f07c60e1c18d9453168630fc8e68c3a870f29245458a8f151a2144544433782fa450c1b1866b01d6198419b831b12f219a454c8a8d150a1d842cc80d30d8e0e1454786231856292444b90e325d22a1a1c2ca890cd22a34330850115162b9454843378cd6097e53e806b187107ce53f831f172905f60758661070a0f1418c83470e3e45cc334838725f243541b183a5076607cc5ab8ca5138a270c5d48c7b042a16640698c4f05620644635815923621dcc403879b071605f43a1812f04bd07ce1a3838721aa0ecc97c83630cd245cc0758385063202bc330821d0eca1c1462781f316922d442d68b4c83e7198433487e105621d9410e85930e3e0f143aa875903e6064438383370d8e170c3f289b5136e328c8e4857725221fda3f2c1590eca08742c983c501a646c43b987e5113e219418480b3287608dc20889af04bd0cde33487550cc21d6462f8c63134a268c41991c918ce1abc19b470798ca26e44dd8707193d1f863b2821d18ea31742d68c708e0b1d9410e8b9b164e2e7c054856322b246621c3c0eb070a0c6c54a8669068e45cc38f80eb070a0c6c33586610b2608743b283870e0a0ecc52493df03e61f82382d17301d60c6c52483cb06c60e1c3b2821d0b2619a438f80eb063619840f987050fc3232c4678a8d150e2a1415881910e0f056412f4705879e07f43348665078a1d541d091af151a2a1416480992282034c0ac8543071a2a4a1c3c66922e603ac18d8319015e19843ac870512f20f441e581ff074a0d741af8a8d14922a1c195825b01a60ac40c883090fc20e1a382c6650eaa0ecc1e5926f06de230c45a45c38b26462445e425f8d8e0f1406991b10fca227c43c830901661b94382870704be179c2e147f78d5e26022d6c6c708e24b6c2d6840f0fed23162b0854b192d1e7e236914689e308941df44ef8cca197a1c6c54d032622a21c2c66b188a0e348b9866b16860e34335879f070a0da461a43858cd219ac1c6879f070a03a497c837f04f630f461a8c3b08da259c3bc43858cce19a43328765015e198443d827b14fa26244c68c3d186a11d41c285e301a221cc434886500d613bc278479f8eca0874075879f21aa0e941d98669187a30dc0c88c3b08da48723e7c5631f0d1e7e33386690cca1d94057875910f60dbc6d583d1079607fc1d9835d12fe29f461e8c3708ea03441e0819119c606f4620438d8cd63114335838d0f3e02bc28e8c49043a199c3348665045e0f3c1d287551312263461e8b430bc6231461d8c4308da47b23cfc38d045e0f3c97c866b0f9e06b41d2836301d219ac05783bf06fe09ec19387e70fe231141c082150eca31244c4898d186a15948e48159241a1e7c3408869025a0cbc9f547cf845e0f3c97c8363189e3114624821501d607cc61f87650cce06b405787590aca2e4c4c4898d241a1f3c8e4886911362e2462086c517a50e36335838d06c60da41e583d1044a07fc0578c350eb23be41ae87cf931a49ec1df438d8cd60e343e78c45189229f43b285930cd219845a190e3186a1b1c61e8c37070a4ba443247cf871a03ac0578c45204a09ec53e8c490eca19a410a86610aca30d44c4898d187a48348e4847501a221a403584ef10e61f3c6e3438d871a03ac48b822507a225e61b79024922f03ac05787591232245c4bc91c906de0f441e581ff17560efa1c6c1ad01d602bc3ac902506de0f441e58ef903fe0efc1ae838d066238cc8e490ef004a03047454979948e0c7c592487ba04a03aa0f9c765043a157c43d812f238a2cd417081bf90ce07cc8ab81be8c471d84311433782d6128c19b4623842a04bc350862292cf0874a1d886911361d9443980b300c634f249dc159282d1de610e943b10d2226c3b281590ef24aea268c2190b5621a443387f922ae0d240f984d090f72cd40f9887a918b15e45fc487b825e474a278c82d186503ae07593a301d621ec33580af09e1214623591cc909736ec4bf84fe89e318e433386690cca198496392c517f64a2c10989790d5a140c47888c50d92214449d89671096056c278497986f60f2c962822503fe07f49458bfb258e14544bc87590d561a341df84ff231e4abc202497991e22314035893a92cf2144238893b92de25b42f1487ba84e4be405780eb04a619ac333887b04e61bdc4528b7c90f70dcc075484b92f625e48e4484985163da2419c47107de16b43fbd28d188d0d16082920b1a850b9e069847105cd03ae1a280eb0a1e19ac0758cb904560f441b8866704e619a40578253068a1984282863b0fee20cc42488a5171e2dec5c3935f15bd21264528b8a906722945bf47f7914a2e0a3d1c7390cbd16f6a1c90a6868b0d1433280af22ea16f49ac89ca8b7b19ac0758cb9284516a6255869a870b087c23a85ac868b03fc075822b07a20d148b9900121c62fb41e783a506e20d8c334866b0cc20e145fb855d0b79))))) (q (q (q (ReplayFast.packedGroup 6 0x87c08841fb8d4215748fd4065803a377c03241bf89561462032c0650cba0072088c0a50f9d01960888065037e4a9c8ba83a5003a0ebc57b8ad30cd20f1458680ff0cc21d845818b0115f62bf42cc856d0d8e1c0c0c8888525bd044608881bf837e07ec12fc06b169907ee4c3801d00ca06fc07f81fb22ea0ebc953866904be0f1406782890b321d8410d8661056a0644381912300d6317a15ac06b18e10a260358c8283f701ac64741bf930e19a403292a701fe450c1b18a8d150a29f431180d3070906f60768ece83331054777418f848208f417d406580ca2c240328669031e0664652846f193106660328b5700ca063c3348bd3197e03fc10d801d0cc21d640cc836306d20f2c1e88ca5188a31ac1d283af03fe16641e281bc833301940c78cbf0cd22f4c07f821b003a32942cc87610cc21d6462283c503320dbc1e583d1074a0ebc0ff81bd98f60d740c88703065622dc1c48807106a07ec226815b07da4ac46584199988a0f142cc87550cc231ac0ac89a3075e0f3c0fe839f06564504a0c87fb106a07ec22581930826150c65b418f80ca261c54a40658cd200740328111161a063c23d84751629063e3348ad3193621a43fc85650ec6087c3aa86610eb22c0c66080d11b8e2bf41f683af07960f3c1b1836f03fa07fc57d839f0656450494084ff160d04464c38a3880cb19a415a80ff037e2e2400e866900ca0874a1d8865105a1d942c9866116862d441e280cf109a11341f6818f16920da4088418f8cc21d641b783cb07a20ebc0ff8b4b06ba4ba445b86c525622d4a088c91f12360874a1d886911361fe443287650b262d245a086c702b221cca0c80b3070221d437287730c121a1408887010dfe1a7c04281990f71019610e943b10ca20b44008765003a19a43aa86610eb201941b1836907960f441d781fd03fe2cd41e280cf168a2134226841307da063c0de835c831f330462e4065843a50ec432882d10021d9400e87550cc21d6418480d1109a113420983d707da01940c7836f07960f441d781fd03fe2cd41ae83c5037b0cac45b911d2562150c63b89670379063e3308765109a104c3aa8c611982105462e8c69075e06a41444065843a50ec434889b0ff221943b2859307861b1c0ac887328324ba4372877300be019411b868502220cbc0c787f2861321a43fc86690eaa330463a83af07960f3c1b781fd18c624ec1cf41bf856a19a418481bf16b50c2623d847519fd06fe07f82b5003a0874a1d8865105a1d9433486610eb2212c6548c4907da03441e281bf06c60da41e583d118de0ebc0ff8c7f06ba064445b81bd256232d20dfc6610eca19a4654884d0826034410e943b10ca164c3aa8c9d014a158c20a81bf197605dc3b9818d249e150c9928cb4856b261c07f8a99149209ec00e82cf06521fb43bf87e70ed21f4c10e85930cd2261c3ac8bf910ca0ad41b193df079629f454683a5075e034c9398a86856b19a453e8a8d056a11b454542b581a608743b28bf910ca20b43ef85650b260b3c13d86610eb229fc225838b07e244ec95d8309150a0ad41b783a924e50e2e1f68765043a19843ac944110660f2c1e888f315220ebc0ff838b15092ffe26c851c97fb15ac9134bf98ec23d925f0c57d0e812f762ba923097a703440678c5a978f1d849154bbd855a0d441534bab8ada2ac25c4c47b08ea32425a2ccc118e92d065a4943f16952ce610f943a966b2d0c9028c368e4f223c39349798eba25e48f88278837f08742d381bf285d2c962bc851c95cb4d6c7fd4a81824e12da53fc7631b8d298e10f8a6294f7087c3638a638eca11f496d4a4783fa16d2311ca8514922a3c3118a98948b005401180c293f7003c98a49c58a7606aa43dc6851b0921e643c887b13de11dc4fe49c38eaa1d6460649bb8fd21efc12449b985f245d24dac56524d5268e5ab8c45197e32946358c7b042a0f140c887030d8e16649b44987803a435417c89858cf20412204c6150811260e06b805c93030bfc9cf497b806644e4123497980ae220a4b3c193032231e248bc5631965233e30a8400919707fc97f433382b6056466140b78486178c19980b6916b07fc88a489f8d4242c243dc47108da27b243cca09142a11ac4fd48518ada1564688484b9892311c65447f78c9610d23f0c08b011208423a2cbc70e8a298a00ec66b00391d2e8b980c68e8b11b45304743801e0044073401d803a1d0c43d470794ca11c4531464d80aa10120f9c1f3063650b200ec01d015e19944e5865f0e7e43521a2c64d059105f62b18bc8803b02bc3a186670c7619ac0be80eb0e0e435462a86670cd202bc1a2801d08011c1e3a286670cd64be41b8827321aa0e9405782530cca19a411480eb0eaa512400e834510a219e40818105040e1f8404e879d077e1fdc39f842722a221e42a08f6f177d0076333866904520f74202800f0032007406b94470e0d1d163348667080219ac97c837104e643541d28363015e094c332822901d61d541a2874b1096214433c8103020a081c04e879d0fee109c3a288798cbe261c8a8873f063215045df47459ede1d144a5894d0bc521465e0831918a51d163b282190e89212e5d7831918951fde594831916890d16057867906891d2e5de831918a11d0e65c817c866f11c454041c7838e03220bec0eb02fa19aca228337189e19ac11780af0eaa) (ReplayFast.packedGroup 6 0x1c7c1b7827b083e123c23487e906424b9417e8f650976140436e8681114a0ba45f38c811512320c5a68c89014e155ca0f42e99f0e43e486782e90bd61dc412642e9a19e0ba42f3840f1f7a3c2c7488fbb036e24ba174cfd31d323f1478a8fd7036e0ba27c3c7d3150217aca0794009ecb166c91c814f0a3221bc8f289b3137a24848e688f89ec719ac68b867f091245d48a182330b363d941d983bb0e7e1cd432a82c10ebe0fac30d83531ec53d963358d170cfe12248a19175083e123c3f483211eca2a5c6ef82ef06260c540708f6f1f0e0df428792391d9e3ebc3e9828b15013ebe5cf8a59175a2e6c59380ff014a2f1e2b68217178d3e1e3358d170cfe123c7b4cf691f0e3f6a7b7c61d08093d9668b91431eca0dc47b7866b0cfe123c7d78fdb95fe01a45444faf8cd619fc2478f8780de01b451c4f6f8cd619fc2478f69973a2b6c0358a589ecb19ac90f914322ea08cc2cd8e851ec60c4c9c88f5d0b921d7c378837f0a121b727b1c27726c603841088315072235c27aec39325290fae335911307d60c4a7a7c5cf0b8e18ea77cd25306713bbe13b83530ebd3b3e6478e3319093b1e2f592f29d43273c71989bc9d3b19f49674e8ba212444a742c01901ba09dc8894e338d4203fa6e3c0a7149136ae2b6855516a9365665d8c9d0aae2d6a69ecb01190201ac54548a58d2a1a443af486f8da61d7c34a84fe8fd3166c335868922ea450c37a91828fcf0be497644f78bee43c2267d38b220a037418a4327899e48e2190c66b1a2e19fc244859b0466450c8ba85af05824e2c43782fd064e1f9c04e803705be0c8486690bf2656020421f83250f0a02b2190c2df1b160a3419042c18cd6006401080dd062a444c8828095058208440c0835102e613dc27e853d0ebe1cd48bc93908fcf166c8a1917510de345c335867f0912123c2d7832705fa08cc3f38019004203746e4831522260254108818106a205cc28092391dd51f9e45287e90fcd229616782f91e0a17a469e47e987620ecc9d38f050bd234f41688eb3272217dc77547e79ae21f9c9e88f051d6617a43f447e78fce42ca3f4c2d11a791f9e2f48d711a7a0b448104327883e0bf41938e9b27a23ee220fc66b083e17e488983130c924e441d982eb07d7037416543279fb63f6414b80ed064e1f9c408883d1f7248e426490f909763f5478b810f07d63f1c2fb88a521e11e163f487849a7b00cc69e4d85a3561844326805b222534f61458eb082ab0a840aa4d2f8c2609da661c215042e28f2588cb11153e01a45dc486fa2ea450c33582fd0b36345c33f848919860c4c18a8053040e082c06e938b1a5e21bc39d8d850d121ae45fd8d3d04ed1a2634586890ebd3616119859b06e60d4c35c868b061d34f62e886b90a1a1afa437cd2f083e418c8289013208e3e442f493d107ce3b1c867829305b221ba661ccc31a5f17d42fb9046998719ac68b867f09124414324917505de123c9cc9391076645cc65a8cc30e760b2c763850120a241840088019080610fc87887d32335345e8ba91430cd617b433e92cf0dee33fc9cc831299ff0a7c8e54cc3a2ea1cec91c9046996b45d41dd87d9018d32ce0a0814923c10c1e069830699531b3436585e29947479436586ab0df1327e11883d099371224888442d885a119a257c3bd21a901e6334848d01b6439c9b290fc80ef12bc2a1400180f2000403b4c7f8d42323a63dc401119e186630c875e98f348bc18b8675119d066e0a1813d23c208440cd922492971f4c4a54c77a16642ac7a34c75a17e433429090ca98df05940c54c6b8072093488d813092db25b44b7802a98d317443264b419682410a2a8c551113d0156203805521f9319e10b83ab01464fe2632c64f086124ee31a86310e1904ee31986370e1904d607682df127601c2002c13b000a04d2631c23504fe013462ed29b048d316e207935098ab0f44628c2012225312e087810d20d1311e0db81bb1e41310e76282d92021228e2a388a298831c3ca054c3f86d2506261ec663188d05ae369816a8ea31c3c3a84c358db6500a619c61d279d30be1db9298822700bc0894c278c2e4f9a606c4531b75300611885b497a710ec81e4b898c9610c25a8c4c11dc92d2e74282db1eb92d1685590b29097212c7914b43888240fa5a0cf230986411a59ac8370f092c5606c80fc92cf259c149827f20092c1e30b8272914b00449c5484d914a213257ed033050e3f82540cfaf1f6d29fe17182d71d39268e887938a930f3a6413f8ea092f73a641438e8492cf3f5c1438f6c927744dc123491f89aa1d0248dc28b12f523ce30b8274910b3e142f590468e5709fc395484d909a47dc7af484d852609fc7f4484ba08e1304820483580264dc2419c6830d51201e4038fab050e3d8a403c27f05263fb23fdd03f081a40ea3f9d2b10a351fb681f841120891f7e45a87e50206242c32647d3a08a103c81d47cf8a3a144c0b384fe8e57013437f4345861a0d1237fc0332272093234fc6991501188e3c38246881740fc20590448b570ac475444ab8a3a490c28d44a5802a008c064444d89fe146a225cec50dc63b1a221c4430a2d102e205903a8887270c2c343f1a39e471c8d7438ba0fe10ec83d43898a3a129428d41c18e0606440e0872a870b110c41488668613129c2c742b589aa4c1a144c5610b55019665c80648223)) (q (ReplayFast.packedGroup 6 0x20de2c88c7a8f37173c21584008a53009c2ca859719d611e456086470b2e16542cc8d2108b2164c69a914d0c5d009e1ef80731b2a16542c8859308d2191c013879b086210dc0088023012643c471489810cd2119429485b119e6344423c8ac90446449c399858a8f37009c3238097086d15d63ac845709fd14a627d8459042111fe2cc85950b2634a42808d1c804f14b4294864707be01cc6ca80010b2211fc25d8db31c5238842608d7d106e14242ba879b086a19a43af8981002a009c0a6479b80221e6a41bc47f097614bc29685290c8e01cc6ca800107c638a471084c11afa20dc1ef85910b2619a49c4850b030a21fc22c87cf1c2a260420689f8906f0f7c2cc85910b26227223fc52f0a5a191c1ef80731b2a16642c88593106e11fc26a8e29107622765098981224d20ee6ca83df0c8e01cc296852f106e11fc26a8e290b2622744fc89810b2220ea44ec837113a241a4c0c60f0da6178a483c5931931227623c852d0a5e20dc23f84d500e638a432383df1b2a19a42c885930c1a1d7c36984f90bc64364472447f8b3216442c98d1f08fe1b3c41dc6690ebd11fe2c98d050b32347c28e8ce902ce11e423f8abe906f14b4294864700e6365400085910a02142428383e31c52388430684970c76211c13d87771c520f7c2c88749224e378436986db09f2178c8e189d71c2a287c4838dd3130222723f7cd2b0d4234b223acaab08e915be7598da08903365c0db882310c215ba039c411090201ca31fc6450c8e14ea2bdc6470bc5120624084bb247112066ca8001090243c4022923909aa13246d68e5d2706211424b44819b2a43c4000803f0902125c2bd84411ac2132491c457b8b26333c668850119a91206022803f107e20dc42387c70b32164c9c18d45088203bc24044878b321654043863f08510d1e334846280e710440398347260a35421f9c65f0cd21c3c3af86d3271d0d1e6ca85950b260fcc6be84870fde0d1c6798cd5087a02a42208e1916ca3894323857b0cbd0d1e2cc8595068e191432186471c3210f46668cd308c62f748cd43478fde1654234865f246a20ec6698347233520ee23492350b2a02a42208b630ae638923f7c5950b26300c6038c09087a110470c8e250c8e15cc32f4487806a16642c982cf05d60bd46f08dd31c1603cc03f81b5090e2cd405543f39b2a16642c9804124a20b3c6f080f3090e20ec3f7825704f60ca2039c4111b424e0c6d08293006600042f387bd0f7e1da43b583f31c2a01cc71084f3245e4edc6df40738f8a1dfc3de883d0b2a165c341849f000e3d940394d958bee36527b2c0f51bc13ace6c58de09b2b36542f68e289b2b17e46d08d951bc1398e25e84c31cc63882704c03b1ec936566ca85990b2603d42438e091075398e8748d7c99a3165c6684e098f8e4e0a6cbc5990b2a3eba24bc5950b2e1a0c24b4d958bda242e2088e288f03218c242d1eb1af911fe114890a800338b42fb800107c6482c26a8d6b088239aa000c4850b32164c6ca847f1c12398c6cb817b090a20ec3c08df701ea0a540004dcf8112023c87e447f890a3eec737847f1b9e3acc5dc4dcf84f63eec737883b0f8e3ef46e7829b270636d27dec48510761e047318d97006238b4026807301de4f446b54fbb9cc6365c01884850b32164c7dd827b053e37dc6e780f5009a1204039878110753eee24285990b263eec40a88391b2b36542404fbb9c5a17c424285970dee33fc31d8dcf0c2244ec71d43f38b32165c1f9447f890a164c2cc847e85230a448e04faf8102108a242ce2d1cc6365c208840d1cde38ec2f8861121e2003c01f84071ad613cc0778e65090a126425d916c890b16642c9883f106e12127bfc1b70add12662ca8597021e1262731ce2d1cc6137471643f5809e0fd27b7c5990b2620fc41b847e9ecb07647ee4f6381b608bc0804eb3852e37da6cac0f51bed3386175929e8f4b00bc03945ff808a17fc87741098216042408687a488eb10646708cd508ea333268bc6d10ebd0d2636187590692096c18b4ca78cae329a329c0990ca532ce24680d922262cee02d8f6e8fd318d431885e28ee319a42da820108c902be05790e6883f3dfc16f82d11d650e1e009936e8643435c13c42c18466166c17e866b228645d497287e90642345c33f8489091e107c7b1827b19720dbc1bd925f0ee20e1c6ef90e3243e101415385af04b60b046b88315040e365459d8ecf0a023d946598f878bb2172c32f4f659d9e13a42498c8781fe321c57f4d95a7a243e40f14b3b9f0e1f4c54080c50bd600b475882d1099f406c207901e870f19ac68b867f0b5e0ba68ba866b1a2e19fc24793a70ee2450c7b18cb906f6497c1b7827b0912133c20f87e906420e9497282fd01fe2cec69e8f65077e195c32d82ef06260c541348f6f019a081c7c383db07c613242f184bb0a7a1a041748d950ec232d41c380a500d62b4a1c3ca49151a2a1c5428a39042a16641e08191243605641c34f659a7a2a5c914921f080a365465a8f0b9b5629ac0548a489b5702940538b369b2b36546d58d3c996b3c042078eec96772bfc6478c8115122d3410d87610ada02949fc922b191248a4638492f814e2cea3b8c66b1a2e19fc24484cf22ea0ecc1dd859b0466450c39f82c11ae20c541038c4104163d8c65c837b24be19541f58f6f0e6a1d7c30d9173196a) (ReplayFast.packedGroup 6 0x20ee0d4871b073d20de001852e88bb000c22e852e903b49dc96f445d800612ec000859108d2207422e8519143e19a488886890bde15cc35b481d800616542cb8d3708bb11a451280008007165448380db148e117440e8507000633d240ec5950b262b2440e8cf288bb164c2ca8a4708ba33cc523890708ba16542c9883688bb12ec000930f08ba291c41d89f088bb241c10084690b6a1b7c25d80010b221174344933a948f241c10084bb000211a452385070b6a15cc35d4a47920e19a451f84f50cd2241c51f86cf0ea616440008689040e12ec99d853e947f036c105859108d21d7c51f83dd07fa00042c981db0bea011251fc4ff0a66117a483c90714061c3c2c884690cd21e363c68464940711a40008a03144b1bcc8884a038cd212ec00085910bea1a2435b49f98ad649dc5fe49f38d7600024f8c5951911241e00084bb261e16544838c8893af17bc35b49c38ce20ff423249078976241c4e1800108224c0471449c38b2a164c2838cb6920f0004472c5910cd21a222bdc5750d110fce1ef85f50af501ce0d1802a8007344c23c8aca800311a400180010b3216542c980731a5233cc1f990fd106f036c564881d88f23442230c45f08c21d643d9c20b09fd1e0610385428e471c3c2a143f38cd20fca297c5970b2632c2294c45f08c21d5493844858a7614f43aa927c88c706a464643f380020d1e2c98599194901ce00085990b2632942348d950006000403985930cd243f422f80db07ba1fbc0edc9f911ca11e450340738b2e164c0008469000616646918ced00e643f406d8ac308f2342a039c5970b2616643348d228003000c2cc859700e6000428681db1a3614bc68041db846600042888073000616642cb81db162e2c4c58f8479068e28fa0edc4690b6a000c03981db1b9a0fcc2cc859716d62d845b98479068e293a1f9cd95000214340ed83e308d23734288812f0909076e039800307e500060398003000216642cb81db07e615cc2b8852908c6346c297c3470f35118e23180010d4214ba231c5990b2e3494677866908f2118c562452f800216642cb8cf11a4e11e43348463106d14a66868d0f0d4234021f9c5950b2e33ac68485970b2a16646908479068e2b020edc0730b2a165c0ed8ceb1a1211e44e58ac083b7000c23487230a5201ce28485010006365423483e303b648d403983f30cee14bc2b98a47188114be2cc85950b22281467d8a0308be13e41fe916e87e7365428083e30a5d01ce0398e290cee000c03980010b2238a470c843d0876354471287330f0218343af84a5182e1b4c8f241db87e6141c00081db0f6638cc68c47ef88be43f427983fd040e01142a147b38d4232720edcd950a020f8c1f98507000601cc00085990b2a11a47148e19087a10ec6a88e250cee1ecc2c681db1afa130471084f308be1fba3d9c50107c614242c88dcd0f02197c3d987171afa1d7c26084f51c411e0616782f705e236846e98487103a1e0246ec5011d9d1e3627c875e88af270c22f43f38a02000c6ca85990b2a1644234845719b6339c4f889f30cd2117c27c83fd07e5115e2808c930a02000ca2b8d9508d211e433485010b2a164422f846307ba13e41fe8abd11ba0fce3af80458e261c5c2f140278cd243f2001c469004e4b3c03980451c5201140398d95166a009c03980451cce365400085930882000c73084c91a0a43d426180431b21000e2cc8593004e01cc0228e67088233f42ca8d110856281c22b83df1b2a00042c884bd1a0a125c1f9850509ba211c7b782cf163636443c6806b036e000a022c90708ae009c6ca80010b222894220804524124c5c4eb808f27164c5c32383df0b22164c71084bd092e20f44458abf14360fcc17c82f71c162aac6d04abf9c4212f424b883d111613a49828da11556382c17c8e08955717ac25e8725106501161ef85911aa243c43239239002200540168045086e10d425d84c91a8a0fcc6b085eb059e125c422824e944b115c01383df1b2a00042c88a2521ee43c46c683e30022005402284bb099236b472e86472716125c21b884707e61f1c1678862944b009c71249d789ea14cc893489d9bb2372c17f8dee88af2afc2c98597158e34c44eb85951a6a10ac512802707be365400085910a2622741f18ca908ae38945558e62958f275c2ca85930b2e2afc69a842b144a342c01383df00e636542348ced113a11e45618ac70bc6184473384411c522cd69058d66958f1f948a54abf804e2ade23492ce95571c4c3af4a1f88d2284e11685b493af009c294c5990b2e33e466e85970b261664691847913962ada22cc04321e9009e01385990b2a165c22c889d0a5234246908ceb08f24364560489d8b32165c2c98d0b1a4633b423c90d9158514a622c80271b2a16642cb857107c614a466e883b881a3852294c02708b215c46ca83e30a5e000429685730a5219a42c8859708d2119406d875f0dda1e6c41b847919e21a846774837958e1a84562479b99ca11e455d452f80e638a2294c5971929116601385950b2e164c22c8d0b106e342222cc02707be36542cc85910b2e164c294852d0a5e1e6c41b8d23144a33b422c845708f22b0c44e85970b2628946ca8591107601cc28984d51c51227630893bd042208a428d883b99521d7a41bc52f0a5a009c2c885b1106e116422b883b277a084241dc5910c31))) (q (q (ReplayFast.packedGroup 6 0x200451586032509245e0528217122d33f667e89730cea177401485cb004a176432f833b1a0a0b2c1f591f504020f4414f84a1240534264d98921138e270407f8dab084d340610091f499fb197468482ef0bba00a42e583db002e0f841608cb923ea052c10092c50d7213a47508cfd1a02273a684d175005217742e583db002e0f841e783cb03fa0804101837b220e1ae42748ea121023bac67e81bb1a022d6a682c3b312be46ba680c9210aca271a67ecf0301da41820e1c0a5038533ee1d4921a8ceb19d41ee83df01ca119a67cc4c11e8924b61ee83df0cd2119a492c3db07c2125485448ed8cd2117a460c7530f9d08b64e58cf111822494116892d0a1223b2116c925139600941ed801707ba0f7c67c822d0b6a122449380c312520fbc76f9091087e422a67cc92513962304476c06b11d933d60cf928499e3089c1e74cef8ace153c5164ced881e4242675c0e521fd14867998f390a423cda674c37307952fe61b986d106ba07fc8a747fd843a2fe43fe8c3e99cf2cf41e74ce584560dc41e841c584420712666c75f0a66333266ec7330ebd3356117914e99a3113c9c54ccd914a12da652d3bf072a45ea63dcc7b0cfd323622a874298f718448ea4c4789761472620c37f25f1301e39a921e81671b1c05940038322158c1d380a900052ff6247867e8203036c24681008507159410c89c884fb09f41414b758a6613a25b9c397071e0bea5b5c6430c8a1d7a18bc317079d2d8e33785e30c920c525b0c6430c92485259ad2830fee2cd259ecf5d0ebd2cd68828312885f037c2174b218772467a58fc3bb23d12b0e3248ac2963703cc9984b1785de4a7a056c08101590a0e1418e98862f080418b4aed88de2f42574c0db01aa10d256fc685065d2b2e00e867e958f19ac03241b18362042c09c4ac58eb219fa561cd71058e024418b442f885e43f2204c66908112b0606c8316957f036c334848d21f92af632482f10d452aee55d8abd14aa01bc51b4abd80da01ac56c4abb970629bc0348aec956f1b6ca144a4f8e320e8a497c92f14dd291e327852d086d28fe31a8ca8945f14b46324a25a6f2113c878800f00224c8c2024a1f8be236ca50dc3790791070e0c883a903850ffe33483ff08c9281e149940494070bfc6c049f38b3e496a4f8c5d10b9218ea4e1c3bb079d267625d814f168124ce2fc82ac8953068c254853c921717ac9ce4907802213da481c22303c9209e08792590b76209a480c3c302b21ec2472c4910cfd227618d80cf01ed216e14282870dcd044623d8110906f0eec1e54803851e3f823f7c52b09611f2e4258c848f43487c31d469f8d3e4ac23cdc903120200aa3c6cfb3087a3ec23a7c647086d1d3687d82108e43176c2e6865e8d671d4c27f46ad806e093c3c380aa8ce703b40564591804200440a5457b8de647fa0f7c66315bd02ce3b2862706ce097405992db112e07bc9fd4575988e39d40dc8eb88867389c21988251b5d139e2cf85a1090910ce21993d11c4d10ce2738e451c4e16742d084310866171c89444e789ce39b42f58d650aea0a2c6f8457581020f5c2c880370af608d412587bd1c4e1d9c2ba8d8f21ee002a273cd65006e15ec11a820f0b36080c2d08df101fa0a2c07686731c6e0f54a0287890bde4ec472280811c4e139c056843d0922394a273c5910f061d9c2ba8d8f0086139a339ce270bf61c822c8c59f0b4201340278b3c8af716442bd85f51be20b747158e108af715ec2c8cddb05a237c22bdc57b1af635922bdce6d0ce615d42c8857b059e023471386ad1c021acc3f8832f070235c2359c0390bd61ef41268df1051a48243c446ad811a0b3c9c646738b220b3c6c78df105be19ca345c5eb1b7a20ca339cd65011a00ec9a445919c220b746f84575821e04342ba457b8d0a1a0c2bace012776397a297c763275514a608784c10d061272250c2c109210ace3e582b288ff159410c91fa88bb033c42d434783fe0f420fcc6b30d5a178a0fbc6730ebd069e8e4867e80070864909400188d2165c3a481f903e207dc2ca85990e9a1d3c000869d00060d1c0d38d2108fe14242838b211a5611745ba900706c64b3c3d091770e7a34b222ec599034e000c2ca83470b2e34842838501000211a422e44858c22100222ed2350d75069e0d38469259e0d1a0d3c347000600042cc85970ae24c3c0d385070de6242c66e41a7868e15cc2b889f280e7069c039445b997218ea1a3c003068d115e401872883b71ecc2324003800223940ed852f08ba000c000859308d2116c22b84d7143636543be87ef0856178c36b8a3f1385115e1f083df07ba115a22dc1db08ba000c00085950b26135c69941db8b2a164c22e8cb70a5e11a40ed848509e614a20edc52f08ba076c103845b147e1d4c27a853e83b710ac297845d0002164c23489c309421a2c3878575048208fc2e68a0703b628bc875899d0cbe4684499856d113915d61f9800089431644000852f0aea11a44e1845d0006164c1f984a1143515d6346853f040a15ea250c52f0b2211a4250853f040a15d43c6452f8a5e11760008ab709ae1174001859708d21e6c55d80db0462040a3cdc5970006117468080e90f35117655b800109ae2adc00085b10a0e2ba41e7400388ba11a400188370dbe12ec48385b5045a1462483ca030e7200023d0c12f13f21e841d2836322ed) (ReplayFast.packedGroup 6 0x1de47b98c3c8dcf0f741ef83e10ea61d543d94583a7362ce445f4579843a4c82276c51b07e306640ad85dd0b9617642e9850f0a0227d445884c500d623821e6c583076e15e20ccc6e70a1e271c1e6819907e211f423b88d887e31d940cc84ed259621ac3c783f1043e26cc053889d19f513b61e688d087e30f3427683f1118d13b60ad86e709da1cfc8f444ed8eca06641e6815b0dce143c44b8025002e0fc44be89711a6a15244ba8675125a25840668207078a03141ee83e1245a2454052898711523bec2768eec87e319740ad4199879a1b9c0ad83f111ae2ce4435878f043e225c4fb850f004a005c1ef89ed163e25bc06280a7113a264c33a8491033227ba1f8c8d708f627b21e6c3cd0dce143c4e343cd8eca1b9c11486c502b6225c0688877079a240c8b989c1124226a44c68d650b850f362ee80290bb20ecc1f883cd06e20cea4a2c3dd07be349a373c6e711f122f63b288bc92070f041e28990912f15dc48b46e7a7ca056c4d8806b098a23422bcc025002e1c440ce874109be19740f489030189056e0ad89ce87930f741f086c513bd056e07f815b19f626c428789c718a21d841e48897124215e44d984770fa221a444d86e70c4e0de44a2489798a21d842b28219241a21a444d86e70c4e32e44a243c98a0a26fc2cb850f138e35ec62887611a1a0f7c1f083630af224842b28219241a219443a8d6511a233044d989a9014a118c1e48427138115e628289bf0b2e26c46bd8d0d07ba0f7c11081450af227044d984770fa221944168875231619844db8c6d08cd056e6bd80ff18a21d847c385dd0b961ae41ee83e111f203444c6815b112e0da43f989a482b723e4686802907b6005c1f08501137e165c0ad8ddf029624842748215061e15c44db89c1032634c244bc8f901fe225c4e34d7b87be0f843818d7a912f164c62887611a1a0f7c1f089b100d6234444b8d6510ea4ba46bdc7011352118c4e04d6587ba198c86c89b6912f219444b939b08221b9a628c3dd07c21b143638c509a6f0dac07f445b8b96174c22d4d3587ba0f7c223841507de124485a45798af233d2400c4690f4e2002699c3db07ba0f7c8454d1b87ba0f8468d4adf8d8e30fc56f86e493bf1b1c4ef498f87ba0f844c792b1133134c633193689a5b288c95889da8e4f1c9c4334d2b81a223d2694ce57077d349e06d84669a4b1c0c38089e69a430fbc61e4d1f87ba436447480a5141134361e28cfb81a22632656c2090ebd31464d292b1137d0d6e368835a893f165c2ca849e87930e941e44c2f846a00dc0408cac871b1d8c1c64a298052005c6fe49f9863a03444c949df93be4ac451449dd87860f144c7495d8a921bf23d9c7b308cd1c8e1ef83e10e451e9e1ee83df11d90c3e1ee83df0cd2122422f40d181a20c3c3d3822f079e2574117801f0ba627e4962914f04ee277496849f981fe0e942ee85cb0d72005c0148c2f0296257454b83db07c224844e789a911f21c0c3b08191042a27e4274913f013a151491549f9842a273c75089f9137930be4ae801f0ba6339465c827725a2278686a89dd85da44fa3d3c7a701a1257660b913e8f4f43541d980250bb221dc3d348fd8ae6245a187c30f01a122be2ee802910130cec617430fa4ba00942ec830f07621e9e16590ea861f088c1e740d181a23434490425786a609da0e1c225258903460e188d1061e095c06889a512e601a44a240d184ae3e1c54b88d10cea273c4d481590786085c2a28191075226dc2cc80d10ee61e9c96f89b284af234433a825701a226da12bcf8711a2151412b88f919ca269212bc67510122a5c12b8191135120262c985970b3228544828509141d095e54b825711f24e8c4d489cf115e03fc3d5c76119f5095e1e1833f152e085c2ee801f0b9617642e983dd07c220243d8815702be277413b895d04ae23f445887ab09fe0abc3ac831284af007c19f85d304ee4e8c2e5801704ae174c31d873692bb172c2e9801712ba24449d182570c7621324eeccb911f1261e1ef83e1032606444be846312d525ee1ef83e113c2118c4fb430f838619741874737909a2512187c1ad061d17864bd8293130d0c3e01285d9061e0f441e5820107660b2c8fa430f8bba00a401285d9061e25cc19d8d05059647d439f9260861f00942ec83df07c217841e783b30e6e0b2c187878123e91786335820104063144889875f06a61782487c217142a27a44878a1d0b3203441e0819113ba48cc93149dd87ba0f840ac815b13ba4ac45134d1d877645d2506c4151419346e46992b111c1070e0e188d09a274e8c45f41c39a1a070a688cddf0cbd343e11283bd079934366ef91731f0d070e01280170186070a685c9a5136e23e4068890099fb257c9424c51804a17643aa871105960c520e1ccfd1366070c48b801f0ba61974685830f076634141e583cf26fe3142187c029003e00942ec85d307d60b2c0d5827723ea0804107820b07a20d4c1874d0b8cba00942ec87110e6a0b2c680cd01079d245e1ef83e12729070e2e585d90cbe2a5c33582c1122e0e940e18920922f19ac54b85dd003e17642e983cf079607f41008203250a444c38e8eee8387085c33a8801038627ac4f491ed122e279c0c69284900311ec2378a14838719d40e18a15142e180e381828283870644052821707be245c518856d03861c0c77987a7082a)) (q (ReplayFast.packedGroup 6 0x24841e0c5cb0bb234420fdc3dd07c24ac4084851282b7151467a8cee829b16646984111835a17742e5810901661adc07f83db03f61634088814d140a15444ff414d82220ea438180b3035a04240fd858d05d217742e586b701fe009400b814d1432056c1e083c908ae030a1e4c3df1de60c3c50643c1814a272c46f415b82220ea407f87610212287410c89b4829b0f6c44f4111816606b408481fb0b1a0ba41e080ff07ba0f7c1e48a0b145a1c240a68a310eca22f42e188650cc221642938a17128a119c08882011c7905360848a21035a00a41ed801702b60534a06891082b704245108a2d0a12056a0fdc1fb0e06110a174c2e90ada15a451042e9941615ac4ff41fb83f60f7c1f082e90ea6150c29d81fd0a8a116c1f742e983f60ba494283ef0a8a08c422dce3d0886115e07f87610166042464f8ea106c61ca4455889b18a21b92221c0b3139d0fbe0d685dd0b96042405986b701fe00941ed801707ba0f7c06183ef061e110c46f88eb11b61a842d791a888870c3c2d780a50a8a064408480b301fe16c471e92df0f5a22b422187ab1441110e1ed872d142e11bc77143ef8a8a06442ee85cb021202cc35b80ff07b60f8450589ff11b21d841d486a1042e115c5ef812b109616bc07990a685d307ec05983dd07c207f410284ff088616d42e585d90cbe19f423881ad05d233f465c82f507dd110e22183dd03f616742ee85cb021202cc35b83db0a621d7c2d791271d4216f48238ac711ae27e44a64443840e07ec05985cb0bb2197c4dc862e87df477c39b41fb816604241ee83e1033104460c880b301fe04240fd8111143a28c447485690ec21a8440e411183221d9410c8111136a23aa0fdc0ff0212282450589ff043207ea059c0b307c238d420583ef01664b3439143ef81660f8471a892113660fbc08483e1016638d40cb89170a8a1c8c103818d11fa0e0407f83dd07be110c28b84672562116c2c98765043247144388d0b11a1116e47480a5121d0fbe05988fd01fe0fbc3b289c687df02cc47e89c700062c7c4b24197821226f2059c0b31382116c0cb845d091e118408489ff0aa60f741f089ed08f61424500849507de16bc85c447b93da2364014801f004a005c035879a88c3065c23080b288e3042428c4461924e0ef4678445d832e02cc18789fc832f00941c0802908c206b40d589c10aae116c23481970b2a02cc2cd83c1003e0c3c24782c10466039c4e1821102ae117429386fd10be23244b087af074e4b7a22ec8db132e25d410b80a506361172230c9c1021211842a789bc88c3116c23489c1016603448b989190dfa0c3c494415b87b60f840ad90a9092a0c3c507445b81664b3c059873f22e9102e0128017019221dc06140b381fe02cc515840b0cba25f2205ca050eca000c49884af11c6032e23680d1133502ce07f840b0eca197405984af1366259400189208167102c07f81090eca034422d88a3004a197400b80c508e211ec0658461016511ee08485dd0b960f741f090e11972161c1e786bd03fe1d04359851688e30e941de8d0911a102ce014801f004a005c4b88961118e4a8c49f847b12d202cc4b64461a3be00941c085d9059a0f741f08461132a28044a782b1256211c44e94461a3be00941c085d9059a13b44c788c912821b1c230899289db0ac423688c31a3611c612e8fdf14fe2d2a236c47b043e2ce4053886b0f1e227222dc65d13fe25dc00191731255102e0848a09143a153c1c085dd0b9600942ec85d307be0344166899f08161e9c50a84150dfa20044748877095e1b242c382b12045102e068899f004a0e042ec82cd1412153c2ee85cb07b6174c00b83df08d21bf450a8abf125a23a410089c30d92031405385aa87e311b44ae43cd87ba0f8436286c71a59066646083df07c2150c9c3853a832b14240a6415b87b60f7c2a784152135042607f815b19ca04220adc19907e2271c084850513ea056c1ef847d08e2238455f8a0e82b70664084850513b227d41f889c707b60f7422d8d4302b619d44cc80b3197225520adc3f1092204242828199141e056c1f889c70eca08a444b8a23140215242d28865105a21648c585271332279406c866b247a0f3460b80fc82130fc44e3819902b6225c38f84bb07ba0f7c1f084ed2562102c23488f927362194416810901d22afc3bc8627273621a444d87f90eca0f6c1ee83e106d21b1ca048c3f0dca189420786850d52423c445883d25e90426234939b10d2226c3fc8871043a0f741f092b10eca164c38f84bb0b0605641b488730af208dc0268031092230fca04836907ba0f84958859f07a619d449686690dce2774066875f0d86240437281090d0a179c354888b0fe21d9c0ca8ade8b07160c4e8462793b627544e9918b01a2263a230c62706ce298a205c15b07ba13b41ef83e108c24ac41f889c70eca225c1ed8879081618843d9939b10d2226ca0489db13aa274c20a90968f671d94014801f004a005c48689050f3615242d28865105a462c695458380d6234a205c3f107ba13b41ef83e108c2056c43c92b1138e1d940cc889707b6102c2c18d4310d2219447f88d713ee27444f789ed113620b41b486c700d221cca04918b0dca179c9e6440b87b60f74074865d1596102c3bcc8ff27362194416886911361d9447f89d113de05641b486c710e650242bc885b0062) (q (ReplayFast.packedGroup 6 0x7021f0c76313690f7e2e88ce287bb165c8f943db881e3dca1d3c61712f10c1e07b8f5f050a3e02174cea305ae3a22011c02322e60ba44b182430482008c8e783a7094a0c1a1e9d29b270503060198c62804743544e690e1018224744b183ab0045054e1bd83ca8183377c0a94023859e008c00a90e101820c1a1d3c963134e0e9c48e43cd847a08fc42643c984020f421e0d02b070640321dbc23f048222ea1bec241047e22ec4c44307847a0904183830f068f3a3416a8f74861f0b4416f8ea6860f08f41208f8285d308f412090d5148a0bea173cc3f100a4472164c95f07350a96113857f03c509fe279922e81b7036c984425d8dd21d7a12cc04f0c160a04360422d8cf21a220fdc6f70cfd066681f8bd32085065e1438f6a832b005c38a87190fd1063e2ba903882a729140c740d18a8614f4387858e80c306d4413402586fa343a00fc40f20dd005e030802506f6034401280610c72005c00f85d304f20aaa066c37b0c720a92065c66305cd01860a9806080d30df497c406180d24be4034801f002e174c13b802507ba1bd437b80cb129a23fc4e891db00c2264c12e80cd1ff20a5c7f240cda3b6264c1ee90d913de005c4e8825d07b606547fa85e704ba033401286df0c0e18a414b887d060e1da43f1935507f106561ed8ff68197009437b86f5003e005c2e98277019a0f6c1ee83e116d2350c86c91db091e032c0cb88ef12a225644a38941129e07bc4aa850312a6156c0ca882b081e2d120cbc06f11ea097447d4195804a1bdc1ee801f002e174c13b83db019608dc37a86df07a60f84699908f2126425434182870c12179c4a8894f082e18aa065cff5081e3fba00bc02506e6005a034c06911de032c47f4069832a235c034894c832b01bc03588c2819701b445f402985da3d7200bc0250da2005c06580290c720652014c3cb075e00a2065c02501a2477c1a380ca832b1be412c82ac82b719f43e940cd804a03341b192f91a2600949d1819502b6033403688ee832b00940ca815b07b60f7431c87d2832b03341b180250bba172c2ec85d301a24be49d183cb117e23d418e831b11de23c431c83af055600a486d415b819a23fc0a9d3a30049044631c86f8819b03341b192f88213028c1588ea281ef09fc4014029804a1774014833d17f10336468806b1361032e368835e81671d8c9064025936602cc1ef83e1019611a43d380250a3e118c4f1846b12f500960668109032e032c0ad80f7004a0f042c6402588d200941ed801707be465c4e5926d0221033606584690f4e21e41ef83db032a0f8484c80cb08d248d406681970212177401480172676427c26081531e7d06560658469246a23f406687a7032e04242ee802907b6005c1ee83e1087a0ba476f8ee5267611247758a110982125473c8195141d033606680cb08d200941ed801707be465c07b9235139604460618ee681ef032c23487a710f103360cb85450ab6153c07b89171455032e0cb8109033203340cc80cb021208b408881fa845b032c0cb81090bba00a42e583db07be0f8435e81fb2132427c2608f3f21a228a432e8ee120f625941ed83df05c240f20fdc3db07be426a0ccc0cb01ee0f6c1ef81990b5e426a0ccc3db07be425a065c197016603fc08485dd0b960f7c1f080cb01ee066423188fd0d6e08b44f54199819603dc187819701fe04242ee85cb03321adc0fd822d8d420f6c85885af214d07ee5168415142d066605980cb061e07ec0cc858105d20b2432e8415126208b44be42e98b02102a164c30f0b0224a432e8975045b02a42d782e883f7279c20a89e2833303dc0cb810900520f6c00b819908ba07ec39d815319f242c20fdc71108ae1d020ccc3b719e103de0cb80b3021215142a7856902b608b448b89e7076e24c2065c1970212032c066c5450886245c0ad40cb81660f7c1f080cb08c627a406683e1016638d407f87650b4a219c414865d07c20f7c2318923117225aa066c3e1019604241ee81988197065c07f81090bba172c1ed80cb019a28ac0fd86b70b0a227c51640cd819619d40cb80b3021200942ec80cd13d203dc1e48587234a197416443c987ba436401283db002e0f844928a27256222bc49a80c31a3e507207bc19701fe04242ee85cb07b61adc2c2889f146103362ca80cb125a081c06683dd21b219d40cb80b301fe04242ee801f0b9600942ec85d3002e0f843b285a510ca21ac3c781fb0d6e16143e785130d861d4c958827913ba3e1c1e4809d01860f344f58d2511aa0b344c886a110ea087c07b8301204d0f362ee8029076a1f321e4c5950cea0f6c1ef845d0a4621d49d290b10d4226841828ff283f724b410383dd0cea04242ee8029004a17641f081fb0e22197416483a308b60cea0fdc3dd21b219d405980ff11aa2644236865d12d5032e23d89b708e202cc08485dd0b9610544f381fb08c2032c38883b30791032e07f83cd0eca1694434889b032e28b4615836325f2032a230c0b313ce04242ee802908c2161a065c0ff11c6032c4be80b313ce00941ed8017095e24c406180a51dcd12be11083b5079d11ee5158415142911c6084851c88c320242c242e987b63b8a0adc2e90ace056c49b445d87b60f84854445ba562144a22bc1090bba172c35e44438ab6153c51543efa15e3ba421f909c87931af43a041118782163a059c0b30222) (ReplayFast.packedGroup 6 0x9608581af027100360da82e30d59002e005800d06c60094219820d0b36167c1018033051e012403884bb09b213540c5851b0dbe38bc2f5872925e101c6024800d00160a3c01983630b36167c3ad85130a2a1b7c37c8175237643dc71785eb049a1f0c44387ff06da0cfc00585eb001a0d8c8dd80250866166c2ce85850b0e1c7c09e86a50d020cec0834049809204ac012843309ca1ce4379917e809300341b182b48017083c0068363004a10cc1068203001604ac0c593fd1b45002e1078d6f00161e2487b8da28017083c310812b00161de46a3400d841e01c420a8da30eae00346a3800b02560122038c00d082a0094219807100ea002c7388d5322ce138c72440758dee1d5c3ae8d7e80e300cc11a800d004a10cc2ce85a102564ebc0248d531c360f5c040807109ae131c7178e230bd6043c0f2878900ea0f4a0f2c5a10b3a4ebc70d83d709ce385c0278d73185d01c6006812b0ee1012601287b7086500360f280250866364c70f820f03ca151c3ba878900ea012401284331b26166c2cf80710ef208e47388da3046a17a49c187bd0f8a1f1c41e851507ae009421984bb09ae131c7178e230e52043c24e87b9084200323bcc0251cd210ca038c78900ea1054107859b0b4205d40c382391b460a4c9c187c50efe01c407484908eeb00942198d930cfa387a3aec0250eea10ca2a3cd69004a10cc6c98e1a83cb11a43ae867f08d200942198d93041e139c6d18e17009e07946f18025086603d448d82dd1c1a077c2a347378f7e1dac9a744158406083439b812b0316166c2cf84150a291cde6bc873721ee381239bc0250866002c6a78d931c091056012843309aa381215ac203041a062c2cd859f0e6e1452107c2b5260a378c10782030b3a168407e8d5301da4ebc5498a8d1c3610545454771804a4eb421942b5804a0ad42194757804a10cc26a859b0b3e1bdc28944e5804a10cc2728e708e6f009426b84328e5b135c35f454b801e20c22a3c0250866166c2ce8d888873003c13a4239806235fa104d3e1087107962068e1e82bb17ac9f841078d021a0c34291b71bfd0096083859b193208e42a38025020e16740f2815d0ee208242a58cd900d62acc963806f0e6d08260f2859d020e00940ae85470ee2334c0358aaf00de4b1c5e541e5804a15143ab820304120ef43a081e509be4fda2a3d3d5004b1674083872d0472151c012859b0b3e144c396c72d04711dc695e8d188e5b15141018209028a07941de872c8e6f2f3c2a58bca8a8f1cdc2ae85471a291cde683854b1a0505760ae8b188a9b15345b8854b16d915362a685651a291cb6083859b0b3a1c8e2aa8c9c8473041c2cd859d2781041e391875d0cfe08e42d0859d020e10c42cd8b5d1c3501d6026804f00e91c8e11c85a10b3a041c21887232412386a391cd5b0cfa11047204239887610fc11c867d0eba1c8a11cc43f08761e242cd85a10e5a354c70f849104724c146d142399bc60a5c07480490bd200cc11c8dd521be32cc70b804f18b508e601982d1101e281c3de823900e91cb62cd85a127a22d746af46c98d9232fa083c75d020e1cb421d843f0e47387c3918d5e8e5b191c0838e410882356c70d875d0e47482433f45db801e4d72083c67d0b9e176c2eb85ab0bba191c08386491bae37a439185c72416386a391c5450b36080c104859d1ab6002c16a812b036e078c5bc8b3e820f166c2d0843f020e2d746a941078b8e482c0834239a1e6280a083c67d0f12083c32491f50b9e175c2ed85ab0c7a37546f1823907ae01242cd859f0b42100470b840f052e1c8c17f81071c5e179c9a7887d0f761ca634186851c464eec6fd472398a6158462b46cb8d9a1b2c2ee47198b361c4430a470d87ca0f8c007912e8e1314b45ba47058cb6069c31985dc8ae715cc60046e7a402316413a42ed85da075488646e5899245b22aac8c51932155465b46c990a22d5a293c0230772258a066c23d047e23344d68527019a01b44a145278d9232e44a1852707991b264d688cd00d623da02cc0591b6d1b162ac8c668d83038c0154675a55203f2337c6470bee1844878800f0022101c21b8627008a449a0e3c10f0939022e04581c68cc71d6437c4661846a317230cc6510ad1185630a8618802f005c5b1462f802e4a1a314c017147d07e600b81f8808b005c0224627802e2602039c01700e5069e00b81a68277005c09d4625802e24ea30bc0171945181e00b8ca88337005c0cd45e3802e1fa22eec017194d02de00b80b68bb3005c3be45d3802e1c122e6c0171b810ae600b82b88b97005c96942bb802e0aea09fc017027d170e00b866e8b7b005c94445ab802e47922d2c0172391160e00b919c8173005c05c448b802e122a2c0c01722dd15fe00b870c8aeb005c8764161802e05822b5c017116505be00b816e8057005c0154569802e178a2a9c55305a23ab22a9cf7b05aa3a4a2a8c0390d0a3b1a2a7c7550cfd149e2e685d50c750f8610c83e087bf128c1ef45238d2a1fba1ffc0e307fd13b601b890a852317a414844af89b64c3a0d1c4890ee101de0d1807680530234014442f8cda10ba000c0011b0d12560008dea88f7000470e447180023952230c0011ca111760008da888b700046ae4457800238fa221c0011c99105e0008e588817000471843f9802e0bf41be91e087870f0c89141c18752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1244bc017059e23142fc88cd0766225c87748d3a70a13a427a851a919b17e49c848c5859e005c3358757054e0c2c15683c7031619fc13488c50762468c55e913f119a1282462c2cf0cd6005c3ab82a706160ab41e3818b06f60b0465c88c5113a06ba468c66b05fa0df432c885a919b4ef487f48c98bee4e422d6ca3b14962a9c5518a9b0b5a2aa2463c5190b6613f40c548c58e6a0e4c1df48c389ca13a22d4c0450b510486272812123591e7e381821d0f3d230685790911dce00bc07683da917f185420248bd9e8e103c79e46d98db21b542b448b9808a01cc2a048b38c9e06ba458c389025122be37581ae915b1cd443948ab95860c4a454c6490ad122964f9851a914700840b9489f9efa0b5474c459d831614642ce8173024213a244ec4fd0a35226e0d783a306da1b7244bc0111ae1222e18a87570311220639a81ae90e71bc40d745758bf22d8432f42d38bf2197a00bc01705a60b3c1a142d38aea005c16785f921de004467088810bfe0b4c43942e185360f2a169c575002e0b3c2fc90ef0022338444085ff05a60b8475445758796005c16785f921de004c14d866b1176444c3248ac3040e197c2ba83d291034c1400b477d82c21df243cc4f90db921ce76982d520311c2e32f870b0ad111361c4844c90df181c37c48398152029c525476d8d4a183432f4575906246ba245c0972715095e30d825688930db41aa86a50ad10e2e2c5858f008a3ffa1a3c0d10b0d0c3e1c5907c861b062c2ba8320802f005c16790d510110b763a986f8802f43541a3867d068e005c17082dd061e008c7498e8f089210341868e9088930b7400b82e11d2603d45444347861e0b741a3801705c2112432482cf1d1e19e427b886b002235c418b86490bee008c38883e31002247a224d203061d005e00b848b061d005e22480170cfa0b7418780231f4a10347cf8fa1061b19bc8808d84802f112416e8fab002e103c7d0401785ba0d1c187830d0616192401182cf0c3a48bc7cf85f710d6005c241c57f13e51126437867d05ba0d1c324886f0bda008c3098569061e0b3c2248b3b245e49fc31387150405112616e8fa5061e402416e8fa1009e0f54746802f01da0d1c32485ed0046184c2b4830f061a0db42728f931f4e441411d81151f461124040843d090620e43b6486f85ba0d1c187830d06163a343248023059e3eac14b80ed005e3e7c2fb920310d621a47d685e711023e8430e8909245e27cc00b47a38bea1e8a434c5f51002197a16ed0d5059e202416e4859844221fa16ec30f05ba122e930911285bb0c3c33588590c920b7c16e8023059e21a42f686130ad2138c2728edd1dae197c38f848b0e8200cc145868b09823b4c9898e7690d30b7416f8edb051a0c3c33588590c92008c437871f0cb2480c4008edd10e609a42d5857f09ca1d0476b8ed3241e433c4348e7690e71964187866b05be0b740118873081e3b5443ad22f0c3a24244f985aa90e70b7416f8023061e216432484690cb20a3412d866b17720b041e590e123d22f045948add0ac63b64306860706a62f0ca098bae90e3046c3d948018cb208b4397880090df0b7416f88590c920b3c769886b8bee197a434c4c10d15216e303820c90b334041874851807e0312418c34f0f6520ae2e285d1034d11267d184491f41209e27d8402868f0d1c16982e11d0d0c3e187882b21be4f44413482b861e0b3c41582d305c23a1c94f801109ee3a3a415c30f059e3a3416a8f751f3e241c94f48279f3e0b4c7bb480d8cfa0412187d0d5101a0b7416f82cf061e4a7c00884f71da5207613c82a6901b0b3c404d0e1018d20161a5931a8fff19dc3ff4803842209e2400c2110ad11ffe01186330bda08e42b447ef836e02c43e247e98e6a10523f1cf891d7e0b8c81b47e1808a14ea058c0350f2e1e2c05847cd8356062a3dcc5eb23811ede96a932e823f047c0c540ad806e02b22a9d24b013a154c7c482d920191ece1b6833a8a6f14dc65647af808a15023d6c70f03551eae81294228f4f06540d7470798162f9a0d0c1a1005511f6383847308fa2f423cdcebb207e10f481e478fa7a204123c4c7df0ff51e061008c6c8efb08a406c818a885710ac38b878108cd1de6949880d0a49005e2fb80168d33015c029818a824f049c34c937c8eeb00d40db91248ee33d147a184bd1e9112b60b7814909591d6e11790d525f203648ed875b03164d8c3afc5c50b9e08443aec7350cbd1d6e87590d50eaf0e4404a8d708e9b0d4c1a885a1012a062a30cc6d122b511fe38183a908fd0786112819d0762078202ccbf9093a0db430c400b8016016230ac00b0c2919be005866e845b002c116425d80160972394c00b1df11ab6005931c8d4b002c5b5468980163332306c00b19b916860058b3c8b3f002c673459d80161d322cdc00b22150626005818883ef002c0fb4581801621ba2a6c00b1615066e005819a8a8f002c74544e780161f82272c00b1149138e00586888643002c190449d8016345a219c00b16b110860058d48882b002c30643d3801644d21b6c00b24a50ad600592a48243002c090423980164952108c00b236902e600580b8841f002c8b5420d80161602101c00b224d07960059148835f002c3af418b80160842083c00b114a4baa03acbbb17722e545e08bb507e22efa038c00b00b21012024cb790a99) (ReplayFast.packedGroup 6 0xc6e38380cd01ba005c16783db0e761cd432c8655122e00740d786d90b5a0c6c48c45ad904a43c4153841f801e200a18dc017078e1c1c06683db0caa196439a82cf0e76245c00e81af076603741639173018e107c877800f09de2364544831b187113be30a84070da616aa20fc707019a0f6c32a8659002e1cd4167873b122e00740d786d922e60ecc39f8cb901ba0a9c98d8211118216ac0d188a487b7037400b82cf09de19e420f837b059e005c06e84ef0cf2107c1ed822d252d107e90f889687b70b3c90f80dd06de0f6c41285f721e2215415343db859e13bc33c801701ba0f1c1b788e1035e487c13d87070b5a23749c8865f0bae191c36e84eb10f21d942448bdd0a02107c98293b521de2364009802d1d9e12dc97183db1dd60c6c0538c4c883f037400b82a711fa07344838ecf083d1d9600b83b106de0f1c16784ef0cf211a490f8cb90e0e03741d2849108ce081c19082a7260a23643b2831b151121e6167921f09de19e400b80dd078e0dbc47081af11ba197c2eb887891bb005c2d683b1059e13bc33c80dd078e0dbc47081af243e32e42e385c90bf20b1c36e82a711fa07340e481cf120e107c46e88d28b5b0b3c00b88f9272213bc47d8cb906de19e406e83c711c206bc32f921f0bae16b436e4901801e23fe87782a68b5b0b3c38380c701ba140427c88d91d9e16b4775831b168d23ee167921f09de19e400b80dd078e0dbc47081af11f2197c2eb86dd19721c1c248865f0c8e13e49c284f508ce10ac071858b121e494427448f9859e005c38380c709de19e406e83c706de23840d7921f0b8e17242fc86dd054e241c487931b11fa006402993bf0eae10dc20f84671d9e140424848c18caa19640d786d9042223f42d5827909ca006400d938b1389225e15683d1055624542fc81fd044a4e4444b83be87b71c1c5478c770ee223041ed84c32129238690f86450cbe17e41538321072a4efc8bc48dba25648ba16fc8e105a20b7c754482b89ca46b2383c8f90446036c06e8017074a0b3c415810511964b344c292b7091e108406a8b17123a1c1c2ff85f911f6236c46c825321de197c3b680130c8a227c1d18cb9191e1e7e6458c711902320c3cf8afe913f23fc3d94707859e005c47c822301b620ac96688cb0842247406e92b701aa2c5c480889f0e0d240606e801711f220ac96688cb08420414247822301b60b3c15382ad1676240448d827892030ddc1ba83530a364f8c28e84ff099a2422415c8f90446036c06e8017074a0b3c05a9305017607340ef89cb1056240c07c93d111ee0ec48b9921f0e420c340388161109a240456e8bbb17822ee45e2879f1769240e47c82cf22e613ba415c01711f2073405d80dd260a02d411182cf054e0ab411f882b01f223dc1868bbd1206487a415c23f01ba20ac482c36f064123e647c80dd002e248c08292cd130a1234247822f25f203f49dc80d701aa2c5c9c589050e7e1cd41d98541035e22fc12b889f109a01d2482c0dd059e487c20289050e0d248e47c80dd002e0b3c90b822f01b6249439a92a927a222fc4914925845e036c06e801711f2485c16792a9243e4f44202892392021c1a277c67f015e13ba48ec8bf180e1012482c017113e232448248f991f2041424792cd059e005c06e8985123a08f42fc90ef0022004c58b92f9258e32e41b787b312421cd40d788a50b561b5c28d4921877e487c48fc8d70745247647c92cd059e005c06e82a7045e3a94190891ba43e1cd447e48f9859e4aa406e8017260a0a9c156890f0e6a23e4401490f854e487c75282788ecb31244878703186d000e3b28002858b0b1416380110b8e43ba48cc2ab0422245248bc37b10dd245615682ab0bf24d0a44bc3d103fe225c0d78355074524460058406921f311461d8af724823122486c00f26e61a62485c69904e1242611181e2920f0374153931b120b2a0416f88e492071cd49ab88fc91f3005c16788f89203037454082d121be133a47fc355069e0aaa47cc73511f123f6108832091f71cfc46d48f986a60ddc00e81ae91c7080447148f781f603e40c548e3905e173c19048df8bd231aa06ec0dd0f5219ac87588e291b3133c16a88e4913f236416f889f081e237a1bec66b05fa0df432a86590e6a23a636c81ae912f1d4c1c7835c89a30c4c18a805311dd131e029827688c7002c20143938b1e162c263846284fb23e40d740dd912e005c167864901ba1cd41d98d71003223a20fac8351ff5037616780170eae225c90f866b0cfe1d6c06e83bf03ea0e4c672822b08664a0c25040dd8cd61d5c11283b107a235c4561936301b907d616788970cd619fc3ad84690c92197c2fc82c1002e0efc1c981af0d8607d418f88f7093a2a6418f82cf018e005c1d28a8b152a28e45248a850ac21d8c054836504fa134247bc89711ee23e636d851a91ef0dfc57141f58cd6225c33f846905822eb45d48b2703ea2e7a47ac8671052111206ec0dd031523c633582fd06fa181c0d748e985fa0df4335865911d20faa477c21104ed23ae10c821714c923a60d782110db209da472cedf081e3ba2471c2c111c9226e1df858b0e36493c44d48e1a56a3dda46fce9105aa3de244bc66b112e19fc16090eb0f52124246dc201040e4f5a46cceab05a24f6c44f48d78c8a235638a8568919b27cc36b8568918b15945a746c58ec2)) (q (ReplayFast.packedGroup 6 0x412a1f8cb9f17362e845d48b9307e22e9a3f1c6d70c3d1f763ee86770bda0b3c161859a8f4317b43d047dd80521fa23edc0170f933aec7c282d920151ebe01992d684c718243e482628f3f41c43cec41120e91df601f930d13951d762e285d10d6d1bbe11792008c9f193c38e46c98ca20b1a2dbc651035d151e2fd90f08a2f2e945cc8b931752032c5d044f1803209c223ec00b104e062a210c273278e09c20b0d21721a902d605a80bb039a058220cc60f0db90e2613682de8693381c42540298052435219bc0171f120b5c80642e9802e1f8a16dc017066e0ba417182db1ee10ba600b82e8866f005c7c142df8caa19642bf88e885871cd4322865e82af4d5c9664029a58e32e401440fb9006206447e402985864c1401490eb066e0ab415380fb0fca153c10882ae81f70cdc153823f058600a487582cf091e03e407d867902ae487c16f92a9121d0cde16193d10cfa1f9497c863700520b3c19b865f0bae1914352836f23060b440ef81d924da234a19bc2c327a219f431980170e7e08bc06d8789267a0c7e0cc8c80861b2d342b18c8a85cb05c436d8ab711ee0f4c58e42df816a073405d830c85a320d469442c3997200a41d28017059e041496689850cfa123424782c3276a17e441288d90cbe1914352851b09f21f4c8778c8f0026227c1d1879e85870414247867d130a4b3401490eb059e0a9c1568157243e0abe117890482af08fc39a821103e9035613c8c07100500a61d28017059e0abc3ab80d5013a437c01482e501b2476c13287db0fba1fe443682c3053e06241b193d1002e454c33587d901b211a447b8cb3035e055c3e98349161e33149cd8cc68587035486f80d9011a0b3c3ab8241058647bc3be867d25710b0e16780d505860ab42fc91848587035486f91db0fb2099c1348abd048218dc161851a81ab0b3c89f80d483eb22942d540d5919608bc06a40dd80921b2202cc6330cee19f42f680cd0ad211d432390fc802f005c06e82cf19724e8c377401780b207d400b82cf01ba1bdc2f741f580b20b441e8820123ea240a0f9c36d0bc50166168805901ba19f4167831f02aa154c07a81f301ba19f49678df505a2016416f41f380b20b4406e867d0aa618e433b85ed03ea005c167851b066e175c0f943378c6619dc33e85ed019a15a420c86470d4a13e422f431f81ba18cc31c82d100b219dc33e85ed03ea03348a183d103fe08048fa851b066e0a742a980f5063e15a4313836d0b020d7498d433781ba18e48a1851b07a207f48b286330cee17b40fa80cd002e0b3c151833703e615a219bd3b50c7218cc33b85ed0caa191c412838b08410c7e32390fd08310b4606e85ed002e0b3c16883370eae0f1c2a38091063e35c2168c3370c92037433b85ed03ea03341e881ff0402444c309856906da0b441bec6d906b90b4619b83d104560374167801703ea033410091130c2607fc2f686490ad20b4418f88f885a303748898613058219dc0fa80cd059e18e416885810a350cde167801701ba17b463e831f87664e4218cc6d923b90b4633b867d0bda3614072927f10f231e20fbc5ed0cbd07ce3ae89f280b3037433b85ed03ea005c16781f31b9221442db879d121a01640fb822b19ca0f4444580e11a5e22ac1d893a683ef19f48808d85121a1f9c96781f70cee17b40668319120e47d445d83d1040e082c07087af1a5e095c1be88a304061a94168871c83ef183c30981f686331924014856913e6230c28b41f791ba07da168c8c30b02145a0f9c2cf01ba005c0fa8913071217b43ce867d0fce4b3c86f80cd27a207cc168861109e10b4606e86770cfa07d4168845f08fa0c7c18c8337150513c633b85ed23aa1bdc37683d1041a1e9c278491399724bbc486c67d0fce4b3c31c8cb90a3a4f4431986770bda033446185690d4a460c4694909808a27ca46ec0291175016602c83d1229e23744868d2e920f08949d3479d8c8e1e749d3490383ea409247dc095266d16862d0801100320084697862e91f30b2c1f586131d090bb68bd92ab09fd016610080cd0c6a18c433591f522260164176800f1a5d237610780290625235e28286dd1187138c4614421877e1084469889691ab061c1514855812a0b2a0b0c16111ed0cd62b483350b951bbe2f7801686130c242c541f5a5f20b3c06e80170bda19dc0fa86ef10aa083a451c8d7112e0d3c1d141f581ba07d400b87e9859e17ba35cc94912b6255c1f089128bdf17b47a7863b0fd2197a1c4c5f322b907d62f781f506f24be20fac0170712076416781f487130e242f7c80d01b90e2665c8388884317bc27186b887130b3c963801d01ba005c3198637114645cc05a81df039a02ec90489cb0cfa1c8432f88b50bae10841c448a381ba18dc16792c7003a4be414f8ac106de005c46a848f13961f9486f873f1145235600b82cf258e007446a83bf27a2236639d873f0e6a1afa46ac0dd25f218dc16792c7003a0a7c560836f002e0ecc33e90df0fca228e41a84a50f662482047c08f08cd0b467d982d12039022e01d808a8713147401585ab07120f6c2744897835e079446a42c391ae080c31386db04f20b0c875487991ae27ca42ac6a50eb9035694f875701aa062a277c4ef035d1d9638d93d28e0f1a9438e46bf91a606ba2d6c5f5045a1afa1edc4e3252d0c6e00c88a281bb0c6c06e87072049) (ReplayFast.packedGroup 6 0x4ec5f38789003a07d2042c33506de019c19a86390c6e18cc00190d5045e021424789cb020a1f9490481df17ce1e2400e84a5106a1ecc9c88920810b019c19a86390c420d8c001808508d22fcc57580ff043a4db499a408580ce0cd431c822f0c6e18cc3ef88b5130602140018be721aa0efc3f28105045e1e3c25287890b7a007428d89f327220b42042c8b5045e041427387e521aa000c87181d90176149c3c78be700561e24458801d0e51019e1de8067066a0a9c042848f0196435439a88250cf24ecc39d873f0d7d032e1bd8334810b4c140824067a3b60d8c064800301d21314234848d091e019c153808521aa08bc001848f08d203a40648363091a019c1bd88250cf2479c90f85f9260a4ecc32f9391230623840d792cd0c8e226c4694085898a03a400180c906c6476c234848d091e019c15390d521c62f9c1628223035a2094064800301d2487c2fc93050c9a43bc47287d3099e00b403f80ab0f0a0ca2033cb7b127224f456c8b7f17222e3c5c38b8517060f140ac87630b2608749cb80d3019615842bc886510ce2e2c0318067105a1dcc4148b2324ae06340858b8d082602143b38783088a06b40c8924f0e362e02222c0ab0889131611784c48ae70ea41f044c5820a131498282a6898b000c33f866701d60414064800317064f443c443bd86de0cd6064800316f903de07b8f8105023d8207ec33504860e8a064c0c901fa09ec44540c98192339441742e5a7724352129c66b160d03de14580f684a318942cd40fda746032613d80c901fa19ac12888f301ae435411783bd0ce9094626280fd0cf60324247888d10da09ec426851b04a2094c55b90d50026172498f40fd81fa08fc064886d05be084439a90d481fb1314247888d019221b407e82e50a3503f6262848f091a2234064886d04f615cc4f890d5045e0ecc07e80d70a3614748d58ab723a24ac22b9c0c904f6213432c8252898b0324446886d04f622d42ba87590cce19ac37382310ae6131490087df0a321a7c1b046e784f604142ba9187000603ac3358667111a488437388788aeb223413d90d502c317bc33f40c98006032433380eb02c2123c11881050efa1e245f34161819219e40648669000603ac335866704f60414377816110f110e60148c24819309ec064888d0f410326451886d04f6487c21c8d571f3a0d4c90f822f0eb6032413a44398aea10e412848a3909a09ec1a1489f871e1532446ccd510d9032606b8019001e479c34c80fd01921c1e0cf8706911717bc86a4879a86a0952436c27b18824be437b882f84f643543ad882f0ebf1d7c139482fa1aa09ec9dc884c904f1c3c0d74707995a067438348198bee197c878870f00221d3a3fcc7f905320a3c7d547f9a0da0a4c7cb47e98db2187a3eec21104e51f2e55b8c33256107962e785d70dba07923c6c61512211c8626485cc8c9f06bc34484e50e12193a014c88d1821000e16780290686000a366d0a3232e3b9a001c00321a9150642d91d488d73ea4149908487e315242b18b2e863715843fc41578e124c5a03bc02b271601da045c31b031501e62c5850d0b1901d67468fa508823ea2034c78d1d1d000e00182cf0e420ef4252808a8007000c117914f25f21f7401480690caa196439f8735076622b447889cb0cd219e458381030fca2134574854107e101a6167807900064be4117914f00d21f740148017243e479c03a83bf08d6123c33c875b04e621340ab850308022e743e985f7058621ca0abc1572472053c2c78b41174511ae11792030cfe153c08181050fca199441788351cad01d616791e7243e01e4001822f229e1f74014801700ea123c3ad8273109a193423585030a2f145c5ce446ba47211aa326c64d00e2073407e4075a1c608bc3ee8029002e480c33f854f0206069c90081050fca199457485f7109a077c2a087ed139601d22afc7632421055e2fa815688772b140d385f50df10e563f4905e82af0b0c45740f9888210ec770408b820a1cd40018985093a196432a88f10fba00a400b848d035e1b34367860704e6100400a884d09ee252a001c1570fba00a400b82cf00061c848f392f906e2022c33f9153034e2c1c2fb884d016b1fb45ce408b859e000c0ab807925f20dc490f87210fba00a400b86790eb609cc04586a5035e21ac2af80f9016a0efc1ca81888117479c94b921f0e421b740b387d90abe02d447b92a90116101427a85050fa61f2a2afd2490c9a157a3ecc5052471157e426846b8fa62e72001c1570452036c1de83b325f20dc439f89cb0e6a196432a87dd0052005c167875b08d6482c07d92a9109a24743e98bb917822f0c5da8003165111ae1149249259a2ba42198541109a0fc21a8cbb3172e2f545e8846b03dd05f60be8b2b0ab62cb20bec55f02f909f65eb85571661055e0ab848f0f1e0b3c0ab848f04621f644e5873f243e1f7401480170fda0d420abc2cf02ae17dc161881927a2261413e4157845e1f740148017059e1d6c0ab87ed0cfe199c1a8d201109a2e720abc2cf00521d6c11780db10324be43ee80170cf2055c426835306a230cc0d787d3104e32020abc0db0052005c167886d243e2e743e9840500e2003c0ab486d8e6a09f2413c2cf0586171459d8275001e00649c5882726ae23da413c01727c64e9235bc4e30d6d20660148c408ff315b459847e9881e))) (q (q (ReplayFast.packedGroup 6 0x40ba01ec03d0cf70be41e5403d8cee19f4001902f002e2aec151803d018a373c69d90708ceb197400183cb1bbe0ebc17a80f70cdb29945218a690ae629721c4c099071116de2db86a2803f007c83a4651979a2f3c5958573176d1936271872f0c2a03f22f2c2171481086610f8219146501e62f280788c970bd41e5405d840e017231bc6af0d6a15a2317c4e313ad0afe15f85688c2f003c203405580aa12122f2c74515da29922e9d1c30472468a2e5c6510e39047e08f833a8b7b499c23345ab8e7a163a2d0c0030921160e23280e3247515e67c4828f20610c1e183829501ed06f68ca81bd20610d7e36c835e815302a40538a428aeb32f42b4456b82da469a293cb9d1a6e2bfa262c01309710d9624e8aeb16fa0d945f144a7823e0cf2111c22320e112962ec845e891f135c2c743df891e101a07cc0f907be1b32168c2d10b19123e8bd8614891b075c0e7818a87c301cc2a1436983aa07340c5412381fe048c07f8b9906d22b6a1b5c01716f90b4602281ae82fb05f43b884c305a10d9e5cd83e11751048e1b58366823f048c08f4483885610da222c3c7075e1f32191c3231e8d10ae32588b287c32eb42b98b2687bf3b8c21f9096879b1274477420d841a2204011436786ce2bea1dec56316cd0e9e100846687132cd41a8437d86b2091a1b0c7a9234633aa1acc037007239e21a8c65310764cba19ac1b501610ca625387e0864b220416d4323a166130c857430b8ea601da176c01727490b962f4828d01d10b567d88fb5087e3a3a0fcc6eb0d4a07e215dc0b70cfd066e110819a81af0a2c06b40f988d203e214fc64710310a1e32a88d084b30c2c4714025806a0092118d2e50c5d08be1db82ba83d70edc2c1414d802e0ca209ac0170649042e00b8322820719b4215410185de1d5a07ec6590caa000c066856881f70f5c61740eb878a0532074c0171d61035e019813481a7005c12c40d185aa2c6a030c03900c102fe14393cc817b3c1c78e82d91ce902de00b80ea80f31d145e640778cb6000c06685dd0b4a187a024cc9d18e632641f08b4e8007000c43b80491396123c118800301a62ff42a786690cce199432d878f130a040c3f288b502161f7c05f80bd05e2035c07e80231a86069c03b80790b1a143c2e9832b016e0342069c049053e45d2024c2e50006034c07d80030cae012446580e90cb604144c2865d091a2034117913f21aa377c0f583af074a035c08083cd0d71040636c83611676040413a42e786fa08fc1ac40f981f21b32172ccd500910b4625f90ac858b0a2c7cc42af803209d20f9c2430cee07ca074c00301a603a407dcce5009103a697c880d21aa000c024865b0486195c36c822f06960ebc45b83b927720e9432e8105259a261442681eb08d206bc1b68ae90df61c7429e8545175a2ea407480fa845f313c02442298a360f7c28e4223a0e6110476641a585fe405a024c04925f1060601081a51cad040628d80bb0ea60bb206dcfeb15f9012600188770006034c90c804881a303fc6478aff18be31c41738b4c8093435406d800305ea0de406d81050cfa4b341148b15020201244858223109a0abc28585050fb2034206dd0d5020a123446580db000619f44c282f5054e08fc59d837b0301036e86a837f0dee036c966804900060bd4117890b109a2ea2157cbcd06a22f0206dc0db00050a7e00182f9101908f6022869a844708fc42689568093000c43b804921a907d627287e081974c6c153404980060be44068105091a232c06580490b46000c4c282f5054e08fc59d83790303196c32b851b0b0202ec2ee875309fe4aac1d7917a81b70bbc87540d98ac203a2065c37b0093000c43b90d500060be44068048812b025416640498196012486a82f90005012617280490452036c06c8505162a4b3448585a3109a145a06cd23901b105f685891d90ee103662d180d90092000c06980d1830e060411480032492034417a90d481a3000c58a92cd1216195c57489850a26036c02385cb02d6177436b861f035e13cc0948ddf01a22dcc8bd413b872e0bea085d23f000503669d1804986fe012437b80cb847a08fc42689428093000c02489e121d5012686a80030cae196c30380d90cf219f40658469074a0be49dc92cd035e1bec0f5822f15d2242c426810b0a8a01240be853d0ad6133426480468217042c0748bac8217327407dc55f0506087456b40e98ec647f43e840d980060414069c2f921a9032e6ef800280ef225403b400380064be2042c51b00cf196424185aa803b18e400e93a100ce0aaa00ec01d0cfd019e32c8655100221ba00ec6670cc6185c39d802280070074033848d21aa08bc0018735076602148758abd227d02161d99173047e19e439f88c08007000c5f38085066a007414f829b1d4a08bc86a921f11c20abc07d92cc819308fc1c440bb919a06ba042c2fd003a0cd414f829b00ce123459d80c9000603a45b0886b0cbe1f4c54085e513760c8a033c01d045e0214033829b053e3a947f387e5074e19fa042c7e50d31019e11790d5003a08fc033825721d619ac06c92030e9a1682033d2012476153c108401d803a03240018ae0803b0d8c0338335010a43545fa90d522e618e43108003003a11a433d8bf301761b0c44040bb8176087499a80fe81772bd453a8ad0803b08bc319810522e618e4001878f094a) (ReplayFast.packedGroup 6 0xebc1b3489f88a2227a456c467113f025c44f8cac91371bc42338873012e226a454ce3317ed22963988cac91474dec88f4435812e10d244fc539086d226e29c8482912b09bc27f47df81c21ca2360c8950fbe1b0244acc9d118a326238bca81099e0b644724209824a082229acbe717d62fbc5f181ef17b5082604b853504111b065ad8563197d0f0661683c11829150e36085428bcb4b548d182cb0e2e14ea2a1cb57196e155c64c43e1842a179202ec54300ba0f8225cc897084d041e08394330971223606392ed21c1222e661821916dd21e614b941a90ef3e142f490448fd3310c7c742df8cb219543f482de90db1a248bc46fd8bf24d022b3cbeb17d22f6c5f886fd17c900a60148567186121a67c28f231a7e40a2263d1f5098e0c4a41cc0ef1d751026204867e906b3c041498e96905f191c882843127161c6c0c046b78bea1ada34cc1fd0715038e0718466894f129c85245498a921a6218cc5930b2e166469141ed863207b22bcc579058b0a5416245658aca158c559482d863a30ea414ca51149a1584529415180760542391c4db260d15563608b56817302e457245498e4615542a48cba90330a047f641a187364dd40d0409585160a5c0768e9881231d84075408b859a0254048808a8fbf15842b68b56861306bc30f80448173050405c423d8b160c2411e475b8eb603d43ef431984860c62406c26d0485157617f82608ab7156c6558cbf0ace32622adc55b1926157464e455b8ab61584657480180fe020481140bd802e02f235ac6710d69096610382588fe709044544755800603322a0c6770a811b564639384889308fc434405980060162121c2430891042600b81088bc31d5444f43f987f23e1204dc2050416026a2e1c0ed1dcd0fe681a82e31d750f062ab8b3e866f0cdc81b421d818e2df45358be90bc22cda10cc21d0431028e0518be886eb0dd4637416d8ba21b540b6431587f2170c18a434f878240da15fc201057d07d62e881f486730ce41a786a48d834f042a4856316a917668728ceb0d810ea61d485d921f900d63f9803500723a4a3f9cf0f006e39ea3f2cea301de40323f1c57f17c11f7e0778ec28f9b099c15c47ad899a1fca34fc69f1f72179c7db47ab875211923d3c38905f501ce03985ca8f434c5c17d479da61609223c7c5e924b11e2627d851a8e2b07ac98d433b8d8e50820f5c7a903d5038663c80e101ca100a164c2c907421c5419d41eb83d62cec2e293e88ae72a5454c8a490ae62a1a3c2d3a505160b5206bcef720aa3ff47e5804d01ad1df612d87708c072c9c5d48bad0c062e6a3a2c7451e511dc66458aff01fe504c62f47678f363202065c36f01951d6e82a80ed1ded1d5e2d7817c8e9b16bc9d2474581da39fa39dc0ed09091ca63d4865319d51c9e153837726351bbe7c282932089038e071827886230d2c99941eb8f522cec0f58c6906211bae8218b431d751b9ea0a8f890526415a36bc09327151b369d49375086d0e665a980a515210d361a6834f073232b40c546c1986609c4583805308cd0ea606f86c080930ea402446c380a6119235fc5d90d690cc619891ce87e3119406f874e84fb0fc413e46b993464eba35ac3fd0fc5178605285e08137026c0b744a7a13a10f4774439983160e6425346a3836a3c0234fc5eb0bd242ca34dcae70a791a662aa8cbe8d13067c29e41ab8b5206aa1d4cc9d169e0ea4639426f8ea61d6405d419b9f523c240db8e8c828b05148d9416584de05940cd91b28ceb09cc108871104e609c448582110032006c3d6462fa12a103c85945cb808a150a242ce7916a23baa15fc2070f1908e611c82bf090901c622a8070807b44c401e402b8016062c03880df005515d623c80a51dc507b636c81ec894b081c2324485847215d2215c4e724e9109e08d854c85470a8c8cd43658802100c2e79376854720e44974285890a101c00c80e30e9e43f2106c4f50d1100f68a1803c837b135c317403d841a00f40de83d10402444c15580030f5506f60de820d807a197415583cb075e377c17a8da506cd06f601e82ab068636941e8822516fa000c06380a91d75069687e84a501c6101a0cac7630e4e02ca07bc3970b9502a60548b2b0146298201ec3cb007a18e400183d10402089488981a50cee03dc00b8295032a1eac32e8366832b18e400180cd032a0ebc1b240f78cee00f431c81a507a2089431a863100060334376820d0f4e03dc1b341a5807a0f441009113079618e4001867d205e1eac17c81bd0ce903de1428fe281b710ac8a6403d81ee00f41e580db05ea0a8a07bc03d01ee0aac06d408f8112023a07bc0f70c6637441518003019a0f2c62a83d122ca07f433b90ef0022004c58b851b186a019c3d9891f077d048e076806b15e62bd4568842715e103de01e80db8a3630d4091403d807a0aac34c869b205e19ec76680ed007a1a7c28d8c350556036c34c869b00061e7c24892830f3a40bc52d8a67146a299452b80f7034a504a34fc03d0556036c5ce469b80062aea01ec0030c4219f401e81bd0d3640bc28d8c3501ee22ec80b86a30d3e296c5338a3514ca295c17f91328d4706f413d867481ef000c17580f70546296234fc64b05451a6e33e803d037a1884001869b0a3630d4817801714f228dc53b8a6d043a1b1c99a847714e11a6e33e803d037a000c5378699802e)) (q (ReplayFast.packedGroup 6 0x5068f38003018e19dc33e80350282154c1b68d051ae1050659b83c11162455206bc5ed0c66034c2eb813f0472479c14e8e9d0c7219dc33e8003019a07d4956832901ae081c232866f1185034e00180f9027e03342f686330e163a7431c867d01fa016401a80dd01a632e495540f9827e3a7431c86330bda19dc33e8003019a1c2c07c851300ce02ec4f980590c8e00d4918854881f30a7400180cd0bda18cc09f8e9d0cfa064c2b487f30c8e070487b82590292050407c83a908ea154c5f441c18c66064c07e85ed0006033409f870b1d3a18e40e082030432088418142199d3a000c06685ed0c6604fc38581930382080c07e86390cee0864181d20711a508661ba88d6841f13f444e8375083101661018003019a18cc2f685690c8e19f402c8475040e08043c688ec8383000c06685ed0c661c2c2b48647246203f474e93d103820164103820103c5070674e867d0a9200d20c9c13f22e6479a09fcddf047219f400180cd0e0a19dc09f93d1248e230a09fc29d0cfa000c06687050cae19dc32e8e9d0c7218cc2f6827b0326230c06b80dd086e070401a805508ea0ffc09f40d7899a0114194853f01ae081c13784650a3648bc46a41938cae17b433b867d0006033426490f1001e064c3a9820f03820ca4252853e8383195c33e86770cba000c06e8437006a117c23a41938bda43c401686570cfa19dc32e82cf0006033444b80d701ba10dc01a875b08ea23b488080550a0a02ec9a282cd0df60e94181821911ce29445648acd14822b3c54e8aa507c2064c0318761245607043bc8801087a043c3308fc2843311dc10c855f15510c0e5588ab31116157a09fc67d0cee197400180cd0bda15a487b813f0a36189c44b80d7086e03e402442839972146a130c6771101092644083be8487000c06686370e8108e674e86390e8d048e31985ed0cee19f400180cd0cae1c1411c829d01761604022812321fa46ac6c2801913f64d12091c6530f41035e0228cad2295034e31985ed000603342b480fd118901f68958243186900d60019055002e00d485193d10eb629aa01ad05502461bdc2f68cff1ffa0a0433b8657049218a431d8c7b0df6180485b90a307aa3ff411b804d20aa005c727846121ee4f4441284af0dca3d4c01a8ef70eb6035c7e590c521824b8413080d302f205dc2f58683021e1ef4181830501f61eec03e86410f69092633b800320aa048c37b85ed19fe3ff41408017019a1c1414e84e31f9643142f582490f821fac85193d10fbd048e09182030df6415400b80030796450c1e883a50e6a089414183af05f218fe3ad857285072cdc5f9828317ed048e4048cb920aa41dc37681230db6450c28d4123802e1bb42f68003019a4f7c8b283cb22860e9428d84f504de18fc32b812317cd202630786ed23a91f7e3ad814c865317448a5848b06511e8e26f81871092053a0b7c16f112909663d1825910111e8e9c987a28fa347d4453891504f11e8e8cf80c68b47000c54a411f86da047a236c00314b2029c0528b7d1bbe2c9a1c8c3710722143c5d44391a3d22e7c0018a5908f22eb43b085a30fa2219c4478391172611b45be8ddf115d0e465cf85610006296410f85a323d20e94115866b0cfe16844e4921b0f524a0c37d8b9b072210ca1a9c75304220d4a0f3c68303cd190e39c84d70f46479c90f86432676174e2fa870b04b915fe32a86590006033433c857f04de03843d492830fbe23741b0826903520ecc2e946c3a45e40243614285850a0fc61f893ae853b209414e47418e161d0432f470b8c8a1c2a3f2c2b10fc918a62f68003019a080c20a86290c75245631982ac92273694309830682e305c438a428f8bd600cc147824c921b00c4149868a8ebf032c172c2fd05c9042e156810b05fa032a39bc5e9052635dc2078736898f1bdc8ea442b80061f9a038c1d500e20da212cd2ef03b2060c0bf842a841f02ec30a41f7921a02dc12c84c706fe083c32281f6898f09649d185ef23d109664868343109a24448f484c704b204040c444c7921a0d0c426891123d202dc90f84c70ebd2446001801723f1243e2e78649098d24366728003120f005c55d42a18202134213bc2e704ee00f214ec2a1053924168e5803c8c2f17c48e543e587c60f942e286168f1b13e43c64903968221a247ec2ad173923e637a9168903b000c5358be7197201ac57545bd841616f235bc54b10390d3664080a71511047e1a6811e88731ce435b4255887209522bfc1af07a615fc13483ea8c4b1274312861891ef0dec00e485390a63482477c4cd24f123a688b84df27fd1e762f5879c8c4700dc31180aa80a3182c02848e38006296214ec29d0079238601b824a91bb038467548d98b5e1682361d31b0d8609e2468cd3b207d233634f88688d6733ac23382070402082c35988fc91970a8c46046b58d6a019a278c72909e210da463c6b500890d4e1a98272918b18fc06e48c19d120a4c76242bd857a20ec3a74819852e20620f7c1ef190122de0d78353100522d6569856d161907be6308c91192a07bc61d48b38176146a386c70d0a024f22458c56307810cce2d78b4085ff140420142b3a2ea147207bc36d01ee06ba028c2ff00a20aca0afc3331626057c58748798fa63202306c6070c19212637a93fe88730a044244029805210e230ac615080d1bbe43c86ee915f) (q (ReplayFast.packedGroup 6 0xa432e8047003a016433f84890cb201749c593a5054e43bc0078c8105fe1f4a02ec01111fd016600186790cd202dc81f92cf08e90076023865d0052007433c80b70fda1bac640401d803a0a6c02386590caa00a400180cd0192016407e885b00ce230c0c391730a360b0435b40598cba0a6c108861b04d21c4463e83251039007600e86790caa196402c8003019a32e41e591430e6a22ca00ec6550cb2016432e802915961fb400e40598006033430386b102210076023805d0cb219740148003019a00740d38acb0d5e1bac66b805908950176014879f044619740018c03002e3adc02cd1730545011e001865d0e9500a600180290056011c02c865d26310166015802900061f9c31985ed0cee19f406680590cae377c4fd805d03fa07fc10085b10716048c8a8840708c9017600187e7079d0166014802b00062232023c02b0052000c3f3863919720aca015c029008e136414e86390bda19dc33e8003019a00ac1b6811b0e0a1db43d986db06aa235428c402b8052011c26c86330bda19f400180cd00561c142b487f301fa191c02c805503ba0efa02cd1030eca44b2015c6390052011c26c802b19721462015c003019a18cc31c8029008e19dc27286d300ce136421c85ed00a200ac02c9174805713645ff85890f9e059c09e8143030a072c01540598052011c39f81dd26c213648a1858e80a31b4c2d4404780d219dc02e804700520a741b68003019a19f42f686331bea014402c863919720f2c67f87a723f101a602380290c7218cc2f686770006033465c9175010a015202ec003019a17b43198029008e03f42b4864700ab43848ba8699079d011e00180cd0cfa19dc2f68633005237d414e805100b2151431c93990e7e015438285690e161db4323806900f6293c1df9165044a33fc1b7878d008e0c4c36e8be708be026c27a805d14d611e42b3407b805217b402a8003019a18cc2b4807b03ae078419c83d080f718e401485ed27321cfc33b80550cfa000c06687050c6615a4385864700d21db41c585b10f1a117c1df9143254e0b04418811f030250c2034c1cf077e0e4c0d4858d0a024a9c0f240558c7219dc014873f037a17b403d8003019a19f43198df5053a014402c85d709ca0db404c81fd040a1a9c0e7805501a61d4c13d806906fa1f043f58639000603341e88cff008e01742c6858b0a1e0342069c0990cee19f42f686330c7200a439f81bd06da175c35381cf00f6000c0668df5053a014402c823d05a2143c13d806906fa1f043f5827b01a305340698ad30aea2bfa02ac20721fa000c066805523561b4c0b58019112e06aa04cc0290e7e19dc1b684e50c7206f42f6939900f6000c066867d0c6637d414e805100b2026406880d7277a04a4023802b03ae16c41c540d7819a1604023809a81a318cc02a845f04f601a41be87c10fd618e40688cb9029a034c5698aff160602942398ee281a7097c05280f51dc5034606881750a320a9428d40d1835a01a41ac837d0f8a1e5c06880d31cf210f479f40d3989604c2068cf41214e222485040998bda026203dc051005237d431c86330bda19dc33e8003019a1e6c32386a70ad201ec04cc73f01320a1465c85190ae2146a04cc36d09c6139436989f30b52319452381db0022008406f93bd005612342d8823c80f719dc00180cd0c6617b402880291bea19f43cd86470ad20a741b686a700b21ffc04c8653121201ea04cc2fb17ce29ac5f28479069d016616780170e161e6c32385690cbe02ec1b6873f00f60b6a028c029053a37d42f68051002e1f6c9cc83f880a300a414e8df50a8a17b433b867d0c4209ec001805109ca138c1b68059151602647d980f31f090266271836d151609ec2a284e500b20df41ac87bd0f8a1f0c3f8888701a203cc7a090a72142130404c40d189c61394425904701330db427286811d8e17ac35480991e823c8c0798a8a81331e2c3cb854518960cd46dc809920ce4194814939901a2405204cc761257e0cb490d8899281101667648e791d1e3bac7728485022a154401c82470bd62224345841d0f7a05d43b08cc30fe248ac43d405180520a7433e8003019a1c1402885ed00b22fa203dc38906a2441413286c280b3154c9cc82e880a300a431985ed0cee19f400180cd0e0a15a43b68a711806191c60781a509f223b2014c0d3004200640088e9d0c7218cc2f686770cfa000c066829d21e200a432b82b900a2016423a8dcf01be1eac87e809905f6025c9de80210022000c066802b078e00f202cc003019a19dc31986391d3a034c00c80290cae008400882b900a219f4382865d0bda43c414e803509c60db402c88c30ab5016600180cd11aa146c36985a91bbe0372028c5ed19fe09e40f6807d0a3500a606980110bda43c414e8021003201ec74e86390c6619dc33e8003019a016401a80d70ad21fcc07e83150c8e10bc45c91ab01ba00a4352805111a2154c19b808903aa0764107836880a3005c609402981ba191c31e85ed04f6066400b80290d4a423480e80511fe233fc13c807d06ae051428d40d78cee000c066863323ce3a7431c80670505016600180cd0bda18cc38580d30022008400c8e9d0cee19f423a80590f5613bc8f340d39d3a18cc2f686770cfa000c066813f01f21c2c14e823901a6175c8f3824301ae10dc0a0847504c243f4476826f057d) (ReplayFast.packedGroup 6 0x2fa45a786cb075e0444639869d08fd073e00180170dbe019404d8469039e2a2c5f48ddf075e2d3c9028c72839f1b7c032809b08d202d400183cb21c20dbc5458b4f18762c0463080cf078a48143fe815918e60cac1c6883b192d058e22783648287050c14b8281109a058c07681cf1e3209ec9dc8819036a0d0c6ef80031491073e13d93c282c7050c426827b237e464a037c003016a01ba0a1c27b109a46348c841058cd240242c140ad802e2fa203dcf2f1bea02b479d807b0cfa3cd203dcf211e5e4f4473b80ad1e7645d42fb8143002e008c234810508ea111c0b18f3300f602040a2878310221094211863d0a4215a434886950405058e9e88469020a3c8473b80ed0286008c3378a9f081a3cc2056cf2f039e4f4473b81431e42005c076816308223cd451288251e663c2405687871b15058e79093d11cee03b40a18162839f4f4473b8f21002e3cc40768a07104a3c220a1cf2f0bee0f8c0a18f2f27a220947848e771e42005c220843f1e6a3ccc33e8a251e761cdc79841cb814a158c47a85a6809b16bc26b84af009a144c91786f50079013646c845508a601342d784d709e613ec27c83fd03960d1c0e792d9091a097401187310b0a17d42e541cf89ae16bc02684f311b2114c27c81cb068e115442c41cb914a4e1a0e2c6130ad507062fa85a504b906f6279934c80df09ec03741ab89ae23e20d4c72516b506965cf806f962201b40378a3c815703b40554193809e182c14093c4830b06140dc81b71db5061635190848303043c45141758d0a45c20b5c1b9036a3c0a0b3ca5f08de2eea0b1c003153d05261a48b40828b00bc339414389aa3ce20a0c03300623c3a09fc853282104c62d781df026104f697d80070f5d04c639e848e80a3177c02841298eb220c2091c7590b79037e06f842c8197032c156410b841a20aa084c7270559038e04d8c7a81ab440c36640518ba20142069cb9d18720c7454440b5a3d244c465c80e327463d3c3148735030e19f405a85ed2396475406a93b902120ebc17c917b114237d40694109a3d232e407193a30bdd03ce6478a89169a2f9c3628c8881c7038c06accb9173a4e8c05a81090cfa03cc1ed8cb923d203fc06a8b7d002e042c9d180ff021219f40798cb922620e4491c410ba26232e45d693a301fe411c1c8945081ab0ebc6ef80d4821302d489891e919720d8c9d18ce5000619fc31089f11e9e18a463d9183030e042c5ce87fb0212296496785090a1e1f9c291873b1745042e3108df514262e74084c0ff14b22e6453d8ba8816b32e467286770cd619e433480e3016a48e43ec80990a2d02d665c867701c603cc8f480b5075e2e746ef86690cf20e946a188cf0a1203f430140b58cf2199433b80b70cbe17dc05a40fd8cd203e6001847481e719748f483b30e6a19540798c7d197245cc672822b0cea000c9d393b901c603e2054c0a9166e4fb452a40f9843a29645cd8b2702122e4a071d1e919724ee407140f3997247a4672822b0cd613441f588fb0865038e65c91e919ca08ac426825301c61cd48b98675054210ca071cce519722134129867f08d247a487291310456038c138827312160d4c3ee800f0032006c02981630b9e17443838ca5088a0be429b85310a7213dc456869b0f0a07ba071cce519722134129867f21ca44c48f48003121e035c43581f70fa6038c87180c71195038e6728cb9109a4394129867f23d2035c16083610b41035e00182ef0f52128206ac003173e29645d68b9b164e11b45e340d3838a000c8738a130c76183c8a286c10c7d034627c80e080cf09bc03340c98c9209042f6865d005219dc2a086290c261c4445586c8813700a433f409989aa4b3a042c5f726c901ee338845f0c2219fa034c84d054e2e0a026c44f11b100ae795802b04f60a0414b82951e363d6c7968613098d00ae034802b1e5603b403d8f1b009a021401482a71eb60bac304855d1e3d01ee03d80859e5603b4471407b9e5600ac16780291eb601ec78b87371aee3d2c3e087eb01da042a03dc2f505c100ae0158f170bfe3d22015c02b1eb6091401780031e56005c076873714aa3d2c3af82ac80570274001802b0cfa3cac7aa801701e62952034ce8327a23d2201ac67d0069017602e856d0ac22d9202ec3bd19ed016690f91e70cbe1fcc32387150f52038a023c8c70175007600e88250cb200a4153865d00b2017433c80c9055a43c4008800f07ce011c00180690afe1282034c65d00064a7c45b80d526360b6c38781e9166e2fa45f38bf114d6155c0528cb480bb209415382ad21e2003c00180cd0cfe069c90186af11060d2c3904059803a209432c8029054e0ab48788011001e197419387390e7e1ccc2be821101fa017433f920300b20d14198888280bb19740018679092215fc45b40598006033433f92030622173200ec01d0e7e0f2c00e85770afa1ccc02386590caa19740148003019a0dec65c80590cf222ca02cc67f159619a45c487ed0ecd007665c91730052197400e80590cfe000c02e849100d2000c06686b480d300a432e80590006017432c865500d2193406689170a3501a632e8029003a0164001805d0cb21954066806900cf181c28d405d8052197400e80590cfe11a432c8003019a122402e80170a02019c16f82c10a6901a632c86550cba0f4c124861f0485019e480840280bb))))) (q (q (q (ReplayFast.packedGroup 6 0x13c1fd41f5823a133487484f30ba217242ef84010966114c0fa41f18002027c70c409d8002027c70c807f0002023401b847b013a130c712819d8b5e164c0f88de0813b058c6a8808108f616642ca819d0f86208c6cb8487085210fc6e9863d013a38920cec47b1aa2164c430819d1c4a37842d781f1802e2fca04ec1f11c1613b46d085f9013a37820f8d3990bf215ba0cec5950b2610fc7bf416388f6051633e8e288003027c046807f0bee058c0f8800108ae11c40a28a1f08c1000603f808d006e058c04f800103e220940ce867d1b6106761068863002e0672106c5f70b3216543de88110cfa37cc723809d010218f421441f183e2116a000c5f707ce000433e8d9082c717dc04f808d21f2058c6c18d41041a10fc6d98d8c841b01246ba416380fe023404f820d247212ec27b80150022003c41285f7006e19e42ca85931bea083c0b18da71b5a10fc24041638b2a4e0c3de883d0a52058c2ca87bd107a14a44088d97087e132472e420f8b3235646a293830f7a1da440883f7090e35546a586490596197c38884ee841b17dc22d8457028a37d423041458b2a164c21f8d971046210c43081450002130c7bf414588b2134c25d84970885027e01b85970b26191c04f847b0bee021414f9239104a43c400e845d001e004400a86290e9e4e2c23885770cd20a4c27780bb03462f5204fc03700fe027c0a285f71bc10516323867d0cbe37cc38f8de121f2209491c84c91aea367425d890d1bd9027e01b80170b262fcc0018037002e16642cb84890b6629cc6028c1b09161b5c43f806b15dd027605b80170b32165c2c9865f0eaa027438780bb18361224614409d8b3216542c98c1d091230b201bc00300fe023404e8037028a083404f84f701da00449c5859309122a52106c09f059e28946aa859721f220946a08d4510c61ef43b492fd03e319f46b34145806e01fc04682cf21f2209491c84bb028a35046a288630f7a20f424b84c91ac1051601b807f247212ec41290f9059e05146c18da710c61ef441e849702c713247214145806e01fc04e8049087e17dc87c8825247212ec0a284c91b6639720a2c081059e16642ca8497108e21043cc87c71042121c21485b9028a35b414588e0828b0b3c8dc88631b3e0bbc6cd409f859e027a085c0811b2e44640a2409f8bee48e48788825097600b422e85eb049e1ef441e84970992110a01bc037013a023404f847b0cfa354400180490b32164c7148e25087e386408580ed081e385422781631572140455a410b81da000c2cc8593154a326c55040a1805218a204fc08d013e3542023c0bb008e14b4022852b0141027e04e8037013d028630e8204813f03b400185950b262a3c2d18571152500de04e808d08f6354404f80030cfa38a408582f505de36846e98037101e1ef4408848701423862085c47b0cba027c25d85af21c2163a04fc08d00fe02746a8847b0976389426184bd1afa388408e8049087e386433c810a813b02744128de0813b023403f82cf0b32353424a8d9d013a027c6f7843f1bce378451285f707ce37946ba88630f7a1da41fb819d8cfa37ca050c647019a16642cb85930cb619f433c80a1017632c42448ca0814316542c98a2f0a5a326c65b409d859e02746f7809f9bea378204ecde10bee48e41f384bb1aea1fbc431408d811a4f446f0408d8b26005c0508bf3011a027c05085a127a2012433e8679013a07c43a485970b260be432d86570cba06749d4820d199634e49608ddf16ed083600180cd017609bc02380450c3a077e0478003079e377c0ff820126b6491c27f864f08cd06762ca8593196d028600b89b9013e122499e800300fe16642ca8597018e307460d87510a02141c6118c190d42308204fd3d108f5023604b800305e202344288de0812f005c86f8abd05e2000c2cc8595013e031c0508489267a025c60e40a1833a02dc00b85990b2a165c2c98c1f185230b407288590e3645146e286cf0da9027e17880b70c92437c90190e70192197a03fc07f1ad64f4471640978e362f7203fc20d00fe36d44128e2c80ff025c7258417046a01fc6ee93111c7638b40ef809f0142281c33e8e6e80ff01fc11a8e2d03bf025c725802f082e43e491c8a25005612ec71d83d5009e083c24c810f0edd025e2ca8e2d21f217dc91c8825005612ec6da820d087e39ac1938e65093201844208e1310424e6410c409399a2113c049809703be168210cc4871bb9083e2648e64841b01246fb4205a5621aca101d2390ead07b61b1916483c32b1c04d41df8b6611f20eece9b036e3f620ebc6a90bce17ac7eb8e991e2a1dd47e941d59fa206dc788411199b62a8c2378cce815b49343154049809202b2037c5d30df1008600880210221019632b865b0cd60edc15b92371176081c1348569112e1a4c48f404980ca2a5c03783b9077601220e7c20105de47d2024c06505820122037c06f14362c048ba806f02a601944b9866b01360c5c234825b18c23264a0980fe832319ac04d415980d62c02088c7cd046101be0378b9e81d71bdc97c4065802e2fa432e8c9d016a000c00b8111039e2a2c5f48c3b160232646ef821b17f645d49538b4f00ca03fc1d78c6101361d8463986c702b21224381819101d63242088c111039f000c545882d173d04460e7811102a603fa088c1cf0eaa005c07f81c306f6) (ReplayFast.packedGroup 6 0x47e27885d882371b4437c8003019a153c21d88f10d1e05b208ac12f15fd042e0978b4c821300a415340db835e0114241409d80760274572403980721ee43e287970f7a20f434585290ab24492062d05b01da3bea061c8290aca2eac56740b9a286168201ac47501ba00d2055c0ab016a2b6a055c00314b201ac5ce409f836e3c9204bc21104e9023e00180cd0b49000600083c2811b00043b9408980021ec203fc6470006033432e86590e7e01fc05b86690cd6199c33b85a508621fdc882843522a21ae44bf891f255a004487a86eb0fda300c54f8c4d0fca332203fc6590cba191c00180cd1102181c04d816080d343c401e40558006033402a80690d561cbc0e0406980d201542fa86e900f31a9432f40698cf61bd402ad3d10006015403483870bb619f40638679260a01c4439808d00f216cc2888489023e2fe403f407980d21684046808900aa000c0348079018a00ec33c867d0bb64f44982807110e6191437880c7035a0e1c30c90e122e608942cf87b3114e0da490f8143277a0dac466814908cd02360448055000601a403c80c5007619e433e85db27a24c1406381ad070e080404685a101ca18641e787b304e210ac0a1836b16822332046c055000601a403c85db09120b04073408980aa000c0e180c680ff191446c933d0b42141c2d991730a1a05cc15a812110da197a03cc00300aa031c0e1800300aa01a433c867d0bb64f449828071011209646e480c7035a01fc0a1836b00f202342d98333023e2332046c5a1011e4ef411284e680ff176c063827500f345cc90f407185ba0ab41e6803c80d34f4403880550006153c33f86630cd64c140348377054e176c401406980e2015433f80b70fda19ac6e18663260a153c888807900d20d2c3ee406980064cf40a1806900fe06640b3842b066d01fe0a18bb880f3000c038867f00aa02dc3f6866b1b864c142a7911100fe050c0348b9520160ac45da839d074610ac0fe85b500f240fa03fc07100aa19fc33580030bb623ca038c6770b36000c06686310bda1c2c02ac2f9079601fc00180cd0cb60be432e93d10dee07ec03891110cce1fb499e8055063d01fe17c807f22ea168203fc0030cfa0be432e82f105ee12243d4808d05f2498433c84890006196c32b80cd0cfa21bc30381af05f219749e8807e811b042461981430c320f3c87081fd26b60b241b3407f9136119c0c480db228a0c2403f81df0a2901fe9e880b902ad01c600180cd0cb60be432e867f2222199c99e80550006033432d81a70d02444499e867f00920be49e882f70dbe0c3c96780fd002e428c8538fb3214a1c94146879c803706dc793400b839a01c2000c00b0036000401fc61102c5006e005803f0cfa102a005c03f0156000400592dd1c29002e0ce800b011a00042cb817f013e38a46d08e031c4a0a4c00d8e21099613cc0de827f096a0aa46df81691bf20d045d8401b82fe38a40468da1052617a40058e03003635f403f811b1bf20454422938280ff00040bf8d7d09be042a00dc17b021e12fc97d400b811a000437a817f08f638a46d0809f0f4638946be800b1c42078c42387c700fd002e04f80010d1a132c27981bd001612c400d81251ece1d74203407f80fe35da046d3050155013e2df862c807f067433e803f02fe083a01fc03f009e05fc710404f811a206c3bb8815104205fc000868d0156378404b8dd30326121c6df8e19047e4c5c1f98533042100fe055804f007e151c000404f8002013c6be84df02a1013e061804f0931030e23d80010b2612ec0a880c3021e12fc71285af033e37e434781450306206c40b80310f8e210c24f85bb026236841798e0302f62c22098c131049d051625d8151018611ec25f8e25033e37e42d7810f0b32165c0f88da10262051401c824f0f7a1da441e849f0b7e08320a2c47b0bd20512098c00108f602ac0988023059e190a0f8c0010d1e165c2c985fd0d7a142c658419f800211ec05584bb02a2030c25f8e250262382c0878687022a211c3fa832f07020e0c55e8dd2830711ec2d780010b2e4bf471486f325b105460a88115009f20fc40980010b32165c02792fd07f638a43008163805215ea0a8c12b1bf2046c085c0b501560544061c0ab000222446be40ab800212bc0618162805f005c01780aa8187067c712847b0306030c2078e15012638646f080170215078e25f8498833f11ec000822d0e7217d43964183830605fc6be819d018616642c9819f03c638940db8b5f09122d920f1c19d0b5e067c00084d70b2600040bf81831afa030c5b281b50b56382a0cfc19d033e16bc2c98c8a833f06740c185990b2a07c411381e3033e122466f41f1830616542c98cf3033e08940f1419d800212bc23d41838002060c061800107d2164c0ce8da1276a45d4645419d833a00042fa83e90cfa08b432b87551c5215a46f085e90c021f5c6c5419d80020fa42cc859300fe30242448c04821710fc085418387d211ea08ac687022a127a0bfc4af0001030e00084af1aa1027e0268000813b030c0bf818309cd02362cc859707e901fe00b8de0806f08940c5400b89e6113c2018319041216cc0054001806e000423d807f013e07c40468d51013a35f40ce8e25087e365c411881f1086204c0fa8e21097a125a0fac47b03ea38542cc859707ea11ec0fa8e150cfa083e2078e28841b)) (q (ReplayFast.packedGroup 6 0x19a41b680510a91002600385f721e2005400782c323ce487c2d2840709f206ba003c0050bee43c4008882521f2433c91c84bb023604c425780070012003400d85eb15561c9470788930d161f1c27682931d01006e015816b021e04e43ca87c3003600940308e390a3e1d3c63a402585263c1200dd2e110ba0b8c782400d895e209487c811b000a001c00481e90bee43c40079239097601ec087800d1dba42240db85e905261072006c4bb0236209401c827b0ff2201c12b8c27245e140436088270a8500260f4800d00123a340cd8b4f087e01d45128fa2801b00ac0ee8e9b169e110421f8fcf144a3f1a004d0cf00123c5473985e703762d3c220843f025e289478640099c1e06e42f38b4f1d32110421f8fcd144a3f12003c1e907b217dc8788011104a433c91c84bb000e3a5c7d48f131fb23f5c8dc81b5021e1a0c2f38791169e20f4294849b0a3e13ac3a7922f1f863db4040841b0249001e86783ed000e01ec2359087210a043c3dc868b0d0617ac3de87c325f620f444385290936079c380928f0dc2475c4274007800e00ac8668f03021e1e3a003d0cf07da17ac004810f000e49643ca8f010f864e0a004ce7f1eb213b414987c30f82202c3f580091cfe0b8c1d68381001a19241668f290e8a0bf409a400d83d239fc17182fb166d002673f84ed0f821fac0c787450299001e34183d9021e44948dc81b1026e06140d98d63106a05dc9c1890d0f7a0eac41e8ec70a52126c28f928f0e9e215c77980830111001691c84bb023643e40988825095e001c8648fd1218e3d5c2f393830f8a1e5c00481e9000a420a004c131000e3bec87c8f57095e43244128fd1247212ec2fb90f10236431c9c187c50f2e00943e188870efe0a4c2f38e5b0026002486080ef082204f430287a50e5605e40bb90790096400c046922f16762194280800d01663d8c552400d9fa2075c0ae868126fa41aa004c131000e3bec87c8f57095e43244128fd1247212ec2fb90f10236431c9c187c50f2e00943c582930bce396c00a90cf08d2289409084532176031482d83d7010204f400b802f02f205dc09680fb0182020c0319003011a022430e922f10ca217c3f084f90a02169c67988810a4a33da002cefb036a4964002800904be0032003d2390976046c87c8131104a12bc00d8eff1d2a3bf42f3938305261f143e187bf0f2e221c3b580b11dea1044003810d1dae1c9402781d6821b04c491c85f721e2004c007810d1d961784640830d0a021852086c131247212ec4128e9502363bf42578eff169a4e0c3e1888702ba15b408f40079dea39f40d6841d000e1bfc07a8ec0816304c4257801b1dfe209474a811b1dfa43e473e93830f8a1e5c14985e70bee43c400992390976048422980b1035a07a420e8005021a05ec7658ed10bc204a40d740b18242111c00d8131144a3bc42578eff104a3a5408d8efd21f239f49c187c3110e1f143cb87bd102243cc2f385f721e200540099239097602c476080490282155c2b681d702ba17043408ecb0852021c9c08eae82833b0400b8293083a001459b810d02f60bbc7658ed11d5e07ac50188051d3d02c677f8e951dfa39f49c187c3110e1f143cb87bd10220a4c2f384bb1dae1c940dc81d702ba10742e086811d960024214851f037215540d4833d0e321f8a00dc82521f2433c91c84bb023604c400d8441087e02c40a28a251e9a06dc0a041459f923d442f48293036e4e0c20e87c500121e2c0179052828348e425d90f9026220942578a251f823d3482781410bd2005c076841d0012188a058d0c3144a42f200dc11b0262012482e813121f20124058801b169d02c60a28049247212ec87c8131035a07a47939173270623243e2900f05b202c20a2c049026220947c5414184f60a4c14c8fd51e2207540cb8f9b21ca457c19f81751f29046e08d916c826313cc26483e4825f05047878e0f1f49020e02580830cc1049611b913c82431c342d0411f80923b0208dc5f10c221f5406f800f0a064bda08ac2f524ca4fd426240eb8bda24ca06fc0290c7502b614685e90159030e0a7802a80ff000c05a890680ab45f44824035840e22b2013c027028608fc01a827b0cd201fc32d86570c0e030c2ec90e5023e015406f80da818701fc013837319d20bd4571405580fe009c01a814304f6015417587a922c5015601381430c3a015437a891280ab00d4334827b004e19fc0a1807f0cae047c06f823f0cb6181c0d7871b0bb2227c02a82dd0186242c8b183c72689030e01a8669004e01fc32b8143047e196c30381af04f6047c2ec852d0cba377c02a8c9b00061ea4175809585160a5c04a80c31fad01fe01a80270cd219fc0a1823f04f601fc2e782110c3a487c22486250e1e047a03fc027028609ec03f837303ee0a1c139407f804e09ec1a18ae2804f19f408a820101d6033401a827b0dee0f2c3348635004e1194323807f0cde1bb40f99391007a1ea40e241158dee0f42085c27b007a45f418340af8216045456a4035824209ec057865b0cae00d4335867702862c1c1b9811a806b196c00180cd0cae181c32e8ddf0cfe07ec0d786f30c62178c0f99143008a08f401a40af8006048413d8017016e02bc0fd867f22860f4437686311a7607fc35282c503e64584412800f04ed048613d85a1046645d48a793b90cfa0b040a184210ddd) (q (ReplayFast.packedGroup 6 0x2a2a01dc7630511005659d862e800f001c2fb804927a2001487c8db307c643c426480110086168400a87a90e521794177803a802b000c00a80b503490056003867d104a17dc87884af0cf20054007807b021222dc3a98645122e02d4003867d0bee0f8c00e90f100924f440218015002236cc00284ab0a3612b464086c10729010e001850f1a7900ee0c781e9169d001e024800d0bee001c1f14027949e1d9421b40019bbe009c32b865d0cb601c493c8001008600ec008800f09b201342808e9d19364e2c20193a510f1013626c84cd028e000402180150022146c033804d0cd201d4028867d0c22076a03ac075190201748214075a0861fb43e980dd19a20ff43f04071804e0004021865d030e377c8f592790a1a1b04821404d80021684022c0f90019010646d835a804f010c01e91430082010c01380750cee166c2f68001002a004400786131a5e000c022807d0cfa1d3c97b808900190106008803b00860104000902f1b4a0ab400780991d761fb43e98c0d19a241145cf9245009a411c371807101fd02660208da511f9000604c80010162010c04f80490cfa0dc46ef814f00060dbc020803b0022003c9b080ad09120b0428084032716034c1f78a8111ca0a3423640ad813202c46ef936111de005432b80010cb61b640218049013e19e433e8371029e0dcc1b78041007600b400885a10a361eb41fe809509720fbc16a82e50f95027e04c800101620054007865b013e0dcc1b88ddf029e02b433b80e30f5902b633f81a70cd208a204fc0990162377c9b092ce8133010404c8ae3016220dc5908027013e0ebc1e5409fa2860d9a04cc0270002010c33b809f00eb17b44824027808201ea000c075228603040598075004e09ec05880170082010c01d802d0022003c001823322ea377c68e8099075e053c474867d05de035c33c81091936012434f871504f222dc073938b0c021bec8bd85710a020fbc16a859d015a092c074818d0f821efc3f5876b029a18b4067862f11ca133c37080f1014a0c045698001169102ce65c802680eb02cc0c380b1004e030456380c3002a197402082a704b609ec021803b005a00446ef809b00ea196c32b8871029e11a42d080c50ee2010c020869f002e00ec0168a8111ca092c3e087eb01da0532062c0490d3e0a9c065861d245e334422a822f094609bc11e82a704f6081416a80cb05fa03a2061c029004d0306013837b0165009e01380b381620104021800f07960f4401e82ef04021f42013c0b506fe1bdc02180b1016a0dfc01386df1bbe053c024865d002e010401d802d0022003c47793610a1a0d9c54b92d504e21d3c13e83ef05aa3fcc30480ac816302d4488409f99d22fe424e838f084d026611993290b69025622880da811b19ac3338669055e1fda044c46911da11d2041c4e909ea0452040caf9018501d632e83da807f005c5f3403391522fb2018c469000d003600680310dca40fa018c031000a40fa018c03120ae3e249c187bf0ed617a43739049081e4d3a017c61100a10036006802f20b2136c81f402f801a00bc0188f89051e40c481f84dd1e4a1ee413d86e704aa1bdc30b402f805e00c6412903e805f3e2481f85eb00661f0c44387c50f2e1ef441e90530d06003425d84dd09aa3c949a59054801b414c00690590d0602047c480330bd600bc792810f098200c43de87c50f8620f43cb8887038e04e4419851f035a156438f858d20a900c60178f2501023e240069059051e1ee4818827b0dce095437b8617207d00be87c903e801b020403a8f89006600342bc903102f640fc8b6905705221f143bf9353000a4122006c02f20a61e8c7928031021e12fc81f90550bf645b48c090d30356415c75f8083001a0ba48158f890dce35dc11d88df0bd21ef43e292a10f160e041a78113209a44149978005201100be01f808304aa00bc373403f807e01d679283e9207d00fe829810f00620224818817b026e1e4c3ca877b0f8600fc82b9383207e4c1c7c4403fa2da00fc03a4089a0a640fc044916d20ad022681f93071f121bd42fd916920561a1c9c185e90f7a50f441e800d09c2478c82a81332099020e391903e81034c1c81f400d9d7e04ac00681b520aa460481b407b80520ab203ac7fb26724122031c0171f0a402c3ed806185ae10ac81a40518bda037a027cb4f1b8e2cda025c67704a100e60b8922e805f184c0b140258392074c0c5401b842a085c51c400d813e3afa004c59b082a037a003c00709aa1324002866903461194103800d0206452c00482070a7e1d4c1058003019a00142f180b50955003600288ed0cd20fc2004c54f0a7614fc10391210915001e04c80f8800b4f446fa85f721e2003c2578825247200540038009001a046c01286690cfe11a464d88c903d60e94002801b245e18544b382a70df62eb45cf80d91751006e0068c9b0976006a012c11b024236ec33f401b89f21a9432f84eb07fa19a42ee889706da006c82f90611f1a4cb4816401b8006377c065809506cd00262fb90f1001e001c004800d8e6a185445f84f90cd22202004c5f721e2003c003811b026220940048003001a48bc201840902860a9c64d8469144a006c96a86890ca219b418d8b3317b223ac0e5401b87be0ed406e400d8bee43c40078009002a48e408d84af0a0200342e883fd0242069a006c4050bba) (ReplayFast.packedGroup 6 0x437401b401d9bbe000200dc003019a4a5c0fc9366802b01b41768bec800300549b0801d002a000400d800301820de46cc854b0296046408b811d0046009c014837b004219a433f80cd0b22027432d83e70cae197428d816f19a20ff403980dd0b8615ca011c0c106f60de40148065075e008c1cf82eb0ea6032c2264027818200a400e801b06f60084334867f08d2005400083790296053c1b7865b07ce197401580270efa4a0a015c7d309b2024c25480dd2085009e01383c70006033400e80c106f6006c014801500020de40a5811d023216446cc865b07ce195c32e802b01960bac81a839b25cd00ae0b7851a804f0304014801d00360dec01086690cfe11a400a837906de000432d83e70d5a0f3c22a82f50fa61df408440218b4203e40f0800c8037007400a8001018200a40018c9b06f20b0411980c2802b00ac00d80210a1a0b0400a4021803a006c2d086790cae196c00180cd01820dec1bc8027008a019c010803301ca001404a84668037030400d809f03c1006e00e802b001a00c406080290a9e195c32e87ed00360bdc17582f519021e6c37586a707424b9c81a401b8056003401880c100521fb400181090036000c06089fb017d006e0068089151100560138679003a030400a917505ea006c27b8109001e22da00dc01d004e000c0668679002a45d417a80c1005616bc46185dd0422042200ac0270b6600ac28085af018200a464d801d0cba19e41ed80030ea60054002846309d214dc05140158ea6009c2d78679005600740608029002a209414d88c300ed005600a81090181005601385b3003a005417c83ce802b009c2d7801d0cba19e41ed802b002a13a400d801309ed005606090cf04b603fc37d80270b6600ac28085af0052326c021801d0cba19e41ed84690cae000c066827b06c6124c26484e501461a7c2ee87090e3609b404581ef190e0b549d283ef002a133c472803501d21b841808399014a0f745a4401b81821bec01385b3005614042d780291936010c00e865d0cf20f6c234800309d213dc003836f0e86003c07f81730676062c0c68047169a057c6478c391906006c0484047808e00d403588b4806b2a3453e80351521011e65a8395073203b45468a7d006b04fc51c40278086007432e867908d200ac32b80c10052000c2d0804527a2209427b8109001e0044009825b116e02043a98df50992001405e851b006a081404280270ee21b042b98cb501da0e52022c01d0b42010c32e867907b600ac32b865b00060334060802900ce146c0d780450bba01d41fe804709d24504955871d075e02641d383ce808f011c2c54045835e1a5c05688c2806709a4941402b803a0114027809f008619742d686792472000c06680c10052311c3ab802b0066146427980ba805702bc767802a809f03041bc8b05000632140358a8e808b48e406080290006011404f867f03c219a4027800c813f0dec060404581820dec021801d2472197432d8003019a030401480cf034e07844ce884b037e1632021c379018100ce2d7809e803b0074060804506de00cc05b800306f2031c48880431d7502de33c80c10bee17fc08480590b4100ce060836f00060334160921f006617dc2ff84f70e16107c0844033818245d41df80450cf20b04001837b07b60de41b780c7016e005c01f803301aa17e432f850103c9035601480030196010c47240b780060114060802923ce0dbc64d9175077e20bc06380b70e9a320205bc0c10052487c1608c9b0fa6101437e80ca808b030405b837b013607843348044817f0dbc06a40b78182026c05b80d700521fb43338ac50d4a480c001837b06de45d411980bf05a6042205fc321277e02fa06bc5f7018200a432f86650cfd035604d81911105033e32e86ba818b2fb438b8c8481770c8c31788bd098633b203ac5d104da01d200ec003018a0334060837906f645d439f8735259e007433c86550cb202ec28c40c581820dec1bc801d0a39030e2a586ad0b22039a060c0b500063da205fc0f301fd02f628d8005268d027e2d093030b0e196432a809f008e144a04fc6590caa1832036cccf00da32e40018159155901b65e48ccf00da000c55640978c963692046c67f0cd602ac32d854f0006050c619867f1bbe025c04689fb001e43c46a18c810f360a5c25340818bc204ec2a6403380660202043c0fd0cfd013e3f68110804b00942a54043809e3c2c02140858f6e194a031c1d903a20f3a02fc6790cfa2f9c02f93b324ca17fc1a1829b1e46004c822900b04f63f8c2f380bf276e098c158887d067e1fc43d992bf2051017e5f38ecf0cfa1a74001806310d643e427b808527a2433c35280bd0026027c09485e7016a2a244d589af069a2bfc4608ea31d123af475a805f049a021ca034063897619f4001900b00c63e143ed888505ae031c81a81ad03b213a43778b9d10d2049c08440558be6055402a40b38052041203ac5d500e902c64428902815b174411e40a389ca041a050c0290bdd027e00b87e881330af406a408981ea20e2011c023034101d62e286be80e308fc0b2406988963ada028c64700a2197c21b803d07c6132426a83e7000a068c0348071237a452c185853e80e319a400180cd00ce0c22034c66900060334050867d0ea61c4c23281db0bc61e0428d4051802201a2026c003019a097443740438146)))) (q (q (ReplayFast.packedGroup 5 0x19140f9804121ca0082009c001002630cc010c01b0079004e64d8669000a000c066800101a207ac07092830c9213ec27983fd21ca0d748888093035e01f407b83970cb617e42fa88550b6e01fc0378da50a7a03fc00980a900e22c92002c003019a000432c8005004219a443a803c804300140008b3b00790076001801d01a6000400e807f0796073c1e8401d802e2f9c00e92c504260dec0e18bfb005223dc0a980cd0d961be434e83a500920174645852f191d00760668ac700020f440ff801d007e000432b865b05ce20341af401d805200041e581e108d232e40009143002e2f9c17a898b0ee1006e2578006802b0054000864b002a023400cc00100f5005600682bb001a00a403f4013800201a2003c825000e0004008cda50025001e00a90f9000e4f44000916d0dca287c3ea88250cfa12ec0188011005a3f3c7e48f991d263c3c7e5817b087e06047df851f0e9d00560008245002a00648b6867d006215e200cc001002a09146d24015848a000405582ad005202aa009c2ad0155003e33e8003019a00a4007867704a2038c32e93d100fe1fea007c00100060334014865d00960324050805502160b6c5be400ba2860006000801d0016008432490e3058d002e00a800122e600748f3921f001617dc0478003019a1c2c00980210182042400788b6802b4f44005c0130016007400a802101822f9c01480cb0fa5002e00080130016018c3ed400b802600048b9801d23ce000c060800b00320e1c9be81088033004c3ed400b800245cc00e921f0026005406080190f9200a487081090fa61fb401c800a8033027c07f800122e600748f3921f0036004c0608029002a21dc0d6800304f602c4434834d18fe3aec80980611f21005600e80250181004e0009173003a479c90f8003019a17e42ff93b3260a43bc32f870b011e006c0098647003206bc0f49231010612dc0be8014803303041bd80c1003a17fc000802122e6487c00185f923ce023c00c876d21de00a401180250cbe191c091801b21c2123464687d300be411a012c003002e0de48fc402391b2006600e800122e6479c2fc808f00310086011800309420082011c0c100860dec06087a901ca00a464d801d0002438411283b10202062c3c4836080430644060401981360302007c019001e030400e92650212016c010938b004613dc06080291a8600fc3b34023804202d400c801d0182003c932810904ce4a7c135800122e6487c8f3801b0cf213dc2d0822706421c1c084805300ae1684135805b00521bc436e90e10a0213d401282030189008600e80c1001e4994084826b00b6015c029800122e619a402c84670b8e) (ReplayFast.packedGroup 3 0x6c006801d000240ba006c0b50a4d00260038005000223b400a85ed0166003400e800f00a1001e0088005000200240098029000e0ab40759305104a2394010801f002e23640f68b37003206dc92888bc803333b48574007800a004c0148d43000e1c8c00c401380fe006c01040098012007400640118026008c00e800d000219f400840259b4a02aa011c01b0026000403d8005004619f400f8d570155008e000807b0af202aa010c00502b60032009c2f500020f2a004c00101710016000800516760082002c001001200a415580130002192c00985f9245e13e4002807880270064004c669002600042f68009005e)) (q (ReplayFast.packedGroup 2 0x119a006c00d0002003c325807a801f0034323800101d6197a006c0090cfa0004012800d0002192c009400d8c8e001c00484890cfa19a40018001001e196c006804d05ba1bec34e809714be2f145dc8bc1043e15840ca400f8c8e104c000865f0bf236945c18a5f178a2ee45e080a7043e15841c2803a801b) (q (ReplayFast.packedGroup 1 0x1c01e80b3228603e2003c00308d2002c0434003816a001c004800d0006033400086550cb21224334806711020f2a006c007000219a4002800d0792) (ReplayFast.packedGroup 0 0x611a400280010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31535 : (runProg 6 (evenMask 217) (s31535,get4 s31535 0) p31535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h4 h26 h34 h68 h88 h90 h96 h100 h102 h108 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7382,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z4600 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z5359,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,Z6436,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R Z7696 u34 34),(R u1 Z201 1)⟩,⟨(R u4 Z976 4),Z4805,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2052,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z2052,Z2052⟩,⟨Z2912,Z6898,Z2912,Z2912⟩⟩,⟨⟨(R Z403 u88 88),(R Z4086 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1133,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1133,Z1133⟩,⟨(R u108 Z2269 108),(R Z5796 u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3127 63),Z7031,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4300,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1447,Z5196,Z1447,Z1447⟩,⟨Z2390,Z6136,Z2390,Z2390⟩,⟨Z3359,(R Z7203 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R Z7452 u34 34),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z4672,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1891,Z5395,Z1891,Z1891⟩,⟨Z2647,(R Z6547 u34 34),Z2647,Z2647⟩⟩,⟨⟨Z257,Z3866,(R Z7748 u34 34),Z257⟩,⟨Z1011,(R Z4860 u100 100),Z1011,Z1011⟩,⟨Z2110,(R (R Z5560 u26 26) u90 90),Z2110,Z2110⟩,⟨Z2977,Z6929,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4136 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1204 u32 32) u56 56),Z5031,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2300,Z5823,Z2300,Z2300⟩,⟨Z3183,(R Z7084 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z656 79),Z4368,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1497 u95 95),(R (R Z5227 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6195 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,Z7239,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3701,(R (R Z7525 u34 34) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4747,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1939,(R (R Z5425 u26 26) u90 90),Z1939,Z1939⟩,⟨(R Z2724 u54 54),Z6604,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨Z294,Z3980,Z7819,Z294⟩,⟨Z1063,Z4889,Z1063,Z1063⟩,⟨Z2146,(R (R Z5586 u26 26) u90 90),Z2146,Z2146⟩,⟨(R Z3017 u90 90),(R Z6953 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z492,Z4196,Z492,Z492⟩,⟨Z1343,Z5087,Z1343,Z1343⟩,⟨Z2345,Z6031,Z2345,Z2345⟩,⟨(R Z3226 u128 128),(R Z7130 u34 34),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z694,(R (R Z4404 u26 26) u90 90),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5273 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6256 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,Z7266,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3746,(R Z7563 u88 88),(R u4 Z149 4)⟩,⟨Z940,(R Z4775 u102 102),Z940,Z940⟩,⟨Z2025,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2025,Z2025⟩,⟨Z2806,Z6663,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1090,Z4929,Z1090,Z1090⟩,⟨Z2179,(R Z5764 u100 100),Z2179,Z2179⟩,⟨Z3082,(R Z6993 u34 34),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z539 79),Z4256,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1393 u95 95),(R Z5151 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2362,Z6079,Z2362,Z2362⟩,⟨(R u63 Z3265 63),Z7176,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z718,(R Z4476 u100 100),Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5326,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),(R (R Z6363 u34 34) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3538,(R Z7308 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7400 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z4608 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5378 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6491,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7731,(R u65 Z221 65)⟩,⟨Z981,(R (R (R Z4816 u26 26) u90 90) u100 100),Z981,Z981⟩,⟨(R u120 Z2064 120),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u113 Z2940 113),(R Z6903 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4098,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1155,(R (R Z4975 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u108 Z2275 108),(R Z5802 u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3140 63),Z7042,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4314 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1470,Z5201,Z1470,Z1470⟩,⟨Z2397,Z6144,Z2397,Z2397⟩,⟨Z3376,(R Z7208 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R (R Z7491 u34 34) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z789 79),Z4692,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,Z5404,Z1897,Z1897⟩,⟨(R Z2668 u56 56),(R Z6559 u34 34),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z267,Z3875,(R Z7755 u34 34),Z267⟩,⟨(R Z1020 u68 68),(R Z4867 u100 100),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2116,(R (R Z5565 u26 26) u90 90),Z2116,Z2116⟩,⟨(R Z2990 u26 26),(R Z6936 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5063 u100 100),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2326,Z5828,Z2326,Z2326⟩,⟨Z3200,(R Z7091 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4376 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R (R Z5231 u26 26) u90 90),Z1510,Z1510⟩,⟨(R Z2477 u44 44),Z6207,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3452,Z7244,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z7532 u88 88),Z88⟩,⟨(R Z886 u26 26),(R (R Z4754 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1978,(R (R Z5430 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6620,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3992,Z7839,(R Z298 u102 102)⟩,⟨Z1072,Z4894,Z1072,Z1072⟩,⟨(R u108 Z2164 108),(R (R Z5663 u100 100) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3037 63),(R Z6961 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z503,Z4206,Z503,Z503⟩,⟨Z1366,(R (R Z5102 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2350,Z6040,Z2350,Z2350⟩,⟨(R u63 Z3235 63),(R Z7136 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R (R Z4414 u26 26) u90 90),Z703,Z703⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5278 u102 102),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2527 113),Z6272,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,Z7272,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3760,(R Z7591 u34 34),(R u4 Z158 4)⟩,⟨Z950,Z4783,Z950,Z950⟩,⟨Z2030,(R (R Z5516 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6692,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,⟨Z1107,Z4936,Z1107,Z1107⟩,⟨Z2187,(R Z5770 u100 100),Z2187,Z2187⟩,⟨(R u108 Z3100 108),(R Z6998 u34 34),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4264,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5157 u102 102),Z1404,Z1404⟩,⟨Z2366,Z6092,Z2366,Z2366⟩,⟨Z3318,Z7181,Z3318,Z3318⟩⟩,⟨⟨Z722,Z4500,Z722,Z722⟩,⟨(R Z1762 u100 100),(R (R (R Z5331 u26 26) u90 90) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6372 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3546,(R Z7317 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7408 u88 88),(R u65 Z20 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4632,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1837 4),(R Z5383 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2623 113),Z6520,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R Z7737 u34 34),(R u65 Z232 65)⟩,⟨Z985,(R (R Z4820 u26 26) u90 90),Z985,Z985⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5551 u26 26) u90 90) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),Z6908,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4120,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5012 u100 100) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2287 108),(R Z5807 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3154 127),Z7047,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4324,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,Z5207,Z1481,Z1481⟩,⟨Z2401,Z6159,Z2401,Z2401⟩,⟨Z3412,(R Z7214 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,(R Z7505 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u79 Z793 79),Z4720,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),Z5414,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 Z2678 120),Z6575,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z272,Z3880,(R Z7765 u34 34),Z272⟩,⟨Z1025,(R Z4872 u102 102),Z1025,Z1025⟩,⟨Z2130,(R (R Z5573 u26 26) u90 90),Z2130,Z2130⟩,⟨Z3003,Z6943,Z3003,Z3003⟩⟩,⟨⟨(R Z480 u26 26),Z4172,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1274,Z5069,Z1274,Z1274⟩,⟨Z2331,Z5839,Z2331,Z2331⟩,⟨Z3209,Z7119,Z3209,Z3209⟩⟩,⟨⟨Z677,(R (R (R Z4384 u26 26) u90 90) u100 100),Z677,Z677⟩,⟨(R u96 Z1529 96),Z5241,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u108 Z2493 108),Z6223,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3460,(R Z7249 u34 34),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7545 u88 88),(R u1 Z104 1)⟩,⟨(R Z911 u90 90),Z4764,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2006,(R Z5467 u100 100),Z2006,Z2006⟩,⟨(R u113 Z2744 113),Z6639,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3996 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1077,Z4905,Z1077,Z1077⟩,⟨Z2170,(R (R Z5755 u100 100) u102 102),Z2170,Z2170⟩,⟨(R u127 Z3051 127),Z6976,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4224,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1375,(R (R Z5107 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2354,(R Z6063 u34 34),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7152,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R Z4432 u100 100),Z708,Z708⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5288,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2531 113),Z6292,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,Z7279,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3764,(R Z7645 u34 34),(R u4 Z162 4)⟩,⟨Z964,(R Z4790 u102 102),Z964,Z964⟩,⟨Z2035,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2035,Z2035⟩,⟨(R u127 Z2849 127),Z6708,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z367,Z4058,Z367,Z367⟩,⟨(R u118 Z1112 118),Z4947,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2214 u44 44),(R Z5778 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),Z7010,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4280 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1426 96),(R Z5164 u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2375,Z6108,Z2375,Z2375⟩,⟨Z3324,(R Z7188 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R Z4562 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1783,(R (R Z5335 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2570 113),(R Z6388 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R Z7355 u34 34),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7434 u34 34),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4656,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1875,Z5390,Z1875,Z1875⟩,⟨(R u113 Z2634 113),(R Z6539 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R Z7742 u34 34),(R u65 Z239 65)⟩,⟨(R u4 Z990 4),(R (R Z4825 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2105,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6914,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,(R Z5024 u102 102),Z1183,Z1183⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5816 u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3165 127),Z7065,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z643,Z4348,Z643,Z643⟩,⟨Z1492,(R (R Z5222 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6172,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z7231,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R Z7518 u88 88),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4737 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1923,Z1923⟩,⟨(R u120 Z2691 120),Z6592,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z281,Z3884,Z7783,Z281⟩,⟨Z1052,Z4879,Z1052,Z1052⟩,⟨Z2135,(R (R Z5579 u26 26) u90 90),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R Z6948 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4189,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1283 u90 90),Z5075,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2341,Z5859,Z2341,Z2341⟩,⟨(R u118 Z3220 118),Z7124,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z690,(R (R Z4393 u26 26) u90 90),Z690,Z690⟩,⟨(R u96 Z1540 96),(R (R Z5268 u100 100) u102 102),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2510 49),Z6244,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R Z7256 u34 34),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7551 u88 88),(R u65 Z129 65)⟩,⟨(R Z915 u90 90),(R (R Z4770 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2016,(R Z5477 u102 102),Z2016,Z2016⟩,⟨(R u120 (R u118 Z2790 118) 120),Z6651,(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4016 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1082,Z4921,Z1082,Z1082⟩,⟨(R u108 Z2175 108),(R (R Z5760 u100 100) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3062 127),Z6988,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4240,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1388 u95 95),(R (R Z5113 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,Z6071,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7167,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,Z4448,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5309,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6335,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3528,Z7289,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z167 4),Z3773,Z7674,(R u4 Z167 4)⟩,⟨Z969,Z4797,Z969,Z969⟩,⟨Z2043,(R (R Z5527 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u120 (R u118 Z2888 118) 120),(R Z6891 u34 34),(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨Z383,(R (R Z4068 u26 26) u90 90),Z383,Z383⟩,⟨(R u118 Z1122 118),Z4965,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2223 108),(R Z5790 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3119 u128 128),Z7021,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u4 Z576 4),Z4290,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u96 Z1437 96),Z5186,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2381,Z6124,Z2381,Z2381⟩,⟨Z3351,Z7193,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),(R Z4574 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1789,(R Z5343 u102 102),Z1789,Z1789⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6411 u34 34),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3575,Z7367,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z7384,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4602 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),(R (R Z5373 u100 100) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2595 49),(R Z6455 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3800,Z7719,(R u1 Z207 1)⟩,⟨Z977,Z4809,Z977,Z977⟩,⟨(R Z2053 u56 56),(R (R (R Z5543 u26 26) u90 90) u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u49 Z2920 49),Z6900,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4088 u102 102),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1135,(R (R Z4971 u26 26) u90 90),Z1135,Z1135⟩,⟨(R u108 Z2271 108),(R Z5797 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3128 63),Z7033,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z603,Z4310,Z603,Z603⟩,⟨Z1452,(R Z5198 u100 100),Z1452,Z1452⟩,⟨Z2393,Z6139,Z2393,Z2393⟩,⟨Z3372,(R Z7204 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,Z7464,(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1893,Z5396,Z1893,Z1893⟩,⟨Z2655,(R Z6548 u34 34),Z2655,Z2655⟩⟩,⟨⟨Z261,Z3868,(R Z7750 u34 34),Z261⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4861 u100 100),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2112,(R (R Z5561 u26 26) u90 90),Z2112,Z2112⟩,⟨Z2986,(R Z6932 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1205 u56 56),Z5057,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2312,Z5824,Z2312,Z2312⟩,⟨Z3189,(R (R Z7085 u34 34) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4370 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1499 u95 95),(R (R Z5228 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,(R Z6196 u34 34),Z2454,Z2454⟩,⟨Z3439,Z7240,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R (R Z7527 u34 34) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4751,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1948 u54 54),(R (R Z5426 u26 26) u90 90),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6607,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3984,Z7820,(R Z295 u102 102)⟩,⟨Z1064,Z4890,Z1064,Z1064⟩,⟨Z2155,(R Z5611 u100 100),Z2155,Z2155⟩,⟨Z3018,(R Z6955 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z496,(R (R Z4198 u26 26) u90 90),Z496,Z496⟩,⟨Z1357,(R (R Z5088 u26 26) u90 90),Z1357,Z1357⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7131 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R (R Z4405 u26 26) u90 90),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5275 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6260,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,Z7268,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,(R Z7565 u88 88),(R u4 Z150 4)⟩,⟨Z941,Z4776,Z941,Z941⟩,⟨Z2027,(R (R Z5513 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z6664,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4032,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1093,Z4930,Z1093,Z1093⟩,⟨Z2180,(R Z5767 u100 100),Z2180,Z2180⟩,⟨Z3086,(R Z6994 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4258 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1394,(R Z5152 u100 100),Z1394,Z1394⟩,⟨Z2363,Z6085,Z2363,Z2363⟩,⟨(R u63 Z3267 63),Z7177,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,Z4484,Z719,Z719⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5327 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R (R Z6364 u34 34) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3539,(R (R Z7310 u34 34) u88 88),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R (R Z7401 u34 34) u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R Z4620 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1824,(R Z5380 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2610 49),(R Z6495 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R Z7733 u34 34),(R u65 Z225 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2065,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2065,Z2065⟩,⟨(R u113 Z2943 113),Z6905,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1167,(R (R Z4977 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u108 Z2278 108),(R Z5803 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3151 127),Z7044,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4315 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1471,Z5202,Z1471,Z1471⟩,⟨(R Z2398 u102 102),Z6148,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3378,(R Z7209 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7494 u88 88),(R u65 Z34 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4696,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1911,Z5407,Z1911,Z1911⟩,⟨(R Z2669 u56 56),(R Z6560 u34 34),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨Z268,Z3876,(R Z7756 u34 34),Z268⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4868 u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2121,(R (R Z5568 u26 26) u90 90),Z2121,Z2121⟩,⟨Z2992,Z6937,Z2992,Z2992⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨Z1235,(R Z5064 u102 102),Z1235,Z1235⟩,⟨Z2327,Z5830,Z2327,Z2327⟩,⟨(R Z3201 u54 54),(R Z7094 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z669,(R (R (R Z4381 u26 26) u90 90) u100 100),Z669,Z669⟩,⟨Z1520,(R (R Z5233 u26 26) u90 90),Z1520,Z1520⟩,⟨Z2478,Z6212,Z2478,Z2478⟩,⟨Z3455,Z7245,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3715,(R Z7535 u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,(R Z4758 u100 100),Z887,Z887⟩,⟨Z2001,(R Z5433 u100 100),Z2001,Z2001⟩,⟨(R u113 Z2738 113),Z6627,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z3993 u26 26) u90 90),Z7841,(R Z299 u102 102)⟩,⟨Z1074,Z4896,Z1074,Z1074⟩,⟨(R u108 Z2165 108),Z5694,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3045 127),Z6965,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4214 u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1369,(R (R Z5103 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2351,Z6043,Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z7144,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R Z4416 u26 26) u90 90),Z704,Z704⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5280 u102 102),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2528 113),Z6279,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,Z7274,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3761,Z7619,(R u4 Z159 4)⟩,⟨Z951,(R (R Z4785 u26 26) u90 90),Z951,Z951⟩,⟨Z2031,(R (R Z5517 u26 26) u90 90),Z2031,Z2031⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6699,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u4 Z359 4),Z4048,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u118 Z1109 118),(R (R Z4938 u26 26) u90 90),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2189,(R Z5774 u100 100),Z2189,Z2189⟩,⟨Z3101,(R Z7000 u34 34),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),Z4268,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z5159 u102 102),Z1414,Z1414⟩,⟨Z2367,Z6099,Z2367,Z2367⟩,⟨Z3320,Z7182,Z3320,Z3320⟩⟩,⟨⟨Z723,Z4512,Z723,Z723⟩,⟨(R Z1763 u102 102),(R (R Z5332 u26 26) u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2550 49),(R Z6375 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,Z7340,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7410 u88 88),(R u65 Z21 65)⟩,⟨Z758,Z4634,Z758,Z758⟩,⟨Z1871,(R Z5385 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2624 113),Z6531,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R Z7738 u34 34),(R u65 Z233 65)⟩,⟨(R u4 Z986 4),(R (R Z4821 u26 26) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6910,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4122,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5015 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5809 u102 102),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3162 127),Z7049,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4332 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,(R (R Z5208 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6160,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3413,Z7216,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R Z7509 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4733,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1919 u102 102),Z5417,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2680 120),Z6576,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z273,Z3881,(R Z7767 u34 34),Z273⟩,⟨Z1046,(R Z4875 u102 102),Z1046,Z1046⟩,⟨Z2131,(R (R Z5575 u26 26) u90 90),Z2131,Z2131⟩,⟨Z3005,Z6945,Z3005,Z3005⟩⟩,⟨⟨Z481,Z4174,Z481,Z481⟩,⟨Z1277,Z5072,Z1277,Z1277⟩,⟨Z2338,Z5843,Z2338,Z2338⟩,⟨(R u118 Z3211 118),Z7120,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z683,(R (R (R Z4388 u26 26) u90 90) u102 102),Z683,Z683⟩,⟨(R u96 Z1530 96),Z5243,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u108 Z2498 108),Z6224,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3462,(R Z7250 u34 34),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R Z7546 u88 88),(R u65 Z126 65)⟩,⟨(R Z912 u90 90),Z4767,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2009,(R Z5469 u100 100),Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6640,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4000,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1078,(R (R Z4907 u26 26) u90 90),Z1078,Z1078⟩,⟨Z2171,(R (R Z5756 u100 100) u102 102),Z2171,Z2171⟩,⟨(R u127 Z3056 127),(R Z6982 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4228,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1376,(R (R Z5109 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2355,(R Z6064 u34 34),Z2355,Z2355⟩,⟨(R u127 Z3253 127),Z7154,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z709,(R Z4436 u102 102),Z709,Z709⟩,⟨Z1659,Z5291,Z1659,Z1659⟩,⟨(R u113 Z2532 113),(R Z6311 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,Z7280,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3765,(R Z7648 u34 34),(R u4 Z164 4)⟩,⟨Z965,Z4791,Z965,Z965⟩,⟨Z2037,(R (R (R Z5523 u26 26) u90 90) u102 102),Z2037,Z2037⟩,⟨(R u127 Z2850 127),Z6884,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z369,Z4060,Z369,Z369⟩,⟨Z1119,Z4948,Z1119,Z1119⟩,⟨(R u108 Z2217 108),(R Z5779 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),Z7012,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z562,Z4282,Z562,Z562⟩,⟨(R u96 Z1427 96),Z5166,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2377,Z6112,Z2377,Z2377⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4564 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,(R (R Z5336 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u113 Z2571 113),(R Z6391 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3559,(R Z7358 u34 34),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7444 u34 34),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4658,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1879,Z5391,Z1879,Z1879⟩,⟨(R u113 Z2635 113),(R Z6540 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3860,(R Z7744 u34 34),Z244⟩,⟨Z998,(R Z4828 u100 100),Z998,Z998⟩,⟨Z2107,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2107,Z2107⟩,⟨Z2961,Z6916,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4133 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1185,(R Z5025 u102 102),Z1185,Z1185⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5817,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3166 127),Z7067,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4352,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u95 95),(R (R Z5223 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6175,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,Z7232,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R (R Z7522 u34 34) u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4741 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1926,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1926,Z1926⟩,⟨(R Z2697 u100 100),Z6599,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z284,Z3885,Z7804,Z284⟩,⟨Z1053,Z4883,Z1053,Z1053⟩,⟨Z2136,(R (R Z5580 u26 26) u90 90),Z2136,Z2136⟩,⟨(R Z3014 u90 90),(R (R Z6949 u34 34) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4190,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1285 u90 90),(R Z5078 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2342,Z5890,Z2342,Z2342⟩,⟨(R u118 Z3221 118),Z7125,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z691,(R (R Z4395 u26 26) u90 90),Z691,Z691⟩,⟨(R u96 Z1541 96),(R Z5269 u100 100),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u49 Z2511 49),Z6248,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,Z7259,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7553 u88 88),(R u65 Z130 65)⟩,⟨Z917,Z4771,Z917,Z917⟩,⟨Z2019,Z5484,Z2019,Z2019⟩,⟨(R u120 (R u118 Z2792 118) 120),Z6657,(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1084,(R (R Z4923 u26 26) u90 90),Z1084,Z1084⟩,⟨(R u108 Z2176 108),(R Z5761 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3063 127),Z6989,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4250,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1389 u95 95),(R (R Z5114 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2359,Z6072,Z2359,Z2359⟩,⟨(R u127 Z3258 127),Z7171,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,Z4452,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5313 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6336,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3530,Z7291,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R Z7689 u34 34),Z194⟩,⟨Z970,Z4798,Z970,Z970⟩,⟨Z2045,(R (R Z5528 u26 26) u90 90),Z2045,Z2045⟩,⟨(R u120 Z2891 120),Z6894,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z394,Z4072,Z394,Z394⟩,⟨(R Z1123 u88 88),(R (R Z4966 u26 26) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2224 108),(R Z5791 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,Z7023,Z3124,Z3124⟩⟩,⟨⟨(R u4 Z579 4),Z4292,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u96 Z1438 96),Z5193,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2384,Z6128,Z2384,Z2384⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R Z4576 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,Z5344,Z1791,Z1791⟩,⟨(R u113 Z2575 113),(R Z6412 u34 34),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,Z7370,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7392,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4604 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R Z5374 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2596 49),(R Z6456 u34 34),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3806,Z7727,(R u1 Z212 1)⟩,⟨(R u4 Z978 4),(R (R Z4813 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2054 u56 56),(R (R (R Z5544 u26 26) u90 90) u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u49 Z2921 49),Z6901,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4092,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1136,(R (R Z4972 u26 26) u90 90),Z1136,Z1136⟩,⟨(R u108 Z2272 108),(R Z5798 u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3137 63),Z7035,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4312,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1465,(R Z5199 u102 102),Z1465,Z1465⟩,⟨(R Z2395 u102 102),Z6140,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3373,(R (R Z7205 u34 34) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,Z7473,(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4678,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1894,Z5399,Z1894,Z1894⟩,⟨Z2661,(R Z6555 u34 34),Z2661,Z2661⟩⟩,⟨⟨Z262,Z3873,(R Z7751 u34 34),Z262⟩,⟨(R Z1018 u88 88),(R Z4864 u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2113,(R (R Z5562 u26 26) u90 90),Z2113,Z2113⟩,⟨(R Z2987 u26 26),Z6934,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4152 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5058,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2318,Z5826,Z2318,Z2318⟩,⟨Z3196,(R Z7088 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4372 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R Z5229 u26 26) u90 90),Z1500,Z1500⟩,⟨(R Z2475 u44 44),Z6200,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3449,Z7241,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3704,(R (R Z7528 u34 34) u88 88),(R u65 Z71 65)⟩,⟨Z864,Z4752,Z864,Z864⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z5427 u26 26) u90 90),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6616,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z296 u102 102),Z3986,Z7829,(R Z296 u102 102)⟩,⟨Z1070,Z4892,Z1070,Z1070⟩,⟨(R Z2159 u44 44),(R Z5613 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6956 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z498,(R (R Z4200 u26 26) u90 90),Z498,Z498⟩,⟨Z1363,(R Z5092 u100 100),Z1363,Z1363⟩,⟨Z2348,Z6035,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z7133 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,(R (R Z4407 u26 26) u90 90),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5276 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6264,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,Z7269,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3758,(R Z7578 u34 34),(R u4 Z152 4)⟩,⟨Z948,Z4780,Z948,Z948⟩,⟨Z2028,(R (R Z5514 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6671,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1100 u54 54),Z4932,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2181,(R Z5768 u100 100),Z2181,Z2181⟩,⟨(R Z3094 u44 44),(R Z6995 u34 34),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4260 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1402,(R Z5153 u100 100),Z1402,Z1402⟩,⟨Z2364,Z6088,Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R Z7178 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z4492,Z720,Z720⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5328 u26 26) u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,(R Z6367 u88 88),Z2541,Z2541⟩,⟨Z3542,(R Z7311 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7404 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4624,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1825 4),(R Z5381 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2621 113),(R Z6496 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R Z7734 u34 34),(R u65 Z226 65)⟩,⟨Z983,(R (R Z4818 u26 26) u90 90),Z983,Z983⟩,⟨(R u120 Z2066 120),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u113 Z2946 113),Z6906,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1168,(R (R Z4978 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 Z2280 108),(R Z5805 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3152 127),Z7045,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R Z4316 u26 26) u90 90),Z618,Z618⟩,⟨Z1478,Z5203,Z1478,Z1478⟩,⟨(R Z2399 u102 102),Z6155,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3380,(R Z7211 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7497 u88 88),Z35⟩,⟨(R u79 Z791 79),Z4708,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1912,Z5408,Z1912,Z1912⟩,⟨(R Z2670 u56 56),(R Z6567 u34 34),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z270,Z3878,(R Z7758 u34 34),Z270⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4869 u102 102),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2125,(R (R Z5570 u26 26) u90 90),Z2125,Z2125⟩,⟨Z2994,Z6939,Z2994,Z2994⟩⟩,⟨⟨Z460,Z4168,Z460,Z460⟩,⟨(R Z1259 u26 26),Z5066,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,Z5831,Z2329,Z2329⟩,⟨(R Z3203 u54 54),Z7117,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z671,(R (R (R Z4382 u26 26) u90 90) u100 100),Z671,Z671⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5234 u26 26) u90 90),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R Z2479 u44 44),Z6219,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3456,Z7247,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R Z7539 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z888 u26 26),(R Z4759 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2002,(R (R Z5464 u100 100) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2739 113),Z6631,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,(R (R Z3994 u26 26) u90 90),Z7850,Z300⟩,⟨Z1075,Z4899,Z1075,Z1075⟩,⟨(R u108 Z2166 108),(R (R Z5753 u100 100) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3049 127),(R Z6972 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z507,(R Z4216 u100 100),Z507,Z507⟩,⟨Z1370,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1370,Z1370⟩,⟨Z2352,(R Z6047 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z7146,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,(R (R Z4418 u26 26) u90 90),Z705,Z705⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5281 u102 102),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u113 Z2529 113),Z6280,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3501,Z7275,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3762,Z7640,(R u4 Z160 4)⟩,⟨Z952,Z4786,Z952,Z952⟩,⟨Z2032,(R (R Z5519 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u127 Z2846 127),Z6700,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u4 Z365 4),Z4052,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1110,(R Z4942 u100 100),Z1110,Z1110⟩,⟨Z2204,(R Z5775 u100 100),Z2204,Z2204⟩,⟨(R u108 Z3105 108),Z7005,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4274 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1418 u26 26),(R Z5160 u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2368,Z6103,Z2368,Z2368⟩,⟨Z3321,Z7184,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4556 u100 100) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R (R Z5333 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6379 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3550,Z7350,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7413 u34 34),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4636,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,(R Z5386 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2632 113),(R Z6535 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z7740 u34 34),(R u65 Z237 65)⟩,⟨(R u4 Z987 4),(R (R Z4822 u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2084,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6911,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5021 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5810 u102 102),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u127 Z3163 127),Z7050,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4336 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1483,(R Z5212 u100 100),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6165,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,Z7221,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R (R Z7512 u34 34) u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4734,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z5418 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2684 120),Z6580,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z275,Z3882,Z7769,Z275⟩,⟨Z1048,Z4876,Z1048,Z1048⟩,⟨Z2133,(R (R Z5576 u26 26) u90 90),Z2133,Z2133⟩,⟨Z3008,(R Z6946 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R Z482 u26 26),Z4176,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1280,Z5073,Z1280,Z1280⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨(R u118 Z3212 118),Z7121,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z688,(R (R Z4390 u26 26) u90 90),Z688,Z688⟩,⟨Z1534,(R Z5248 u100 100),Z1534,Z1534⟩,⟨(R Z2504 u128 128),Z6231,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3463,(R Z7253 u34 34),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R Z7548 u88 88),(R u65 Z127 65)⟩,⟨Z913,Z4768,Z913,Z913⟩,⟨Z2010,(R Z5471 u100 100),Z2010,Z2010⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6643,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4004,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1079,(R Z4911 u100 100),Z1079,Z1079⟩,⟨(R u108 Z2173 108),(R (R Z5757 u100 100) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3057 127),Z6983,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z511 u90 90),Z4232,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1382,(R (R Z5110 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2356,Z6067,Z2356,Z2356⟩,⟨(R u127 Z3254 127),Z7157,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z711,Z4440,Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5299,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6312 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3519,Z7282,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3767,(R Z7649 u34 34),(R u4 Z165 4)⟩,⟨Z966,Z4792,Z966,Z966⟩,⟨Z2039,(R (R Z5524 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u127 Z2852 127),(R Z6887 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u4 Z372 4),Z4064,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u118 Z1120 118),Z4950,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u108 Z2218 108),(R Z5781 u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),Z7016,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z565,Z4284,Z565,Z565⟩,⟨Z1428,Z5167,Z1428,Z1428⟩,⟨Z2378,(R Z6115 u88 88),Z2378,Z2378⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R Z4568 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,(R (R Z5338 u26 26) u90 90),Z1787,Z1787⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6392 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3561,(R Z7359 u34 34),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7446 u34 34),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),Z4660,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z5392,Z1886,Z1886⟩,⟨(R u113 Z2636 113),(R Z6543 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3861,(R Z7745 u34 34),Z247⟩,⟨Z1000,Z4845,Z1000,Z1000⟩,⟨Z2108,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2108,Z2108⟩,⟨Z2965,Z6917,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4134 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1188,(R Z5028 u102 102),Z1188,Z1188⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5818,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3175,(R Z7068 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),Z4354,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u95 95),(R (R (R Z5225 u26 26) u90 90) u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6179 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,Z7235,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3697,(R (R Z7523 u34 34) u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4742 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1928,(R (R Z5423 u26 26) u90 90),Z1928,Z1928⟩,⟨Z2700,Z6600,Z2700,Z2700⟩⟩,⟨⟨Z285,Z3886,Z7805,Z285⟩,⟨Z1057,Z4884,Z1057,Z1057⟩,⟨Z2142,(R (R Z5582 u26 26) u90 90),Z2142,Z2142⟩,⟨(R Z3015 u90 90),(R Z6951 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z486,Z4191,Z486,Z486⟩,⟨(R Z1286 u90 90),Z5083,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2343,(R Z5914 u34 34),Z2343,Z2343⟩,⟨Z3222,(R Z7128 u34 34),Z3222,Z3222⟩⟩,⟨⟨Z692,(R (R Z4396 u26 26) u90 90),Z692,Z692⟩,⟨(R u96 Z1542 96),(R Z5271 u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2514 49),Z6252,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,Z7261,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3739,(R Z7554 u88 88),(R Z139 u68 68)⟩,⟨Z922,Z4772,Z922,Z922⟩,⟨Z2022,(R (R Z5509 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u120 (R u118 Z2794 118) 120),Z6659,(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4022,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1087,(R Z4927 u100 100),Z1087,Z1087⟩,⟨(R u108 Z2177 108),(R Z5762 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3068,Z6991,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),Z4252,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1390 u95 95),(R (R Z5148 u100 100) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2360,Z6075,Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z7173,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z716,Z4456,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5317 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6347,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3533,(R Z7293 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3793,(R Z7690 u34 34),(R u1 Z199 1)⟩,⟨Z971,(R (R Z4799 u26 26) u90 90),Z971,Z971⟩,⟨Z2048,(R (R Z5530 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6895,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4076,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1129,(R (R Z4967 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2225 108),(R Z5792 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3125 63),Z7024,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4296,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1439 96),(R (R Z5194 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2386,(R Z6131 u34 34),Z2386,Z2386⟩,⟨Z3355,Z7199,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R Z4592 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5348,Z1808,Z1808⟩,⟨(R u113 Z2576 113),Z6416,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3579,Z7379,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7396,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4606 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R Z5377 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),Z6460,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,Z7729,(R u1 Z213 1)⟩,⟨(R u4 Z980 4),(R (R Z4814 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u56 56),(R (R (R Z5545 u26 26) u90 90) u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u49 Z2932 49),Z6902,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,⟨Z1154,(R (R Z4973 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u108 Z2274 108),(R Z5801 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3139 63),(R Z7039 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4313 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1468,Z5200,Z1468,Z1468⟩,⟨(R Z2396 u102 102),Z6143,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3375,(R Z7206 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7485,(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z4680,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1896,Z5402,Z1896,Z1896⟩,⟨Z2667,(R Z6556 u34 34),Z2667,Z2667⟩⟩,⟨⟨Z263,Z3874,(R Z7753 u34 34),Z263⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4866 u100 100),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2115,(R (R Z5564 u26 26) u90 90),Z2115,Z2115⟩,⟨(R Z2989 u26 26),Z6935,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4156 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5059 u26 26) u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2319,Z5827,Z2319,Z2319⟩,⟨(R Z3198 u54 54),(R Z7089 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4374 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R (R Z5230 u26 26) u90 90),Z1508,Z1508⟩,⟨(R Z2476 u44 44),Z6203,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3451,Z7242,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3706,(R (R Z7530 u34 34) u88 88),(R Z87 u68 68)⟩,⟨(R Z885 u26 26),Z4753,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,(R (R Z5429 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6619,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3988,Z7837,(R Z297 u102 102)⟩,⟨Z1071,Z4893,Z1071,Z1071⟩,⟨(R u108 Z2163 108),(R Z5615 u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3025 63),(R Z6958 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z500,Z4204,Z500,Z500⟩,⟨Z1364,(R Z5093 u102 102),Z1364,Z1364⟩,⟨Z2349,Z6036,Z2349,Z2349⟩,⟨(R u63 Z3234 63),(R Z7134 u34 34),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R (R Z4408 u26 26) u90 90),Z702,Z702⟩,⟨(R u96 Z1644 96),(R Z5277 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2526 113),Z6268,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,Z7271,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3759,(R Z7590 u34 34),(R u4 Z156 4)⟩,⟨Z949,Z4782,Z949,Z949⟩,⟨Z2029,(R (R Z5515 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6691,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z349,Z4035,Z349,Z349⟩,⟨(R Z1101 u54 54),Z4935,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2182,(R Z5769 u100 100),Z2182,Z2182⟩,⟨(R Z3096 u44 44),(R Z6997 u34 34),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4262,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1403,(R Z5156 u100 100),Z1403,Z1403⟩,⟨Z2365,Z6091,Z2365,Z2365⟩,⟨Z3317,Z7179,Z3317,Z3317⟩⟩,⟨⟨Z721,Z4496,Z721,Z721⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5330 u26 26) u90 90) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),(R Z6371 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3545,(R Z7313 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7405 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4628,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1828 4),(R Z5382 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2622 113),Z6500,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R Z7735 u34 34),(R u65 Z227 65)⟩,⟨(R u4 Z984 4),(R (R Z4819 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u120 Z2076 120),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2947 113),(R Z6907 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4108,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1174,(R Z4981 u100 100),Z1174,Z1174⟩,⟨(R u108 Z2281 108),(R Z5806 u102 102),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3153 127),Z7046,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4320,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1480,Z5204,Z1480,Z1480⟩,⟨(R Z2400 u102 102),Z6156,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3395,(R Z7212 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,(R (R Z7502 u34 34) u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4718,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1913,Z5411,Z1913,Z1913⟩,⟨Z2671,(R Z6568 u34 34),Z2671,Z2671⟩⟩,⟨⟨Z271,Z3879,(R Z7763 u34 34),Z271⟩,⟨Z1023,(R Z4871 u102 102),Z1023,Z1023⟩,⟨Z2128,(R (R Z5571 u26 26) u90 90),Z2128,Z2128⟩,⟨Z2997,Z6940,Z2997,Z2997⟩⟩,⟨⟨Z472,Z4169,Z472,Z472⟩,⟨(R Z1260 u26 26),Z5068,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,Z5834,Z2330,Z2330⟩,⟨(R u118 Z3208 118),(R Z7118 u34 34),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z676,(R (R (R Z4383 u26 26) u90 90) u100 100),Z676,Z676⟩,⟨(R u96 Z1528 96),(R Z5237 u100 100),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u108 Z2491 108),Z6220,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3458,(R Z7248 u34 34),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R Z7540 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z889 u26 26),Z4762,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2004,(R Z5465 u100 100),Z2004,Z2004⟩,⟨(R u113 Z2743 113),Z6637,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3995 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1076,Z4900,Z1076,Z1076⟩,⟨Z2167,(R (R Z5754 u100 100) u102 102),Z2167,Z2167⟩,⟨(R u127 Z3050 127),Z6975,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4220 u102 102),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1371,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1371,Z1371⟩,⟨Z2353,Z6056,Z2353,Z2353⟩,⟨(R u63 Z3242 63),Z7151,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z707,(R (R Z4420 u26 26) u90 90),Z707,Z707⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5284 u102 102),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2530 113),Z6291,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,Z7277,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3763,(R Z7643 u34 34),(R u4 Z161 4)⟩,⟨Z960,(R Z4789 u100 100),Z960,Z960⟩,⟨Z2034,(R (R Z5520 u26 26) u90 90),Z2034,Z2034⟩,⟨(R u127 Z2847 127),Z6707,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u4 Z366 4),Z4056,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u118 Z1111 118),Z4944,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R Z2212 u44 44),(R Z5777 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3106,Z7009,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),(R Z4276 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1425 96),(R Z5161 u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2370,Z6104,Z2370,Z2370⟩,⟨Z3323,Z7185,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),(R Z4560 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R (R Z5334 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2569 113),(R Z6387 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3551,(R Z7353 u34 34),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R Z7424 u34 34),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1874,(R Z5389 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2633 113),(R Z6536 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,(R Z7741 u34 34),(R u65 Z238 65)⟩,⟨(R u4 Z989 4),(R (R Z4824 u26 26) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2104,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6913,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5023 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2291 108),(R Z5813 u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3164 127),Z7052,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4340,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,Z5218,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6167,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,Z7227,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7515 u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4735,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z5419 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2686 120),Z6588,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z276,Z3883,Z7778,Z276⟩,⟨Z1051,Z4877,Z1051,Z1051⟩,⟨Z2134,(R (R Z5577 u26 26) u90 90),Z2134,Z2134⟩,⟨Z3012,(R Z6947 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R Z483 u26 26),Z4188,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1282 u90 90),(R (R Z5074 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2340,Z5855,Z2340,Z2340⟩,⟨Z3213,Z7122,Z3213,Z3213⟩⟩,⟨⟨Z689,(R (R Z4392 u26 26) u90 90),Z689,Z689⟩,⟨Z1536,(R Z5249 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6232,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3464,(R Z7254 u34 34),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R Z7549 u88 88),(R u65 Z128 65)⟩,⟨(R Z914 u90 90),Z4769,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2015,(R Z5472 u100 100),Z2015,Z2015⟩,⟨(R u120 (R u118 Z2783 118) 120),Z6644,(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4012 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1081,(R Z4912 u102 102),Z1081,Z1081⟩,⟨(R u108 Z2174 108),(R (R Z5759 u100 100) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3061 127),Z6986,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4238,Z512,Z512⟩,⟨Z1387,(R (R Z5111 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2357,Z6068,Z2357,Z2357⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z713,Z4442,Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5303,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6320,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,Z7287,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u4 Z166 4),Z3771,Z7669,(R u4 Z166 4)⟩,⟨Z967,Z4795,Z967,Z967⟩,⟨Z2041,(R (R Z5526 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6890,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨Z377,(R (R Z4066 u26 26) u90 90),Z377,Z377⟩,⟨(R u118 Z1121 118),(R (R Z4952 u26 26) u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 Z2219 108),(R Z5785 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3117 108),Z7018,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u4 Z567 4),Z4288,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1429,Z5179,Z1429,Z1429⟩,⟨Z2380,(R Z6116 u88 88),Z2380,Z2380⟩,⟨Z3328,(R Z7192 u34 34),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z734 15),(R Z4572 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1788,(R (R Z5339 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6399 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3572,(R Z7361 u34 34),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R Z7450 u34 34),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),Z4666,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1887,Z5393,Z1887,Z1887⟩,⟨Z2645,(R Z6544 u34 34),Z2645,Z2645⟩⟩,⟨⟨Z251,Z3863,(R Z7747 u34 34),Z251⟩,⟨Z1005,(R (R Z4859 u100 100) u102 102),Z1005,Z1005⟩,⟨Z2109,(R (R Z5559 u26 26) u90 90),Z2109,Z2109⟩,⟨Z2976,Z6926,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4135 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1194,Z5030,Z1194,Z1194⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨Z3177,Z7081,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4356,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u95 95),(R (R (R Z5226 u26 26) u90 90) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6191,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R Z7238 u34 34),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,(R (R Z7524 u34 34) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4745,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R (R Z5424 u26 26) u90 90),Z1933,Z1933⟩,⟨(R u49 Z2719 49),Z6603,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z287,Z3976,Z7816,Z287⟩,⟨Z1058,Z4885,Z1058,Z1058⟩,⟨Z2143,(R (R Z5583 u26 26) u90 90),Z2143,Z2143⟩,⟨(R Z3016 u90 90),(R Z6952 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z489,Z4192,Z489,Z489⟩,⟨Z1341,Z5084,Z1341,Z1341⟩,⟨Z2344,Z5918,Z2344,Z2344⟩,⟨(R u118 Z3223 118),(R Z7129 u34 34),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z693,(R (R Z4400 u26 26) u90 90),Z693,Z693⟩,⟨(R Z1551 u90 90),(R Z5272 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2515 49),(R Z6255 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,Z7265,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3741,(R Z7561 u88 88),(R u4 Z146 4)⟩,⟨Z935,(R Z4774 u100 100),Z935,Z935⟩,⟨Z2024,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2024,Z2024⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6660,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4024,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1088,(R Z4928 u102 102),Z1088,Z1088⟩,⟨(R u108 Z2178 108),(R Z5763 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,(R Z6992 u34 34),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4254,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1392 u95 95),(R Z5149 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2361,Z6076,Z2361,Z2361⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7174 u88 88),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z717,Z4468,Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5320,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6356 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R Z7693 u34 34),(R u1 Z200 1)⟩,⟨(R u4 Z973 4),(R Z4803 u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2051 u56 56),(R (R Z5531 u26 26) u90 90),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6897,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4084 u100 100),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1130,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1130,Z1130⟩,⟨Z2241,(R Z5795 u102 102),Z2241,Z2241⟩,⟨(R u63 Z3126 63),Z7026,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z594,Z4298,Z594,Z594⟩,⟨(R Z1444 u90 90),Z5195,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2387,(R Z6132 u34 34),Z2387,Z2387⟩,⟨Z3357,Z7201,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R Z4596 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z5351,Z1809,Z1809⟩,⟨(R u113 Z2577 113),Z6428,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3585,Z7380,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31535 ok31535)
