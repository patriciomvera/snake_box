import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 9002776810074652622884) (lf 57349)) (node (lf 85837127663781805736280076) (lf 702645110390882328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 1004406080123928584) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 990902975072010314) (lf 1892515) (lf 1892515))) (node (node (lf 22541666230281) (lf 3440955) (lf 7748515307749944885286) (lf 22541666230281)) (node (lf 417827) (lf 9298167905236374257692) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 860278798225293332) (lf 1663051) (lf 1663051)) (node (lf 200118431989860) (lf 6125057697579801018376) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 9731956875) (lf 3342691) (lf 1062950674377801784) (lf 9731956875)) (node (lf 10994736874783047434250) (lf 138550679928886) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 1004406082137194534) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 6936642381429482881036) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 83572547584016) (lf 990907373722501202) (lf 3691192343)) (node (lf 135802102669491) (lf 1117005965339295822) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1004423675531460664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 7231871355800711905300) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597575) (lf 3326229) (lf 846766896878944292) (lf 1597575)) (node (lf 8117414157133615890572) (lf 8265006119719660945432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362575929) (lf 1004423672310235144) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 12818645072) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268844169) (lf 3162439) (lf 6936804527508742930474) (lf 10268844169)) (node (lf 88859811120685952419553314) (lf 8264961092519480180776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832722117) (lf 990873288258060308) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 8707610875103090622472) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 3277173) (lf 1062952873400860732) (lf 44531361882121)) (node (lf 15906349221) (lf 123159127523406) (lf 15906349221) (lf 15906349221)) (node (lf 64327135158293) (lf 122606687420454) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 747674510937079820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338296188949) (lf 1080949682139791376) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953443865) (lf 131956025802836) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305051) (lf 1062972120223285308) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 7748461254658811691028) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 909817290051633188) (lf 11074084997)) (node (lf 1826971) (lf 7084306414808068325404) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 860280996711710732) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 120953259155548) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3293521) (lf 828760193340211250) (lf 11476770955)) (node (lf 1384489) (lf 1080987067146305576) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 882810541331480612) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 9002839845076273135624) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3408255) (lf 107759119499332) (lf 5570453523)) (node (lf 1071961176664260774) (lf 138553498501216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650899) (lf 93464864358442) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 882782499758440460) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393365) (lf 9664364560) (lf 12416393365) (lf 12416393365)) (node (lf 136901614182553) (lf 9298167939321234718810) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843423) (lf 107759119622212) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 8117450179329202356244) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 1098968476817358884) (lf 4764917767)) (node (lf 6509830161) (lf 1080969474154692636) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 76972189941772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960491) (lf 6936606350433440595976) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155211) (lf 3244381) (lf 8117450199120411656248) (lf 1155211)) (node (lf 57727112224777) (lf 1080969475362652206) (lf 57727112224777) (lf 57727112224777)) (node (lf 184724396580942) (lf 1004423674189283364) (lf 184724396580942) (lf 184724396580942)) (node (lf 66528306159701) (lf 909801896888844296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182728842672787832836) (lf 1966275) (lf 1062958370958999622) (lf 10182728842672787832836)) (node (lf 133602945163411) (lf 7896134310629814681664) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 97862910869554) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 1098955282677825548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 981863889644453904) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 1004379691844468744) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 990900782491205702) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 9003001981259928535060) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548869) (lf 3326217) (lf 7231952429390097743908) (lf 548869)) (node (lf 121506572230805) (lf 1080956279746527256) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 891817738707189768) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 122609103339594) (lf 1990819) (lf 1990819))) (node (node (lf 9740061028098951421958) (lf 3375425) (lf 891803991053746214) (lf 9740061028098951421958)) (node (lf 1466531) (lf 100066832859176) (lf 1466531) (lf 1466531)) (node (lf 58829979607051) (lf 1004403881905946644) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175177963) (lf 8117306057544056471560) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 3309929) (lf 7748515319844572790844) (lf 11745222795)) (node (lf 15772016811) (lf 16107651130) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 1004411579695415334) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 8117234002149041668108) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 8043465042451602014224) (lf 1098999263142936668) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 1080981572138221646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1062972119954849848) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 9002758786880050085908) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3522841) (lf 882795692287361060) (lf 872488965)) (node (lf 221199) (lf 8043708241229526974488) (lf 221199) (lf 221199)) (node (lf 106115557171361) (lf 1062954524547579912) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 129749620613200) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3293511) (lf 7231970447087142141994) (lf 1138699)) (node (lf 96218610196615) (lf 864783493069537320) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722061) (lf 1062930883168428052) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 765686710423339016) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 3375481) (lf 9003002003250161090620) (lf 5436088337)) (node (lf 129754989936804) (lf 14630469716) (lf 129754989936804) (lf 129754989936804)) (node (lf 64327135043605) (lf 1099000915765919782) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 7231952416195958210572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598984) (lf 756683907872915472) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11511056563710617518104) (lf 1117015860944044116) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14832853149) (lf 1004411581708681284) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 9002839851673342902292) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 990882084149657636) (lf 13221601413)) (node (lf 1564815) (lf 9297915703657241051164) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 1004403881369075724) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1099000919389798492) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476885643) (lf 3277139) (lf 1062947375842721842) (lf 11476885643)) (node (lf 57727112241189) (lf 100067235512366) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 1004411579561197604) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 846751502105542664) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 927820693310300176) (lf 945863680867319876) (lf 14161191059)) (node (lf 3154452497) (lf 1080969475899523126) (lf 3154452497) (lf 3154452497)) (node (lf 1843415) (lf 1004423674591936554) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 9002902897670079692812) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 16107307024) (lf 12416393353) (lf 12416393353)) (node (lf 1116994424628641944) (lf 122604942254092) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843297) (lf 1062972120760156228) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 8117459186528457113620) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 801731998506172454) (lf 10134560903)) (node (lf 12953329821) (lf 1080977170736201756) (lf 12953329821) (lf 12953329821)) (node (lf 14430101703) (lf 990868890211549196) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 630578721601978376) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187981) (lf 3375457) (lf 891813886658396216) (lf 1187981)) (node (lf 57728185999369) (lf 1080983769014026286) (lf 57728185999369) (lf 57728185999369)) (node (lf 184724396580880) (lf 122606553202724) (lf 184724396580880) (lf 184724396580880)) (node (lf 112434676557187077582389332) (lf 1062924286098538504) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 119852807913507) (lf 1062960569982255178) (lf 10182981046450943836164)) (node (lf 1089971177395601554) (lf 8043744292016778559552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 105015306682418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 6936714443421567451156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1134986279256752144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1004392885984198664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843811) (lf 108858631249990) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 6936723459416915230756) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 8117396144929766834212) (lf 155659)) (node (lf 103914386137229) (lf 105563317338136) (lf 103914386137229) (lf 103914386137229)) (node (lf 516155) (lf 909801897895477256) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1098989367538212938) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3522881) (lf 91266445082662) (lf 92919001325703)) (node (lf 10773348921001831055364) (lf 11274977320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 891794096455729172) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 6272640657369000624136) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892968591) (lf 3244397) (lf 891816085681651772) (lf 13892968591)) (node (lf 8633913991695749628042) (lf 119859653066816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 91265841102886) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 6936714439023520940044) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 6198808649475800924176) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 1080983771161509966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 1004411581171810364) (lf 68725987057749) (lf 68725987057749)) (node (lf 9335178535360133824700) (lf 765693305882492948) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 8707745998485074772004) (lf 1409392645)) (node (lf 1319067) (lf 1134990677303263256) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 1099000913752653832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 990907373118521426) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3244363) (lf 882798990822244394) (lf 5033271307)) (node (lf 127004935774343) (lf 8043708250025619996712) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906414733) (lf 860278799299035172) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 7231952413996934955016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 3539321) (lf 8117459212916736180292) (lf 79724123619464)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 882810541734133802) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 9002839847275296391180) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715094462601) (lf 1080956279209656336) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 1080983771698380886) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218653) (lf 107764957970500) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 846758099175309332) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 8117513238520078680100) (lf 7231862348606289805445)) (node (lf 2214830105) (lf 105563585773596) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 1004410478438940684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 134153237332072) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155085) (lf 3424599) (lf 846777890384609336) (lf 1155085)) (node (lf 31338833174537) (lf 11677630510) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717199) (lf 90165322702884) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 9002857859474782650376) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 11275624488) (lf 9003002007648207601732) (lf 14161240211)) (node (lf 167128854757392) (lf 8043645209526441345082) (lf 167128854757392) (lf 167128854757392)) (node (lf 2040033) (lf 1062972119015325738) (lf 2040033) (lf 2040033)) (node (lf 16846119099) (lf 990868890010124300) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 8265006115321614434320) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487963) (lf 122608834625599) (lf 33539064487963) (lf 33539064487963)) (node (lf 12986944728738600452128) (lf 909835989198389318) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050873) (lf 990873288056635412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 828753597881057318) (lf 13355835527)) (node (lf 15100813465) (lf 131951865004060) (lf 15100813465) (lf 15100813465)) (node (lf 14430036103) (lf 122604942589964) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 6789068426640514777096) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286285) (lf 3490145) (lf 990893079265935416) (lf 1286285)) (node (lf 101716168319113) (lf 102266795671606) (lf 101716168319113) (lf 101716168319113)) (node (lf 63228026200147) (lf 1099000915631702052) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028083) (lf 9002956938666584981512) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702645114753925252) (lf 138546787287075) (lf 1062964968028782672) (lf 702645114753925252)) (node (lf 31339772796967) (lf 9298167925027583557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1099000916571226162) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 738671708118220820) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237069845) (lf 1080983767000760336) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 860280996443275272) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 747687703466000420) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 7305757420083579682852) (lf 1204357)) (node (lf 8117288054694580748428) (lf 123155503644696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 122604673957896) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 122609640030288) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731907717) (lf 3227973) (lf 9002956955159259398182) (lf 9731907717)) (node (lf 15369314469) (lf 16107503656) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 105013293219860) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 747672310303211528) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973577) (lf 3285391) (lf 8117477222917199183932) (lf 1140973577)) (node (lf 12684976269) (lf 138551351017536) (lf 12684976269) (lf 12684976269)) (node (lf 64327672045651) (lf 990896932522786854) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 738667311682322444) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 702640712344371216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 981902372551442516) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861204) (lf 122608163618876) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 7231952420594004721684) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 7748524313849688014884) (lf 4630683653)) (node (lf 1826977) (lf 9298140881439586730008) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 860277698176778252) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1062964968028889170) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033385995) (lf 3178833) (lf 990885382684540970) (lf 5033385995)) (node (lf 8486322024707362447522) (lf 1116985074618368040) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129755929673868) (lf 1004400584444756004) (lf 129755929673868) (lf 129755929673868)) (node (lf 17181843694) (lf 7748461248061741924360) (lf 17181843694) (lf 17181843694))) (node (node (lf 1204243) (lf 3416479) (lf 909834883848290372) (lf 1204243)) (node (lf 131403384971431) (lf 123159932829786) (lf 131403384971431) (lf 131403384971431)) (node (lf 12617996332616565440534) (lf 1004411579963850794) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615707) (lf 7305793435686459179020) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349909) (lf 100065222246416) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297241) (lf 9150593984532266614870) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 1004418178778546244) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 9002857866071852417044) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 990882084955062308) (lf 2617319431)) (node (lf 2214797329) (lf 138548935098396) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 909832137485139980) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 5460866824533992112136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094170578948) (lf 3391835) (lf 7305793459875714990136) (lf 1206980094170578948)) (node (lf 2751766537) (lf 1080963977804431406) (lf 2751766537) (lf 2751766537)) (node (lf 1071978770998050958) (lf 945860936114782244) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 882780300735184904) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 14630469667) (lf 909835981749305414) (lf 15944596496403)) (node (lf 11289920813158002606098) (lf 1080977172749467706) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1004410480989077554) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 8117513225325939146764) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361547) (lf 8043708236831480463376) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 14966128703) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 108858027147334) (lf 17248821469) (lf 17248821469)) (node (lf 17249018097) (lf 945837292588253204) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 846767996390572070) (lf 7305658333200028598407)) (node (lf 8265006124671490523280) (lf 8265123215508996046876) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13356277897) (lf 1098955282677751820) (lf 13356277897) (lf 13356277897)) (node (lf 9224444023324234301610) (lf 7748299118475156291592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239499) (lf 3195235) (lf 8117513249515194957880) (lf 3154239499)) (node (lf 828755251310133384) (lf 119858981978166) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 63228026183699) (lf 1004400584578973734) (lf 63228026183699) (lf 63228026183699)) (node (lf 138555110105330) (lf 1098953083654569992) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 1135026961187029027) (lf 1098999263142838352) (lf 85771907383428)) (node (lf 93696104730989123407855654) (lf 963883575726997582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1004413779926663224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 8707601874500905631764) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 1117024658647875600) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559227) (lf 1004400582565707784) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 111057050402890) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 7231889378995314442276) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 801730898994544676) (lf 90117)) (node (lf 85837127663781805736230924) (lf 8264843990133075312664) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 882810539452432392) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 1004423676739420234) (lf 1990891) (lf 1990891))) (node (node (lf 9739988966106397196292) (lf 3506491) (lf 8117450189224807006246) (lf 9739988966106397196292)) (node (lf 1351843) (lf 1135039057962696732) (lf 1351843) (lf 1351843)) (node (lf 58829979639883) (lf 1004393986301149204) (lf 58829979639883) (lf 58829979639883)) (node (lf 200119438647402) (lf 6789140484234552836104) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 9731956871) (lf 3178857) (lf 1098979471933636664) (lf 9731956871)) (node (lf 10994736881380117200906) (lf 105565599039546) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 882810541465698342) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 7084234350616960499728) (lf 9003002015344788996178) (lf 5838675991)) (node (lf 101717107859607) (lf 1135020364117213262) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 105015709335608) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 747678907372978196) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3375385) (lf 8707709969688055742500) (lf 1204363)) (node (lf 270359) (lf 1080969473886257176) (lf 270359) (lf 270359)) (node (lf 4362575905) (lf 105012488110088) (lf 4362575905) (lf 4362575905)) (node (lf 16443613413) (lf 6980100176) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342585993) (lf 3211591) (lf 7231952432688632627242) (lf 11342585993)) (node (lf 88859811084653856798556166) (lf 7084387486198430908456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463941) (lf 1004423673115541524) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 9002758780282980319240) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 3309941) (lf 1098981670956695612) (lf 5435957261)) (node (lf 15906152589) (lf 16107814990) (lf 15906152589) (lf 15906152589)) (node (lf 64327672045637) (lf 1062954526560845862) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621024313) (lf 765688907835981836) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31337759285257) (lf 92368640737296) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 1117012562409111636) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 1099000917242314812) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 8117396136133673811988) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 909817291662245924) (lf 13221568645)) (node (lf 1237135) (lf 756690504942682140) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 1004396184787566604) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 122610311299164) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3162451) (lf 945853783786258482) (lf 13624254603)) (node (lf 2751782949) (lf 9298167911833444024360) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139655) (lf 882795693293994020) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 7231970428395444469768) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 3441023) (lf 1062957271447371844) (lf 10134659219)) (node (lf 1071961176664260750) (lf 16644964472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650887) (lf 122606955659306) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 9002893890470824935436) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349897) (lf 117657408552976) (lf 101715631349897) (lf 101715631349897)) (node (lf 864792845495894168) (lf 1135039062123446362) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827035) (lf 122608700686404) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 882786897804951572) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 9003074047650059616292) (lf 4765048839)) (node (lf 6510092321) (lf 7896134290838605381660) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 122604942393356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266891) (lf 7231754255613330292744) (lf 8255266891) (lf 8255266891))) (node (node (lf 86321394720901) (lf 3277149) (lf 882806689014251576) (lf 86321394720901)) (node (lf 3825541129) (lf 1080977171944161326) (lf 3825541129) (lf 3825541129)) (node (lf 1513262256791076880) (lf 90166933315620) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727329415253) (lf 945830694042075144) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980732527781374738436) (lf 131954281570368) (lf 1098987168514834502) (lf 83418980732527781374738436)) (node (lf 133603213598867) (lf 1080977173152120896) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 122607492530226) (lf 67626072694859) (lf 67626072694859)) (node (lf 68726792364093) (lf 6125057704176870785044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 1008885487811330064) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 666607518017028104) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 990900776048754758) (lf 876647) (lf 876647)) (node (lf 9482761497348356702400) (lf 1098959680724336660) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 7305739405685070168100) (lf 90119)) (node (lf 88521223348365) (lf 1080959578281459736) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 891787499385962504) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 1062960575552520266) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061028098951421956) (lf 3408193) (lf 8117459196424061763622) (lf 9740061028098951421956)) (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 1004406080929234964) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941739) (lf 738665112659066888) (lf 1941739) (lf 1941739))) (node (node (lf 13892706443) (lf 3342697) (lf 8117450201319434911804) (lf 13892706443)) (node (lf 12550758539) (lf 138550948364346) (lf 12550758539) (lf 12550758539)) (node (lf 133605361344659) (lf 909832139229970470) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 9002677717688710758412) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 8264825971336519286800) (lf 1099008059235991656) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 9150548944137946316878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 1099000916973879352) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131196) (lf 6789167512429386874900) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 7748515306650433257508) (lf 1409359877)) (node (lf 188431) (lf 9298086838244058185752) (lf 188431) (lf 188431)) (node (lf 141300197728441) (lf 1062924286098661384) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 129757338239056) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3342663) (lf 846770193803214890) (lf 1006739467)) (node (lf 127005338443943) (lf 8265006128515753967656) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906463885) (lf 1062972117538930708) (lf 15906463885) (lf 15906463885)) (node (lf 16040911023) (lf 6789203534629336137736) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 1062952873401057340) (lf 82209907356971112272592904)) (node (lf 129753781928076) (lf 15033172052) (lf 129753781928076) (lf 129753781928076)) (node (lf 12544308438262509879364) (lf 860288695306485802) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130805) (lf 828739302619283468) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428900450345582600) (lf 7895963147455695224848) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11511308765289750265880) (lf 1135030259721961556) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766813) (lf 909834889686761540) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 7231970434992514236436) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 90166933454884) (lf 11074183301)) (node (lf 1826959) (lf 1080959578549895196) (lf 1826959) (lf 1826959)) (node (lf 1459221260487139394) (lf 1004406080392364044) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621361843598311524) (lf 129755190755432) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13624369291) (lf 3391829) (lf 7231970454783723536440) (lf 13624369291)) (node (lf 3825541159) (lf 102266258800686) (lf 3825541159) (lf 3825541159)) (node (lf 43435743043599) (lf 909832139095752740) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 8117414143935113560072) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 131951059296272) (lf 9002956971651933814852) (lf 12013723795)) (node (lf 4362461201) (lf 927841584434233398) (lf 4362461201) (lf 4362461201)) (node (lf 2040023) (lf 105014769811498) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 909804095912099852) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 138548129792016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1116998273120665752) (lf 122605479125012) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 70925010313297) (lf 1098986074036666436) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 6936804525309719674918) (lf 11208302727)) (node (lf 15100813469) (lf 963856087936303132) (lf 15100813469) (lf 15100813469)) (node (lf 15503843527) (lf 1004423672578670604) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 9002641686692668473352) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537246853) (lf 3408225) (lf 9002902921859335503928) (lf 10537246853)) (node (lf 101716168335525) (lf 1080987067548958766) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 1062954526426628132) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 1098953083654373384) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187332) (lf 123156241842260) (lf 1098989367538090058) (lf 10182981046451145187332)) (node (lf 1089973376418857106) (lf 1080981571198697536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 122607492726834) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 7231862348601457147924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 8265105194513416765456) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 860278797419986952) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 122608834904134) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7231871364596804927524) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 828752498369429540) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 113259898847256) (lf 121506572181645) (lf 121506572181645)) (node (lf 516151) (lf 1004413776705437704) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1099000918181838922) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 3547567) (lf 1062940778772955174) (lf 10268778631)) (node (lf 10773348921001831055364) (lf 117659019165736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 1004411578487455764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 6789149491433807593480) (lf 1974509) (lf 1974509))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 8117459208518689669180) (lf 7600842263877932630150)) (node (lf 12684976293) (lf 123158187999296) (lf 12684976293) (lf 12684976293)) (node (lf 1089990970752647314) (lf 122606687223846) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 7231862344203410636812) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 85771570872336) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 9298140911126400680014) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 1004413780195098684) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872510601273245884) (lf 765693307493105684) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 9002893903664964468772) (lf 2483134469)) (node (lf 1319063) (lf 8043744270026546003992) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 860268902083624972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449944167) (lf 1004423677276291154) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3260747) (lf 882798992432857130) (lf 2885804043)) (node (lf 100617059360903) (lf 1080977171541508136) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 1004393987374891044) (lf 15906611341) (lf 15906611341)) (node (lf 140753663541484) (lf 7305739390291907379208) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170764) (lf 3187075) (lf 8707755023276515573828) (lf 87970662170764)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (node (lf 65426781003847) (lf 882798991828877354) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018041) (lf 846753701128798220) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 9297915697060171284496) (lf 10268893321) (lf 10268893321)) (node (lf 136902151184567) (lf 9150566962934502342742) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 107758515519556) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 8117414150532183326740) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3326247) (lf 945846088681275428) (lf 1105927)) (node (lf 2214830097) (lf 10469670940) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 891817738975625228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311464) (lf 134148204068959) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 8117414170323392626744) (lf 9887580933094851559428)) (node (lf 57728185999399) (lf 123156980039726) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 105014366961700) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 882780299124572168) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 131952670957608) (lf 1062957271447568452) (lf 14161436819)) (node (lf 167130062716944) (lf 1080969476167958586) (lf 167130062716944) (lf 167130062716944)) (node (lf 1843353) (lf 1099000916034355242) (lf 1843353) (lf 1843353)) (node (lf 9298289549712696230074) (lf 76972793921548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127819) (lf 1080969473349386256) (lf 6107127819) (lf 6107127819)) (node (lf 32439015923739) (lf 122609103093823) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 909835982755938374) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 81370840432660) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 8707691956389057855526) (lf 11208417415)) (node (lf 12953329809) (lf 1134992876326518812) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 1062954524816015372) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 6936642379230459625480) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973575) (lf 3514795) (lf 101162049732664) (lf 1140973575)) (node (lf 828755251310133384) (lf 105565330604086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 50033483997203) (lf 860280998456541222) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028069) (lf 990866691792273416) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702645114753925252) (lf 1008923975214694486) (lf 1098993765584617552) (lf 702645114753925252)) (node (lf 31339772796951) (lf 1117024661869101120) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139083) (lf 882810542673657912) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 7748371182666264117268) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18143888187405) (lf 9298140877041540218896) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311931) (lf 765686709819359240) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 1098987168514957382) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 8117315080136474017828) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 7453331372673524531236) (lf 1138823)) (node (lf 8117414157133615939732) (lf 16107372568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 945830694914506760) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 120959097602128) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3260741) (lf 990883184466690086) (lf 10268778629)) (node (lf 1026913085091496068) (lf 138549740404776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772377291) (lf 81370236452884) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 7748380183268449107976) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898505) (lf 3482023) (lf 909830485801779260) (lf 44531361898505)) (node (lf 15906349227) (lf 13825114190) (lf 15906349227) (lf 15906349227)) (node (lf 51132995624981) (lf 1004423674323501094) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 7895909104260166680592) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 1008923970718318676) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839366271999406669852) (lf 1004423675799896124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 7305739396888977145876) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 8117459195324550135844) (lf 4630814725)) (node (lf 1269911) (lf 9298167903037351002136) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 1004392886252634124) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1062972121699680338) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033517067) (lf 3211601) (lf 93465468338218) (lf 5033517067)) (node (lf 8486285992611741450374) (lf 1134999473396285480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682572) (lf 1004403882979688484) (lf 129757137682572) (lf 129757137682572)) (node (lf 17181843692) (lf 8117396129536604045320) (lf 17181843692) (lf 17181843692))) (node (node (lf 3422724115) (lf 3539325) (lf 9002920942854914785348) (lf 3422724115)) (node (lf 131403384971407) (lf 16107913306) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672278) (lf 909832139498405930) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 882782498147827724) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 102264245534736) (lf 10805780629) (lf 10805780629)) (node (lf 106115288604825) (lf 9298167937122211463254) (lf 106115288604825) (lf 106115288604825)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 7305793440084505690132) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 8707854084876131860516) (lf 4764803079)) (node (lf 4362346521) (lf 1080966175619760156) (lf 4362346521) (lf 4362346521)) (node (lf 56630687948871) (lf 909804096918732812) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 6051162634893771505672) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094371930116) (lf 3440987) (lf 7453367412465659838520) (lf 1206980094371930116)) (node (lf 7046766629) (lf 8043618181331607306286) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998018190) (lf 1004418176631062564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 9002893888271801679880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074131) (lf 1966115) (lf 945864778902536262) (lf 46730922074131)) (node (lf 11289920815357025861650) (lf 9298140900131284402234) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1004411580500721714) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 9002956940865608237068) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550643867) (lf 8265069165716397735952) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 12818645087) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 122608834707526) (lf 15101304993) (lf 15101304993)) (node (lf 17249018081) (lf 9002956945263654748180) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3277113) (lf 9002857875967457067046) (lf 1122313)) (node (lf 303139) (lf 1080983767806066716) (lf 303139) (lf 303139)) (node (lf 1630345) (lf 1099000914021089292) (lf 1630345) (lf 1630345)) (node (lf 1941613) (lf 8117233999950018412552) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 3228003) (lf 9002956965054864048184) (lf 5301723147)) (node (lf 101166412513416) (lf 123157516910646) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222141603906) (lf 860288695038050342) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885498596) (lf 6051198665889813790732) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85772108734596) (lf 1117015863829921888) (lf 129749620686928) (lf 85772108734596)) (node (lf 93696104730989123407855638) (lf 981897974504915022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 101161445752888) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 9002749779680795328532) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 1135039057157390352) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 1004403881100640264) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 122609103142986) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 765702101975515172) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 801730900605157412) (lf 155653)) (node (lf 86322065875085) (lf 92369177608216) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 882780300131205128) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 111063493050442) (lf 1925283) (lf 1925283))) (node (node (lf 9740061023700435124228) (lf 3522875) (lf 882796793409601574) (lf 9740061023700435124228)) (node (lf 1368227) (lf 95668786282536) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 1004396185324437524) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441399517284) (lf 6936714436824497684488) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11745239183) (lf 3211625) (lf 7453367414664683094076) (lf 11745239183)) (node (lf 12550791339) (lf 12482936890) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 1004410480183771174) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 666609716033650700) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 7600743184681767469072) (lf 1062964968028962898) (lf 3691175955)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 122607895380024) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 7748380189865518874644) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 7305793448880598712356) (lf 7158066364012550996100)) (node (lf 778273) (lf 927825091759816728) (lf 778273) (lf 778273)) (node (lf 8657575997) (lf 74773770788872) (lf 8657575997) (lf 8657575997)) (node (lf 15906676933) (lf 14966128720) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342651529) (lf 3227975) (lf 828755795293700138) (lf 11342651529)) (node (lf 88859811120682653817520134) (lf 837761895305265192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713357) (lf 81370840555540) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 6789167505832317108232) (lf 16040943823) (lf 16040943823))) (node (node (lf 44532435656713) (lf 3342709) (lf 9002956967253887303740) (lf 44532435656713)) (node (lf 15906349197) (lf 138552290541646) (lf 15906349197) (lf 15906349197)) (node (lf 51132995510293) (lf 1062972118746890278) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 801717704855011340) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 6862945479326081286160) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 1135026961187029076) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 891820491177246788) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 828743702276407316) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 8707773020082839044132) (lf 10000375941)) (node (lf 1564823) (lf 8264898035527627112476) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1004400582834143244) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1062970465587028060) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3195219) (lf 990889780731052082) (lf 11476787339)) (node (lf 31338833174565) (lf 1117024660258488360) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806791) (lf 1004410480049553444) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255332403) (lf 7305757404690416893960) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3506559) (lf 1098986069003206724) (lf 10403094675)) (node (lf 1071961176664227982) (lf 16913399932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 945849386612178986) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 891789697402585100) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 119856431841296) (lf 10805780617) (lf 10805780617)) (node (lf 1116998273120780456) (lf 1117024664016584800) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 1062957277017636932) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 8707745989688981749780) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79187223900077411688054791) (lf 3244337) (lf 6789167522324991524902) (lf 79187223900077411688054791)) (node (lf 10805813401) (lf 8043708243428550230044) (lf 10805813401) (lf 10805813401)) (node (lf 12027736546106338197510) (lf 945832893937762316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 630578719991365640) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279629) (lf 3342685) (lf 8707746009480191049784) (lf 10537279629)) (node (lf 7046897705) (lf 131953072963630) (lf 7046897705) (lf 7046897705)) (node (lf 184723389923344) (lf 105014367158308) (lf 184723389923344) (lf 184723389923344)) (node (lf 68727597867109) (lf 990866690986868744) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046451145187346) (lf 113255335444515) (lf 990902974870585418) (lf 10182981046451145187346)) (node (lf 837769598262853778) (lf 981890277923520576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033349713947) (lf 1004418177570586674) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419804) (lf 6272631656766815633428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 131951059697680) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 1004384089891045384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 9003074038853966594068) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 7453313358275015016484) (lf 155655)) (node (lf 103914654638229) (lf 100065759117336) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 1004411577682149384) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 1062960569982378058) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3440961) (lf 909818391173873702) (lf 92918464454791)) (node (lf 1315073083908046852) (lf 105564391079976) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12175256455500754599946) (lf 882786897200971796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 8707601867903835865096) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222791) (lf 3178861) (lf 882808888037507132) (lf 11745222791)) (node (lf 15772115115) (lf 12885590080) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970954113218) (lf 1004413778718703654) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 6125057699778824273932) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 1080947483116503056) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 9298122896727891165262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 882810542942093372) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 6936741465019331723284) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 8117450188125295378468) (lf 2483101701)) (node (lf 778263) (lf 981868287690965016) (lf 778263) (lf 778263)) (node (lf 141300197695649) (lf 1062972116733624328) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369543845) (lf 134148203995216) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812045835) (lf 3162443) (lf 846770195413827626) (lf 1812045835)) (node (lf 100616656707719) (lf 1080969474959999016) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611397) (lf 1098959680724262932) (lf 15906611397) (lf 15906611397)) (node (lf 16040714415) (lf 801715505831755784) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3449251) (lf 9003074060844199149628) (lf 720655664502898824)) (node (lf 129754989936780) (lf 1966164) (lf 129754989936780) (lf 129754989936780)) (node (lf 12544200348022960848916) (lf 1004403883382341674) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130745) (lf 828739304229896204) (lf 16712130745) (lf 16712130745))) (node (node (lf 84122774184073) (lf 8043537100045640073232) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511308769138242289688) (lf 138554572243028) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16980386013) (lf 909834883244310596) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 7305757411287486660628) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 1062939679261327396) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 100066027552796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459212463387459588) (lf 882810539720867852) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196222757368004648) (lf 129749620686943) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624500363) (lf 3424597) (lf 7305757431078695960632) (lf 13624500363)) (node (lf 2751782921) (lf 105564793733166) (lf 2751782921) (lf 2751782921)) (node (lf 131405532717255) (lf 909817291058266148) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 846751503716155400) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 131951059558416) (lf 990899677141106756) (lf 14161207443)) (node (lf 4362412049) (lf 1080981570527608886) (lf 4362412049) (lf 4362412049)) (node (lf 1761433) (lf 122606955855914) (lf 1761433) (lf 1761433)) (node (lf 16846315707) (lf 9002920912068589207564) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 1080963975791165456) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 122606552866852) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 1098986069003329604) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658034753) (lf 909808493958610964) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 7231952430489609371686) (lf 13355786375)) (node (lf 10805780625) (lf 981870486714220572) (lf 10805780625) (lf 10805780625)) (node (lf 13893165191) (lf 105012756545548) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 6051198663690790535176) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3440993) (lf 909828286778523704) (lf 10537246853)) (node (lf 92919941079177) (lf 1117024660661141550) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033618231379) (lf 1062972118612672548) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 8117513223126915891208) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321931657363) (lf 123158389325908) (lf 990907372917112912) (lf 86321931657363)) (node (lf 8929061901273685835922) (lf 1080983770221985856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 1062972119552196658) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 7305649324896429572116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944730714125) (lf 1080981567977472016) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 747672311309844488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876579) (lf 1062958376529264710) (lf 876579) (lf 876579)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 9002839860469435924516) (lf 1106053)) (node (lf 121508719730837) (lf 10201235480) (lf 121508719730837) (lf 121508719730837)) (node (lf 516143) (lf 105012487913480) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 115461539381328) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520455) (lf 3178821) (lf 1098969576328790054) (lf 11342520455)) (node (lf 1315106069256880132) (lf 119858042454056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14698537163) (lf 909808494965243924) (lf 14698537163) (lf 14698537163)) (node (lf 1941733) (lf 6936723444023752441864) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 3309933) (lf 891816087292264508) (lf 1187857)) (node (lf 11476967565) (lf 16107700288) (lf 11476967565) (lf 11476967565)) (node (lf 8929206034056095482002) (lf 945847187588923430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 738667310071709708) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 7084252365015470014480) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 1117024662808625230) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 105015977574460) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 9002776801278559600660) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 7453376408669798318116) (lf 4630618117)) (node (lf 1319055) (lf 1080981568514342936) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 666609717040283660) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986815079) (lf 115455701016658) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033287691) (lf 3293515) (lf 9002893906963499352106) (lf 5033287691)) (node (lf 127005875364007) (lf 1008898681950863400) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682628) (lf 860280998322323492) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175186156) (lf 7453313342881852227592) (lf 16175186156) (lf 16175186156))) (node (node (lf 87970662170760) (lf 3219847) (lf 9002902928456405270596) (lf 87970662170760)) (node (lf 91277957943849737030778894) (lf 16107880534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 1004410480452206634) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 8117414146134136815628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416393367) (lf 95667175669776) (lf 12416393367) (lf 12416393367)) (node (lf 101717107875993) (lf 9298140915524447191126) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135030266232520860) (lf 122608700489796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 846758100785922068) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 8707809048879858073636) (lf 1006706695)) (node (lf 4362346525) (lf 123155772080156) (lf 4362346525) (lf 4362346525)) (node (lf 1876165) (lf 891789698409218060) (lf 1876165) (lf 1876165)) (node (lf 1621361843598295080) (lf 134155384815720) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1206973497100812292) (lf 3539287) (lf 846777891995222072) (lf 1206973497100812292)) (node (lf 57727112241161) (lf 16107552814) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 90166329475108) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 7748515291257270468616) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 1098986069003403332) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9150449853951027707962) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 1004403883919212594) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 1062926485121794060) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 927820693713305616) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 14965932095) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095471648) (lf 1004413780866187334) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 1098959680724140052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 7305757421183091310630) (lf 13355901063)) (node (lf 15100813457) (lf 8043744272225569259548) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 1062926485121916940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 7231790284410349322248) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3539297) (lf 1062950674377605176) (lf 3154255887)) (node (lf 101166412513444) (lf 12214501430) (lf 101166412513444) (lf 101166412513444)) (node (lf 63228026216531) (lf 1004396186532397094) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 9003001974662858768392) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85772108734610) (lf 131955757334563) (lf 120953259130960) (lf 85772108734610)) (node (lf 31339772698647) (lf 1135039060378615872) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 1004410481391730744) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 8117306064141126238228) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129505521677) (lf 1080987065535692816) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 1004396184519131144) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 747687705076613156) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 846766895268331556) (lf 1204359)) (node (lf 8117414157133615939724) (lf 136349643374616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 1004418174752014344) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 120952655151184) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520453) (lf 3293509) (lf 1062940778773151782) (lf 11342520453)) (node (lf 1368103) (lf 7896026211044618059816) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 122605479264276) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 8117315064743311228936) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143082815497) (lf 3178869) (lf 990895278289190972) (lf 18143082815497)) (node (lf 15906201741) (lf 117661569302606) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158341) (lf 105014501376038) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 6789149493632830849036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301653) (lf 8043483056850111528976) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136297) (lf 131955757334612) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492374438441861148) (lf 105015977771068) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974959) (lf 7453313349478921994260) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 891802893152731172) (lf 9463472261)) (node (lf 1269903) (lf 1117024659184746520) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 860278797688422412) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1098993765584724050) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3244369) (lf 1062942977796210730) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 1080981569588084776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970471896088716) (lf 860290893927120932) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1990771) (lf 828737105206640648) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 3359103) (lf 945863679390908484) (lf 5570207763)) (node (lf 131403384938639) (lf 138553095848026) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 1004413778987139114) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266907) (lf 7748515293456293724172) (lf 8255266907) (lf 8255266907))) (node (node (lf 101715094446217) (lf 105562780467216) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184553) (lf 1117024663345496150) (lf 136902151184553) (lf 136902151184553)) (node (lf 778327) (lf 1004423676336767044) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 882786896194338836) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 9003001990056021557284) (lf 2617368583)) (node (lf 6509830169) (lf 9297996768450533867548) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990151) (lf 1004413776973873164) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 6124949611188743929864) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3539291) (lf 882806687403638840) (lf 86321394720907)) (node (lf 31338833158153) (lf 8264979110216524578862) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 990896932388569124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 891787498379329544) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1966243) (lf 990900775847329862) (lf 46731190542357)) (node (lf 102816619585683) (lf 9298167921729048674362) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 1004413779524010034) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366109) (lf 990868890815528972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 1080977169930895376) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 860264503768612872) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 945864779774967878) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 990873288862040084) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13745036271623) (lf 3359035) (lf 7305793449980110340134) (lf 13745036271623)) (node (lf 319523) (lf 9298140883638609985564) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 860277698713649172) (lf 1613961) (lf 1613961)) (node (lf 1639378441399517284) (lf 666607518621007880) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301723143) (lf 3260771) (lf 990893080071340088) (lf 5301723143)) (node (lf 101166412497032) (lf 16107618358) (lf 101166412497032) (lf 101166412497032)) (node (lf 102157552558725185994768402) (lf 1004403883113906214) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908754148) (lf 6124985642184786214924) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1677910035) (lf 1135030262339436640) (lf 134148204068944) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 1008919572671791182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 122607895183416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 6789149498030877360148) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569869) (lf 85772107743256) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 860290892048072712) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 3457287) (lf 765702103586127908) (lf 3457287) (lf 3457287)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 6936804524210208047140) (lf 286725)) (node (lf 103914386186389) (lf 8264898033328603856920) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980123837) (lf 1004410478170505224) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 111057654505546) (lf 1990851) (lf 1990851))) (node (node (lf 9740061028098481635332) (lf 3350935) (lf 9002893904764476096550) (lf 9740061028098481635332)) (node (lf 1400995) (lf 1080959579355201576) (lf 1400995) (lf 1400995)) (node (lf 58829174300683) (lf 1004400583371014164) (lf 58829174300683) (lf 58829174300683)) (node (lf 200119438647396) (lf 738665111048454152) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 13892722831) (lf 3228009) (lf 882808886426894396) (lf 13892722831)) (node (lf 11745452171) (lf 123157785346106) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 891817740720455718) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 7748299120674179547148) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 684626313834856464) (lf 1098993765584797778) (lf 5838921751)) (node (lf 135801968418983) (lf 8265105228598277226574) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1062954527768805432) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 747678908983590932) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3490073) (lf 7453367401470543560740) (lf 1089541)) (node (lf 221207) (lf 7896134288639582126104) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 122604674154504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676901) (lf 129755190755408) (lf 15906676901) (lf 15906676901))) (node (node (lf 6198790635083801870468) (lf 3260743) (lf 828755796904312874) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 1080966176425066536) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611403) (lf 122605479460884) (lf 15906611403) (lf 15906611403)) (node (lf 16040943791) (lf 6936741458422261956616) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 3252619) (lf 990895279094595644) (lf 5435957257)) (node (lf 103365502861452) (lf 14362001492) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327672045589) (lf 1098983323579875366) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 6936804511016068513804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428896601853558792) (lf 7084306408210998558736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 131956428505172) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 891820484734795844) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 8707691946493453205524) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 945846087204864036) (lf 11074117765)) (node (lf 1826967) (lf 1080956280014962716) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 860288693293219852) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 1062972122370768988) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624270987) (lf 3227987) (lf 97863514849330) (lf 13624270987)) (node (lf 22542605918217) (lf 1135039058768003112) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523106831) (lf 891817740586237988) (lf 44535523106831) (lf 44535523106831)) (node (lf 7718199347) (lf 7453331357280361742344) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3539327) (lf 8117513256112264724548) (lf 12013707411)) (node (lf 4362461225) (lf 8043618185729653817398) (lf 4362461225) (lf 4362461225)) (node (lf 9076798001593970114710) (lf 1004418177033715754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 891789699013197836) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458905) (lf 123154966773776) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120780440) (lf 1135039062526099552) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827023) (lf 1062957271447494724) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 9002893894868871446548) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 765703203097755686) (lf 9597689991)) (node (lf 10805813393) (lf 8265069172313467502620) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504384708614) (lf 1004418175020449804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 8117197971152999383048) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537279629) (lf 3318163) (lf 9002893914660080746552) (lf 10537279629)) (node (lf 7046766601) (lf 1080981569990737966) (lf 7046766601) (lf 7046766601)) (node (lf 1513262256791076880) (lf 90166933577764) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727597867093) (lf 74773770665992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981044251920580612) (lf 131955220398115) (lf 111057654382666) (lf 10182981044251920580612)) (node (lf 1089973376620322978) (lf 131954280923200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961290) (lf 1004423675128807474) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 6789140490831622602772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1116971880478834704) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 860277697908342792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843843) (lf 108864469794886) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 6789149506826970382372) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 828752496758816804) (lf 286727)) (node (lf 121506840682645) (lf 102264782405656) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 909832137216704520) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1062972121162809418) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3506497) (lf 990883183661285414) (lf 9731907719)) (node (lf 1315106069458231330) (lf 113260972589096) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12175328513094792527882) (lf 1004410478975811604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 9002749773083725561864) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706439) (lf 3195245) (lf 9002893916859104002108) (lf 13892706439)) (node (lf 102816082649227) (lf 117660629778496) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 105014501179430) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 6789140486433576091660) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 9297843639466133225488) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 8265123242996786741326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1004410481660166204) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 7231889370199221420052) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 882795693897973796) (lf 4630585349)) (node (lf 86441664369572614215221262) (lf 131951596568600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 1098953083654496264) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099008066820014244) (lf 134155384815696) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 2885787659) (lf 3195211) (lf 9002857878166480322602) (lf 2885787659)) (node (lf 127005875314855) (lf 9298023796645367906344) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832672909) (lf 1099000914557960212) (lf 14832672909) (lf 14832672909)) (node (lf 8855513644349823500462) (lf 6936804508817045258248) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720655664502898824) (lf 3506553) (lf 891820483728162884) (lf 720655664502898824)) (node (lf 129754989887628) (lf 16912449620) (lf 129754989887628) (lf 129754989887628)) (node (lf 12544308438262509764628) (lf 1004406082405629994) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018101) (lf 8707691942095406694412) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 8264898028930557345808) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719529) (lf 8265123247394833252438) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101304989) (lf 1004413780731969604) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 7453331363877431509012) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 1098968476817162276) (lf 13221798021)) (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 882782499154460684) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621353597059760168) (lf 129757338239080) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7453331383668640809016) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 113261375242286) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 1004413778584485924) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 8707709954294892953608) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 8707854102468317904964) (lf 12013756563)) (node (lf 167130062766120) (lf 1117024661198012470) (lf 167130062766120) (lf 167130062766120)) (node (lf 16711868569) (lf 1062954526829281322) (lf 16711868569) (lf 16711868569)) (node (lf 16846250203) (lf 945832893065330700) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1080966174814453776) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 122606687084582) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695248) (lf 1099000917779185732) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657838145) (lf 945837291111841812) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 828753596270444582) (lf 11208351879)) (node (lf 12953329817) (lf 1008892084881096732) (lf 12953329817) (lf 12953329817)) (node (lf 15503909063) (lf 76972794044428) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 6124985639985762959368) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155205) (lf 3473761) (lf 945857082321141816) (lf 1155205)) (node (lf 101716168335497) (lf 1135039059170656302) (lf 101716168335497) (lf 101716168335497)) (node (lf 63227757764691) (lf 1098968476817285156) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936101522781798484) (lf 945830695518486536) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657349) (lf 16106815523) (lf 115455700910160) (lf 86321931657349)) (node (lf 1499191) (lf 1080987068756918336) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1098976173398679602) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 7453223277486374420500) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537051025429) (lf 8265123208911926280208) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 1004393985495842824) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1062958370959122502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 7453232293481722200100) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 7231970443788607258660) (lf 1138821)) (node (lf 6936696433977169445004) (lf 119856968712216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 74773166686216) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 115455096930384) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3195205) (lf 945847188192903206) (lf 92918464454789)) (node (lf 11342749829) (lf 123156577386536) (lf 11342749829) (lf 11342749829)) (node (lf 15772278987) (lf 1004413777510744084) (lf 15772278987) (lf 15772278987)) (node (lf 2072813) (lf 7231871349203642138632) (lf 2072813) (lf 2072813))) (node (node (lf 1140973581) (lf 3342701) (lf 909830484191166524) (lf 1140973581)) (node (lf 15906201765) (lf 136352327729216) (lf 15906201765) (lf 15906201765)) (node (lf 51132995625029) (lf 1004418176765280294) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 8117306059743079727116) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 7600761199080276983824) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558553) (lf 1135039061318139982) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 103360469008444) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 6936804515414115024916) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 891802891542118436) (lf 2483200005)) (node (lf 1564833) (lf 1080983767537631256) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 1004384090159480844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 122609640210514) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885902347) (lf 3342667) (lf 9002920928561263624234) (lf 2885902347)) (node (lf 6715398561535624495238) (lf 131952670310440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120959836651660) (lf 1004396186398179364) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541484) (lf 828737103596027912) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662154376) (lf 3391869) (lf 909834882237677636) (lf 87970662154376)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 891817740988891178) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 846753702739410956) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 1080959577744588816) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297257) (lf 1080987070233313366) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 945863680263340100) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 8707709960891962720276) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 9002956954059747770404) (lf 1543577607)) (node (lf 6509830173) (lf 16107405340) (lf 6509830173) (lf 6509830173)) (node (lf 1613957) (lf 1004411577950584844) (lf 1613957) (lf 1613957)) (node (lf 1925227) (lf 1099008066416705644) (lf 1925227) (lf 1925227))) (node (node (lf 1206980094371930122) (lf 3359067) (lf 8707709980683172020280) (lf 1206980094371930122)) (node (lf 3825541157) (lf 138550143057966) (lf 3825541157) (lf 3825541157)) (node (lf 999912930287337614) (lf 122606553006116) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 8117450172732132589576) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 13087801408) (lf 9003074065242245660740) (lf 1220629)) (node (lf 11289920815357227327522) (lf 8265069188806141919290) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 136354475983000) (lf 882810542271004722) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727732084845) (lf 1098955282677628940) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 7896134284241535614992) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 122610311200831) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450596896) (lf 108864469598278) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050817) (lf 8117513229723985657876) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 846767994779959334) (lf 13356032135)) (node (lf 15101075617) (lf 8265105201110486532124) (lf 15101075617) (lf 15101075617)) (node (lf 1630405) (lf 1062972117002059788) (lf 1630405) (lf 1630405)) (node (lf 15772246187) (lf 666607517010395144) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3162467) (lf 1098979471933440056) (lf 5301739535)) (node (lf 92919873962120) (lf 117659958689846) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618214931) (lf 860285396503117862) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 1062924286098735112) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83572884127876) (lf 1135024762163740707) (lf 1062970465587003472) (lf 83572884127876)) (node (lf 30239992635415) (lf 9298276011418640646208) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 1004411580903374904) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 738671709728833556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 9298167898639304491024) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 860285394489851912) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 111063492853834) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 8707610890496253411364) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 8117414159328276348964) (lf 1335431)) (node (lf 8117414155484147122316) (lf 1080963976328036376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 990866691188293640) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 122610311200848) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001391241) (lf 3342661) (lf 1098969576328986662) (lf 92919001391241)) (node (lf 56628540137479) (lf 8043600163634562908200) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 1004418175557320724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 747672311913824264) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 3228021) (lf 103361072988220) (lf 1140957193)) (node (lf 12684927117) (lf 119860592590926) (lf 12684927117) (lf 12684927117)) (node (lf 46734814781461) (lf 91266445205542) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 747674509326467084) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 18143619751945) (lf 8264843985735028801552) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136281) (lf 1008926169741606996) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043740) (lf 122608163815484) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974943) (lf 828743700665794580) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 8707755005684329529380) (lf 10000343173)) (node (lf 1564827) (lf 92369446043676) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 1004393985764278284) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1099000918718709842) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3260753) (lf 1098971775352045610) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 1080983768611373096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137633420) (lf 1004406082002976804) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679251) (lf 8707691939896383438856) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570256915) (lf 3383707) (lf 990899676335702084) (lf 5570256915)) (node (lf 855780147877691534) (lf 16107962464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134471) (lf 105014769614890) (lf 14430134471) (lf 14430134471)) (node (lf 8255266875) (lf 8117450174931155845132) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268876937) (lf 113259361976336) (lf 10268876937) (lf 10268876937)) (node (lf 136902151184537) (lf 1080987070501748826) (lf 136902151184537) (lf 136902151184537)) (node (lf 778319) (lf 107764958167108) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 7748515297854340235284) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 1062939679261524004) (lf 4764852231)) (node (lf 4362346513) (lf 8265006121918684200988) (lf 4362346513) (lf 4362346513)) (node (lf 56630687883271) (lf 105012756348940) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960523) (lf 6789032397843495747592) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246859) (lf 3178845) (lf 7748515317645549535288) (lf 10537246859)) (node (lf 57728185999397) (lf 1080966176827719726) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412305) (lf 990882084351082532) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 8117459179931387346952) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46730922074117) (lf 1966147) (lf 108858631127110) (lf 46730922074117)) (node (lf 133603213631667) (lf 1135039059975962682) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 105015306485810) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366077) (lf 9003001976861882023948) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 963849490866536464) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 630578720997998600) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 8707854076080038838292) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13745036271621) (lf 3391803) (lf 882796791798988838) (lf 13745036271621)) (node (lf 352291) (lf 1080987066340999196) (lf 352291) (lf 352291)) (node (lf 13289160840) (lf 1004392886789505044) (lf 13289160840) (lf 13289160840)) (node (lf 1639378441399517284) (lf 9002677715489687502856) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301985295) (lf 3309923) (lf 9003002001051137835064) (lf 5301985295)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 860290894061338662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138555110105316) (lf 6789068428839538032652) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1677910023) (lf 5756068777307456864272) (lf 1099008059235991632) (lf 1677910023)) (node (lf 101717107957927) (lf 131955220447310) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1004418177973239864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 6936723450620822208532) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736280084) (lf 7084252369413516525592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 846751503112175624) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 1004418179181199434) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 8707628904894762926116) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p38400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b4960469d8d3a1ac2288c4470a213e169618f850a524202961c5210a3a3e02343c41d020a1a1a960c25507e2073c0ff51478a42451a95fc5290a424522415c1cf0b7a4a3c27688d711b224fc49c882b119e07fc111853aa57b1f2c2c992b704ae23d40ff8831912620c2947c1d50e8213b42b4469fa51e40ac7b5851b2059175e2dc85d68d3b1a7c34e860aa577106c0c68388a57323b4495c92d12554ade2dc82570b26174a5b6cb6d16cd4ad67668e6903ee39f25b6cb6b09da2db2959d2b3256a07ec0fe8e58a56b39ec0fb8e66a56739cc73081f91d95460e09b8894a2a33f848a8851f23054ac63d287ad0f114abe21c803902ce495c22845118db2144284ccf892132147c84352ad995e38fc28f8dcea24b3ee4892851f221d14460a98510a557111433b860a87d310641f452a9846208ec0e552a7808201ac053485d910e2172952c239048e072a951c1490a254a8600e80a6a53f17142e08556a53b01ac15e529b8b86171428652998c8619043e05297860a0f9a1acc28106b14a5613281caa527111c0a48510a5231d241f4528fa51e3dcc28b8f74a51f149428f9050a51b197413f9200a5171f5c2195289888e1442943c63700b61944942c08725072424403c8e7100d4a067a48f4d09863d5a1f5c41907d549fe20c874907d549f60ed821ca4f7099c0728132868b10741a25279882e09a42174b17962e49c293bc6130ca149d608f89b0a4e70d04353c6ab0d4e182a226c439089949c613f80af060510de3f08436a4df184c228526d85060bac1c682be962f470c4054aff8246049c72f4a1d943a2c5c57983a515fd2c5e1cb839f162d287650e8a0d07322842935c04b02e149a617382cd1e413a8675082cf1ded46d621e8665236a498a933c03508a5499620c86cb0d9e0f9a931c27f01760c0a229c61908a5498630c865d087209fc057803506062154229489d91ce227292fc62d009e0a6a92ec62b0ded207e473881ea4b7188c3c186f6a4b31e1437c5257913e208644388209ddb09ac3d887a30b5e177276bceed1dea147476b5255a4aa149c28d8ef0a4ab3bb42908ef48ea717ec2fe8752a34319148d05253882e1f8413b8432a4a31f842ee524f8fc209dc21a524d820a04ca925c40924931f5c21a52478f92109a922c2730869490e21c8619089d49060578910a373185c8dc523fa38620fa91ec4430b8e171423a486981760c0209bc93310d104c609b8235026148ee141804b053548e60a9851486f7104c1bd5237805e113c04192359002225a919c02f089d48c62218071022211d2911c4430b8e488c689522f86fe4682916c025234a0d841c6485f927e217a915c237049204ba416c8eb0e8b24e441647438e8a1d0c30542bb850a0aea8d0c285234148a620b87dd076610da913c417086d4896139813689b3171c08884d8a44701dc23a5221911e23c647988f0a43f101c3c5521d8db2054c1b4521b820a09cc09642218d92182c38686fa843f087c1188220a40317bc9008684a43314a409d81688527185414952178c7a018c23352158522484e04292119082200649a8800a41f1a8c35b520d823e0352905d1f3108548261708290a40f1d7434249118052048406a47ef8fde244434052058fce2252901c5ef2403243449988f6a3ff1d7429386ee851f09ec14751eb84f647aa8fec65b0d010a5613d8294a3f7197434051f98ebe1a0a8fbc44f0d0a47d644c91f3924e24428f6c6370c9d21568f68854a3e30b6c14851ef8e32065c1c648ad915a47b64998894a3d700cc14a51e983f203620dbc8ad126620fa0d6c1b7035a09328f3c61d007214a422951e58dae1d441b551e38a4204f40b451e18c3e0a528efc257045e174c419893f11d147760b491db908a207648c881ca3b307e406d492f904e23cc49751d78d421ada35dc23504660d143da838e8d0f1a8c1a2417b8e8e15f20bac17b003205d2341c6870bc21a0a35ac6b50f4e1aea8eac65b0d09474e2f1864ea39b001c00291cca3a305140a1824ca38b18e48e486511097471442544d98d5a13628e7c41d06851e4e2e386ad09b91e463c887a30f254676144919ca36f002400191b6a39b1b041ac48538b8e13623fdc7fb10a5472e42888a991ce22a28d7d1af10a9228649988ac8fcf1f9c45051c9800e000431c82a2a38f22848e2c9331205470e4998854a383228c45751bf800e000c32e8300a3731d7c34248c9920624748dc47f38fe623228dec009000246ee31b8464920b19443f5c7eb120946e632885e50dd121be3f9886e91471fac45151b78cb6123a8dac48f0fee216a8d9c685236322b48d7c9331219213649a884c916b18b43139152867f107419f47f78fee22d28d6c933109521b64368859924e21628d5c7c70cf946a631c8650a34f05240bc48179236205a0cac191032a00928d2c193031e00920c4c18b0312009221ac4170869468e3a381dd0af9468603b82bca33f170c24a84d8812f051c1b4408d811a025c01246ff8f561e9c18383428df31bfc2fa86f8a33b051c3678368a33708cc11d821c80430a1401085ff057d466611a823d0439465e291851721f50a4613d8290a32b0a142fe835f057d464e3d587a303b60fa28c8c147004a181c1b5518f808a05e272dce5b231e00a40168efaa31f396c73680331cb1396e0158031006e396a8c6c263084d) (ReplayFast.packedGroup 6 0xbda992c5ad0faa4c929a9c62100764d46225934f85224d36424889ea697090c0e553358faa4cd2984c427261206a29a4d1a5071d481e3a8858091f709bc1dd92268e0f1a3430546998e12061c29e44118e76073c20885950f8e095c2dc88e911d621f43a2892107b60f640ff82010ed21d9c90380af0cba1b0409d8681121a470c09b883d06020d64383869911f54d1e0c6838ca68b1d340ef836307d94d0e18291ce96872d0c9a0c6930d694cfe24f84b8927703a499f4831906224ea99fc0a302614cf60ea856aa677041493d5339831a0e3a99bc06b05754bee97d85d4a66b09d498545b184d616c42ee533383ba15fa89ec52122794cc633d84bea65f08f4097532d83a2163c39c856aa65711ec09a5329892a15fa993d20b0d094c9613b85dca647039c1339318a6431264067531f83ce1d442bf531d9052237298dc0e902654c660838132a62f04148e7531580820a6a989c82d04014c0e0829302a62348842ea530f8d2e03a425f530d84ea1772985c5ad0bb94c26413888ea60f074439c84ed0ad14c162949028a6071a8c8e753018d5a473a97fc7f311354bf639c8568a5f71da497cc92111d510de20b8436a5ef039c10c52f584d616bc2ee52d9913a20e2964c85d10754b1e3fc88e8a52f09a4913528f80ce01a412652738fea20e2937c22f11fd49b600d80a6a4a3187496952478f8e48de2ca92f2a4671a8c1a0522d910a23d2911c1530db20daa747ce8f05ce418290cc015003a05e2903c7670c2e1da28ffc41d258d20ae2c6882aa3ef49b415d51e1883648b28efc5b923bd476621c91f686870a141a151bb883a49ca8dac439246d232630888c8a3230a1496445d38f96174a8c6c03123b1251e30b91fe928b185c9034943851246424a0c41925b124fe2dd928e927b00bc9374939817646d249bc41d252d24d62e092509267103c92344538872114a496c5c52445249e21c923290d3199443446bb846e1aea48dc43b237523ce01b91e091cf187c14a429384f60a4a449c03924310a3613d828c860709fc181430184fe0c02249c43d092517562dc85d488c310ec23044678876119a1bec41306f90a9613e82a4854309f415042a384fa0a8a247c43d091d0de6209837887af10441eb4335882a0cd21adc28106b50d5e14083569123103c8c64427881e109a227c439089d112e21c844a89ff10fc27f44638876118a232c43b08c913ee21f84fa8a0710fc28144fd887e13f22b5c5bb0ad5159e2dd85669067224c419488791262242442c893110921e644988789053224c414422f91e608ba417c8f3105d209e47988268027221c0094867910e219a424c8871091205644388149013221c40447f591ce1fd2460c8e71181204e473881280cb246c03248cd925a2332468c92d11a1248649c893691b324e446c48cb9272232a43fc93910fd23ee49f88fa8ff324fc3fc48d7927e235a43ec93f10f921ce49f88729233246449048e39232238a43dc91910f5238649388e0917b249c45e48b1924e22c2432c92710c9203e493880e917724d445d4863926a218a41ec93310791f9649987e4918724cc46147a1928e1e82480c9410f4123fe4a287a091fb250c3d048fb927a1e822f7c8fd0bdd23e647d85ee91ef23e42f7483d91ee17ba41dc9010bdd20e647f85ee845f20ec1174837907208ba419c83d045d1ff641b822e8ff320cc11740658ffa0192009c7f900251fd63fa80128fe31fc400947ed8fda004a3f4c7e900251f963f2801287ab10441ea43d988220f621edc41107b515a62dd85688a6f16f429b453b8b7a14ea29cc5bd0a7114f62de853c891b10f42464491887a1242245c43d0915140621f8500a5e716e42e945cf8b72173a2e8c5b90ba14b0613192c082f7170c0bd52a785da4a9a945c417251510de13b8436a53b0a1494e52ab850e4aaa948c41925214a8e22392a2a45f191491752638cca498a978c273249948e636c9238a3cf10e48f352178c3647aa8f2c28923c9468e21d92168b5716ac8d14341883a0d0214dc283053513762e384dc8af3170c2bc449f888a127a04bc289012d135e2e384d689ab171c26a44db8b8e136a1c5c41b07150e3e20d838e8723106c1c8450d888e14321f6c41907d90f9e20c83e687cb10641f242bd850a0af215cc28505710afe14282be86cb0a241b2436985120da228ac4470a29143e223850e856f0a1415b45478b8a151a1c4c41b07110e3620d838c8dff042437f436d85120db21b3c28906cd0dae144836a86230a1c1884475888611d2289c4470a2510c620b84308867105c219442f882e10ba2c0c5c30b0115f62e1857c8af7170c2bd457f8b8615fa2eec5c10bb94b1622192c4a537111c94d52ef8c5648ea92fc28324bd492e134924aa43b0a2490e51ef883647ba976c6a30d714bae01e80a6a5d30694973c8ed104b24b44124343856e0af43208342a5cb0cfc0868105014d20d641a822ea5c7081c12652e18072114296fc16925bb495c22852db90ee234e47988d290eb24b443a52d9860a0f92136c26d02694b5e0ed8216a5ab0adc15c80150be20a6a969c6ed25a31144967c89d1245426609d92ae9f0b3e1484c52cd84d210d2965c26f08694b2603792c305754b1e3e0833d04994b1603b864508e94b0e08681090049114621c8450a58316e43e785d2a1031f3c2c9815d256e)) (q (ReplayFast.packedGroup 6 0x1adc09389ce9a3b10845814d0b9a0632c41918c3d062e33cc05783ad01b203540f5811f17d606fc0ba43ad9a0632c420d841927b233dc11b823f1016470c68e8cff075a348c18b832319e630f41e792631a16129c68c821d03fa293a1d6cd1d102a245c408887b101604dc8e18cff1a0632c420d841927b233dc1d68c3d062a33cc1e7865d24c60c0c6858011015251fc6818cb10c56106c20c93d919ee1bf435e9480a8ff19ec3d987ab09521e3a1d6ccff083610649ec8cf728fe3464a428cf3291216cc6818cb1009618ac20c854f0582107437c86fd0e36180c188802302ee066c1e08cfb08420eb2a44cd031962012c3158419083a05e401183110d06180ca43c7550df952161e794838cba49c2a40cd03196218ac20c841d0dfa180c1888cf3079e0d6aa3fc0d10cf61ecc3d58237047e160c0fe8763043a1e3c52c4d1d9a0632c41898cf30642348c32e8815122e1a043078d1ca8fb203c421547b9a1619dc18854798f061be2683d4770521340e2a782c11a3a18546838d0300760a4ca3bc84728eb227422754738426463aa38c7810df1519e96d9418a8ab1b343c086fc9a0f51542a787bd0836107420b94671a0e2fac05280a3078e50cca37cb1528db2b541a589c89a0f347430a94550a9e0b0420d8417005a0a4c4238841100e1fac32a871b078e066c043805b08ee341aa35c21703ee51a65288a4f07e62962a33c7bd04921eac11b84b1187a343c09986b928cb048c4e4546383f205a28edc16723b60a4aa30c71b078d517e31b805b08cd517601b816723b60a42a2dc63724ed516629f9292a8af05240bb545585160bd42a7545382422602a28c2950dda512e48c8844a88b33fc1e78cf2959317d400c829a8a9f153c20d841d082e2bcc54483471591510e36086ec8a9f106c20b944b0786066c1c994451962510c38d81c10392153c6408d1d17d600dc30a82e1250e2a4c384818728324b6c29e544f95220e54586544b99f6105ca259448a89b1b34951544b8aaa510aa24d449072a0e6c5085449940a0e5c5465445a886091411b841728924bbc3158c81053601045f58731288a33eaa24d4430836105ca24855507855126a2194478f561ee439a54458396068c50283951421510e20d841716860f1467d8399073a2a32a20c041287f18ac14d543d88361074a1dc06b056d4f7611a823d27b950e64398888a86f00ec01b8f8ea86b0a1c14283408a1314242a354338fb21aca369c6d70da550c639d8768a78f009496193c6a85f1f7c986542da39e0d1418482ab0c1550ae06380bd097150a607382670439509e137842ea84b021ca11d2110521508602c802f010e48d422647678f8e1d9a081c10102060092138c27126171f5498543d9839e1cec1ec527f880249faa0ec5ad2839507e13b8934a83b1f5434b84010f1d506e2028434a8331c240c3837ca8130ef4a0454178b2a0802a0ac1830e0614eaa09c3a7280d5046424883aa81f3bdc16c905ea81b165455d540b8c421142a04c7dd244d501ea0382e705b2404aa03cebd05b63a0a43cc87911e950162c7858d17554c4e12b81d10b124c4c97953fb873e4feaa01c39f03021c141be5401832e151a97dc73925f54ffe12e81a8a7fb1c0c39253fb83024fea0a6c151029a09329fdc7cb26bb09749ae4bc58832076c1264b8183b60faa4f3cb8109be279a5cacbc513f2137c5ca53f98d5a044426d53f78c3a113c96786e8a643042c99053f588f20bda9e9c18727a54ec610691d0a67b4ec422747418e824cf29f9c1db25214fc636786faa7df127c25e53ed860a0faa9f5c10d05660d12963c5b903064b1c2eb53e9863a0faa9f3c6230ded4f9602c82a4a7ab1ab49ea53e3904e21da9f0c18f07114f7e07883ff24f94f760788216a7b7164412e8766a7b3051c1b24767a5e64be43b352fb8f8e4bea9ebd2c306894f560888344a7a71c241bd53d1803a05c29e7c4950f461e9c2bf823d10a54f061d792270f4a1e9c9e053cd838205d29e5c613089d4f2602c863924e54f1e18391cea78b08f42bf53c38fd623da9dfc2a706820cfc3da93bea7830a9c1a293bf84860e3a9b6c3f926d94ef6182930182224c029ddc0b1006a4ee622793b781aa4ed640a889ea767227c22753b18ca24ebe3f58896a75b01ec14e82faa6cf09ac9b3537f88324dfa9d5c46909a94a3e94780a6a7534be497953298e8e4ca29d3c46d09ad4e2612b815d27124ada9d2c1dd0b4a08729d1c7d30d714e862f986030df54e7e39b83eaa7230c2c9c8539d85fe0faa9cdc8d911d54e669a68450a72f1f4c348920ea6db4dbc1828435046208d49b653438f5e4d0a9cac23508694e4e159939186ba00929c7c33f05da0c9a3f8c86f0fe14da60e7936883af075c0ec8024a6d30fd49b4538d84e649229c5c1dd04394e2697381aaa70f18a437d5385902a245a9c1c7d50e921e3a9c0c7110f814dfe3a683e90da71b4c3e0537d8ca24dee3f58840a6f31e9c1a25377911e4dd647885d6a6e71d1c2d1878e88230fd420845d58b2a1f1c2ea53718fae4b2a9b7c3050f461e9c1f5823d26854db69a187af07d54dae0e793698e760f6a9b3c7df0bb9222e3b4892111154d960b7816d00494d8e47e88d10a7916c63ea85b0a6c316bc1358934a6bf0774994535d8bae4d6e97381a8a6b30e3c50e53578fd6243a9aac07b053a) (q (ReplayFast.packedGroup 6 0x107404f841b057217ec15b801b062252f45fb8cb500a63394a228cc7198250f4a428be719ca1ef412487ab046e533c09686b329c1521625284b119a6332c675865b098602ec48dc91b1b1b47042474d5f824e53825fec28525a9216ea42885b1026343a5fbc09f050a107420d92d486db027c1b6943d288a1ef43d580e906460c7c3598d5f1812300c5fb8bfd094a0f3c60a8c0f098624e26afcd8d29c2049c6af4d8d8832538c6c682e7079e2a9aa71c7b308321eac257878f29c2049c7138d951c360f3c3b18b5ea9c30b9c4d854bd8892027ca7094c52986339422788970fd65314a5e54e1813e1124a6fd44508fd5376142841b083a0b0496a54db8d9a4a22a6cc75d23b147563b191d4a9af32d4a498ccaa9ab00ec0178be6a9a748d422854d19a62524c6d554cf823e30e2a66c02f08a248d404254cb865e0c9ca64c66d0621531e0cd92aea96322a441c54af8cca4b249314d9d85d200bc44f889710121fac043839f24ed215642a844e949f51146d286370582293c3274d8380b652c2527ca4f1b7e18647258d9d1b060c5c6a54d9d850a106c20e82eb25a9360e5278dbf0c32392c6c18d571ad252bc1908d9c9ae7201ca5b4a4f850a106c20e860f0c2618446e292d505d635cc19083171b1a34c4a578a4ea98b0bb4a1e54c3a98618543098cc0a98736fc3108ce4a98305043f254bf925e0692a5ed445198e18dca1e82c10c9d52ee31187810de952e62b6850ca893512454450998a524262a4fc03b293e0a42a5bc05b010d52d63908b42a96700dc0d182dd284952c608f8084a95f106420b8d1d879e3472a56c6030ded51860cd9460a9571b3494954a9802a00740bb54a785de50f2a52c7830df9528e39094a1a6fa0a3aa4fc8410fd6516a1b6c4190836107415b82b9003a0db26e5c05b0346021a6abc419083610741b383650bfa007415f4a4f8832106c6e58a4f1aad527605780d4a9371fac3275499a88a106c20e86310c6e0afc0358c08a92f17ec15f5495908e2274493549388321074a48c677019a0c42a47c02d05254f0e9e18650a91b4dec327548b8cba20f2a44c2eb24754dd69ba88769c2b130c70d855b1c29326670d81f919310db62fe836ca90318549be8292a8ff16fc07f822ea8f71fd4423546d8f7a1eac35c824909b6314c62c946b89862772a22c41b083a4e663228077057d476e01b81a323b54af6108878ca3ab186c14a920b23a9349e3f7884299ef188401d8cf69a474e6414a44618c6e1182681c0bb0cca124267fc0b101b133ee35e850099ef51dc14a482790ee209c0d24cb1908e204c06c46eb908a24643754c818d9a1bd261ed1f30cfd2fae146854fa8fa03521e9c003000a0c0c436835a875b2dcc1cf8b48848b068c943409f8f7a1eac20e809f075a0914359946c848b09146818cb10a9e0c8c61e8321005233fc5f5842105e233ea1d6c4190f7a1eac20d841716062c5435983d319024f6467b409f88321ef43d5841b082e027c9ec8cf7075a2c0c64086b3162932066818cb1062e0c84a2243ad9a0632c42a78249046e0eb4191812d06420bc467f842119f50eb620d8419013e4f6467b8d0319621ef43d586b316120eb46918315063e51121d6c41b15fa153c67d8d2705f5027e1228d031962153c3de87ab0836105c64083d300561acc5f58afd05e2027c58a8cfb072e286a122c4190f7a1eac20b83ad07a64af467f82450d6651ac58a8b0901ca0fc452b546b875a0f4c3de87ab083a105c359946ea57b0eb46818cb1063e09161e987bd0f56107420b82450d662c541a58ad4848b0f4c6918cfb0a9e1ef43d5841b082e09143598afd162a2724693c397013e286a122c3d31a4633ec6408245049208dc5f581cb025a068c4c04d23987a340c658854f0f7a09243d5823705e22fac68cc12d0d6633ce08f89c89597183c34043d39a0632c419083d31a0632c41918c3d1902106411b823f082e51ac67f4a4f8d9e0d9a1e9cd0319620c846818cb10646320411b823f19fe0f4c10b869114ad0f4e6818cb103ee0c8c61e43ad9a0632c420c841b082e4f6467b83ad15960f4c691947b064233cc67f83cf1606293c1fb8b0b0d222c221e9cacb075a349c20c87b30f56105c33d83d319fe1e2c3af8b1914b2244e1f88b0a87a70eb469386170cf62b2c20d841927b233dc0ab8d0319621ecc3d5841707de10343aa878928f60c7c6798c3d0cba02bc342890d122a470c409830101aa343c1a587550c2e1974342891312321b0420b8d1907a61bbc37592bd0b5a2c4a68cc65d24e2470c486867e95970eb420d841927b233dc6818cb10a9e092411b841d082e51ec6798d191a460c841918cff079e2c0c5658421069633ec4dd82f10259346620d841927b233dc1d6947b19e6340c65881eb1a4e1974a3f831f042a30f468c80af128a4e1406c547f8cf6349c3d984190f5633fc3c5875f079e2c2aa3dcd271a0632c43d987bd0f560c5c1898d230f1633fc3af89cf8d662d121d6c4191a0632c420e83ad139e07aca3f8cf3062a30f406c80a9016251eaa3fc1eb1a1e03c461e4d0f815e03624e7c54f02ea273c685c3c1037e0bea4e7cd031962012c0bc802302ea342c1d6862b083610649ec8cf70a9e107437d8603062233cc4e780a517d5273e6818cb1139e30f4057920c939f10643de87ab063e03a467f83cf1a1e) (ReplayFast.packedGroup 6 0x17c46ab8d690d821bf4728491b92360db401d80331b7e12c4636491b813e153ca1e82c106da0a344238b59113a31b448d84b117cd2d666118d4b015e0db40198b589847027c20d841d0a9e01ac15f85fb287a0b041b6841906220c740548c6d00660a345acc847102603540918e208a9f027ca22854f16b2392c258847e96b3308c2a7891b186636fc5ac889f10920db4527c02d149d30ce2248cb50a9d246e1b6828b2986186c2588e4a8a9f308c636891b1c96153c2f08c388a9f31b448d8e4b06da308c0168c330cae153c6a586651c0a128c6df8295269a2d622a7c36d005a106420e831101520b6408f854f052130e604f94451bce016c1b6828b0bbe530c2518e211c0a130c0588d8d08c930ce48d8e4b18da0db4611802d052a027ca228de7107e211c450889d16b236fc2518e211c0a130c058848e96b30db4016844e923731b4611891b1c0a02c45ac8847102624447104be7889e36fa5acd21706d9246e1b68c6d0c36308c01694931a96246c527c2d90521246e0578847102648323d9c65d0cb6352ca498e0486db027c3d9836d1236339463694c50052308a48dc91b013e293ca628b590cba196ca6b4b59813e293ca62891b287a511466382c11a61293e1b687b3149e2f9c0148c38949f1ecc1b68dc51236027ca22862d149e00ac0148c3318a6522431b8c4705d2538448391f31596197432d94ec949f0db45ee891b0cf61ef412487ab046e04b435994ea86db246c3d9809f18e62d641b6802f0c32308ca4c831517e2537432e8a4e86db31cc48d809f288a32d41b684a508fd32d61248237026a361a1b6cb5918e6246c33d809f288a1ef412487ab046e32f465a836d181132f633d87bd04921eac11b8c0f06db1ac41b6813526ae357a65ac91b16b231cc3d98c7d06db092411b813526ae0db418a8d3e98fb130c8db91c123792d66639891b0cf61ecc000809f288a10643de82490f56105c6728cc729aa3304a4284a5196a136c66986b119960c6426180f1197a2d645b183f114d131ce48d87b30006027ca22841b083a50f403594c505820afc6728cc70c6231cc66084a519a6332c32d84c329c2123c458890698e7027ca62943d12363394307841b083a01ac15f86310bfa511466382c10f6600240008007007231f4327890312121fac3f3889d08ce112c298929319b213bc28b88f719ba196c2548cca92371ecc04f9445123633946638ceb0c6e31cc6f084ab29aa184c6658cd3287a130c16091bd0fce353e481864e98e71ecc48d8ceb013e511466387bd04921eac11b8c39006a533c660491b813e531448d8c731a9e37166e2802f005231326e2cc03006a2f726a7c09f298a51143de87ab094648ac35c8d4f29c62f726a7c09f288a00a4a724c7398e600a4614491b8006027ca22891b094a12c47138e0b1c9637b426191bd114a22c42478665062a353a48dc09f298a537a3d9d4bd0f66246c6f094f106463712a78c09f298a1ef412487ab046e12c43588e27026a30a4a68c1271391378666084b119d5246e3d9891b297a027c12482371bc2531409a93569bc31ecc48d82c1297a027ca228ce5198e33042528de0a6af1ef43d5867b0d66027ca628d8726ae272432e865b29a212946fb8127181d361e6df8d87094a38129abc09f298a1ef43d5867b0d660b04a22860f13921a0448787eb29ce375c0938c089b0f1ef404f94450492120426e87ab0cf61acc6f38c231c42130c09389dc8f67246c04f87bd04921eac11b87b326ae531409686b31b0e308c6798c6ca9df0354a4dc80d100202126c3c7bd0f56027c3598249046e531409682eb0582361ca4d865d0cb653aca76cc4129263162a75c09f298a272408f81231829361e3de87ab0d66092411b812d013e51146f68c291b0e31cc31b805b023e0214404890b29d3106c20b865313a60e644e6549ba9362b2aa73c63729c3183c327549b813e53141609445122a243c40987eb29c2526c30791ed013e51146048d37023e524c06a80b11ba1538630791ed18a5526e48a8813121a470c057830101aa105c1a58b14a6af1ecc675832b12360b04672809f288a331ca498de19996196c6984d3ba936243a698c60f0c6e293e32793570d011ecea5e809f288a1ef41248237047e1ecc5278cc7196a330461c9493095a1374665831b0d26337466984c3197a08740fe8a68949f027ca2287bd04921eac11b94c5062e04b46988bf11a6e310408f84a309b634fc35c946b1a751ece48d94bd013e5114a7094c50f6636fc6f38c2318da128c08f80af1c423814a4e84c30cca202c450848e8f67293c251809f298a0b043d98de0949f027ca628c03149e313408f8909102652726f0c249046e04b404f94451bc22f74a72cc5f024e51b26f0c7bd0f561ae404f944529c6047c0428803101e52723d9c09f298a092411b812d288a378425187b317ba016c6294de19806016c6d247b38f7a1eac04f86b9298a5114a71805b023e369404f94450f661eac11b823f095a17742bf8de113e227d42c28b2ca9c709243de84db18123054607812328d55386a5e809f288a1ef412487ab046e331c6608c39299f128c26d8cd31996130c5fbc6b90266048c4ee491ba97a027ca2284190836107415b82b900a6006c2fd831117ee33946638cb51982521461c80af299e128c6698ccb0986199448d54cf8832)))) (q (q (ReplayFast.packedGroup 6 0x170411c85c7145628ec26f8133131d53ae2e285c328a953a60268176a9cb051c0bb5421858e508250bce430b82170c50c8a170b0a2852a71c6cf0df9537e30e92aea98b11f46e14bb1976251b451a54c38aaa1be25d8c7bb0f522ec434986b0976338942e085c529862ec45db54c38b8a171ca628b892986137c4f64a358b8a28d2a6ec1c129aa329a92bd25702c5535e3dd87a90d655356294851f1caa533ea3f8e36a987092c11c94c2a993203c3f654c58b8217145db54c3814204ba5d8ce251762390c25984af0952393c6e18e090c3217142e38b8909be130c4f68deb01424b146138d21236b01648da4bb1976217142c28b9c976317142e18bb0a8db1eec3d486b8a8170ccc15153598b8a170c35e86bf18ce4d5e0a48514a477189c91d51c598e2184ca3691c5186e00e4a428451112e1fac9ab871b00725214228889f10124a7c0cd8a91255e0294006808717c14716638946d0c2617042e29359281600ec0178c3b17c24bbc0df831705da155c6218c3f0e360ccc8e2540ba94e319ca3686132986502c404889f121611449ab85170e3651c463554c3a8da184c2e085c50aae1c6c9ab94bda8ea24229acd4a718ce31c4a3686130b82171463d93590a3a114444f889710121faca059357295b1c6c2ab54a78b8a170ca3b5359848e1ea411c87b7007600bc61d8be1284a06fc17882ed244e312439a9358a933147463354858a52147c63d8c6728ff1b3494d54778292143aa36c2c105b60b9c61d942517c151562239238a84b189c98a5401a802315aa05c5c50b8e066c0df8be1296e021c62b805928034b1461f53578c2617142e3945b18ae4b148d48c3e8ed71f1c3b5532f94e6161c53651cd8ea2079c1f549238c3a24744918137113a47342284c598c323162362c6c50e760d6a98ec26f077e489a968c5b90b221b9c2e992b90e4948ae225920da75e193a8eec2e70c9d4706118932e9cc7018c1514e5182460352725c5eb0a0120de32d8d2680cb019441b4e27a4061a0242ec665015e124445b885d102a212418080d506920a42710c1f723c5386e3a385789c2b07dc8ee82949c17183c5f84e05a6f60a426fbc19b0aad1fc63f8835a9bdb02c406a4de7887e04fc05687e49bc3071c0da824c9ba302c46e84dd78c6e016c2324dd18cb6123a04fc637013d37161bf82bc9b7f18e49f24db18c6e19426d5c37f06d1369606580cd07d5365638c94009b0f02c432d91b3091d35a6019802d1cc5357e18581e307c9213e151835110ca213a6abc03b2815352e1fa86ee910f1f3421388870e4934fe30f86c105220d6409b883e9a6f1cc492c4d2b86e20ccc1504ce582823392691c62100760a52675c6210076348a672c6c70a013376a3f88fe99b31e04669c6230df9332e0548310998f00441ad4cc18c4200ec2274cbd8cba1a125aec62328a92d6e39886fa92631cc437c4887910e24c252ecb5b16ba162452e4cb58eaa1a12059d2d10ddd017613e80b300ba004a64cc5f3295931ce3fd889e988f311c48a868498db207444d91e698bf068c9574c5988a2314e8fa8680989b01641639424988f22748f34c4182724aba61cc333069d30ce98e81a89813147c2284be78cba25125acc0b10ab612423d9c02d17e1153e424828e86db349c147409f80b61eca010c36d16b2153c30a8c39052221043f591ed17ce008425284b116b20db42a78615013e51146f68dd10cb61a0448b884905220b04170943d181100865ac836d0a9e185404f9445004230e41488c33108647cc565865d0cb634dca498dd09873153c16d836c9867153c31b8b5906da30a630a8c0e8043008404f94451bda2d641b6854f0c2a0b6c5f8c291047f2104021c7eb23d900865f3809f288a1ef412487ab046e107420b84a309b604cc35c802118a6317c62c946d09862d8c1a58ae28043092411b8be70266128c2568b5906da153c30a809f288a106c20e8021050a08fc5f8807b287a01aca53804329320b0415f82910bf620fc42388411142204c3f58c29019e009461980af293a343c0918dd71bee32643328149092238542474c338f7a1eac35c854f1a7e34ac09194e898532f9c2568b590832107418d83110152035406c812318512fc63de87ab17ce1ae412482370266128c5ac836d0a9e185404f944508321074a7182e1023e0a444238813293a03545f880a9299130a670d81fd1b292fc65ac836d0a9e185404f9445188234dc5f88d3f00b60b84090921498470214601d2830c9d2f9e5ac836d0a9e185404f944517ce369431b8c23180650f41608c0e9847153c04f94451b4a18dc1b68c158c2a0b84607d48d05212f9e5ac836d0a9e18548f8836d0a9e1854a3b4bdd85c20a4a5acc36d005a00cc01d854f0c2a027c5ac8bdd1156212414782c105be50f45f384b118052f7604f854f06da00b4a4c803300760004a228bdd1b4a31342558dab0f6636c25eec09f0a9e0db4016949900660004a2284b10946314c62f87b318b12d6604f854f06da18545ee943d05822d641474bdd86da00b4019803b0a9e027ca228c0317ba302461484a5182a31f46074be797ba529c6234b5990821fac2a7836d05b6027c01694991237185432747b3898611922a7c91b1c961ecc1b6861b013e153ca1e82c1051e210c8f986850eaa106c20e806b057e18c413d94451bce10ec41f883d0bfa) (ReplayFast.packedGroup 6 0x200e2e187bb0f521ac45d0411b824a38dc08d8e550f0e19ec2268e090f621ea42e18e430f121464393c55b0eba2e92092d4a7194e113470485c50b86143c94d801d0bfa48f46f581251452046c72a87870cf6113470487b10f52171c6e88c71095e390c3c485270eba2e0a092c5c30b8a143c00e929b0bfa48f46f5811b1caa529c6538441247235ac09d86c105021e1c30b844d1c12196c21e8bb111661fdc45889191072251c22f8e43095e31c405880310fd9046ea6786dd0f0e19ec2268e09087a26245d88bd90f761ea42e085b70b8e11f46138803194e4a9409e802b07261cc423b8e250d6237ac29a85330986016c99588b7115e2024451808308ca0454092811b0bd22e540098727017224ac3fe532b9c4a113470484771bd6130c3c3865b091637442ad8c71095e390a401c47d184e113470487870cb626240e08d850aaa11dc7128deb0986016c40d86f90eaa200c093808890071ffc40187e723e611942ef86849c4300b4a1194b690370b0416e92ef19d11e1e3c38c711c9e17142e1881b1c6e529c287947f194e04e472a84b31c86149c25894df1b85206e3c38c711c9e12cc7218e4f0f0e31c42268e090ab6206c28b84b11b85206e2268e090496170411c85c30b8e2e7c5bd8e250986137c6f5932b13c11e1e727844d01a21e1c40d8e21096d47a61b88d6a9c43206c72180d1089a38244c4824b0472170c2e38e2528fe38dc2ad8c6d194e06fc23b8c27025e37ac65ac12109862762636c0d1047209042e1815703f208642ad851b14d9206e3c094c313111e1e7278e551036390c3c394a71c6e1afc2268e09016217042e184ad1b8600d430e851d08a2227c44d881512321bbc3aa85b503d603623c3ce55194e00c46368e370f0e207444d8cb48f0f04f451c80310b82170c0b18e2103d6367c3c385b498db28e42e285c30a1e04e4256816718da370a51cc529147132d68f38a39895a370a40dce55089a38240588e4f1036353465a8a39194e07e406c8811103a47a251cccb5089a382472a80b11472370c30e852308a2227c40a80d903fa0c6c6cf4cb5806200d46538a391b85297606884b69473113472a94a71c6e1464704855b0b86171c5bd885d9472389240dc44d1c12395452e8e4f089a382465a881b23d2329c190885d006633a252ec2ff0b06395406887b10f52170411c82410b86367c1f5821d0f1a07f43b08a5d14fa0f3c2ad8d6b29d638da42ed4a7064238dc674855b0c3e21728f4c03103f2149c0b54cb58cca02c440788b116b238dca538ca7006247a2539d4a7194d11362e285c3089a38dc2e38a73093e008c2874a73889a38dc301929a889b113463884ab1c9e12a42528e431b86186428b8a73194e04f49574a738b8e170c2268c71094a030c24f84a91c86370c28b84ab1c9e186430185f329ee353432e8989037e309c0179243113247cc65a8e4f01e2263c3ae86fd1ca9263e2e085c314e62e942c48baa889b53dc4c48bb10f7e1eec12582470f521edc2e185c7131e329c2268e4f29e653ec72194fd239e1acca7f875d1caa18ac97786f90dfa0f042fe86030d9e06fc24f82fb003647daa7fcbad09da2f0aa7ec989131e329c22694fb29e61ec43d4878f0f12102c685c24b29ee1eec8e792ef0c56012c3df82470f6e170c2e38179004600740a3849f0bf6180c8fb8d0b0df553ee4c78ca7089a393ca7b8d4d0cba10fca7d821529fa1d543c28e550c2e12843428dc3122a147444e9266a9fb17042e185b4a9f753dc068832ca9e733a42268e4f0c3653dc6a6865d29e653e640a89170d0153de2e185c729eb033433b849ea9e700cc4c78ca7293a53cc61381211c4953ce0df8988a9e3051ca76c6cf06d511362e185c70cd6128c2538e25093e370c72180a9006a145c2268a3b913e2054728498f827a00c44c78e4f0946129c6e18e430a3e07e40b18a25903a226c226498f931e28946e1815701a2092c11c824108fa309c2508e4304323894097851b145704844cc4a25806204f421f851f24ae499a4c7c5c10b8607ac0fc81f71c86367c4c78e55142f1e142da498f83f2390c0f58521131e07e472184a11456370a4c7c5c10b86132e3aa85b4899314d429984cb099249ba4c4cbb1049608e42e194ed1c6e263c6388a171c1228946f5847b1c4a04bc6138121131213b44c34a17976253b471b8a170f761ea42e184a70d6228bc51bc4ed146d28965d894ed1c6e2894514c4c31c4928962e185c7145213b451249858242130c4c2498fa9da38dc2e085c3142e263c3aa85b5095e084c51d8dc30a3e329aa76ca17294e329ca768c71095e28eca6a8dc2a9db170c94d86030b8e17142878023093e382421e85fd003a48f46f594a7194e1b3472a85111ad60a0409c85c1142e263c3aa85b503d600c40588161103220743f2889b00b6479ca628c269477285c3dd87a909661ac45174a01a94e38da4c7c98f142e1eec3d485c71402329c71286b1145e53546e184a11c12284c51cc4c308ee37aa518c479025d03f607d80fd0fc928065d885c3294e38dc5008a3909da28c2500ca3b142d263e50b8a01131e28ee2d98174816714740594a019402329a515c5c50b8600e430e91e7113e226c410891902ce1bbc09c813d0d7a145471b4a01942e12b42598dc318e2263c2d9878729aa367c0fb8a00931f285c71284b30496)) (q (ReplayFast.packedGroup 6 0x3b205ac11b03361eec3d887a9016e02d401a8039007631c46538ce902ea0c8c18f82131c9e367c3c786b31c861d8c5d640b780ba183430c86211c9e33a405b832101721b3c5ad40b99b3e02dc1918c71048e08e412087b701720e44a448ca7042e07dc52940b9816e0c8c638811b0336092c11c80b905e2309c0afc12d023e270205cc7a9047210d41e140b7848e1edc05b838d1b0a046c3d4823915ea0e5c9138b0c816f017411c82410d9e1bf466c83230f06390c6388d9f043a07f452940b580ba51fc71b811b033617042e28451113e21242ab87311b0a02d409c813d194e05dc01f804b184e33a440d8290816b114444a891f147237ac02e85c10b8a046c0cd85570e62230ca3f8e37087e170c2e380b516f625a45cc850101fa117436187e502be116c05b80b911b5116e02e947f1c6e170c2e28b990a66046c0c185c716f609745ec85b7106638940e9c4c50b961e820afc11b0b8617145cc818304ba2f643d482390b6e390c0af883311ea4b049138b6482bf02b405c8c710952382205ac451112a247c51c8deb016a28a402e947f1c6e3824a7b8d4d04fe057c21f84f508b502d62288895123e28e46f5811b00ba171444c91f311421f9c44f947f1c6e10fc3dd87a90b86171c5bc8965030614cc712845f0fca119405485e30c7602d4704849f0cd61ac45bf40b583a6046c12e805d28fe38dc21f8bd90b6e158c2ad80b1016a390c638883309661e848d58e4e88bf0174a3f8e370b8e17145bc853309ea046c0c1896504ba10fc5ec85b700be117c41e8a31106608bc47a88dd0ad6156c32d8e4325e6393c3e38781170515ae39e8bd90b6e38242b594f70b96353433088fe9463157c5188e4291b7236c7044bb180c618f42324a3980ba17042e2811b0336155c3988d85048e1edc2e392c508f634841c78c271c4a0b440d18059299a329c26f919d23d22d2a22dc5c30b8e117422d87e5107a02a42428657093e382248fc5c11655057e2e28b2682b7170c2e38b930ab61294704405d80ba370c0af84af1c86056c72a87bb0f621ea42588e4f0f121ac43ae8bac82bf01746e1847d02bd21762e185c70986156c532415f98e201746e1815b1caa1ec412587a90472309c0af8e091c4a04bc25084a30242390c72787890eba27a20afc15f00ba21746e148938b8a170c287929b003a208e2fe923c82bf01746e1815b184e31c412582390b8e3894097812113a9056e2208e55023617142e18823194e057c290852702b638dc7219239147235ac257847708fa393c14084a118e238946f58c271c1210ec02d80b109861fb44588dd0904739541258239294e38dc28c8e43095e11dc23e8c711c4a04bc6f58c270242049426184a11c1104962e285c30b8e275c27689d880bb39540928e550c3a017401a8039007631c46538ce9294e38dc35f88231b0a224c191831f0e36393c6cf83150ebe3534374865d187a247a449c02f184e00ec674803518e2046c0cd87a904720bc418f84350795017672a861d08a2226c48c805d0d7e224c3764a7385e211fa518c56503aa3824a7b84a709523534727926118e1236ea7b8d4c9127046c442c19b131102d605a805f091e17b40094787828e012c0bb46c5842a05d20f8c1eb02e903b67128e090162048c069405d81da395430e84511136246444a8137113e046c5ec85c50b6e170c71b8447247235ac53986c11042187421c889302761bbc376825103a21b141ad83590b1e15a41fa818111b6237443a88851066500c02e936a81db395430e84511136246444f8821112a04dc21c811b17b217142e180ed1c6e111c91c8d6b05021b043c38e43294e329c449813b0dda09440f88359146216543774a318b8217142db85c30b8e2ebc5c78187282a03f4500c8d10ff91e1e72a889b1232227c410861d0f0e1d542e285c3088e48e46b585c1294e16d465381eb11251e1e72a85c50b86111c91c8d6b0d82046c0cd85c1295a1ba2076ce550c3a114444d8919112a230c08d819b0d7e13ec280813d01da208c3c386e913131c6c94f48238236066c3d487b70726200e39a929e8f0f046c2e085c3173e04fe0c1825d0f8e4ba497940ed9caa1874228889511861afc280813d194e04fc09c8011023613ec0c1889b1232227c40a819b17b21ea42e085b70f6e170c2e38b9f16f6097494f871b0e6a1ba41c98595034a05d40bb882301da1fe463880f701a51136036923c82371e1c08d8dc30c3219ec3dd87a90b8a170c71286b11312200c500844d1c6e529c2878c41194d11363c3811b1b8618645d884f709ea28c4613844d112a112a226c7870236370c30c844d1c12196c21e85c50b8e228424784c31bd64b140368d21247a09f4318883c94631e1c08d8dc30c321134704865b087a17142e3802f124e2254450848f098637ac9628d2104fa01643f24a019312113470485c7090a2dfa4c4c7870236370c30c844d1c12196c4c48bb129ba53540928d85194e3954a538e3709da06fc613802f124e206c44a889f11422024248800b010d0496294851d1402329a08dc11b095e1eec3c3867b0f521ac40928e3717624cac27685c1174e1eec3c3867b0f521ac471281251c6e2ec499584ed089a382412582392846130c26f8deb14622792a11c5c716fd4cae3c3867b089a38243dd87a90b86171c23b8deb1c4a1ac44a3c4c31721) (q (ReplayFast.packedGroup 6 0x36434281eb09951fa601f92a102ed1e8631c805905aa0a8a3adc9e513e213b44f6473d8162183c8fe93851221198e30785c10b8a304c60e8c190162196c8fe890d122a22844098dd1092237b426f8ba709da2eda32fc5c50b8e016c02c85ed9be24b146924561842a17042e18a168abf17042e187810b6a07ac06c8d0f016234f418b8cce8a6718e431b84f999664b14664445b8d9e33620c2cc97030a32742618c9d01a21eec12587a90472171c5fb4185992e02d402e8c93030a116c64784f9095a32aa27cc5c70b8a4b14641847917ca016416a80291126327c13e80b1087a1574307865b1a9e1f9427c883c88b7324c02e8613006a113c44b87eb0aba171c2e292c519060b3c328871b08f64a7c64e8be5033604848da418599260614647805d08b611ec5f2445b806a184c2e385c519264b14641855d05aa034a0c2c47917ca03443dd824b0f5208e42e184ad193a04bc358812113e1034e906844e816b034402e85c5047209042db85c708b602d46518c9717960864657843d016218442998c8f006a148c2288895113e225c8d688a1101220543f5855d0abe12442f6865f0cc6158464992c508f6320c5f2805901a60b543f29277010e0a940c2871d0e421c7c3d081a48ac332bc6518c8f0a46184401a8451112a228405880d10472090410c855f091a130c64e455f8aba148c308803508a2226c48c88950fce10f45e585c50b6e170c2ad8561193e111c91c8c8705021b04a21871d0e3e20f432f848311fe234c2af85370a760184232455f8b8217142e38b870b12298a2aec5c50b8e18e431b8c830a6b4b14649453380ba14cc64f855b193a034412582390b86171c23b847d19262f940978cb48a671104058843d0b8a170c91c8c872536143c14085fd0272007423e923d17ca324c64e80290986016c05cc7e91146375a05ac45b01a2092c2e082390b86171c05c8a5d294e02d423b847d025e14cc70c8ddf183a130c09089d513b616144ec453388b602e452e80b50a66146471780d1049608e423b847d1bea04bc618812589860484092453388b602e452e80b50ab614cc068805d04961ea42e085c5047216dc3db85c30b8e2e8c5cf8b9916f625a439a8393038228b423e847704ba060c09781a513c2209426f80f711da38bc6ed8bd518321ff42eb845d005202046f3875b119114ce05c845b14ba02d438d94a701a2017412585c10b8a08e42e185c70aae07040df8477025e14cc71f8c311c5e37d42ad8cb48a67170c2e387211afe35f46bb85190ab607d62618b7a816b017470981f5016a14d43908d79098f070494f40b59c26529c6ff851917a6034412587a90b82171411c85b70f6e170c2e38735038237ec23b847d1baa304c097812113aa261c4f189e113be131c0c1873d0abe14cc05a45359c26529c6ff851901a2092c2e085c50472171c2ab8ba91bf606fc09789e683eb529c6ff8e130d7e01743088519087e047406881f5107222a44038dfb17a6034412585c10b8a08e42db85c308fa11dc609812f1baa00a409089df00b6375c29a8533098e020c4f189e10abe157405a41f584f609fc6678d3d062e12ea08ec5c50b8e18e431b8d0d258a3752069c03503ea047406947a190521e824cdc4f708ba1f9246ec4c319ad236e2e285c70c7218dc42dcd05258a36a240dc5c50b8e34a49628df48d8717142e193568cc30b0493b40b9a94e38cc70180d1049608e42e386611b7a387c23e8477025e02e2330c0d1089212da31dc5c50b8e18e431b85cd9a364b146f2445b88b629722e5c1c9253d15ae01a80d9098b20549d9445b81a212eca3f824b0b82171411c85b70b8e11f423b812f0ad62f4c6ff8e031bf6304c6ea845b0242157c2ae863b13c627544ef85cb0b9a131426385330a6a49ba31dc5c10b8a13b42c289ea8ad70344125823908fa04bc23b947f0b8e15ac7198e1f0173308405c8de48ad70344125823908fa04bc23b947f0b82171c22d855b1c3230746ef8121098627542c289da88b7034411c847d048218ec330856b043a116a330c0d1049608e409785c10b86171c5bd8b9f13c2137c08f8c188c7717042e1863b173e165434b8ba48c7717042e185930b2e1a5c5e0456b8b82170c3c18b390b86117e2c88b3c88b717042e18a6d14f2164434b8a7c83a718548f5415b8ab6339208dc7eb0c9503b60a3836a816f0bc498a40b584ba20cc0e9405d80ba02d46e1947f1c6e092c11c85c708fa11dc6138e251bd602dc72184af094231c40978e0901730484261812513a902de05a8dc300ba11dc6f58e25016e367ca3f8e370f621ea42c180b909621294727878f1c121d8c261815a8173160c05a8dc31c4a017423e8c27016e367ca3f8e370496171411c82410b8631c410e812f024207f44cd899d09da266205bc05d016a370ca3f8e37087e046c0cd85c10b8a02dc653804d02ee05d409c8147042235ac63882810172309c014855708ee38943988deb0242361402d881b010a1ffc3f280b1015e236a05cc0b5298902de05a8dc300ba046c0cd85c10b8a11f42ab8c270e62068c6c240b5816a33dc67440b580ba51fc71b80b50b82171408d819b0aae1cc46c285171c86535465387b10f5208e4120804b02ee05d40a381eb042608546b583e918e2367c21980b71c9e0c5c68e8d4c816f00d430c844f10b6227c6a6881529ee) (ReplayFast.packedGroup 6 0x499a4bac27f009601742e185c70c763924315880d0dfa1af430188f9093e203c4ba49db8cba09fc30789db0872276431d8e330a3a1afc96c926693b7197413f860f1b72236c4ef8dbc935723fc02e860f29ee1c6ca5389db135634d46dc88db1b7a373c13f865d13bf10fc3ae86bf240126ae30794f7006a113c44f8899102a47cc4d58d491aa61c8469681c10b86171c4a28657093e02a401180d903d649aa4edc80d0df126ae01a89aa93b310e42918be723ea499a4d6c63923b926ae32e899b8c1e261e629844e91ff23fc3dd87b10f5212843c486b10942529c02e860f29ee497c160899b1aa6261c4d4c65d0d0218e469d499b933619743078681121e1fac327863b0eba2d124cdcd471a921d7428c8bac930f354c40d89698cba34c247fc62d0096170c2e388fe89e70614003805d0b86171c6558ced009613cc30686130c22372472b88ff8942203437e86f90c06127c011855502ed20363d887a90f1e102c68581749007158419644f380ba200c00394f71aa2061467684f3000200d40148dc9185a38ac92f82c105da34940918333109d13ce02e80071956061467694a71c7653dc6a8827f0096200c2e185c7101a113c6e4925f058223fc4818909102613cc32b896892eb008c68781eb02f125be160925e91ff200c327480d912e1fac44f8815195633b4025880329ee35442e185c7101a194438d88ff1cae18ac37d860312d3343c24f81eb1223008c0bc48ff8e361c842638d88901b2254a538e3b087e53dc6a8827f1006170c2e382c125de395c35f883d0cae127c011880c90b31afc376480d913e20540258d0f03d605c40df81c1185a0ba46c448038b8a171c31c86370bd91ff60de817689e710fc8e1883d24e21b1c35f83cd1ada53c472b43578cba470c41e94830d8e1afc1e68d5929e2373a0c2c03300ba185400385c30b8e074c4238813113a061433584a3093e113c0548e511b69061600394f70516034419540b59b9247ec69a400780ba02d40c2800700660d5c0e98847102613cc70780b101aa048c71544f380ba185401981d310821fac16d84f3023a193a3adc21509ef06f40ba44f38cb602c43fe4357895a00cc02e8615294e074c423889d28da113c2794007816a06141ab8035000e51b4a5384ad09e736e4068824b047236d409984f2800f00a401a80071b9211f46164007a94e00d4014805d0f761ea4359800909ee001a32fc47d17d113de01480d1049608e423e813309e63062004cdb908fa3072003c60f006a002400180070b8a36bc46d865b0d022434450883d092213d42788b9c89e7048c22dc5c50b861d6a1abc18509e60d5c36e845b19da383c05894a71c76034402e84f70cbe1fb623e84b88cbf034412585c50472170c616812d05ce047c4d589ad09da26a227bc2c109ee30b408f865f29dd13de3d487b705e206fc401445b816a0614256805d06ae1844a5380d10f62092c120946d08b636bc6dc8cc511b610f435f804b0642189c6c78317019e0fac69a827f0cca52bc47c83cf10b23564434814712860d94199829b055a341222dc45b09ed1cf60a0835a89ef017430894a719b6333c28e80b108a228ec66b445b80ba18443d887a9047209041908317086a0fac27b873d0fda114422d889f102a03540918d988fdb017430894a701a2092c11c851d1bfe307422781bf08f604cc70c8895254e377c3f38d170abf130c5d8445b80ba1844a538451113e226c40a891901aa116c09186bf1c3113de05880af1a79116e06c8d4b0dde0fdc5a943578f761ea435c80b5030a13cc27b84ad01a20174125823906ae04b422d855f1c2623fc6e7455f823e0b9c25685830b8a1e042af880d0fda36d43f5880110c622ec46d865301160d4c27489ed13f60e9409f445b895a30c43f68c0686af01741ab845b0fda384a22dc8ff06af12b46628dcf06424bbc18b845b0abe363c66c82ed05e234d46ac880b0d7a34146ba83cf06e204dc1ab48ff8162017430987ed1c5e28ec22747ed8c2613142af44f7a94e1ea411c8e3b19da395c2b092ef1b4210d427b473d8c26047c9dc44f781a2092c2e282390b862db42108d8905e230b409688fe89e7061405a805d0f761ea433d86b30e7a529c48884f30cb602c43078cdb1c7e4bbc3408915102637b406c811f03d63074052817489e719ec06884f319e2158419744f38cb602c421e860f0b8217142e18681121a24548f988a1102637442488ded01b2048c08f81eb0b6a1d54279896f173a13d427b899b24021fb43188053247a376a279c60f0b8a13b427984f112ea1fb490080530c6218e431b923d1036303468482ed25dd2446a5380d104961ea42e282390b8637fc6678e130ac24bbc21a8d9316da10846bc82f1025a304c47fc11f0eb51cf63dd87a90cf61acc05a8185294e1cf46ff88d381a2092c2e282390b8637ec09981230eb51cf602e860f294e196c46488d329f2013405887bb0f5219ec35994a700ba37b406c81eb0e7a18b414d8175014a047c33148d38cb602c421e87bb0f5219ec359805d0c1e17142278db911b61afc340890d114220f4248896f09da25d2464c65b0162132e2e085c3113e226440a84ca9053130c48688a11ba11cf602e860f0f761ea466b86b123fa1cf4331890d122a228444e8dd1089e130c662847919911ff62e085c3108e210c40984cba3e6))))) (q (q (q (ReplayFast.packedGroup 6 0x108c05a87a904261ec42e085c30b6a1ba618f878a8acb48344934563816a108c212c2132799108e05a8007186e108c02e86e918ae18dc4ba88ff18ee183c21284c9842a4f32212cc7718f6277c9ac94a718ce10fc3d887a90b8a170c3c5928d188653dc62e865b240225e44bb84ed12e1108e3748c5712ea23fca538c6717921eec12587a90b8a08e42db85c30b8e18ac977856129120bc462584350d660d14096832d16da116ca7b8423084a0d2c62e8ae315ce2ba42b2856309911ba64ba88ff18ee529c633805d0f76092c3d485c50472170c2e392c50dd231ec977856105e210d43598345025a2db422d834b15ce2b942768ae88dd3171c2e292c5187e183ca538c67087e4d644ec89cf123a277c374871b098d277e2e085c30eaa1d7c2da82151895273e31c827d0c1e277a4bac05d048e1ea43db8c4912ea0e3c61f89cf0e6a52d463d49df907a1e3432d8c4329ee31724ecc51d08ee31424e7d4a718ce17142e1919d188a0dc457c8af709da2bd24d5c1bf253d25d62e385c5258a315c62488ff18ee01743dd87a904721edc91382e50d6625d417692ef0e6a31ec3908ac492eb18dc30794a718ce10fc2e285c317c2016c8ee89030fce119c4ba878d18862db42108313189525d6a538c670b8613d42778ba091ff47142568c508f1b09fc307948a816b001c02e87b10f52171412085c7016a1e3447f87550f121e3c31592ef06260c7c160927f188631dca78865d0c1e311433f890d121e46b43f58975189226ac61f92c505da315c5f089ad8c6e47724d5c6391a5525d6307831f29120bc461f89ad17c123fe3c680b5000e1eec3d8824b0f52170412085c311fe26ac4ef831f062a1acc8e783eb12ea276431594f12912273c7238d251b4235446b68333079e2b6c2c38adc939f09043d883eb04961eec8e789cf1ace366c6a48d1b079e0ccc56f49cf84961eec8e785c10b861d8c68089cf1a5d277e3dd824b0f5217042e18c6b18ee1d743b18c7b189618ac1899489239e310c3598c3f139f0ccc574858715d526ae3dd824b048e1ea43db89cf071e26ac6358c77189230fc3ae876318f6312c8ce8313188a473c62186b306e20ccc56c49ab935606fc4edc0f102e9276672b89d91c9126ae4e782fb12ea4bbc4d549d98ec6368a4e7c9cf0df218ac37e85fd0d9e155402587bf0f76092c123823904821edc0ba8177003a47dc8e78315062608724e7c97518f626ae72b8e490ec60c7c6d1497592ea1d743b08c77063e36824bacc6b1c8e1d7c18f8d9a91ff02d43dd87a9139d208e707855b1c751e3665180b51956001c61b87bb0f62092c3d48239063e0c540748c8b0f1e473c35984350ec6132e5ba8aef069627ea05ac007016a0c8c61b40b5862e0c843dd87b104961ea42e282390482170c1f580b50996529c41183231886312c63391cf02661ae421a878d29e2311422d8b6d079e0d2c56f478d8472090410e8c4b0f621ea43c68c7b0a321d844c74823896231aa265c32318a102d619191c4800f01742e185c7000e53dc0c280b5094e19ac251849f015223fc2658cb71a9234d419093cb104634ba47fc0d10f76092c3d485c1047209042e18035198a36f46da81330d720c8409189f113ea08742c489a08997170c2e3866b093e02a425184a700ba132c66b8e1f1b6a0c849e58d991047227c40a880e8997128c253805d1046132c9e5482381a208e41208cc51b7a0c846c7821d03fa048c068824b04721a4c09989a0901f07f406c44f3806a113c265c89f102a0d5e091949c816b001c02e84f3016a0d5ca7b8c850c1e1284647803509950d5e05a800729ee32142798ca306ae32bc4ec8be7191e245423e8813193a49045f2435780ba13cc05a800729ee32140c28c7f194603443dd824b0f5208e4a3f8c9f06ae323c23e86b1193a2f94097880d8242116a1abc62b0cba157430783568b1f51fc64f4357806a203c8ec86bd290d02d62798185000e02d402e94f7196e0d5c670858f198a19743078cd70d02245440992410cbd163e32e80af0c1e10e401a89d919e2529c66d851724ce498444a889f11320f34461881523e653c406c86851972163c67248038b2a2e7a1abd4f7196e197430784a1198a00d44c340b580ba001c27988ff016a529ca7b83571046200c4068d46900753dc35f8803101a354a411d4a70f6209046dc86bf0d8e373c6ac856107d653c21abd4a70c1e53dc1ab8d3511b636e413f865d087e389a1abc60f29ee00d440683570e364a7c0cd81bf0382113c5fa8d2d113e1c8417488091aa652dc043862b0df634e4029882290070344401480d806a183c265c44f0cba02bc01a84ca86af183c06883571006354a330d3af24ed0d5ea538d47087217042e1851d24ce226c48c86e90eaa1d7c2da82151a5d02d647f805d0c1e53dc4d580b51a9234d421c94a71a8e145c933889b112e24643f586610d7e0d5a330d4f700ba354c4ef866125dd0d5e3ae86e8816b09fc47f805d0c1e53dca5389db13be20346dc843f06ae243405a480d80ba23fca5389db13be19743078439006a25d440786bd101a38fc28b86c724c235c41e680ec901b18ac40686fc93bf53dc02e87bf0f76092c12387b70b86171c31886390c6e206c315880d0dfa180c367849f003648f468491cf23ed203e01a84390cba09fc47c883d2402203c44a8d0f0b2e) (ReplayFast.packedGroup 6 0x14f40cf8ae901f62802324ca6d0072177c07e86370c720de440d873108a2227c4248895026e17943188d0911fa24b46ad86cf06d22d0c00e8649057a0a441758532925b17042e2813b1bee4aba47ec36f06fe356c09d835886f329b401c89770a6618dc31c80fd0c6a18cc2ef85e50c624b4c38f864906f2342491e847b125a014c516812729990de601c84511136246437792d307262ac42e285b70b8e4b141758adb11fa21d456e8d5b06f20dfc5444add8072114444a813702760d64a0192ae95b70bac2e1873915292ac62e285c717a24b145e749778bbe17944bb4a6d8c6e18e407e85df0bca02d429a8533294e23fc01d83ab103614744bbd2d308a219249a748d5a8960a422aecd0905de01ac6e241a1a8fe0eaa0cecd5b258a33e207ec6390c6e20ec2ef8a6d29d603f4516819d0342055c0d192a50756157446d8a150c7711dc31d455d827a147c62f43ab8b8a171c68b92c51bbd06860ce86390c6e20ec07e8a2d05d229b42ef87b10f52001c05a8535147614cc4bb8147233a0114016819b06de05e414882110426211443d83ab0e361be40ad878e833b18e431b883b01fa28b4174881b0e42067405a8533005a239a0cec7a90f6e1cd407e85c10b8a055c952855681fb29b431b8add0aba18e441d847d11b653ac31b847b1bbe2ac456d813d17a218d42ef85e50bce17a42db8451255e225444f81a1033a230c410850109fe05a429e81d111aa20cc07e8ae98b8e2c6a558c51f15612b760df897695b700e4558c47d11b529b631c8637107618c412387b7071a29b42ae8add1a122ac401b802b0a662b8c6064ab18c7218dc41d8a6d0aba2b7468482470f6e0e343188adb0a662ac4571c2ed25392ac631c8637107629b42ae8a2d03462ac456e87a90f6e4a7c39a8a150c7718dca3f8ddf0c7228b43dd824b0f5208e428f851b11b618ec25784ad1bb6315c56fc12f0d62203256ec6390bbe18c42e285c30b8e4b1491e847b19f22fbc23b801d0276068c46d92af0a3e143c68b4adb8c7218dc41d82df0bbe0a4442087eb14da2ac494f871b0ca92ac612387b7071a18dc31c8631254a11ec68480a5253929b612387b7071a18e431b883b0bbe18c40ab85630a660b7c4bb819b037e28b40168291108e201c52e8d09010e014c17e82bc94bb48f40298086945b17142e38c0d258a2fba4bbc6390c6e20ec0ab85630a660b7c94f871b11ce00ec01688db08ee11f460648e78bbe0a4442087eb0ca921be39a8556907717142e38d77258a33f208ec4ab023a21bc0ad831d00ba206c30880b50b8a171c41d92c5199237546ad8d3904f610f4360866512ee23da41dc05d016a206c3088cb31a1a342467c8cf504f610f43608665107621241e9847b17dd0f4e170948e823b21bc0ad8535016a001c02e86310bd2179c31c86370a66206c51d84ab023a0f4c6848cf9247a014c0368a2d17de00b4a47883f063a33d405d87e50282529c68b43d380ba17142e392c5063a18dc6ad84ab023a17942f18d3901760c946c883cf06060f4c8e1883f11cd28ee2e285c7280128e6420829094630bbc94e486f8a6a07044374a2d85920b845f7486f8a6a051c4378535000e4714a748c5090df01140bb45338b8a171c299415b8a6a02d4003805d294e21bc66d8c3b095612c42598ccf198a3384309851708962254461815b197214d436794f1000e02d461d87b104824fa4514c623294923fe39884c690df14d4a53800700ba21bc5148a3111fe31446338c6b0946318c62e855b145a130c23b8c5694631c6ca5384ab096212cc6d78db91b7a156c51684ab1b5e236c30a85c50b8e36d42618da9258a3414164865112162124148802d08f6301a516c5c30b8e2c7a4eccb7b0b222e4a437ca291462273c29a805d13b211dc30a94a7048e1edc46d8db91a0a131c1c78d75233a3564363814106e20d64435886f109a21141528001052127664e78535294e001c4ec89df145a36e2518c535294e001c5148a3118ce12c46dc4a318b8e17149628a29139e001c51689d918a128b62e185c7095612c46d78da9096636f46da855b09862ac423f80a5253d28a64e7805d13d718544f3c03b1a0d277e8e28c5093b314d400385c30b8e529c25684a30962319c6358c6318ba315c2ad84c3163d273e16d805c8a6b02d4003805d186e157463f86150a6a32ac2588c8f0076113c44b89778fd6163a4b8c37f06cd163e30a82db0c9d14d602e80b518fe18540038c370b1e14d46578971192e12942548c8f194600eca6c4971816a31fc13d853500ba18540038c370b1e15746578971087a23e48f988f70fd6192c33e89770eba323c2578ca292f3170c2e380c3093d163e32d865d192e53dc64245358b1e19ec05a8c7f000e30dc02e87bb0f52170c2e38423191e12bc65184a5192e156c3588c9d1722130c23b8c928847185401d844f113e21248f840b580ba02d421180470ac6157429a862b095e323c30984b3195612a464b829b058234ec8fe45358ac632bc2b1897100ba18442ae8423016a1eec3d484a9095e12cc64b8c8f19561ac464e843d0cb614d447b8977023514d62e285c704fa259c64184c30a6925de47c883923e6227433e86e7089525c62e285c30d7e1b0464f9455190d158e21180b5096602d4211856312e212bc10992ef02ea17142e380a508fe25d696282fa92e3)) (q (ReplayFast.packedGroup 6 0xb84261948f1bae22a4423400980aa02e408e867b29ae51fc125823900122fbc68b8d130a36346c257812f101a30fa004c5c10b8a055c1bc92a50aae1c6c08e867b29ae51fc032844901f6497c16086511212201c004851b088212bc25085e717c200c433145e780b600aca5b808503462bfc6be44419b020eac6104009801235fc1d5c02b1b9502e602a806502ae0eac2f385210172346c1bc819e8173055c25784a1095a067c1bc824b047204bc5f78c3f1a1a00ac05c419f8f5217042e287b7033d02e6058844100aa047c02d87bb0f521ac421d85c50b86171c2f68e3b1c56143c2618139129202e22f6c43b01f617142e185c70cb651ac70c92390a1e4a6c6b181390d7a0a0493945e78f76092c3d482390b8e30c472484af094212b463d812f1c261ac471784f9824251aa1d5c1570f5217042e287b70a4e34a41bc819fa54a21ba032c157049608e412085c70c1e184408e8c311cae12c425684a3043231ec7248e13025e0194717411d849608e4a3f811d075612bc25084ad18ee30b471d8e0f033e38aa1d5c24b047230847198e470962128c6358e031c3e067e0978124823b51fc2248157049608e412085c70b06146c0048e3b0962128c70c812f18ce08646ff8065898604840fc899680ab17fc27c80550c261134308881b0c1e17b405a84b108ee12b451d84a31bca3754a3f8c6d0755015e011849e80ab17fc27c80b500ca015402b811d033e113208ec0b51a12055c51687a90b8217143db85c328da0de441d92a50346155c51a873528fe28dc1d5405780aa17fc27c80b500ca28b40ab805728da04742f392a4823b28bc0d185e71075015e226843900ca28b449e88970fd603ec2e085c500ae155c38d82e724ed015e2ff84f9016a015ca6340558bfe13e405a8065145a224c1d5843f00aa206c315811d0c920054027923d089a17f449e88970fd618ec37d46498bfe13e405a8055103618ac08e8893075610fc0328a2d005611dc226893d113e225c40487eb0c764a7c0cd829b0df60b042fe8a5c8c77019451680fb0e361cc493b82e91075047644983ab0a3e18ea02ac893075617fc27c80b50a42224c1d58065145a0b9c221811d0bfe13e405a805700ca28b40158ab10b6e10fc324871b0e3a4a7c0cd8477089a24f444a889f1186208440484ff0a02058c0e880548c93019451680fb0ca2242444e893d0c7711dc22644f98b8a171c27c4635805a30522f6c5c50b8e17b22ffc065145a00b42f4453d8cae196c4bc8d0c889b17142e3885a86e7051c0bc4057827a04ec1b983ab0db2015a0c2c19b03410306170861523b60034a59406588f611346c887a90f761ae468480c100ca17ec07d8533199218540c282db147625e46ea853d0c6614d229ec43d04f617142e185c7294e0eac5918b3516760a3c24184f52821113623d87a90f761ae406080650bf6170c22680070a6a28eca53856112f20eac6f28dd50ab62cea226c47b089907ce1ee8342830b11ec06080650bfa18540c28373006e3854a3f83ab0a3e07ca1b9c5c50b8604e409e85150755030603285ff1036047423d80c0823b17142e186bf0d820eac91c805681830474664827b1a1201ac40d861100ca18042ff85fd0bf603ec1b9844d000e14d416d8a3b007e1b0c4bc83ab1baa10fc41e86651a72030401281470c92015a226c11d0c6633221b9c83f0c220b6c148803b03e5047668480650be203ce176931480cb1ea43db844d1a12019402b853d107603cc6648533023903ce22680f303e711f46d4411d8c6a206a079c06500ae14f441d82df13d501962268d0900d601ec55880fb0f76092c12385b70f6e0a041aa811d10760e3415e82bf05820bb466491cf0c2a53dc6ea843d0c76206c46d813b006e0a4441f8847026e204ca3f83ab0d8e0d641ad864906e628ec05887e501b203540e781f301e60192324c2810c91236e68482ed19921854160828101f6001c29a8a3b294e0eac3638649a9ee375421e828f107e20f432d831d1be118ee41d87a90f6e1b7431ac7210e6a2d0a08ec44d1a1228c41779337023a18d46648d090a66206c3088d090d8223f4438889d08fa36a401c852908a118d608e8633806e17a607d855d8c2a0b6c607411d81f61eec1258007016a28ec6648615239e0474a7b858f1be2375448391f323f914f6226855c8a670bb4a20419d803a0da202bc5c50b8e067202ac08b010e094c02b8055140214f20d0c5c10b8a03f6398855681f718dc31c85c10b8a03f407d88db08fa28b40d080b50a6a14cc0e082e1005a155c38d88e6834318dc31c81a1103618c407d88db08ee342407e8ab10c6a18cc2ef85e50b8a16dc2e1802b0bd214cc1709209107e211c4228843026e230c40f891910ca23f431d83ab0a1e007415f83311bb6049c1a8463b827a148427f81670a021bb437781830e3e1ce49b145e981f6236c31b863901fa11dc2f3c3791a11068607d88db0c6e18e407e85df0e6251fc23e929f075628b40cd8477027a00ac68481a102ce207442292090a660de6175925e834303ec46d847d0c7503ee31b863914da03ec0cfc5290a3e068440d40fb94da00e431b863901fa2ac431a85df0bca179c2f486310b8a16dc2e3837910361cc42288895113e230c4108649258a48f423d8053145a24b467c94eb075604f428084ff255e05a43f281d10306) (q (ReplayFast.packedGroup 6 0x56c47f8ced1b120b7c29e45e789f2003c2f3863b05b633b231dc03900aa184c0048451112a230c450813d09f218ec32484b319c119262558ccf0ab614042f588dd091518ee00784f905b6179e01c86130012114444b87eb113e21244108895118603ec328871b0bce184c01c800908a2227c424829119d9179e255813d02d20a4466784b319c2121c2ad8cfb24b514f630985c10b8a14d40ad8ced00760a44a4f88470e36201c2ab819b037e52dc61644f9801e01543098125016a002401c8451113e202402384ef0c5614cc14d8323058230b46e58d8889df18ac175829a801f003c47f8535027a13ba278c7cb262513be47f85350072184c0048451113e208439885c10b8a37dc0b3448799c207ec65f400f801e0b940f9c12505ce0b6c5fd85331975003e30980fb001e02d400481a18072010e9068450801f015400786130896010c44b400f80aa002428b8535001e00bc01d8be919c206fc1098174801f184c21d80fb0b8606840f987e7090e20f4007846709da2562243c5c50b8613bc2788b3083e7225422741a18c26195c32d8979199e527c148871b292a26ac609412580aa10ec07d82470f6e049400380b50a6a30fc65994a704f6185468b8487034223fc67e838f05be467467c86c709f234140f9815b0522349441f853d107913e609280b5196614d40038c3f294e345c24381a111fe33f416f87bb0f52170c25284af096211f468686b11a360be42ad8abe834334a428e851903423412243c1250a6a001c61f80b51966529c68b861509f234a424386bf0336179c68281f313124b4a2f3cd29294e345c3d887a90b86129425784b11a1a346c69287890e4d13e60928535016a32cc30a88ff19fa0b7c27c8d0503e64d4227cc125016a32cc29a88ff19fa0b7c0038c3f0f761ea4258847d0d620be455b4487824a14d405a8cb30c2a01543d487b71a52121c39a8cfd05be1c84a4f8d0508fa0be455c448783822852092c4f91a52002402a85e71a0a07cc3098451112e1fac44f8821090e091c3d485c104721edc2e192af02d2066c0f58125253e346c38d87310b6a1e14a2d8cfd071e10cc16085eda89e2bd2092c4f9024a34a227cc0090bce34140f9861308a2226c48c84f91a2e121c35f92af110a1bb2092c00900aa179c68281f30c26114444a88c3114213e468b84870bda34342ad85010bd6049424545ed801213e468b85e71a0a07cc3098451112a2284461889f102a17b444c91f3112e1fac07d84ab12f2349432b85f30c0619f432587550e361bda2f6c487187e07e42ff85ed1a1917fe2ad8e4b16b117b6a7b8d0f19e9179e27c8d17090e002402a85c30b8e11f45f78d130056179c68684c300262dec307855b1a4a12b468d45e79a262fbc0ab824b0472090425084a51a36086461f812f091307e4515401380b610ec07d85c50b86171c261896516f22dec6eb84f51156228c009848911ed13e6004815700aa091c2e287b70b86171c22384eb24720e4427c8d0508fa344ca3f929b0a1e067c30180230726127c68684c316f22d2c384818728ce14ea27cc5c5090e00242e0861303e651fc94d8d290d7a4b4c957871b1bed121e2e285c3027a04ec68b945519f107ce01c803b016a32ca0d0c4af1a3504962618d12823b09ec479923f10d101961bf87bf049607ca004c00900aa0474092947f00ca00dc30a81a10a3e06146bf82df1a0d06860928065006e185400481851aea0b7c14888410fd603ec32741858b82171439881c90aad049603280370012015407d85c50b86171c0928d051b9e14846dc84472472143c94d8d590272008c2fe86bd0c06127c6d78185180e0684518836f05b634fa0d0cdcf0f521edc39a94b51ae9049603280370c2a00240ab805501f617042e285c30b8e14a49568d29088e48e4287929b1ae204e4011801d0bfa1af4301849f1c2604941ac836f057a0b04a4f871b0aae06140528c30830b185413d843b00b6482441f87e70fca20f42438dd6824b51d44384065801204940328185198a14a4678418582ae17142e1818509f214a495681a11a5113e62e285c31a0a36e40d0c2eb0a1e2b2494d418582ae091c2e287b70b86068468281851b7106860ab82470b8a1edc2e18529255a34a40c2c44724724a6c0cf838d0bfa2b8a032c12500120154a3f8db919b6345c3098039030a14cc6bf8157183a4a940324185a8fe1494719862b0072170c2e3873105d602e437c829b0c061e0400b80471c76127ca428dff1192113a092c00900aa147c2908cc51a0a373c299811d88b211fa05cc62b16b5019694f82e903461c6c943400988fa055c02a824b0472171c0048065095e128472d811d28fe12b4a6b812f024a02e461d8ccf09f2335a092cbe9182630c4616827b0c2a20dc479411d82ae396c25087bb0f5204745f084ad0d62198c616411d82ae396c250824b047202e461d8ccf19b604bc0928cd68173185417080b9296e2004420920881730b8430a80fb03360a4442087eb13121942032c0650172047428d8cdb183a1854170802d00b60614043819b034606846bf411d81723384610861505c200b408e81859012242c8f6411d9842016c2208185010d02e605c8e490a4238ca05cc5270a3638fa032c5c50b86171ca3f850f2536008c301849f0172149c6788c311c26019471740b999c2308470f8e0300cb) (ReplayFast.packedGroup 6 0x23f6a0382d705ca3a2a47bc0af0cba0c02473c61d08a12376025821502f1236e8e8817891a7161496048c98932042c26b48ab807e06fc0bb488584d2506a1bdc70506f516962d2936690e312c4098486f83ba15f242ec66f093d216e038824c90470ab41c7481b85c6501a406c5230a523f72400c63905451efe369836a8e4f171c083824c8def096c0d246c384aa097c12d897e8cc7167c32fc8e1118d19265288b0d02ba284231dc4ed0b1a3f5a31ac3230d6917fe203938c8bcf1a9430545618b4212549e785dd046208d42bf87af10a514f63d387af0f1113e63ee931c891309d4099448784d210ca220c257040107d6a4c8c5083e71f2c9fe40c19c2653dc6a940658d820d62009c66108a1003e00780c1002637240ad800f00ca03043198cc48027003c0608db5001e01940608cc5002601540f9800718a2382c63e8daf12f2195c69841f3801e01940608cc500aa004c01b8e0a8183019400980550f761ea42e085c703e6016c22080090056030433d860f0d6207d48f6890916fe2e9c40384df010907d607d8486818311040f9802b001211f4032801328fe07d470c8cd71c5604f430a80c1096235f463187311c2a51e46cc41f58012055c02a824b047209040fa812f09f2130c29e84a10432128c63b84891c8d14f63dd87a918ba37fc35c88d289f303ec2e38dd713aa1f9c0908903123630ea0fac5c30b8e12bc25284b11c8e383c41181f488830154a3f85c30b8e001c0ad94d7088238ac63b84af094a391c7078823128d110600381f300ca004c07d8441090f18d466b445b8aaa1bea220c60f00aa47b4481890b0fce21246eb84c3088230ec0168290888303ec2528635199d07ce23e947f00aa170c2e38c1d03e6001c5f084b1095e1294a6b8c2118263064261855b172107cea3f847d183a0154004844129ae07ca220c4b1095a128c5f08c2118da304a0f9cc190496170411c85c716fe2e9c26184df18262794252812e80cb51fc092824b0b8208e42e380b502ae0024032847d06f24a94a368a2f03e6307460c813508b62dfc26f8ba683e702d40d18d7f1afa092c11c8135024e116a032c0b50012004c007947f024a01546dc813d0a66301c01580651aea068c6e58805103a059a032c0b50a66301c3dd824b0f5208e427782eb008e31440328321025a1acc93a406598a2055c11c82411b1e085c0fb8a428027003c092801312de14cc1738c0680874cbc5374013801e092c11c8241008607cc0ab80090882004c243847d025e0b6c65d80651876335c5f487310242496410c89988027003c009848785b63312009c00f008607cc004947f00aa129423e84b1090e183c16d8cdb199e335c5f4813d18fa004a243cced05c230b20f9c53511fe07ca220c00f28fe015411c824102ae002422082db198a336c25284af199e335c670821b090e2172220c4410c2a0b8401b947f09f211f46dc8d8f18a204f470a44f9983a04f43244441847209040ab82170496331465f8c3b08fa07dc5f4812f1456335a021c2df05d2197c662400f8c26003c27c8043088214f416f8561197e30ec003803103ee002409e92de8ac30ba43098125016a002401c813d0ac114f6220804309f2003c30981250a7a02d40048039027a198c2b0c451113e20842998c010bce2f8229ec44109f2003c02a853d0c26002401c813d08a2227c4108849052218ea29ec00702b630ec63b803b1c1511060078561088217fc27c800f0c26002401c813d08a2227c4108849052214f22b0c4490a6a056c2b084be8cc700bc02a86130012534c6e544418bfe010c1c984f9001e0154309812501f602d42998009007204f4228889f112e208440487eb1b9619445f0871b24b2518c22045ff85ca010a29ec16900cb17042e181eb142e1b0a021c53d11fe14d400480390c26114444f882109f204f4398866300860b042ff83cb0336058c0928065001e496422487bf0f76092c12387b70b86171c16d86c309de0c8400a80170626473c8fb85fb27dd17fe0928043058214f4398866300ca496447f85350072184c0048451113e208444a84f9027a003c37b83b10e4e0b6c46188a10582049402a843b01f6092c11c85c30b8e30ec65c8ce105ce0a0436385ff17d220f4667806b0cae04cc24f8017014d1c9e03287bf0f76092c12387b709de00541898407239e49742fe91f68def1cc492c88ff0a6a0b0414287bb04960f240cd816305b61b0c96a8313239d1b0e61d81f919c10196367837f06d20d9c00e80648cc713e429e88ff0a6a04f40048731008608e43d484350c260b04a6383ca8c93300470a8be08c7730ec2f38cbe8a7b010c092853d197614cc1738bfa8a7b0b6c021c00f0c26010c01d853d1892001c0048451113e21240e9453d808600ec30988ff0a6a00249a84043801e01543098125008630ec05a8533001200e45f08451113e225c40487eb0a79179e0fb8168808703ec309800700620024021453d81f6194438d94b703364a7a27cc00f0c2651fc09280fb18ce001c018800908a2225c3f5864f28fe13e416d8cda89f314cc1738c1c801f015400784f90072184c0048451112e1faca3f812501f614f460e85330b1e336a29ec61308a2225c3f589ac89f3184c2e085c5016a14d4a5388ff19b635fc01d82df0522527ca4a871b183a06fc2ab400f80aa003c27c85e70a6a)))) (q (q (ReplayFast.packedGroup 6 0x484a5a4c9210ec92b6656c8b489b031a5c3c74d178f96360468b4d538f962d145848d5314ad4c769378bd0a633054c2895313937a2d0c1cc89b893cf18844f3531193960fdc4c9530984621772983c93b28dd2b661a58ad8a5f71ebc3d3921ea5d30ccc08e4ae793da2b9c1a58b6a95db27e45b9834b15d9282e511898d0696282a03cc46d00f14b9e119838e8e7b1b0439e4d998f5e1ed46cc40ff81fe0cd2970c1cf08812dc63e28b70909f018c4274df58b2a37d296ac30b019d4b4e13a9318a5a30bc4176838ea58f0e341778390a55b032491c52a58f9a109a941c53f08fd49d631f8474a4e746b44bf5271820e135a937d235162949ae3e587cd16dd354e0e78d52a42b18dc51d4d3b805a485250fca1f0732288a1d6cd3b07592d3638187051699499e131825704ba27fa91cc67106212f4e1198bd2803f17c491c401b803e006c00a82ad234a01e2930cb7514c20fd45a9525d9046181a92dc32b065e0ffc188524b9442094452f5241850e0a0c195523f81d204c291ec32d07d20c42101c257040548e62f986ae95ef1c0c57b523594ae0fc458452138f7a1ebc3dd87a7242502fe367925c817b02fc05e824ca44311fc2a68474a4274a6415f52098b262f428fbc14902e146d61cf91b4a34708cc8d14bd5874a0692347c68f17a947c62c481d123bd354e2ca8d53145947ae1308c42a3d352fc39451e195fa295c5a28b2d236b1f14128815d0dce46d28eeca3f23b7057454851d988fa12d28e2c37d27c64ffa446c5050db520be2fe86030d5d06960ae825b07ee165c499888d111e209441781a4a36b06043828da0a357073c3fc4193871a0e2c0c982baa347090c0994e378f9638da731d2e725e5395612e8a5c996b0a14144838a834b32d40d245e78d52179a497c1971caa365237bc92f0ded395636c83909c9f0aa403c4e4b808a05ca721c289088e1b643054e3b875e4f0435dc2a70d7538de68b93ad27f5389e12e815d25d24ada47ec6cd0df5206e40d88fc9c4b07742894e15814a0bf2707c1130499382612b8994888311042e84d998b0208ec2a3483184ba06046cc41ff906207fa6fdc6e715210f5e39d83d69beb4ea4a184deb85b60b0c74f4dd58306372e3e3935c9b87370c82582c32121370e16d82cf1fe136fe17382cd05b23fd2515c25d14ba1b9c3cc8a2a9b47532406c4da1a97e1c926cfc7cb0bad366697485d09b27065c1c84d9185b23dda3b5d3a90ed514ee8be82db209d061e0c3853a9b0b295c0ae8b2c9b034d549fd4d7180f60bda6b5c18103062a726b4c3b30e69354e41692f2888320b42204d519ea61c847ab4d4f967e4fec57e4d4d956e4e245234d4b8f8e16449794d4789da14ea69dc3a5072e2d3a69cc59507ee2f42697c18126b934a669482e705b63a1a695c18106f534a682582d91dcd22463e79311112134963e58d1784ba345a690c181034934762d1857e9a37152c9624d17a6ea500a680c63729012f2e68091ec92532f2c8f6487390e624a49fe4d1388d21aba686c92f0351342e0f381df0a25342601683d300b6484a682c1a9125e1c922a7c54f1215340648191ad19b133f62f1868099f7065c1c74cf9a4961be21b6c65b06d933d632e868119d3243448b91c3109246fc1484cd98c7a398a61fc14f187d28e64318a38997f00cc0d5949c844700cc06b81aba8fa0a420d3c1ab0446069a65ac22703fd080e2ca85d5105a080a659c52919d532be9629231067d32ae59189c9194f137c59f4c9785ca0b2c7fa4c858f9a3212649cb4315fa0e7c50d4c8b80e60af2643cc871d7a0b3c7494c8785ce0b348384c8584b64c2251bc25d146d320e2d3878898e301dc15d4c6d9d020b3c7454c638e620f2a62fc2e70c721e84425864e98bb15442a983c697cb1f3412d8be496c72d8c26f8b6e98a72c545e78b3e98972d9c5e88ba6988b060c0c08b4c98871c1452e4c3f87be0daa61ec7ff01092f563d787a717a9309e7e1880d1fc5305692c84be98131cc43174bf78f9609742eb4bef98e627aa5f3d1f508a522a642888a923452f3e1318bce97cb500ca1c842697b34ba42eb4bd58b5a1e225e9c24302592f46960922111212f3e3e7937711212f2e9418084979309cc9134bb785ce3a825d4c2a7071d036e1de86f881af036c00180d6973b00bc5ce4ba3a5b2479a5cec085172748d44934b91a572175a5bfd09f059a3be25bdc267042d2db601c85290d8249425b2c5e315952d6631c864f120624248d6889d2392113a5a5c6c102760d6a57cc03501a52bbe31c864e95d304ec032419d86fe06746e24ae3a75e28ea56ec61326790db630d836c95b750d49e34ac98d4e50b255fc25d258d2ae614493928c0f181c8f0480f815e203a558c039181129be01a844e94db00cc70a4a5d8f8a4b4251dc60f23b928de2c392fa946b184ca4f4a2d84ae505a515c7c727b5285e0198290940300dc14849eb8c264b824eac03508a126b630791fc93331624a0249978b1a4c1a2e9c5b90ba5208e0c9882292ff0b546df4711807635a2284c7110a110f661fa83d892f31d24a0e497784d64e922eac2570ba925962d3932892b316a49af49498872499a49ec439127924d6139893490d309fc43448f384f623ca448c7cf1121158e0ab85628b57170c2d54125824a34824a3c231047a04ca496c6370c72422248dc613124d) (q (ReplayFast.packedGroup 6 0x13846178df311721f9ca2f4b858a922e1263cc05b08c5110e2218c7919dd38462738d6f917a210a63cc5bf0b72519a221c5bf0b7616f42dc8283009652bc63c8e530c26529461784e1117222ec3f388a11186225c2278003000a46f42468df31c22110c03680c3004a05240a38e3d1ade52ce3638502a95f00d42df85b90246138c45d88972796394aa52c1270b7e16e427188bb112e246c729549f8d8e0d629f7c5b327dd52663eb84308923196c2485495805202126cec63900b222546ce91ad27c9523e98a85f1266d4b2613f92c89123098c448548b8de21bcc2f3548788361c3c3e047078d121c1aa42c6a302d5520e11a84daa8fb1b4c1b354518c3e5142a3dd1cf021a0af2a3cc6e7168551d636a86d10f8140ae28c902aa0a31474828546b83a60b6c1a7c84310ca0d3aa33ccc128c7512c2704a3994720d3aa27c4e9289722f444c46c98d961b243e054398c561bf2a16c74907d92c7e2e285c30b8e2c7458f84ed1635508e386870b0c15507615393bf062e0bd2a0dc3b92671505e3ee8bc8a82b1f443c4541188d24fe2556c683270a035a045c50b0b010226045800101112a1e54389b106962ab29aad35513c919ae335849ea80f05bc0b6841d258609340ec9364a80b50d401292c300d60d12a00d187257e309a727c2c305ae41c2048c0911c9d4fee0c681caa293453428d9148a7e71b342865187a30e45529f7c40b27d31a5c3c853e38f5e1e8c35953db81e2087a9e3c28b065d4f060c683caa773003c02e416b8fb21ae20b2c16b000a0592557d47b05192a8e02d860f05ce24a2520ca41155e0fd45514a8387e62a0a9d9c33926d54ebe3e38b7494f7164c2c28a7a95d72bac56053ad85960b9483c53a985960b9484853a58c2629ba9c9c61914dd4d663109358a60f084c98347cd8f961f324cac259132934763a38d1c9a570e7c695492f8e3224ba67dc61b142d31c638c8cfa8a1319146384191832214229c4c40327e547d68fa844aa6ef19f445d890ea6eb12bc197534da69a461a9b5c06b26a14d9e2cc936391c2226279ec5211e79461e8c3851f1fc549369269350a69b1474294934d05923f629afd2bf22a94c669a693191ef54d3628e85291ee5426e01c803b1ee12b961a38ae49d3b04140964deb9d3a37ac17082c72135190632082b895d72dbc1a38aeaa593199496488689fe736542ab4d23a69a348a74ece9d1d120b247794deba0b20b547f94dbfa0a23dd4290905c98db36fc6f58c6ca65f18748304fa19f323ea428e8fa0a55f04f428f92ae9d0318548c542c5a6be0b147458e8105a63a0a162d32f05be0b1474f532fa65e3af29afd35f05d20b4416e8ff4a6bf4d7c7f382d520254d7e17082c720e14d6630c861320bd4d5e30a861b0c42454a9a8c64105754cf6164803b29014cbe1648e92a65718e487dc2c929013bc601792509db73b6c294851f21f53b6e873852121bd3b567b98f7b0a3a3daa73aced51cea39e428e8e7e9dab3b54294851f1de13b5676d85211da94c6628f9056a60f01148fb52fb8d7e1bba970d02b1ed61484819444184ae1102956c2e11a75499e01c852924a1492e36c931897d702bc5f552378c360a425eec02f12364d345ee4fd780b601648444a0394063f5a916c25725c13f5e933924a9f833f5c28e8fc0968f07440e78b46a3c3125426b4a03a4ce096c12a8a02a3570c140ed83ff07d507fe39d81cf03fd1da61828401065107fe0ff87689cb303a42444d9f82921b6a689c5d5245a4da2427c63d109d2e4631f8d1283e71f2c5c881f29b03029417d4725a6821c9247dc23b0486033c0c446718f7a1eec3388311255a031412647258f4e23ec3924d53814a0bca1eac35507a91d9e37385910ecd1c969a087249a2f3cac08f8eb69a1b488c6ca4b7180c60a9256cc1831a1a4ff2392c7a70e4a2214983493b88161ebc3d385b31b011c963d38725260e0ebc2189227086e0fe4203824f14ae2d0c5a28b3f1612256c4af841112571f1491b47258e4a4c1c2038b4314362bf41cf91e08e4b1c9492793068e4b1e9c392839308622872392cb3f14364cac5a1893b267a1e9c983843105e21c94091812702ea361472c47258f4e10d411887af0e4a0c5c1f582611b3e23a42dc8afd14ae2b545848413030203d48d5472584c2367c476892b10ea23a43d3843504621f2c2dc87af15fa295c56a84130e0a06049fd8d2b01ea1c945ec811f06aa1fe436e83e903de4bec6a9493b967e24ec994839316862b6450d81270f964d4256cca1b1a2e2bf249dc93b138e4ca41c98b71168624ec56c4b71878e4ca256cd32f1301273656c89cc8f9b1f345b8533da6824d5c99e8553167d4d5e078933d26ae4c1c203924f167d4d569aa8b66932b096c1288994a6af286c983933d16864d5c9ac8437075e47829acd33d167d4d5e1c98437167d4d561a58ae4a67b4d0499e534f85320bf299ec7a7267a23ee47d93068dd31ebc3d383230dd14cf65a180d10f4e4c1c442933d0862489c1f783f9080e093c6a9533da60e0e4c1d7933d14361e9c4428b430f961ebc9a7812726a3295c9c48b2ca69f09846cf88ed10ea23a42dc8ad515fa295c20a80f50302345c69587f9063e0c541aa81cf07ce2c2299ed30712762d0c4c083af07264cbe3d388850f96264c4dc81811c4e2702995c93b13914ca617e82f500d6) (ReplayFast.packedGroup 6 0x16f42dc84e317722ebc2d68b99176a1b9c2a88bb2977316fc2de85b90b4212545c349d796f22e2c3738b8c918b11dc23d8c251b8238d4017861d1bd1138e27188b98b7616e42a48b3889c716fc2dc85a1092a2c82001c8c51172110c00184e30c2216fc2dc84e111762304487890908f6301467e8a3a918b11dc45cc003118a110c2df85b909c222e445d87e7121e11842738de2918b110c00184e31c0e23146d384a11ba5139e3ae868289c718446e68e07117222ec3f3889708c2479c2259243124e148c28e8027006a37f464a844b0a3a148c49384e309ce12a471844e7818611142258523124e479c2548cdf1942307c141814900da0092271c51d1bba32446054003888618445ef80031b8e139c29185290a3a39146548e3913ae14fc6f784610fce138c44a8e0d089e00d461a49d7829216f42dc850f0ada16842d384b917764c1c2aa86e71771139e3088dc70b7a16e422588950fce230c23094d91bde38e429f8275294a535213ac5bb0b7a2e62001cbdf04ea000c2558dad0646537466140038956000a271c5bf0b76319213acbdf04ea138c001c4430006139c22144e3989e36b465288af114622ec63a8c0508f653ba13acbdf088618442df85b904ea339c2218bdf04ea16fc2de8c4f297e369c23d8c0518ea22e446194d91b6e14fca318bda84eb129c6088dbb0a3236dc2938c8d0292313c2df85bd0b72048c27188b90fce11846d3853f28b2143c2fe849508f6275c5c38275025e01c423a4c118c22148c6348035089e225444b87e711761184a25847b1bc52f7e66684b10946315445c87e7114230446528bde982311f42de8e531821315623e8cad115e228c5ef8c7508ee11846054bdf88fa16f45ef945f08ee3152656c47d1959512e6348c75183d32b66568c75194a3042656c5bf0b7232b45ef4e53a8be11dc6e94c758b7e16e463a4e0191c6166a666c5bf0b7211f461584771bde394c2304c758242138a61ac48118e9000e30885bf0b7253142df85bb0b72000c61a848c98b7228c23048bf806a3294456844e89cf184445f8c5b006a139ca25844e917f0c8c45f8ccd0a4633aa45fc61101a20c8c666803b117e37a46758529192937f662a847b17bd325662d8e011bfa3044a668c94a97f118445288bd09cf16fc2dc812309cd124e2df85bb0176199424951b38cb646cca634df3a98e37cc2314e118bc619f2703c5bf0b72531c61ac4e1117622ba462ce0708c122fe2df85b9024e38441e9405388aa22fc02988c5186a129c6d64c358c4e330ca6e8dc0918b014c6e085bf0b72371c27088b90fce11846d388c1121222ec4878acb0bc628ec23d8c04917f014c6e08053088636ec2df85bb0b7a16e445f8db70d7e146427d94bf118922fe6dd8c3529e617d42df85bd117e11846d3853f28c6143245fc5f5117e371c2558c4f0b7616e445388e30b3607e4a678c8ca9e717d46dd88bf1b8e189c66194dd1b5953be2308da6a9bb16fc2dd85b909c222e446088a11212122c2f1858e986b17d46dd88bf1b8e189c6618527191a51646d386371869533e2fa94591b4e18dc3138cc3186b11843f389030b1d22fe2df85b90cbe13846db88b9117e1f9c471846108c6369c29394591919014e221860d00a630d4a6e803929de148ca6754ef8bea18346508dcd117222ec3f3889708c2112c6f1851d28b238c2a6ec60d089e225c45d8dcca9ab16fc2de84b528c712545bc4cdf9982112c2918cde986b18342df85b9186a00d4a624c358886183461a851d29b21fcc44d844a98cb22943f388b1112a1234001844e986b110c0298c350b7e16e4703846118ca518c8f354a58b422e6a703c5bf0b72229445e84e098cb16fc2dc84e10bea18342df85bb117222ec4508897089e000c2468c65095237f4a2c8dd2986b17d430685bf0b72138445c88bb0fce225c23091e70896147461a4ca58b7e16eca5240538886014c6524c658952325261acc65186a516462a4ca58c1a30946528e410a46049ca6a4ca58c1a00bc6f48e350bea31bc9518ca50a522f6a637c5bf0b7615b47038927112a2284a63848d1c9a02c42598c6e80a7110c30680530cf618bc02094cf0a5214746528e35037e515aa67c5bf0b72339ea31844a97b716ec2de85b90bef2e642a48b9e88c716ec2dc94ce80a7339c66088950fce227c42485bf0b7a23cc65285f700a601b423145f78c1a00ec6f48e35029200fc5ed8cc11136238c44a88a10bf217dc2df85bb0b6e16e4a6e80251c8202a42468e070196031c291859b035a07ac8fb54dd8bf217dc2fa85bf0b7600fc0a492a3004a15b4054848d1c0d37a628e94dc99cf39343138ce688c7118c6f454dd88a24bfca6c4c759c8a31d42548e0ca9b316ec2de86bf09f553562df85b909c6512c225465f8b7616f435f851929aa197c27d54d58b7616e43ae85190b31534e0618024a99316ec2de851d0d7e532422954cf8eba1662648c5230a52378c64894cd837e4c1aa64d2ff09f530be3f384628887110c61754c78b7e16ec32d848a9ca7229445e8cad824e138a230c5bf0b7a1182221c443195a00e42df85b91ca6184ca62d463089d52fe45d84e0a95f0b7c50054a581621232a33d2ff09f938f60fc859a89fb16ec2de813d09f937ce45088de9b9b16fc2dc84e099df05240124443888630be6e685bf0b7a16e4729847d08ee))) (q (ReplayFast.packedGroup 6 0x255c1278b0f03064ffc41288ed24f624ac528424f973630841878ab8826b4bb43e98b190d461f7c589948516861a1c14e8105026a09b4098824f04ce284431a8a51125623b443a940315e6319454683cb282532861ce8af2992b51e45864c8b831a322a1acc6c106b1059696e816499231c646c946618cc2246a646c56d2495218e18491ba83d315d40f4485790ae218c1a84c75a6fa074a150c2cf0c72183c5dc833310ae21343f58863054219341cc8c3888f300a423c4c6f8c521bf2635cd73108d31a62b6851298cb0a9c1a24c55a25214a48854c4f8e1e506a61ac3bb284d1a1634291af24c508060e783f504011bd63ee86f4984334348f74c1f8be6180c37e4c1185c23422605c61b05860ccc67a4bdf8d9a1bf25edc52313a92f5e2b6944c97730ccc47b429f826e09f4360813b107a1f9414f8064976b101c21a4bb38b8a4e023efc10509121f7ca1784b30d6d2e7e0828e589737065c38c91ef07220a9c1e54b8da3a205dc0bc81af25c52e2e9c483e90e9a1bf25c4c3ad14792e1e31089d4970b00fc67748338826060441948cba5e614bc46588ea96f30fe49274b61880e52625abc5f10bfa1bf2599c56f0a1920de30d883695473b6c7d04a6d9bf62a6a531d24b1b2928ee0a0949e944f050469f49f18f5a151a4eec4b70cd612fa4e7c215065d262e9da80d6929b188430a90e292971864309861d231521de309932e898b131406b48358e1e0e3240fc1d7042d1fe601881f701b11b8e30d8d2719f517362108b14835b474401f88db02ee08240d645b784b6097c4c544858dc619f21acc63906e20b4c3288903235a04dc152800d06b10f661ec8ce10ac602d470f87bb04961ea411c82410d7212141918133064231ac10c8d9b024607dc4d044858f761ea435c83d919c2158c3d882390482121418a831f1b360fac21a821b24dd12162428c2108fa12fa242c3d919c202d401585cd00f6289c02e80fb1c3e1eec12587a90472170c2e386b9026a0b9c09389dd1296253404289f10ffe20243f2889f1216121448d8a3b16c2380a23cc11f15450f6602e8cf71b7a16dc6f2847918420f4c42191f307b2129470189ad166516de4e7805d07b233dc6de84a51c0612c47238e1f18fa382a1ecc9cf18d62e146de83d91c06128c7238cfb108647cca7b8d4908bb197430d868087b30f6430a805c87b331ac0588b7918422e146de84791bca10ec019827b0522211c0038a270fea018c22e8b8707b2392222ec00900b90f6653180330522211448c8847103e20fc46191c3016210ec13d8bd70b8216dc2e38a270fea29b4a2e81690dde5144031806100be366c12881ed0ff220d411788e910fe21dc49594031a7e359c1ec94eb24c638cc6a484ff07ba11745ab4b87908e11e46f2843b000e289c3fa806327712e1663580330c420a44423889d08a22e14724947f1c66147c0034b858a52147465194a71c652df69db892696f331ac01982d9023e2de470180b101aa1734a4d4b79a9ee352465f86210c362d866de84a31c8d17362e285c700b2016c2e64b338962391a598c51d13aa4b3c97d48d58c3e235497d4a27827a04ec5134a638d821afc513cd6729d638ca3b5c7c70ed525f635f850091b307840aa48cf8c2a0b841e9937b1b61222e11992268b4b23644674445883a1aac3e040038b7e000c22285bb111616f45c240039116111400186dd0f3e16fc112822d0f2e16f42d0941f0a9215442a98b7916c22e2c51383a512fa298c2d28b888b47168c0bd488b8b7216fc2228b2083cb079444549d7807a534a4bec15d1b4125ee2a586fa92d74d8c2cd405380a6155a4acc273085d014e234805309b517e624a846916d1111622285f90b7616f42b08b309173079c4b68511117123160f388b98ea20fa237ac3bf04de10ca2fcc445118913463a88958888b22e422284952755111e48691fa888b152c3da85f90486134c2a3850700061b3422384d116d2043c085823d2976259422286f5004a18a425c803d08fd17e645c846923c111162fc86090de9110e2228442918b16f42dc8b329117078401244739116109a221c4970c15000e2dd85b913ae000c59c427589aa135c3da80538486151a001c2750006110c4b58053118a135426b87af047a1602029c96b04ea11cc26a827512d611cc5b485a700a511ce2398003088611dc23d8dc1184a18742918c6f1c81014e4b5847313ae014c22185bd0b722ccc22385050a96179c4bd86e712f92da626a84d70f5e4f1241bc837242d25b60f3920692d7275c2dc85bf164111ce4eb827500a62da42df85bb0b722df44b58b9f12da11a42398d990a0a179a5b4c9d70b7a16e45cd49d78aa215242dd85bd1662152413a844316d215842df85bd13ad2da63ea85a326123472239c4d510a614fc239823d0b021ca63a5874f0c15138e30f85190ec24bea13ac5bf0b7a16e413a849516d22e1c27185511715138e27180031c8209d424a85bd16d216fc2dc8b87283e2d842218b790b7a16e42df8b870dce149c5c68271144e0e943944b6984ea12542df85b90a922c8213ac4e3117209d2394c79f044a08b43cb91e88def041c26d42758b7a16ec2dc8baf283e2da4001844317722ecc13a85bb0b7216f45d7879f045a1e5c3738bb504e216c45198a7502ba0e9437b8728977316ec2dc85bd0aa22eba271c4430b76) (q (ReplayFast.packedGroup 6 0x258456d410392c2040a564c961159146ee4b093648d4f2584353519192c246428d2c961237508864b082208e8725843a1518d92c246920c4c961031106564b08194811b2584046402592c20092305c9610c1525164a380ce8a2b1b542b78514902346343ae8811102a246448b86ef0bd6251292ecae9230627aa49ac5a1126937d69c084b89b3b15f44ee46758f9219d24b1c2571be9244e20f891292a7258c4a942d185a23672048c10d01211826304925c8c0f1824303532f83be4cba72cc7dd1cb12cce36a8b3297b718745ed48778c4221da9c5c615295d16de13185b6a7130bb4a47408b83c2022a64dc7cf275d000e0018c9a9b67000c6d94c178006305a711c0031c4538760018e1c9a23000c6884d61800635826bdc0031af535060018d4099ab000c66a4c6180063182714c0031c5137e60018df89c2f000c70b4e2d800638b26ecc0031bb14b0e4b0833112aa4b0a0ffc3f503fd37d63e38df497d700cc5f5525d8e264972642c3a5190933a630d8ce88c0f1c4c3034079821e01e25f2c39717c932be9808caea70312fc2d4849ea6fb251ca1453738392029a4b1c955068e258a9b8c7d526e5365e0018d96a5174a2c4ae5363877a46ba9acc26927154a2e141828725154d5e3d39394a4671e9c11a922692ab25541428287246625729a6c5af233116962d2893e91170e2c1c487a5111524ae12b892aa65f0d741f6469d92c21f6434e472b8e561cbc3e053098c7218541648650a4af00e492b53038e1a191a92bd25708a14be62c685970b262f02979c3f516314bb6799911d03f23ec2971c25704aa094c4e84a87936e2a1a96ecb2f07ee294a96bc3bd16c14b563e78bd8a59b3e1467082cf269925869a08960a5171a4c19441878e12061a931c31505f9391e1f98e46a4c31f6439a52458986410a5d1c70f071d2e4e3e392f287fb01ec91f426f84de0ec43eb83fd08651b960178b928dbf1b9436f8ba29cab1c1472a46758cea4be49604e55873e39523b3c73b04c61d9a5dac5bf176947a679d91e91e9d061e27681869e7f3cfc7ac851d1ebd481e8e38db0a3e33f5428e8fbca3d314747ab4bd984ba2f628f0c61313d618dc96c4e9d8e4a135266ec7d71791039613380e51d3931960828c64976b1a6c66e4b49969223aa436c7d717690d6e363835a90d70cbc19583f906212136387838a8a070dc451d886b109a2dc21adc141079e0d6c4369262882716f42dd85028753104c20783a89c831f7492249139c82244a8e2c2310b011f4e3e391f081ab00d405880d510162054450889f0fa6123a8dbc6190cb61a044868915114222748db844e9a4f00b430d8d27052146be3ee843097272e4c0435193880a1bd25b8c63d16e1460639a8f0d8f5a1e2a4cbc59504ae1f1c4cb939b25e50fee1fd8f0ca1670e1415e509984d250226f7c26f076206346f7838ca11b1ed41a04fef8f4a151a204c26908124a2a7f3c4110ba93bd67af811f1de93e863f287ff010d1e4e8c0851f1fb9044608887929e1b464c9664edba9da488c0a7817a9cb30ecc2184e5387661c3c1c682332451393e2f885fd0d3934ae36a850c90f3097449588791a5539268d093d49c8f23a443e83d69c8b09945e24e4187ee51a2489c91328d11d9e1f987669c731f042bb8e388ef71dec3b887c096cf09cc9144a7195462e9c5518bad16ce34e45384e39a8ea144a719d491097938c61ff92d69c3f072464b4ca983c64b52651cfd50a3e45ca33ac3f328610f8633a83e10621325e6518c9719512b8670f82c315c1387e79082db1e19383e33386690f81383669c8990817b02f47074a85951a268c1a58a849c0f438c4f390129c07188c5ef4d9b962a366c4e44dfd8d2a1a2c30549fb93f60d345ba4def8f4a489a6f4c34d16dd37966c28a1a931b26345044de394e22d9c5d38d39175935363d186da96bf075c133824d026603748d24a838ada16d252dcd4d14110fc693083f114b60fdc5af43f187e22a0a6eecab309be2b02525c9a10696292a6e9c2351b9b1e9c8e74dc1a3f646bc4344dbd95fa286c1cb8b149b77008c0bb498d931a0d345114db7a6ae4d64818860f205d36b637886f30c15369e20292789b43125c23a4d9b869a2a625b9cac513f20d345b94d9993ca2adc1a68b668213107408480cb0499364e3c294389ae7112c6b3c6392419303e01d8639181d35262c7937b03a50c06199865d1002002c1804d0d8cba2b2a684c2f12881302e8429153181642ca67ec40726e133d61968215097d1ff601f87fc99df47d43414ce7824607dc06b4ae595ca2d9a1abc03506ad33866708feb059e40ba670c2db0586421266fccdf05b60b0c8464cdfa0860b3c7f74ccd8c3a4262431c60310c52b861678f18936f26dc1a4834713a526de4db834d15c1331e01c844e99871b041ad4b598c262d62656c6130c72034a654cca31fce0b3c8094ca385b6393a55cc2cf20dd131630981230989255e3d287b50d710c0e1e78cc706051f7e01a80af01aa202c40a91c3113e0c043e9c5e1089d1a8e9a08a988d0f04141a24135826a2c52136c5b3097d093e23d93f8826b1a1c35194850fbe0a745a18b13026a01ec05180a1151a28441d3824f15e6060438291c4849f52145a18135014228440518a8d074e0f2c04c807b25da1f4c58c847b16861a8c3ef8b13142209743439303020a) (ReplayFast.packedGroup 6 0x2ca45938ad109ea0ccc5fa94f71826120c96c84508483184c07d85648343057c16080b5025a017430980fb0aca0b0461885290c260682096c24128da224c226815f04961eec17583450f5208e418a8313025a2a72449c15b07b212b43d4815f0f761acc17581250666092c1a28ad4889b1eec3d492010d66056c1ec824b047212bc0968a9f1a8509060af824b0f760bac1a281250f52090419186b315aa0ccc18a8d348483057c603824b0f760bac1a28125047204b46288893023e26d419983171a69057e226815f0482497c449cc0718a21eec12587a904723462226c15f048201740ad83d90f761ec43d485c7008e12bc18f943f1b92363c603878b1b9e1d7c25486b11b6a36bc563844d172d057e120815f063e011ca1f87a90f621e2c0ad83d90b82170c07885b482bf10e412080b500ba057c6168be11236304ca7b929b17ea30c413f865d11261afc71f491b8c2600e40ad83d90b82170c32d8893027a147c558889f104205a40f581f70b6a30043aa8785166230c2449c439183a2fe4a3f94eb11260a04618891f181a14a48f0415f84824834120891b18ee02d412582392536395c294815e9237017407d8ae312354a6e2e185c7287e02e400b8603093d484604089c0a41b112425c42418ac60c84191815b07b208e412082170b86170434b85b4889b0b54261844ca403056c25683d8a37317f437d492b882224aa8cec405079538fe30780fb107a38fa87dc439087636a271fc90d1595377e1678dde92530b9c4944bf98b8a170c5fc94551839068607d81a097df2fbc5b84dff8d9e50e2163d211058d004e38d8012858f00b402c82c7010d377e906893c9563184c5584d65800e12bc6244d5d85f6497a6adc01527a135560ad83d90c561edc123838f05061eec3d882410d9e50e41b483670f0a00641f5829b061a36b417d847b2605327ea758d54978331240908d7c94770dc451d4bbb8bf64cda0b2c03902c9289601c8a2502d12a7e2e085c719552a7621a946e94cb1244008897c933b36bca7b8d34931f197490042c58d7e1b041628cda91ff1bbc2f591b8858b53ac65c415b97762f044ce898f0a36056c5328535016a01340ba817900464ee414e87b7048e18a402694230722170c2e3847d11fe11dc2aa82f9058a1bec301849f153a2a7c1b88d791afa130c6bb4a9f9aba358c2618d5a953b17142e18a9d09da2a7a4cec98f0a2e146c5e0815b048e1edc64788ff02ea35d40df8c0700ba4ee405a82d5053a0e3c17c919d1ab20dc4544498f978251fc0ad898f1b72149464f88ff02ea35fc0df8c1d05a301749dc82d11235263e5e0947f131e056c532899d0f76170423e8477183a01749d180b51c32377c66d8ca7182126765e0815b14ca51fc23e8c1d1c32267463384a51bfe130c23b8dde933b092c2e082390b8603440fc8121025e267c2c2899c97831ea43d88583131e2e0e34b8788931f056c5e08b83131d2f062e085c325f22f042c2858b15012f062e185c125f229f42c88a7894cb2f042c685c10b86171c5328593171d2f062e085c30b8e299c2c28a649777056c2e085c316562ca42c48a529757164410d4b838b822cac2e18b398b0e2ca24f9c03721f527660498024923f1af435f86c12536359210dc58b1671056e0ad840b043627642c5891f0b822d024eccb83123f086c0ad85c30b2216142058b3c8437170c594821b165e102c0ad421b8b82161c595415ba57a056c10d85910b0a170c59e421ba57a056c10d8587165d086e2e18b2882b74af40ad89f30b822e0c2c58b2a82b7056c2c182390482086ca538e1882b74af42c182390482086ca538157043a50a42e089d9123e2e0c0ad8b2a970717042e18b3882b717042c58bc729ae12c46dc852302b638fa48fd2bd0482160ca1489d90472087410d891f13b227cc0ab85c10b86162c28c8517177e535c258815b1b9d27ce2e085c50b862eec5e084ed175527662e389d90b0a161c5c184df13d127662e185c713c2137c4ec49e193c216444f952bd8b0608e4120821b043a1ec43d4878f09621ec43d48157000e056c95e89dea85f060c5ec4d7180b2016c02a4c858d7e1b046dc94eb1ab12f965f28181053a35c46425423a7e2051c8ce8c4f02ed506e36086170ebe1974377891d238604dc1815207a8be0ba490344ff827a147c27f40b38c4200ec0595413a43a25b29e0d3c10721320e3a38c82a80f0f4c016883f108e21048d688070fd625fc1b794068fb71f6c97a4d03997a46c468154078ca2518404354058302060c32a53ff84624c2a9ebd34112b94f163a5850b10dd4bde2d481dd25ed216e03a885aa76f075c10c52f784ce4bda9dac2652552085a9d7c10f00492dee0738b7a9253016c093892882cf0004006816690af215c47b4ccba962119234dc7470f1503fe34d80fe96bf1ed43d38734955f09ec55748a9809a515a32ac8a916e1194e367862b29da0d9c00c82a70535177e32a85df0ca520068d688010fca0cc466545a58b4a061a4b0c96116bd36b64b08dac9bfb25846fe4e4f92c2393a9d5c96127ad218e4b08862970b25845c249d792c2275a394c9610e5107964b081e4903f258440f539b92c250120ebc96103ad4e564b09422a7232584a03534992c24d229c0c96129151c1e4b0870691f7258447d536592c24e4200dc9610035179e4b085e695b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c00780c123f6395c6c48d0919d9030600780c11a5a342465b4009801a056c1ec84a7090202bc01c805d279622648f986132772002472b91fb0181002602e800900be0174390812480bf02bc007805f024a26240cd81c9199a327c6bf4125815e00e402e93cb112e1fac30980fb0c95017e0068481015e00e402e93cb1136246444f8821112a230c309800f00f60492006c0af007201749e588970fd6184c07d800f001a192c38d805f2772384c39085cb1af1049609e86bf23c625f497d92af09fe094499681831865017e02e82cf025d003602e812f001e017c00680550592018623d8cc8801b003400980af007201749e588971176227c41088950fce03ec09782c10892003c2af84c3024a002423284e500d6059c25c811503364baa02fc013015e00e402e93cb112e22ec44f8821112a1f9c07d812f001e0b3c02a81250012130c23284e502ce04540cd92a6801b004c057803900ba4f2c44f881508920614006832313be02c4728400d82c2017409782cf179a004c057803900ba4f2c44b88bb1136246444a88a10fce184c07d8055277200242618cf108ca0b14005800d00c2017c377848d144a1f4c2704185815e00e402e93cb113e20540c28161199d061600980af08920c8c18b89df06ae34f20b0c63300b904be0578039025e4f2c02e412f912e1fac057805d01f6184c3274013815e04bc38d81611c3251fca5394eb1c5e004c64e4161825e1c6c007805d01f611ec6ed80af02c238bc0c293b91afa0b4c51a927719ae242405a889d15610586097871b015e147435f926724a202d401d8cd6825f02bc007805d0c2617042e289ab193a37dc12040b387ee2242057c0b3015d02de32d84c30f761ea42e3805d0d6203ec4b3883919961fdc005848e815f017405b8db5015e373c30880fb001e11ec6d490fb190a056c1ec84c31b5e53dc2538d351b921e3422340b780ba02bc6e7800f00f6056c2e085c50b8e2c8458e80b70e4235d40e48a1304ba060c9ad85d2816f171c02e80fb015e003c3d485c50f6e170c5a1873516362c7c6dc94a70a1a323c2fa8009016e27cc662412d8c7a20f2057c0b3001e04b40978d7500ba4ee4169847b1b5202bc628815b07b212cc0cf8daf0f761ea42e380a51b6a1ac42618ab2825f0614007412d801e061405980af18a2067c6d7800f02b60f646ba84b3253e11ec6e4871b1b5201749dc860f01f60b4c6da8651238e157a057c0b3015e001c018812c815f02c4057899c825b51fc0598db9027a003c23d8da92772018c0c28d7500ba0b4c13e829d087e1f943fa883f10a24e2c5b88cc506e218ac6ac86cf1aaa1bea059c47d001f02cc0074013923e499a007c00f17d2004c1c9815b07b2092c12382390b8e04b40ab81a30396058423b84af0942332461d812f199e261466b4161858e0172096c00f18fe01740078be900260ba407d815b07b2055c0038c3b095e331433082d10e4233c2009c00f0166004c662805d08ee33240b08c3b17d2480423c8cec8027058400780b318762fa4009812d0e361cc40038cf1058a14a4778412d801e02cc009805d098e31fc22485c10b8a37dc16340b386ea06840b08375016648046288db50242017430a812c816702cc6288c7708ee017462b82e107a64deca7340b38752372423b805d1be202cc71543a9a42e21043f5805d01f60b84a70437582c2056c1ec8be106ea301c2508c13240220dc6164375875205845f083751a462e1a1d4c161000e2f821bac5290a3e30c4a3f8c1c858f331430992af19b651fca758cf1199a32e2120d2af1c3251fca758e2f199a358a0d0cbdd00b9067e0ad84a907b105860ad83d9095e003c2e285c700ba11fc9628c6d096636dc0cf89e702c1067e07d800f17d21594662416181f6056c1ec8c0705c20f4c42087eb29c212cc6e4412d801e301c6628d71255903e666d94a718fd020e01694808027020c5fd800f197603e46ba815700ba004c0cf40f982b60f6423b84af00ba35dc6be8c49016704846084083801e32ec5fd85c10b8a322407c8557033602cc6ba8083025a362a0afc02d189904b602e93b9058e0f4a059c15b1aca0f62041c15b07b2529c6bf86bf005a17042e1851d11ce02cca10889f0eaa20ec40485b500b6084c5e0808281f31c6c016805d01f60b84a40400f8ac6003c096819e801f017409680b50ac6004c0ad83d928fe1eec12587a90472057c0078d7f1aea12bc2568c4915be35f2007c239048e04b42b181cb016a004c0af815b07b251fc12581a3001e36e42578c67025e514c70c400f801e0b5405a81a31ae200ac04387ff235a25fc1b88805103a0a740ad83d90b8217142e1813d02c203e40f5860f0b6a1e046b68d550aad03e609e843f0346003c16a8d71005609f407d815b07b21ea42e082390b86021c3ff8805101246b43f2881d10f6242c4bf87a101f205841d4865106ea0e640f581cd0e4616d48ef8785086628820afc12d016a158c009815b07b2092c11c8c07095e12b4a6b812f153e3062009c239048e072c00780fb28fe17042e280390c26057c5fd8c1d05a6147c009855682bf00e411c8247039603ec2e085c51ae20b542ab871b24ee2424403889d010e24f40d1851f1afd04b60d0947f02be0b0405a82eb024a04b402e8613007210e413e80fb04961eec1a285c50b86090460e851f163e) (ReplayFast.packedGroup 6 0x444a658c2d920b1213e199884e963f2c7c0094ca18fb2393a4b1c3f512c515f6254857c993f1b340aa4c9d8aae16d42838d94991f1d7c7754c77a156445c83b901d22464ba47d84b7b928e023c1338c7716f616a49518ff29913142423f4c858f5e1e3a289d24b0012144a073d42901ce470263fc61923ea1a0202ec02100b91ea630887a898f70adc1ae802498ef4a2c10e821f007e075a633c46f08e2287a62bc1e50af5290ea068a4281c708ec067918c81bb03740718c5188364634012800d029e0e42550c4a7278a19aa1cbca0715560e5c5504a498b2616445244c4d80723bea624cc4916852c7638a8b1c98930e9c1d18a109877142c0bd44198832003261bc007178129f62c28a7c9867513c53742c9807618e416480d28f530b543d44c31893e15d425f4c2d8196079424f455f8cca157a611d37709c9157e05d84c31b1a157a60ec6c1209d09361268b4307463282601d1ef1439212e4258b708113300c0444c19944a4d1a413c181104e500a609d145227a3ef2606c9a309eb13d454d4a9d953a12fa603c5a1267d30062d094f4889b180c2264bfb8a52537a179c33905e52fa63d68be897f34374390914497eb149c16944339f3e43bc87b90dd23ce4bfc2194be98cf228925f0c12527cd214e24c885297bf0ef44c242c78fba0b1a5e6c3af05f92f1601181128eff4e6423f421984ce08623bac7750efd2f0623f854b24e92ece3e880fa827f165409f4b979e2a4d4c79d4b8d80ba0af21c2c38500252e26807900b098640325c3cb87205a149c8194b878a4a14a482e4b318a4a0b4a593c2d30a524542334c6690e9a182a58fcbb30e2a182a58ec46f0c8d2c5e73a8127023e47a24f4cb4315ea349459549e193c216142c389e895f309744c14751a68a0fb43a8850c95c752f42ef4adfa2fe1c848bd488d8e522232559c56d29e92ac628f85291eb52a7e7818f0b0a3a3c1a3bfc77f00252a7654184b894cb2994292852721cd2996870852921fd28d62918fa2944b1c5c389860a943f1ca40f2857e93e718dc3dd477d82aa4b0a0ccc0b7041a081c0cc47738ee61df400949dfa4420f1a4d5c72d0e66004a4cec2e701a526260628112930b4e5439a497d835e06ec006497b9aa23caa4b3c42f086208d49bc43598e4218441ac48b5916a461428e918a92c3151423f48f991f23cca48fc6391075246e8c188e691f3048c08f8ec88c87190c85948db8a9632ba449c7d10f1521ee191813090b71eb43d1873487530ea44934851a076409428b9038907700e40694839a5b61a620ccc1990019207631c907486c70d8c3054805a34211fa3fbc2c113cd1fd601d82db0fa718dc06947c1824a182a3dfc33316b1070e80d84c32031034e30980d28363070c0d8800c8f77184c57c47b784e604ca3d8c37f27311ea602c863918451e860d981c5001915a630984c3237a113a29cc1d7001914de0a38024844f23b447488d111ae14dc29c8799044e15a23bdc62917bd1cae4e0898102ba264a391cb1729391b4e39485ea8da30e645a146c983ca15f2342c237049204ca330c0e10976033419545798e5215e2146ccb105190eb61d68a1f171119463b1876122fd192e1a4834d159913a60918cfb1ade13a2273d20b09cd18ce3ae88d48357048c01981ab006637b22f7c0c106d117ae339849e8bd31d8c34145cb8cba1a122e3c49b0cf11716394857e8b87185c32d843d0ab61afc47c85ef11621fcc53245c183ca12740674565a09207e478a45639e1e40440fc8f668a6b04cc4a381550205078e0f184ff83be009227aca97152247ac54444c7846a4d2a247c41b031a0032246d34116891136955866d0971111e16c82db1df101ce039806f00191116170935288671afc27f43ab85d20eaa1ecc61123510ea61738d6686eb52ac366897a86af18e46a442d385a60d5c7ed85231f7d0d5e28b85191f8d0b4e7e08fe085a3032400642c78e1e35a2162c61b051d09365448b4307322a32003c00710b5092e003928e848f001c3954241800e51f2084c007021102f600380bc8473001c70741f5800e38e20e5c0071c8906b6003877a8343001c4b0419f800e2e320c2c0071bc1059e003844482c3001c0d6415b800e1efa0a6c007272104be0039474824b001c36440fb800e521a07cc00711b5030600386d2816f001c9d840b5800e2f12057c00702990186003937e80bf001c8ff405d800e4a6202ac00723a1004e00387c0801b001c12640098bfa1b441c892c7266d001e00480070019003e2f1848e801b00240578449001e00340098c37294e07d463d89ab0e36017405a93b901f64cf461d4013833e002400980af0872003c0ad83d900ba14d405a8613042612cc02a8e4b028e017c66780f919da32e4363847b016e332202fc15b07b2170c2e080090a6a084c25985b5015e01743d887a913ce0b249dc86c50f1501560048535037e003a006c05f00ba0034057803b0bd10036057800d0c260172006c19f0012004c057800f00ba14d405a8ccf0896225444d87e71142246403080552772130c678800d0dda1c6c4d54061815e004c00480b5089622543f3819f199e003c2af806080bf002461b805f0ac630ea02fcceb015d00362f585e5091e002c2324009825e02bc01c815b07b201749e5889923e6003424094f7094e002416982c9018214a402f40c1815e)) (q (ReplayFast.packedGroup 6 0x1a5c00440d588fa37c49a0847b0ba2045423e80d5268204cc2e8847d035210dc4ac8cdd0c8612e46d383f90cf6291a321c5d1026606a45e487a5282e10dc3db810108f64bc404c808f2346325c63d943b1842155a239c5ad1afe4cda004c47d096e04cc2e892f1013211ec142943b00122aca0d4d341153204cc2e882730132023c8d1894708fa4d0423d8417035215442a4941f0bb2493c1e4875b1a6e11cc1428643249a0dfc5598013166605520d4ca1b08fa12dc2ff8583013201ec4ae8b3f168a2acc12e8b9311da20940d4818115fa00265b38c9d080a00222e8c47d15c217446f8934102660d0c1c984371baa2a5c9b684b90d2e369c545867b0fd32a6c4b18a3e8ba32b8423e85d11be206922e8cae11ae211f49a081330ba21524a0f87e9249e34dc6f8941f165a24842d0850e924335e460945d188fa37c42e84765a28a279c82745d1a6822a649a0813308fa12dc3f484b90cf63754570807b1b861a5c2c189c9167e286c5a282590ba2372c9b687c711d60604584892115fa1cec1d9837f0eca1be4a3c8dae95c311f46f8847d09724d04575447388e6048c5704aeb9ae211f46ea84b709b21fa46558a990aa215242d085af28e22cb42878a8f1af24d7c7e14a8f85b6379476a4945886e1fb69a08caa8ee7135c91984d480134bc48d1847b0aae365400487b701324a2c5bd938d193a040a0d6d00f21ba43dc6598f9e826711f425c8133268250940d68a9906870b9416b904a835b5094099934108f6366c08a80d595320b9416b903d1e32410c81784c301a904ce3f6847d284a06b409981a5a1ba43cc211900e82674d046cd847b24e206b4a12934106862cb43968697020a04d4099826714362d140d28a5686872e2454741ada682254c03d83cb0786154420d834302ae00fc3f488ab02ea468c0478147034206b40828aeb193612dc2c18a1b0ee3069c12e8e628e5b2c541a38ad48a2b4c2430a8e0486870f2c2a8854b2682366c0478099068511ce6708cdf15c221dc9dd4343a68250941e5873123461cb41e18b2d06860e4428892cd15310d0e25b91a3128e0f2c39983c31b82106c9a0837f06862ccc0aa8472868711ec9388733284a254c4d58b8d00ba1abc193933b0d2e0d0a239c3c308360f2c39887330cf64d044a98945020636a40d087370a2a1dc42da831b12da11ca0d6c2670e5a0f0c1c8924d035a1dcc9be4c49989228145468e13874a2d0a63dc285287631ec1c64343820a01ac18d840d239e0d0c4a287af265d2e3603593b301f62e32707d33b1bef0c142064cd799ae403a6f8d425097137b61448c909bc31f744424ddd910a489c8e285b49bb74fe46eaca9913920d2456a4ca7a6da20ba509ca13194e26026e7cf71209e499c8144dc989ae13549fc8235048619c21eec3dd06d535de6bb8508873b0e745064dc188361c3c11c4abb80762aea406cc27101a14948c44db9a23a3d440fb8fd09b6b39249fc4daf8a7636bc81482db228136be6759003209649747b84da98c864ecc0094d77861235da226c5fb0be611326d0cc010655363e2ab8c4da3de32346ca4aad8ec607f45564bf5897e12240808c0695cb1c5c38c8da114492ade5728ab696df00d46264abb806600dc7814aa7954e5242559c1030f6d2aa63da87af0db6179a553c8c529e92a9625c8ab3097d288e5118aa9179e2ad253fc6db1bf9288e5528aa907e62aea501cd231ae24e6c543447387e2378c89284730b062fd2239cde31406288c5b78473178d288e64d8bd114451f7e09187df20010c2e185802494d329a44d084df14fd291e5238ac71582258c5534abd9bba26c2504cabd158e2b046ea8a0895b3094456c4d8b8bce136a6c4c6a7068915de866906b21422aac427456f8aee15bc25b4b89971233dc4a690db03563ca25bad1a3071d2d4e8aa85272299288e5118a6116ea2d4c128815d0b2e07fa6bfc5a10bb21d4c02e4d7d9922155a6bcccf726310d0ea1e806b287604141a14d77856a182a6baca2519990e8e1d18b949ae300649504d6f8c161aac3234d6d8a1235a63228cae9acf24bc2ab41e783ce16d2041c2e10105207e945881e829b09940a640098db20022262c03509893596a1a93aa90c717cc4314ac9a7ae2b226b1d3d723491d2e12b92468e0f1f2c95b418ba7ae1c1a048c18b0121022e3a5808a9ab3027404a8bb5a7ae009202ec29d00b92df60178b7c882b10545da4b8b83b62e2a6aac0331471354630c8dc09a9310f49644d4385124d9269ec4a71a6b1b4c6ce4d2da0fe42549338f829a47005c9364d19822600321b1c02503bf077c1b14cf1a246441c2948fb0993f43747cf852921ed30c661884b896ef1b3c64f47cd8f9a1f1c5bb4ced871a32d48c64945804a040c4a24cdb86560f7418849438096250a598c51b1662452a1eec32b07ba0cba66bc2db21e5333e76582e7224d333665a934886c74a2c1b183ea9997053c0064ac39bda4e148fe4ab9a1aa0b9c7574aaba0d60b3c86a47c9957243ca1cbc3970f91291612a847294332c4c50c8b41160e096c1f98472940f0ccc42b47c99586281c55a8aab034a2912239c7c908e50d8e186836307d133269798b02996f32dc7654831942220c45794cc5a7320bda65dc31524ca50e2064c0c906212c9e8a88b27228e0b4a65cc40d24720cb2520c913148132de893901f119e) (q (ReplayFast.packedGroup 6 0x2d7c50186f70be602640ba85f5011e00242a594b915320b948be8fd3257e361451741a18342046ca1284bf10224c5431585f508f6023c00493410a9652e413b93f926462adc0ba827284ef068408d9425097e00242a593150bea52e4408862b0be6023c9a0809902ea2cb4139cde504e506864088685023611ec04783cb21d23cac86e90f30c6e00d4069864327f24cec5cf81a084e747c47e7413585ae279a08dc11b011e11ec1a18c490e3604d4814904b1e2a40dc309945b006a52f209ac9e7228244bc79d86150269046e23d808f034a0f2c38d873104e640a48258f15206e21dc01a8637089e046c44b427388f6023c67b9141225e3cec30a82db026b18dc63a4103a7f207a2047c47d02060024047843704e6468c9788959179233743db8107026909ce047847b020610dc9a08ddb195504d63d28101026a0a0c0209425262a4e245598da707f217cc2fa8b7506ce127c54e817511b104d69a08103011e10dc13992f1282e09dca1d813489131e0c70142738206251404742199bea3792047c10300124d0440881150d0a251c8d1847b011e1304969872727f21bdc133936b092a04d4a129315097e18ac0ba8b5f1892139445d890f0b6a37943aa86831f4d04d664b8a98811f20448d1868502064d040479425262a17cc5fa8099043231246de8ba3026a4e2210cc47b284a12fc0ba93150c5617d40818009268206842a594b915462cb20d0d425097e05d498a862b0be200249a08557189a4a740d0832d29ea2a942d38a708343160c315804107de0c4c62592e51546007c54185410ee9026693d81011be9023e40891a302064d040478219097e09cc3028099097e468c3428009034201ac62493411b7a0cac197870f106a4ecc6a187750819068697b81a08433468c081934104e600242538c4923461a14081854b043205d4455814726fa02dc41a8105287508669a08009094e2cb48d18947020608642444135826a2a62262cc27101a2d4a244cc491b7a37949878695106a1444a7182d2811f4d044a988112346251c0818009011e026424484c5097e0cac1978677019a53d455286c5004a169c46c8e0f19b51316253856f022a131455d894d0ac6141a244c10300124d0424484bf1b4217bc302c6c5065d17be25f858306560cbc55283ef24b22a8c62544899022023c081934112a6251c08a80090bde17242448101020a2adc2539335261a1be43d18a651b3a2e142628eff1f32253461945ef8012040c23d88112346251c9a0807b094e17bc2ab88ab004605244f88d9c8bdf045410c84c51576253428382db158a2b049358a5a8a0f438c79690fd1f4a141c227456385b62a62262d0131e1e40242b184c48adf22ac0ba802302922a849be8d9d1452216a09ac1350742286a139c2731891141e0fc898a84e72e8c6de41e9865619dc435413f8a261bf2081c103082e0e4c004934103d21f742a885070a9617443db8101082e468c4a382730e4e127c21a840502ea17fc97b8de5027d14d61fc94908a2720bc092450f882e17bc1b28ca706d1141e08181e907664d04287849d9b6a37520f4c103082e00241e4847b03d2251c8d1809904e61edc3938101093a09dca0f924f0fc21d6c49a85eb093e217400986030c0a0e04a5c853484ef002423d8099082e468c4a382730e4e12742ab413f94362cd459f8a57027e2d120f4c47b0206002428793f90a26507c92787e104ee0fe40f494910a0d144e23d850f020635c41e48009092a15bc02080a700ce136c3da85128adf002423d93f9092a125c6b88d2327ae21ac34a8a250a27155c0cb85128a1f040c00487ed283e493c3f08277180207a4283c4a70655041e08387b683d335c469184170082092c44283f903d112763db810125e2468c38c8547093a2acc1428dec893b141c0a9849f17763242081c1030d450fc61b0839082070f2c398847d02050686a7a832a82074d044a983c308362044047809902064f340d081050e59040e23d83cb0a96204404c808f234604549a0895307861c3c20d80090206130408386f727f2068455b936b119212541c8802524961f241ae8f85284a4c5491c8cb9059e18343aa88b51bca308c32e8f9282070f2c2a8854b1022026404789472682254c1e1870f08360e4c00483f10046040424e80cd0342143c2b79425262a0cb425f85f507de160c2da8103285a1dd400f8c4b026a295c59f8a1b21022c222b7c3cb07861c3c2b7837f0f920cfc55b456fa3460e441958953094e15bc55b82b5262e1ebc53f456f951e50021f8d1a3128e00241e583c308361744399934112a60e4c012872325ee15bc1bf851106ba0d844909425097e320c337840d1f0a0b3c1f88de51f6924861bf89530f922adc0828d890d2a18ba2b7c7330e1e0e440aa856d0ade142c25f805d1bf920469a08d9a8f930dfc28892cc8e4717ac42e80fa8a274fe428985468ce7149c408466f893e169c6f1410388360094081836b093a03340d0927f0b6917463378673135504ce2b6850e81ab1974391400981aa4d0409985d125e211f40048a990c8711cc9c493a90f9111ce1a181a48013035409985d125e211f403d8393001215442a4941f097216bc2d6942508e6370c54d8a0516862a4c51f87c51bf62b62239cb7908e5002606a847d268212e4a1280091b862a620d4cff113ce41fa004c47d0972) (ReplayFast.packedGroup 6 0x51c1c843f19ac60cfc12183f125852ace7438ceb1da52ac688f8ec9203a233c88844dd8a120adc320806f09b9244e4898cc928d124ae4958b4294fb29f4009410b82164eba54fc06f09b52a769e083c48e132d345a7870917792a4e0458364951f083c104800c951339d44ae897f1f092a0e9668a7e9503005c6dd4a7f9f0a257473a855f0c72016443b940694fb0174357496392c63a2a375c61f0dd60a52538d14122de14748be488d8aae22342da4a6da31a0e423a3c7471a5529967ee81f71eb921de43b861f0c2a4552446c6950a8611bc4468dfc93e329944f8902b2065299682e90512059298e80f8cf72215296e8f2886e94b32ce45974a539656294c2ca8697165d117e2c2845e9487290c55a4a0984ca28222f7c5ef16250f9e8e6924b07cd1b5636a85930b221a5c52c46d594aa165c34b8b4087cf0f9c1f286d51a15291662a8fb2946b162c5df4a2f83ba15ea508ca810b1629e2506c7ad0f6a2c7a501ca032495282610f927d01d924ae59f8a5712be2d14584895b1255280e8e6922293e7484454849f18a46145c82b49b38d2e1be24d7d1cb16e1269e01a8f148f731eb43da87b9163d007e00f8368934b33dc291904e9323373c6968abb19ee4cac8a0496794ae2d141fa8b0892c733dc76c42d385a647ba075c0eb276925768c392bf1fb214747e149598e5216024abca6d16851eae54f8ab11e7a3d0a3adc0590c721d6a35cc7ab0d71254e5a18b1307322bea4a3ceaf023e3c9a4a2cb43161a0e6457a40c5818a25f249ac039005e39ca47cc8f90246049c7304921944a4ce245dc685134522d65f3868281d703ac06f818925290b4606282d0858b1a0c90582c48e1b12fc38684b88fd33c6c67b8f428d6f1fa435b481d8c6e2072417c7c716922e4a408c9af132226cc4b189a4901b0ccc62f47ed934e26bc70689b28fd3475c42e47e1a62226f23e4ca651f3228d47d447b78cba3162071c24301c51dd63d686468eb74a14327474b825e1432396ca97153628fc6898a8a8e4f03bc02844e78c36139c1484395872a5122386c4950b691c2e26f8b2a8def4c9c148441188221d2a342caff1a2d19de512838e8cdf1c84041466b8c2618648804643805e00e473843a1894a13520c5c70d03150e561d08a11072a28321d0c3a107362bca0c5c70b0315121e3ee84868c1b179c26a430f87ce0fa418784fe8bff4be42c88a7c8bdf2c1c1f98b408b3f4b745864573a29a33ac82c456f8d3e33dc8858fab0a3644221cec1170739159665580691b9d157e98c92e08a8342d489d90870abe44d2034ccf700d1143e89f8cf72091141e019932a88e732a40124443983a400a216c61f231510667c68f7f1f5a157c7d7435ba2da42e48b2835b21890e765868b05165e2cac52989130e7616545224277828200cc69f40a7a21e3eac854811d220901b6356927480d3451489b90b1023a3ef2033c46b088500f626c92c480130024074827700d2002401e80a700da019c2a89341073a0c54056439d9baa2a649fc8cab1b8509de004803d00d603a4053411b8836046c9f042738f6a2fa2034c00901d201a2083cb43020e2d0c544839f140901a6004803d014e204403483c92682019c035827312ce3752139c319015901a600480e900d108663d28430815b0cfc6ea4069801211ec6b8803d014e01a41399341249e01ac10c80ad04ed0b4e5318556843301a4004803d0432029a13bcd6706d509ce004803d014e019c0358319067e092e9a08dd482b70dac417815a80d30f2c034421980d6493c6be41e9a7f232aa0d0c03925bd053e0ca847b0a8d046e0a58cca80d3002401e80a700d601a41c787b512ae280a08bcb2705a6149c598411595161fa454b4107874e0e72081c405043d04061958df7065d02b69b68dd4813353d4196408f80aa05da00fc14f029610641b3400988fa023c04c87b70202105c08392f1234602b423d80092682040c1418041262a2acc2ff85f3003e37d424f84bf17ea2a742b98115282e2f247f78556822b26ac64e83c88207023c04c87b702024bc405681e90011023e23d80ad0132107c0479341020604549538dd500824b941898966822b36dc23981171baa40a479d83311aa9040e23d8d711a4602b404c808f2682040c0209315254e029c2f98067115604546ed847b1ae202b425f80a700d217d42f983931a46026420b808f00124d0403d8c31093e301c634824b0ae6169c21684290236007c91e80130702143a08dcd650f6a151c5044115822a086426d87a7110a379208acfd3059e3e0a081c47b1a4602b404c808f00124d0408181152282158c814411588f6045c08a8dc2822f279c8258f1513e640da08acd71115636dc691806b014e009c227889923e633dc825904d1ee22b2c32b8218815b02b404c8009094e4bc408a9425011e045c8a090291e7644fc30a82db044632fc0fe90b10a6a441a08bc4a725e20454a128cf720963c548248613006a113c44f881501ae52740fe8ffb0a6a4072056c099011e00249a08dd508f635c46919425083e0cc49fc866b1156129c2ac80ad228240a4a358f3a815b11ec67b904b19a23c5481b8f712092184c01a86370aca14942278895113e226c3f3881511c6035c06c859b0b3e045c0058011015a1f1c2338abf24ad026623d811b00820684a1284bf26824c543158c490726)))) (q (q (ReplayFast.packedGroup 6 0x19c224ec4f51685023e59f8059011e0ec41c986f5139212741308b4315fa310c596449d8d2e2d12047c059011e269472c83bd093a32aa4d2c08f0fdb11fc3d8c55708d232aa237c55708de37f429f8697094e16d44b687ec811f01640478e5900b21f7444283bd0d2a1a5c33d847f2342152c4b18c6d062e1ec46ea49639baa4db408a47539492290a2a2c6f916861b54056875314ad02b62a28a96811f023c05693db0daa223246dcd630322162a446cfd1036a1caa36ac6d514a5162e961833e878b0ce456d40ad80b21a5c04784a70aae11fc238853f251611bc6fe858b0df20f1418b8dd5015a22149ee8dcc815b023c34b86f908fe155c29f8059094e11c4945846f1bfa162c1e283170d2a22342da8a8912b208f405643c5878a34a458b89a28b171be423f83af0b164a2c18b829710ee16d48e687ec90ef09a440f47ed8df2223454985b48b170ebc17b829d0ce22c5c31343c59a520f144d1437f9fa63ef47c88f831f9a18e430983331a91044e23f82f7007a18fa047c059011e1f744428174811f023c91d81130d2e01641bf86f90b162d0a357c7ed13c5162e43b8b2b152e162c35748778a8a1abc2c58a588a8b2a444d18a9b1bf60f8e2c88ef486ff4d640ba408f8226016420b837f009605d41349199011d0dfe02c83af082e0c9c17b837f012e4f649b6919507c6356c134807286ff01641de86970df20164089868b0d2a0dfa1d4c2a900490dfe1938175150222141349359233203243d287a315921b6ca3b941113b9044e34b928b00b2105c23f8175110a09a41048a810f4a1e8c3ee80070df2155c29f854508de11a45478dfd02261b6c9b68b4927b20ebc1bf8c6d157a06a44d183a91d0e33dc76943a9823e3d4c79d8f570c220ea23ffc2cf05ce3a8a3a9cccf25660b9c532458b8ea62efc2c58bc68fdb27dc2c589ee8ea716442c28bc28d5f1abc388c2e705b63a22357ccb112c519c64f48a148c7f0ebc6624627968627044e589b9130239544e341b59ea2047c772405980b2154c0da4561a43203e45e281788a1f09ac2d793b689a715840ba94771dda1b6a111c31b064a16bc253840d268a4b0c23941e78aa21be20dac1b503ce0c8c17b822283cf079c111c22300b10e7613585af27bd088e2a883ca83cf04c4a3781b505ee189c02c8551025d06d691f81b528dd032610e927d019106d602c8551079601641538c5c830b06446fe403d807a11fa097c31715b101d60058b7c80b348fc02c831700ea04bc111847e825f04bc03a869700b219b418e8317063611fc31f8b910d5e11b426984cd096e1ef42ab81b50382071c0c280510ce2207c0f34075825e1ed434b8059063a0c5c1c98339060a1ab417b8c6d157a01d425381a9073a1c6c3988a230a1e269481491410e224caa03ac059062e04bc19c8c6d05ee1ab455e86ab06761ef418e828708fe1d4c38d8bc10e62155403a84b71bfa1ffc35e89908ea7016418b812f06720bdc18287b50d2a277a1e2caff15650e7663682f707261be451183cb153a488c0e08a82825f04bca374223950e0bdc1db9398825f1a5c02c831d062e0c6c33d83c50d2a129c6cd8305083a0a1c16082f7054e0aac955839d0e6626ac09787290e622cb4111887713e1088e2468b2d022e27c49e681eb17563cfc51a8222873b0e7495543c580b21a5c46d831d096e1a5426c8305083a11fc336831706360a1c1c98a7f18da0d141e2854b135648c43a985a9148223e43f643c5878a28944ef4a7f88fe01dc32292c52442152c1e548db89b211fc18b82f7258a152c46d4a359dae047c79f439d87261f8c37c83c7025e07049ed839c93bf31b41e58a9d03824fc49118a7f1659236e23f864500ee136415389de8fff2a3c6ad405980b203c402c83230d2e03a43ff82f711b60f2c39893cd1469236e0e085550df228d23ffc05901d251bc59988da80b304c402c87311365016602c83210ffe28d417b946f166711fc03b864526020a9c4db89de946b3664543930108fe236c541833f068214fc086927491b711fc980922f0c8a4b148d089b70a9a2e6a3ffc059064207043ff82f728de0a9c155847f11b60f1a3ffc1c107962a1c3ff85f1136f236c23f48398b2228d22e2d29328ee17f42e247ff88fe152c3d8438380e60e0c68c47b19ada2cca3d4c53f25890e4602594891581016619386270722280c5a4847f0f622a2441c9355136e1eac73a895d1f0a00a408f80590c7252543ff91ad05460ccc3d487bb21692a26175922e9073107423f8d63067e0d042fe823d046a043461b922115b11ec622c835507264c0423493550f6226dc57387ab1cea3e1408f8059292a1ffc8d68a8910724f4a5a4c1c10f0d2ce60e094e496632cc4655439188fe0c9c31393d716621a2ca3783910a9632bc96285fd1ac50e461c88ad905d61534599cd630bfa32ba598d30128dd2c9e2cf891307ce045a58fc5231f552c1e7dc8525221d0e461e583c5036a153451283911ad2322257fc11f172d2bee24a875294db357c5364af5854e0bda4bfcc7312fd2bae15f83b705751df619f823d04861df2570c23d046a085a56cc3cb078e0a5c17583f1a11a0fc251bcbad17422e9c51b8a14958b0aac1548dfd268a2b6a1efc23b07be0e42560c3411ac60cfc3da87af2586051c6cf4abfa8f2123255bd2c3239d2ad65408177231a) (ReplayFast.packedGroup 6 0x16402684ad0372070402c88a9030a0c6c19083ef0d161a5c25884a3095a189433d8175145e11f417b81b5053a00840ba820d040e2a049eb854918ba289415382af0706134c30541b5858251bc26c8cab146e123441c81b513ed06e60a3817702f206e41da93df06c90616345869700b212c4251804d095a189419d8327030a22a40a481bd28de0bdc15483c4867701643128317072251ba111c591119506160e0818505ee05d48cc946f15920cec1a241f585522b6a0c2c29d00420bbc193804d02ae4f5c1c9817502ee28bc8cc919b00aa09ac23b84d7141a1c6c2a5946f060a07d40c28b2c83eb23e465b81a993c21aba0c2c5ef193632ac24689a5107206d20a7c0191b5617f46e240db900a244a053c7151bf901a62938b1e80c3442c9a9901e80b30164053806100d200241df89b280d31a5c03080db014d018602c80fd00d2018405383bd0e4901a602c80fd00c21aac02c93d71bfa1af44fe82ef0d2a236c34b80a705820bc405283bd075e4db435683310f4e22149e68557249e507c2d083250636160c2538069165a07d4a3c8b0b16022cdc2d28b3c80d306a41bf827d0eca2d0c0a7818500d22c6c594843b0c7a2cbc820902909061b7a07ec1c90011029e0538059014651ba053c05903921a5c49880fd00b2002417789e30046027404a82f105821a5403093d70d4e1ab435583310cce1ebc3da89fd0d2e1ff405384ab185a21742858d3c814f12dc18e832501e24d144898c770832088c59680a7170d0cee3d787b50ff9088e4f3902116b23fa20a7d03719ee44ba07ec0fd0bb6154402c800905de278c34a806127ae1a9c259809d012a0bc434b8223029d07d62a087e913ce1f7a07ec9fd00b21a5403093d70d4e002417788db01fa27f402c800905de1a5403080a327ae1a9c25988db05e21af435687af0f6a155c38d87fd195626420c2c76500d24c147b8414f80461ed4193833b18a20f1a030c05927ae27f40e4800905de01841de8357283e053c0708362829f01640308357039200241de814f05de0bc44fe8697096e0f7c215841717c2507c345869527ae155c0c287b903ea045c59643dfa7ae12dca0f8327019a0d8e6ac8557030b2c740c2435780c2053c02c81c90012027404a84b306ae101443b435780b21a5c0e4800900c20ef420b814f013a025417782f106c610ac25986f927ae14142a485a10e960d5c5964363a7ae493c28240c183ee27ba030c0590392002404e809505de0bc4345869501464f5c4fe80c1260637f41b187ab0a1e12dc2af873300c20c9ca4880cd29264f5436989aa86c7016405193d713fa072400482ef01824c0c6fe8551029e027404a8697094e0d8c2da83df0a1f0c6c49743df946a51ba1b1c08b15b651ba060c05927ae27f40e4800905de1a5434583c7144a191c6fe8697029e027404a82f106c60304078850e8183028c9eb8dfd0d2a1a2c512809d012a03043d185d907be1dd43d5c31d125d1dd63ba84b687bf0c6c1ef840c8eeb0c9c04780cd1aca46341b092c68183028c9eb8a25083603049638243068a51ba2afc23d09b630b21abc7ab0abe3e141ab895c8a0b129c34a85570b6a2c746fe850503c9053e02c81c9001202749eb8775077a20c4442936128ae2a043d2814e906313dc02c477580b20724004809d012a0bbc345869501464f5c4fe869714864e542a88731076e4c0c9e68b3928ae2a046fe80f103ae1b6c39b866910621dd49fc946e9063055c051807b0cf60e4c2c184a709aa2864655848d19361dc44188675141d290e02c81c900120274177868b0d2a4f5c5214775896e36743ba8d3c941b1f8c2ab8a0d0a8d1ff60de803f0ffa515c0a386da94870f1c5128ab4946b0d041a2831d15c1288e08584da829f053c2ab49fd88f601624fbcf5120922fac85c49ef93fa29546978a4c93d30ef4a3741e583ca25624f1c09d1ab20c1c2c54853804a042c429416182c2085a46dc09d11b606441838d588147028c050c0a10011277e3828af69373358c9a2858a934b271c4c0942f13850fc61f8946e925f0d04a374805860a51ba3f6c341150d1ec619f9357068119c6a0983668a874f5465543df8cd20f7c1af83ec89eb0d7c536449da92237221b1c3630aad11be55f8b2c86c724bc1e341ff83f607f4782408fa5165244066836280b30164047924f064a48940ff4447888e3a3a0ffc059011e4d8492783210636101c1fc846f093a0ec41d9846f0cf607fc636847f0a9235b20ffca9b147e2a442cb8a0523b607fa24ec553093907fe5a189a3147e2a6c54587c504a607fa24ec551079111be17b847f0a9235a431f4109930226e44c989cb236a2702047c05902120eec1d8808f080a0fe420383210cf611fc8d08c6d148d08e64028c6c822712744084109a47e023c084811306420c6c6558a99260232246364113821201640478407080a0c8433d8d2912c5042602c808f27ae1014214842b06360c941908417075e0ef417b847f0c7e01dc3228caf260225842a1853f02ea08e4028869508de12dc61681091a69023e91f869700b219ec047832301e2044c61a83b10ce211fa089c08f01e212ac25983230d2e016433d847f022613d472c8671a34231b44b144f5864612cc25580f102261fb41918d2901e21a5c33d8962822711fc34b83af077a0bdc089829d0a7e05d437c81170f62)) (q (ReplayFast.packedGroup 6 0x12cc34a93d70b5251dc0b08297150205dc0a181470a421b6c6fe84f508d90586107820905fa0bd40c88327012a13540b08573866e26222b7c68d0d124e5493044d39ce63ed41708f6886b7086c655835a872f1d4c1cb40618daa15bc2b9806109a6434a2a1ccd30d9e21341ca84ad0349117e30a94a08437150c22f821b168115de0ba8b2686c345747729049119e45d2180c2cf0601044608883608a2314442bb410f821e4e9a300c1e1187517fe3008ca08bb74f5c43145d9814648fa29bc2890a6d099e13e880081bb099c06e45c5863e32ea2e1c7dd17bd170628c85c28b4b18e46ef459fa75a2aaa2bfc023154115de0a887508a8b00bc4ce435b86b64472021c0430bfe28420d2ccab0349150e52c8b2a8a431a2c33b8609055e37f20dac1b50bea4a4a287c669170113d623d92a70c8d11b617d82ab086510ae2188dd3085d0b4e25b828d88ee1352135d13f13ce41220ffcf091ebe14847ac41f19cca0b847a941e980660a320c8c47b05f9038e0eb821c814f07fc6dc406780ce12b423e847701c6029ca0f8d9a814f12c425693d70aae029c34b93db0a89038e033847d096212b4071924f032253a40ba814504d608720c8c11d0d2e4f6c084815b8a1e51ba084c6850e561f847cb40e380ce11dc9eb855701c6029ea7488a902860644053854681c7019c23e84b1095a1a5c9ed80e302b60ebc5a186d50212223409381231ccd056e0718067095a155c251847708fa12c434b8431085e1e8c118857f05a6324c342862681c7019c25693db0aae11f425886d5111a32aca08946e8183050c2a3406780b2030403380e31b35019e06080590d2a4f5c0ad854902ea2a04078826b269a16bc4bb92f513ba12dc9ef94770f4a1e8c3d384db08f6019c23682fd12861b6a0adc2c1018201640f4815b283a01645a186950d2e286c0f8831700964c045608cab053a2cfc6928afc83e311bc2a040d983e203620f4c0c100b207a4071850e83d303040adc05928de038e93c8174819f465c87340c180b2030406792531b35033e060800900b21a5c33d80cf086210bc3d3823501c60c5c8e78dd481c749e440d8962819f366c060c0590182494c2a4869727ae038c1918317052e04a404a847b254e056c50e80cf0856150a0adc0590182494c0ad412985f611fc03b864508ea32bc6fe84f50c120afa071c0590182494c2a4869716860bf403d841b143a06b45968b4514362afc3e289c90e1231140948d04819f09ac40f40c183d2016407184310f4e0c5c2178235239e1f0c93c8323019e10cc03d847b09b6324c6558f2b21a203047cf44338efe0bea067c05908620c5c2178235046608c43d29279052e0c8c34a868b0d2e4f5c1c7882325a20e341578e431bfa182499080cf0b82129c08b8cab111a07fc02140e38d2e1f8c0f48297062e0c8c02c869527ae10cc23d92a701c62874a37938f13724f744898543a1a23c9c091857681c7507407144338d2e1f8c0f48297062e01649eb82fb08fe19142a18a1d27324c0465787a90a6232ac219454380b20bec23f86451bfa01dca2286950d162894a0e860909ea29f496286d723dd13d6011872510a507a602c81e9085e08d411984310f4e1e945a182fd05ea11ec26d8cab035a324c160805927ae0abc1c68dfd0db2150c5fc872119ee413a0f4c05905fa11ec20d8a1d035a07a4a37441b80b2056ea0e946e81c71a54345841b1aea289427a838f0716008c4648dfd01c6056c32387af1b4913d620d8d75144a13d401188c902b60e2a0e5c0e30719025e0768097031a072a2afc2a718e1064e2fe871303250ace9f582b30f6a33322a1d141209629c49a94541a02a279c873409b81362762287cc49283a2872282c7a50f71137613089bc89a70b7c80f44cb84c23822241c47d05f911ce7608eb10a3a3ae2235c03311a910ae489859f07ce2a8a0e8cb4703a2073c1cc8b5081f3012c07c4419962a0e9450d43f18daa0f7c655891307ce0d121e2c46b0d5213520c2c1d9019d04760978551030a0f14190831b0d2e016425184ad166251bc19883f1023906e60dc85270a323f3a1f8c48d165a164459f43c5825e15440c283c527b6016434b862508ae0fc41bc831728de4c046b1858b268a244c1ef43f18d2e01642588327030a0f149ed80db094651bc26c83df8daa32ac88e43c5895a01621bfc3b705ee0ce4909412f825e366a0d5d1a102221372097c12f03560dfc19080a505ed0dfe02c81ab025e0614256855306fe0e0e2a1946e86ff4f6c0e3c6970daa2cb455f917883570a7409783b5030a4f5c02c83930356128c256869708ae15340e383830d2e0c6c19282ab055237f49db840d158a4d1419e84728357016425882eb064e0bbc09782c1030a016425184ad0d2e4f6c2a980db11f20dfc36a81aa825f04bc1e5437fa5da264a0d5d01f1e6a44a488c861f03550d8626a84d700de484a097c0590c4a0d84097946e86c30dfc02c862506c20c6c22b83f1078d0d8602c84b106fe115c3458625064e4fd49eb82f7078e51bc512830713c6463496383611add0e0e265935515da2b9c4e687c50dce21cca0c437f878e0d8e153946e83ff07fc976435793f62b1a1a2c1b922da14847e8411da2ca412485c9179023a3f4219dcb0316222bcc2d28b0e83733f548b9851b22f106160c28d9a836b51dc0ee85c4830b) (q (ReplayFast.packedGroup 6 0x9aa0c9d301130a216c5af86ff1b3a2adc285849e821300f419284b70d161a549eb869300b203041908021030a182ca0e831b2602056c17e809d014a1544084872f16ba1b2c6ee8dbd0349042619284b70d7a0c6c980833106421a4c02c871b16be2adc04585b5042a1592010c6930d2a0424060803d0642056c02c82f5053a008417e809d012a1a2c0c9872f14522d5c28982bf0932181a084c03d064a0304190815b0d26016417e809d012a4f5c34a868b05ea0c6c0c98a2916ae1b3c08482be83274f5c0b3c5c328dd058636189fe82b71be40b3803d01820c840b084830d260b0423785411c2a056a0b3c161007a10dc1fc84050d2624aa0b0c6f90d26016401e811d080a0fe449584ad283d030634b80c082270d0c66b40c1807a044c0048693018219ec2a9847d037e530c0b08d9b080a258a0b0c31b064237549808cab068606b2089c113018200f4190881b0d2619ec2028b61086e258a089c6931b3504463a98a96818300f406081110226101434994c30239030634880c082270444a61869300b2128c088803d064219ec08e83f9077e0ec42a9839303920584089411599623bca088c693007a04442028c6302390446349803d018224c401e80670d26030425684a300120c8433d811d07f2507c08883b3022a058663681ab195634a2088c067007a1a4c06084ad023a507c01e83f91255030620387830239019e3498058807b1a5c01e40619b5a4e540b3403d80ce530c0608161007a120c033803d0ef61a4c251819327ae04443118317260212b46698b570d9e15e42a8835a807b03040c98161235e4f5c088841d00ce00f40c282fd05ea025404e8dfd0d9a1b2c3678551061e01841938339048d018625980f102ea244c030403d8182064c0b091af27ae0444a0e83310d26019c311831706460a5c98085511c06334c5ab86bd24ca06a40ab817502ee05142bf854b12b232bc01e82fb067e01ec8cc8583038e0e0c883911f222e42ac49686131a91071e2f78b2d1936286c3b88421067500f6176803c8353064c18b80670182044414b8cd31c061b3c3be82ed16ae26da0c9c6f900cd06468d7946e8223019c37c8161235e1a4ca3741098e1e072a060c69302c204440c9819102c21a4c033862327ae002460f8e030df2334c5ab8221235e1b3c06084a3095a12c422b857909b20c9c1838ced072a1a14084817502ee1f6c00e81a9057a37ac55e90f082134f6c08440c180ce064c349819102c203040ba80f1064e1be40ba87db02ae334c36786cb235e002420e854b048e1ab419c881b109a2af41ca898d151a2a5c6b592d48183002403381910e4e2d5c37c819301820c744db40c18322058400480670df2206c0c9841d19a61b2c12386ad0aa21b3c49b91af183e4f5c31182210d2619ec1938307067233b42a193db018106d601181df0621064e0b0869300ce1be48d78a8683230c5c03394410c46530c0c88cd30d96497c37c829b002a4c0420e8bc1048d0646033862305360054a2081610d2619ec9eb8b57057637f43678193150e46bc6d39253020e321c4b1418585560bd2060c009072e0302095c259025505864988066825f184c2d2412989ba2c4a081cecd059a41e2033c6970d26019a075c3e51abe13fa060c81114820302071c64b1509036e4d189bd068e26d2060c1911d9502b656b834b1631029e0bb94570181019e094831701d611f406d8067095a154c25184b101c602b409781c102064b2c3d382d3014d02b640d80ad168504a607584570962038c34a829b064d0446a138d9a81d7016406d8067284e366c071c0db00ce04a4256855302c20c8c14b831727ae128c61a811d014a153423b82fb01c6131c07584d71956071a071d3d711f630d408e86950376038c2fe818502f2008c9a28521122604441ef4185a7ae23ec08e86952332143c0c2816d036a28bc26b852106ca0d6a071c29d00421a549eb8dfd0c1a0aac15880e30ac104a60b08317052e036c0338c35023a02949eb854d0251064608f8f3482c3036c0338c35023a385206dc69301b503b616d82e71cd9036e07680db00b2047425884a31bc21bd492787dd02ea12b40048435046a497c23b84d7014f32ac0538d29147d03b606d83bd0d26047206dc69702c2064407693d70ade46bc2aa8b5f0aa24f6c06d831706be128c23b84d507e22cb21afd3db0aee51bc98083de81b7120c36a8a6301b615da0c8c16101da4f5c2b7885b16be15542a88175032212c42518483115253a41699333062e051c1ad41918aaa2a040ba8b5f10b603b49eb868b0d2a03c425b9395233646640c88297062e05dca2b8521239e05140a384331b3a1b6c23d8d8a83230bf40c88327012a02745c284db0d9253d20b0d1af27ae15bc6cd40eda7ae15bc8d78d9b01da152c5af885b27ae15bc2a884ad094e46bc0b0831706be0bb4497435fa35e0bec01e946e841f473ca374161895a129c259858303220c9c26a841b034a2cb46558cf128de108406d91ab0b520cea076c55502ea058491d855502c2002440d8209288e12b423f820f000e152c2d49477094e12cc8d78a8101da0e5445d40ed864e1554004847f0a964f5c34a868b130a216c9ca856f235e11b407685fd06be11d426c94ca81db03b49b78a8688db1b6c6bb884c82c315542a58b5f10b6511c9eb868b0d2a4e540ba84ad094e) (ReplayFast.packedGroup 6 0x4da43828881110621fc43a822f12020df40558659053d1abe2508ec68ce711dc6ec46719c22538231fc11f158518d632e85d68c471d7c30b88fe8b93184c6b943a985ce0ea22c0c6170dde4b3c4a443038ebe185c32e8cbd121a470c09b8302879f0f3c2e543038d820c0a096c43b025915fe2d88556852b0724333400f80b6003a002c0050529043621f810c89bb18648fe425d8b2209720c9c44909b904760c985c9023915ce03785728997098c2ec84ca8afb0fbc5934239858208e21bfc37f05f9072e65a81ca8af318fc17e44f3873e209a187d28b061d130e4d78bb086d316b49f44327865e0da4193425d84ba2e4a12ac04d234d094e128825304aa260a0ffc1ff098603cc28d8f5a898714642938f0688cb146473c44419b7e11047bd851b20ad110628c85271ee50da60518440855f465430582af06d1110618e813087230e44825861320510e4630a862122810d1e9ea864527f103ce7f183471f8e0e4473f80f308463dea1c8c4411fca3f8c1a3839088830d1c7e384411ef6279c2208f7b05b63f8a220c32301e6188a1d4c11f00eb184c03a4347868e11f473f400f816200a4090800f18790d1e1a383a9084b4d044e443a9875203a478543a99fc603441d48fe500f6188a1d4c47908ee3f2a03ac07517390e462a28fc6868f049c7ea426b8c2a474c37140f381e6181c7f240f3868e3f1c0798f0b04d60c4c7dc83911fc6183c16082f105da3ea47c4842115de242c433835302463f521c8c62d262909ae7858fe30c1e3e548fd890d238623dc5dc826a81e73f8c307862d062a3e548fd890d238646b418080f31f110d1e7ea8fe30c260d1c7f2831706463e542798f0a868f3f8c30983471e1615fc5378987112e178c3f5864f05820b9400481c91f510d1e7f18613062a3e5432e91fb130e24348e191ad237e0c04135c33127123e2210cd21d0ce225b454940ad815a272a105c6391851003e45087e700b6130c0078464832b06541a341d18f5e21bc42e410d85025302067c10d019e43fa086c10d21f21474870410da32e146486f40eb8c1e203206fc3af043233b2003c41d063e001c61a89da800f18d4a37841d000e0bac14c831506460c7c1c88341084a090437c83c113b5001e070863528de107418a93d7008a037c003823d028a0ea419f40df8376276a003d3d7083a18d4a3789db000e01140c48315277e4c0414c8323063e08dc068800d258604340a3814901d6037c10582ed0556154c2aa826b03a211042529220888349bc86b8eaf21aa433486790d10c1e31f449441d183a22512135d3d70e5215f42c041d192a629ec0e8420b883a36044ed41d192a649bc0e88b09195648b413541d192a629440ad922d088207445aa40dfa60202942a68974800f08dc102820b01be46ec0038090883b276c0e0841c81d703ac0868672883b0c7ca1386351b35105e1e383cb05d62ad2124c7a50f5a1ed42bc42378d5e105c12482372635105e20e841728dd1abe3de86b8849b1554126458fa92e0c422a7c6150a9e163a19ccb1908162942179c30706721ed4179829719991aae9a08b3e8d2b2d0c580839916311a4615789208d1b012c31594e50aaa4fc2345c0a310f5077e1ff81de851b128414640c1828a0302344c61d0ddd19de1b88a268b0b197490191fa844f13b42c28227258119ce9a189368cd32ae417282e31d99199e17780088c97187c01682dd0521191e01f81bf23ed0b8630a82e10f6518f630a823f1401189e30a82e11c41189605385568c4704c401046078bb200822a2c02f0a89175e30c89868a8b183c2a285e3130d170e05180208b6f0bc491f45ab8cba196c85b45a58ffe2dfa2bfc039006a3c2a2bcc013048e4e84110426d81e21a5c2b7826c8aef1864677456f8d2e03c425b93ef0b6603c425d840b233218a449d837508ee16ac19684db29e915963d28f0c8a87008419744b7881612da2a0c61b0ded14861ad862b0f81006e1e3801b0795143e17a800883171f640c5419d8bea17c40ce4427911e109a285c19b0011062e39a818b0d611416022803f026113fe02c846c89eb33e40ba44dd95762dba1c0c84512321bb4a2186bf218509063d38c84807b0bbc01e41d780260e0412040c582de05b4143802503ae031225bc5b3043d12669cc8a9f057d038e11e80e2870b4f54356838485a72edc169410382060b9c1678e9489231e946a6446d880a0cba219c4b1095e1e421a2d245207906e60dc8344885b4a0c2ab441b8ab6340a1f8c7a70f5e1e2a1f2c14928e50f7e4ae82e71ce90e5e0588490872b197415843659f0e425c28f908486bf0a1403b802486b717c48dc43478a0a151a1a1c94b0686455430b91528687183c308915685a73bdc166909c8563185c623426b96860e6452641c78da22bf208ac711022906f60de905f0c2e41820dec6150c22183c83141ad8c2e19ca0d4c291246e10b208ec5b70239064e2db819304b22742071c24302aa042a06dc0e301b50696023829a832716dc08e8a20830b1f1c2eb4171854e4f520adcb6313a504761308af882132c6c38589c08183081c0b8403d837a0022010c697018200f41908021090603040ad83bd0d261cc408e40218182056c160803d064a0c6c19093d70d261a2c34a805905fa154404a809d00424c040c2860b0212129c61681931c061b2c3648cab0436))))) (q (q (q (ReplayFast.packedGroup 6 0x12ea1a3c5ad0faa1a5c9eb93710f221e3c3148743068e17ac25d4521a7fe168a289d25f0655134e0ba8134853f3ddc01c902e846f08dc14f41b1846e06c2124c23704910b4611b82d0893f08dc29041d7846e075a1c2c2370709031611b80c481f308dc07c4439846e2a3a1cac2370ac10df611b85d086cb08dc2894199846e06621b0c23712f90d7611b87a0869308dc4d54073846e01ca123c237048d02f611b80bc833f08dc0cf4125846e049205bc237016d02be11b80ae80ab08dc02a4013846e004a006c2370019095e55e872c8087010c4cc92f910062e92100c59504ae175441682008687008c9d086fb0c02127a179c23705a20c42169d0f122f20d84390917484a3094469042cf85d60a6414b86c2823704149eb93bf054e046c1838687011a0bca166c23704ca14e20fac1f51ac902ce2ca80b2859700641ae8cec827f08dc09f424b9b2239f20b4d3411659024e2ec824a80230b04008800903920b0464b925f0022325c0b482c1284a024c88082cb2139024e1608c9700225094a208343012605a416682cb210a3c8484f8035089e225444f8899238620548f982cf0626419c47b834929390b3e8fc9078859b0b0464b8011284a51041a1809302d2438c8388f2d220600d422788951132470c8f98bb9214e0c4c8fc859e8127004464b8169058200242ec93d703360c8c00382cd0596438c7d291010cd600e418a90a70666024c36b944121da440c4eb852918810b360b48c970bb2001c7c3908500720c8c84e85d70cba0c5483341698582004400481c9058200440048e1f05a605a416782e50bb23c7483980071efa11f483680390bae197418a906482d30b3416782e505820044004836502d2072483581f71ef90d961608011037e00220b4c3650c0e0b3406882c1002200242ec8169284e024c1be86b508710df6132881e86cb0b0400880090082387a169c2c1284a0042166c607058200440048e1f059e0b940b49073059a0c4c83242cd8cba25bc83682b1806a175a0b4c01102070b0407e401198da0e54158803506ca0b3400882cf02060c8416987b706263a42081c011059e0e541668365056231b4160810302d20b4c4a4889f113220548f991f90b4a4bbc7378ce71d3105a600882e5190e05a41ca4011859a0d94158839518da3a7c1658c8706fa004475081698892019a008c103006a03441608949113e208440a84d30b4a4bbc73e92b50ff200440b444d3929222648f9889b1232188a1becc6d059a3a7c1b282b1072a0c841698949112a470c5dc83131d510b361b28395056200d463682e305ce047c1668c8709a60b9c166811f06fa3e1c224810303ee019c84e898b1291134e190909d1292227c40a949d0626419a1bec035058248ec977909d0b4a252444f8899102a47cca4e9067062647e40814365872a31b4160837d05c60b9c1668c8706ca3e1c02592ef0b4a1474185909686cb11240ab852906ca02e42d2437d872a31b41be8e9f0596321c2698e7d0a52147c2d280b91ddd134e160804b25de169428e830b1ddd0df61ca8c6d05820b941678c8706fa39bc02592ef0b4a14741858e9a86fb14a428f85a501723a6a158c39518da0b041be82b109a60b3c3458e5d0a52011ca1f85a489a70ac41ca837d18da0b047348047287e169416a85291cf90ac6158839598da0b041ca82e7059a497c842439598da0b041ca82cf24be3a5a1cacc6d0582497c76c437d98da0b0415884d302060e543458e6906fa39f2345cc6d05820b3c72e837d1cdd134e63684d3059e0c7c72e44d398da0c7c7344395856231b416084d31cd20c8c02382d3287e169418a875f072a3aa2269c2b118da184c16789eb1cba226419191f3062a0b4c8fd8e90856331b4160926905ce0b341918047063e41e484e943f062a1694833875f0cba0df41588f8681731b3405c430b8382515a143c28706150676175819d05350c061b98a0929c904d67da83011ed21a2c73983d306021a2c26981351f6e39cc7b488410fd653842f18d268da309ac9bd8cfa8d171a2c23e8faa86033ed47d886d11efe0b3c09a86b51f6e183c5778903238646b41808f8d0bb20c54a328f008da304d435a85d90da2534473946d18d163eac176925e8d17176409a868b1ce61b440358fb51f621b6478086db05da048c0d082e5082e3e5a36dc6db1f691b667da86d90db7108c7b446d98d1639cc368806b0bb20bb420b868b1ce61b4417685d9254e3ed409a8f970aaa51049c4831501e610ac35a872116e51b5e30c885510d11b467bf81351f6e18647da82cf0da2303c7b446d1826a3edc7da8f7f059e186436889a91f191b5648186d3a38646b418046d19f6a3dfc31c82cf0f760c5478041b5a516182c188874d03691a2e09a8fb70a8a3ed209ac1350042028c438413580423eac0338f97026a1a2c7b446c3860a26e2332c2a90b15150e9c3847e8177199405d42538162368a0b0c253132a0582193c3270a851ae6033832a8d63019c19746598bb251ba2c0c76d0eee017221cca61069a268220ec10b09ad105e020937287b350fc00c94ec86fb176420e42d581d2001a14fc04b0506070439884f50492105a0f6c6b51531068635a89b082770b541ec40bb887a02ec9e440ab8a5200e421c86c1027616044a48bfb03421d643ab8895113609440f6813712322ba45a594430302) (ReplayFast.packedGroup 6 0x13bc18a832317da2fcc3698c2a836f226c22940a1814236cc06181b70146388c30984610fce22546608cc708c906de0508db3182e00bc10788a50fce22c444a80c30b7e16ec22785e10c32122c19c8e288143030c7118461096212944528e29014237e20a0d4f10d9e0dcc18094e50806530a061c14103ca38a430c81fd036e000c6308035011a490c45f88951bf2230c1468d61018609d2146ce2303ca38a46308141006a490c44f8849036e000c046868d0a7909d65eb8e1683cb07f40f28e2283fb050404685bb0b7a09d4714828d03fa365c3c183210912335470b8d57112a230c27d86bd19a507f614682751c5238740a08c61006a16ec2dc81fd0b36239447188151136203c6ab8d41062e3352146c2751c5238740a0808d0a2e385c3668a291c3a050428b8e17036e000c04686cd28b2376413a8e2918c2365c0fe8303051a3352181c69728710a360a08c610b7e16f43108cc10ad622540058c2e84eb05042249330836f31840a080350b7616e413a8e29036e3874292859908a506de13a8e291c460a346ec808d036e385c0a086cd089214fca5c84b8851b31840a08035095509d6711814118c216ec2dc861303ca387429281f912d627520f2c1410c26318425388bf1bf106de63081410a3e13f446387f31162238444d89491c5216ec2dc8ca51bf2129c71e8e1c828306dc6308db3000605040f28e1d03f2023431485bf0b7616f42dc845704ea299c4a78a7914ee12546338b6884eb387404686290b7a154400d8c811c2e146c2a48a6a83cb000c2df85b906062c84250808d0c52079423484d504ea4f5c36685e683cb128408783c508ae023431485bb0b7a16e45d7897303ca1b342f3828c860716ec2de85a10a922e6453a815d0aa628ca0a0c1eb00060c0c70e847d182e050446f87e7041e19ca0a0c08d0b7616e42ce859b0eaa146c0a04303811a12842d485b308ee1dec2d785bf0b7616f42dc8b8f04ea2eba0dbcc61036e084e23b8db2836f376404685bb0b7a16e46d98e2308c2229c45287f311c622c42cf8ca51c5237e430784a11c3a06dc0f5859d0eaa1be4498847d0e3635ec9038c16836f01342dd85bd04aa0dcc0bc8e171ac204e4a5941418ef6385a061c6c70282104a050c8b1298d023618184931c5a38a4630808d0142030c70b84631b6614a40018213260e191c2ec81c1182e001c2548d7b19aa37e4a6381b70c95118e1818c61095e0232061c51d01850286046830318c20284061c4af1b6502860468e2d092638a430b830318c2028466a803b01850286046830318c2124c7148e2d0142305c01786170187030c22840a1860631840468e2d092638a4050800323ce030e44a88a1298e12a46fc40a1860631840518006811b38b42498e290c2e0c0c6308e1d0a42148c6d9865f08c6385c46f88e31142226ca6384511aae479c6fc802f19aa000c0618c170506001c0a4808d0141148e1818c611c3a14842498e291c5a12946f98df88a43124c7148e2d0eba185c1818c610a4636cc25291b31bf10c0e2498e2d1c520c0c70e875d0a7236cc23b847d1c46376423c8c16860738b42498e29060633542908cf71b65148625085611bf10c0e71684931c5216fc18185211b66128423b8df91bb237447118c5b115d14862d18e1701a216ec2de85b9089214a4290856d0bed0c0e1418e2d092638a42d18e170c2e03442df85bb000605242d2804b1b2e1d7c6c38df9094215b464681331ac214fc1818d41154a288c35083f1178516960a488dc8ac316fc6e888b7109220542d18e17006623cc67f85610005168e2d18db30b4a37e432f84a11c3916962d18db30b7e374445788a31c4611dc2308dd88b4700d4a64456183d60952255c4ab2485124e71684930b4636cc30e8c61117e37e42538e1d0ac2388a2d1c49308ee31847118dd908c22294458859f894632946fc4599913607e4700452198c237e46d9861d0a5214822b0cbdb0a72227c3b088491b2e0c8429ec1d319a914e62dd85b917b6148c9b34521994a22b44ea45138c3a239c92888970bca2412255d20508c1124e716831d0b7616e425584b3096235046fc8db31c3a124c29188b31142238c44a85991aae1d8466a83211b2d119666a800700050ce62558df88613531c8d884dc8443183c008864e841f16fc2de8c7883ff3ac44f38e8282f72c3458283f3165d05869eb92c3060e0624006402580b20cba00dc5510b5a1a5c0ff87d508aa1bec09282410bba08cc11885530b6205d45bb88fd02f608d499a932502c225e49eb87550a92006c92f831f04421c9200dc47708ae092423e820f00361984012420f87de1bec36786dd071a28745a189df110e2c3419c8b03161e19244158b10801f3e6c7cf800f1f3907fe2d687d50a9207fc3a38b8283ff16c4289827102ea16b40dc930b046205ec23e84650a9208d42909335264a1a5c1b4853d041e12940ff81210611083e25d8319041d06a614981a88a431a3c9d145138d2e16b43ea878927c62cb2232d25501e6119473d434787a600b463543098e56270c4e2863b132508869928b9f0d2e15bc110832b0a26154c2a8930b02ea08d423b847d067e0a9c1bc8a1d0d0a1cac7d28e711f4e3bfc23c8f9a844318a43ea869724820c2418383470ede018447e85210c520c1c1a3869724820c243ea876f0442004c35685ad10ba)) (q (ReplayFast.packedGroup 6 0x3660148fa10fca066c40580d8859318a447e425b80960c2a11bc1490d9a08da0e7c62b034906860e0817504da24c2046c08d0df106364bf893c830b028c953418383820b220a5c4cb25c6297a090c175001d046e37c947901e503de0d088a481bb38ec58a840f0abe2cd41538a1b04b6060c06e8a57023627249ea814b277e2c8c17f830501ee2c2491a81cf024206343ca8426820b361426940dd854e0cc44aa8185020a31943da8ba9104603748d14185829606120eac26d1689061671d8b151436096c153826d277e2d1417f830516120fcc499888910fa0f5c1aa93e113c60bea0a5c9c902e22c8c07b8e3b162a097c9df83051612157c59a82ff054e0c241368b4507e6061420c8303168607544268ba31676488c0a585a914b506162a98cab03090c264e48171164603dc71d8b1504be4efc1828b090abe2cd417f82a714ae48d40e78d8106072c542078a1b0832060c5a1818d109a220c1ea411b8d76046a0c2c3931b4e2c542ec89c90aa62cfc130826d168a0c0c2aa8b4307322bf415393bf25760bfc1828355030a391c58443038726369c32c42c9828e53a20a8c1511c490ae601b91d485174fe424e426ba242092e3ae911c83570a2c29d8f57006645f414988410fd609ac8bf4121839e063444183da801f003c7cf40759b1a375a007c00f00ea3bfc0908f8b062a33dc7b3412182423d9c0d58fa70b8639c412589e6835704847b3803b0c6904860908e710b863e9c30c865d0d0224348e18fa50b863e9c32e8619089206ac4c391bf06624e22090c02f024218d47d3412180ea0c8c77f40759f4a4e9444c91f300ea170c7d382b91f2e47e407985c31f4e11240d593a5113e212490b85331ecd01d6738812105ce01d215cd3a5113247cc6868f8b0626108c7b341ab9f323df431c81ab1dfe00443dd41ab9f323df41648f67062a00443df8f8a8343196c45e88b123e6138424585870cf9003e0078f98827f4f5c2f885fb0d21003e007847d1ce1003e00786b51f4e3e947cf812705ce01ec1fe81a1027e3bfc23c84771f3504fe4f28fa50c1e12bc25280f124c63e8c7ce89a11f16165c2c68d02801f3e9417384b109463bfc23b800e80bb0b0427c800900ba0b1c1d98e531cb2206c1fc83d880bb04fc160801103560ae418184070fba01741fc8afa860704fc00882c123420ae435487dd290610d215cc2c1002204fc6da82b884970b641718f66827f1f741818309076604fc16085ff241e0ae4008413f827e0b0427c80090fba22140ba824a86130b0427c8009027e206a116d227086208d4116413f8582497c18184f900121f740088309027e0c5c16388850a9605d419c85f10bea0af400e832486731f7400882c1058e221427c817524be002414d801500320af42fe8325a5120f7c59643178c560a6c9b680150ca6394c15e873116c22d5a09fc7dd17fa0b1c7298e590c56004c09f43098fba17fc359920f0576190400a943f058d092e6f280ed81da092a181c2c109f200240109225064a3902180d1770ebe45e217ac1831a8d075e41489ac80a301440eb8174851b146442c4289887a184431c827d053a088432d8903120e20f48f9848484f316045ab405f8bfa1b2c02f82be846f012ca1c826d02f108be02686cf06e616cc63740058c3e1afc271855b123a24944618849000a1402116c313067d08968ee8a048427176c6ba420f865e0cac1ff82151c6507f64058cfe83f73bac3ae8ee8831f0aa40a640fb8de61bc43538bb281d30fbc9378a87060a0ca2009c7850f061b3c144840106d60d9c76d8023002618a40c786fb01d203ea009c7850f0612fc074801283cb212ca7341d786c20d74028418f80261e1436782890c5210041b583671db6008c37d80fb81f612ea05ec4970c19004e200826d0d9e0dac203831906ce063c00e831f187e0a240eb8629094a006c13980130bce02ac05e827903ca0ed470a41e58c5202ac9a88c4f0df5075e18f86cf06d60c642038785096a1de476d80230d6e1b3c1b580230f0a3b6c0eb81e510ba4c0454341e58d9e0d9c00983870fd9075e14486cf06ce1e1476d836b004603ec3bc876f03ca1c9400981d7070e0bd207dc7790ede03ec9c0872283cb4efc1c2885d03ad02ae19889550d4d000e00180aa836f000c419418d800608ba009c7790ede004a0b2c0f1096d058e29b8cec827b05bc16640c3831a0b32050c23d066e0afc2c7929116ad02360ba85b10812300c2ab406980d22c1a001c0a11bb2084c0b1800319aa2f7471140038006083c6d9400382c60284061808d1c4606dc09e8dd900060c0c70b86cd0a7e52e46fc8309096638a209ec163036e388c09e80c3063e35ec6cb8e1d02ca000a0dbc2d50185059630981a30a4a07ec0b24163982e028423d8dd8827b023431580c3063e011c36e879f044a08b43cb83931a1250fc27782c1062a0c8c0db8c2517fe07945f68bf3185602e411b820f0c7220644308903121a183c32e8c1b17c6301461c864d0cfe147c09e80391a0a0fdc0b141b7851a07f40618323011a0c5402384ef017206dc68f83031a2906de01583011c9a38d428f84fd0fe606da180c30306023512181c51f28ce24f2180c61310190a360618323011a0c5402384ef1c4634441078d3301d6371a13ac60f18bd083e050867283fb0234315823700050796061808d008e) (q (ReplayFast.packedGroup 6 0x3c4132806f00e600341974073863a19b4064406f8bb20084006816d28e6273a006c01f00de05b40b782650bb20a6c003923b0be600340d78072801b05bc037829b0bea17cc91d85d9000e497c00f816d001a01d410381d902a20cb41888d6527aa074425e40758bb2001c132821d02da01bc0b781c11b4e0034189858b00d7176406d400d8382369c136816f00de0a6c2fa85f30be24bbc91d85d9000e497c00f816d04ca4f5c6459191001a0b3410381d902a201ac196831104fe01d412680ce80eb17b40bd90d51d5e3c9c1d490ca80e7085421c832d25860bca00fc1c1003e369c039401f87fe076c0b6816f04ca4b0c8d58941091e1d3400f40738bb2008403785d90d6a2a1a037c1c11b4e15540374071962a0fcc584406f8aa6176413680711b0201cc0d78091168601d4044829d0aa617640378b0d137a04a456694790b22352c07a876b105e23a41f787370f361ce439d885f16222c0c19a81dd273901be2ec826300de01e4568834b138101e6a3c859114ba1e64417406f84c605b40b785d927ae0e6403c823d021601bc4c48097138251e42c887670ed620bc4dd83ef273d025e04b834b15a1025e13194790b2210843b54079835e05bc2a9826527ae0d8416680b503ba0ab4578821b0ce901ce03a807300e2029413686f901e201e404b8553165501e6078807500e601c4052826d0df202a458680790ebe1d745e840a981e2025ea3c8079a1d63b0488184791e6101d613680710bb206bc04880ac80e7360413685d900f20a9c05693d71b0201e415691bb02de030c06380a9014a031407882a700e209b437c855300ea025c1578b4327ae05b40b782ad0186042c1538073192a17649eb816d02de0ab4061810b237602a415381570aa607ac06a80ff26824d5207fc5d90b2214bc46688ed268232ac2e740d58cf6252c2b540738bb201cc4df834b159d01ce131829d02ae176403989c1136a51e42c887671a96232c474803510be035407f407381e219ec1a5807315a1025e2ec80791b020a9c2a98089938e2c4c1a58ad280eb1be42a98089165651e403a40898df20b042a985d903360abc04b89c128f23d247b08e6b0c6e183c04440978df2055c130809715a20d2c58640758b563d247b08e6b1e9a4a0403a4097a8f216447a48f611cd6232c02d860f0dc901e603880a504da055c2a985d9262625144a98261055e1a54a3c85911196112423f407384ca01e4104821500e603141964079a8f20f8a038c54d014a06bc0a6813f027a01e495d933908ea1c4c0388096827b05b40b793d700ee04f4962414d835e36040a69398827b042c09e414da7ae063a03cc16d02de4f5c0858079059902469eb809102990abe3e787cc80c31f4403040518bea014213fc015056509f600a866484af0bc420b412d84fa04b20c9c193064908ee01182ca827f0ed409f420f850a0aba0e3c27f0b090666309922a82030a0c24f40e585b6153a033c0671fba3f0c28b8fd880cf4524292879280b30b7ca46938a80a3180c3678c18808b03c4193403f8c3e186c8bf4025962a384c50d4019838e2c5200bc04d002e019c00b802500320edc1d9804b007e01340228051041e0394a428d9a80a3005c0128019077205d200cc01900960144012803f15e9014600c801700960114282802100b20f2c0b7805080b3012c02280170a0a008401283b108da05d200cc04d008a012c00b934100b2083c0128019076a05d200cd3410a0a375200bc60700960134022832f003212fc00b8b61086e1b140258045065e013425f8215007e00543869220802f0114025832b002a005c026803f004a0c2c00c844d03320cbc25f82150262014608093971b350066022804b004a00fc02680190bfa1c5c1ee838b071a0ad411d8243041e01420ccc2bb10d6336c9a0838917a62a1a012d3410096009415b804d008a06640e082b683330f1c19c8174804b0adc025804d008a1ae401f825700960adc0268045002e00541bf802506920f84358402584ae0adc1e08175007e095c02582f7066e00541bf82b702d6095c1e0804b009a011400a80250a96066215bc30b04af0adc022803f00960df41c2860726820cbc1fc832b05fe2d8440d84371b4e176404993d504ad0ade00a8045007e012c1be83850c0e4d0419582ff065e0fe45b0881b086e369c15b921b0e5a36d455e4385809a019c1be804b008a11b41c283bf02e90e160e083c880c31bcc030437da6820dae2ec8d9a867313fc6d3430b807e012c17e427384e600ec0198f3a84e7269c814418b90de356c3644167a7ae1072013c339004e028c9eb847d08f615549fc816706161cc427b802115023024139837d24b5059e23d80a308fa1554013833902ee35c41b584d5029215440ba838502ce09b40c58495094e086c59689f100663cfa0b3c38506721554051847d08f6009c0bb8d7106d618bca1984d527f2028c9eb849702cd0e1619c855502ea11ec051802702ee35c41b58143028e20d49fc826d16ae1264287436b8672009c2aa81770286051c41a93f926510d760ba826d183d0cfe82480331ea10ce672d819308fa0c9655d8f1300623daa065d42b0196003218bc70f19990c2623f85430df21b3400d8ff284e7135420e8147155105061178140839709cc0e540e38c1a135c36686cf01c50c0e534815d1425004e36780130df9) (ReplayFast.packedGroup 6 0x8563318ce483d3133c1ff828a806701340e0817702724f34078816d0c0e0e4c0ab81e9212645ec8b8917721923d5428c8033049a285469f871b0e3e0dbc1bb83c717b2507c59541e982da07a47a7916d0066139a0f4c04d02ee04e40f48f1f042a423a128c5190c6507a635f843f0c3e07ac0b0825122ea3d44862833f0c7233ec41f81e9026e20f43c6800b1986195c85c83cd04cd094628c875d042a2354016823f88fa399210ac75d025b1464235408580b20134054805903e60214108816d010e05d48c784b1095e12940df81450af60c6417c8a91152a28fc2c68214810b01640f98087010a431c83490c120063c943908506810b021c0b6812d201e0214795412d810e05b411f812d06b23c7c042c033010908fe82590911ea645bc1b88276825b0d647f8808788fa3572042c61f0522211c403883f026e058423e823f08ee3f5c043808504b204b41289091147645ba128c92d0cdd04b6360861f052220fc09b91ad0fce41bc8748f2b21de43cc995812d17623364a02873d1bce1c7438f873f0829093630f8381052108fe75b8e991d5a3a1c33b8ee2844b1304553421d9dd2323c76441f380b225bc0f942019e560ba473241f39a52074e081811281fb005c29b4059a68207cc79d80fd228201648a0860f04a1016602c82c10662074c814820121ba08741908313228642c442b82a1023e41fc1768ed2843b43748838421162a38ec8d78c351925074e160833103a651ac4218841083e21943f5835115de193c2ef811f20fe18c438d8ed3054e28c486e80a5075907ce07e83312282181c8a181f300b20b0410e831520520894177907f0c720884481890b235a21248e48292844b087418c9107062a40a407e83052282181c02c82c12286183c1988ed3005a293c51c88410fd6193c20f82c10bc601c42a0421da28203f43038059058207cc8a1860f066242c4100902919d2117202cc05908f62a641738ed284030bc41758ed318be41fa0f9c0fd21ba07cc18f8315220e10ac2e641f3a282437417281f305fa2a6207ec0fd0cb106ae5848a57168a080459f40fd80b206ac07e857903e711ec02c41ab8c0e450c07e82c12282176432c841f03560bc41758ed320fe07cc858831519e63cea0f9cc390da621820d5c5d921ba06c40f98ed3023e3cec18f8007186a06ac50d41f3a1ba4e2410e8c3526c610c421781f3192506c62ec89c881fb016428480111531016607e805922824d0454c82e705b600447699389205101669a081b108fe0b04897805921ba0bc41dd902922820e448f6863d12163ef442481d313b63cea02cc24d08fe0b0407e912f228218dc11f83f9043a40a41c8805919261c6c22f4059a25e450431b80590e360b1c729822529e200dc7de4059a2820164a518fbd09ea451211fd12f228209341c9847f05824d8c218842f19261e9411992d120520e4411f828e849b029423f421da7120c8418f831320fe450c8a08f3b054242c20d8c65901fb0cc40d8824d0c0e450c07e82f105d64504769827520fd03f6126821d01fa3b4a10ed14126820872126c1b10bb2437412682631e76095476982e3023e268a12ac24d03620954a1281ec84ab095486e4263a1ba0c5418f910708561084546825585ca4502126d12f066206c48a08637058211fc176907f19b246b4481822104a106c68979029049a06c40cd91410c4e029476941b1849a0b048148331225e181c8a1861b0362437423f866720fe2f2c8a041b1a052181c8a1861b049a0b0419881b1220e10841a7828e836340a43039143049a0b040d88331063242c4674860722860c64858865d15964502126c2510cf61ad4814824d21ba0b5c54c424d81fa3b4c3039143225e40a430d8a4f10821fac90a9140836340a49fc85d91e7609cc1268607097e12e419594f50aea095416082d905863b4c83f857303610956303914327f20cc489785d919f620fc42391ad100e336483f857304aa0bbc8a082e11da5095689781b11b063b4a0d8c1b1001109463039142849b40a486e82d704e644bc8a0839117e108968978d01228108761738a98842b423c8bb917500ea42e2109c15b07462af2104c9130d8651ba103c60f005218fa102cb090e822cea0fdc53128ed057e0ba815e83e71e9497341db967e2bb40f98ae683b332042ab8c990329021e7eb808683573b4c0d18fbc833b0b744f3418f889a0caa02ac175037601520b7c70f258d053e13487dd213248a494b814f153105b6454800d04a9058613d82812005057e4ab822501e505460928b5a829f01741e1411b8eaa046a0a6ca1b07362bf209fc7d1230104f60fd8ee482530b0407fd2431132034c8f98b6481b7014418440d594962982067c373001a5392064c7430fae487a063d3f91d3903160d5904e81874efc1838212816b0b7c01683d302be145441f839f24e502b630d8e8080a3014422d40a9828e53a404bc00d02f10246360875f0d1100560ce8015029d02261cf825080f30d946c940758cba2b2c369890c80e70b9c16d8e8c80df09ac89140458c6e18e48454021a7fa4ae42e9401f9b4e0eec00f925f07620e4c00684052326154c2ec93db0b6607245a18c0d08fe4684008401f880a0112006c01f001a1764010832904220caa00fc00d02da05bc132801f02c208141038326803f01bc03982110636007ca4884ba80e7)))) (q (q (ReplayFast.packedGroup 6 0x31606286d3214a02dc7c840c5830a41bc05b8f8281830c5418984b91e5646bc06683171b79018e38d916122f6030484986371206018c8d6940b054642f419883130321009e2aa934101861c6c013847f00120b044f39037209618dc56e803904e6276c7b840c1a2c2516c8bd402788fe155400480950582028c9eb80c30c0e36dc06293f913d2143c06c8b2d018223246ac80271eee03f45c2814320a605bc28e8517057e418413c9058804f130438d85df1206242448387e7113a47cc22791bd004e3db481f814909ba214425490348183155423f80090146181c38d80c3018a4fe44f480d90a1e36dc160803915c6030480940d988fe1fdc00440c58aa2031423f40c38aaa4d0423f805901861544062c0a31955030e23f80090146181c16093f901861e9ca3783bd1b4e10c43b9853502ea37947c78fc31f8a25a47dd40c3a7f211fc00480a309b608d4a04946e818337940a783631b7902de9eb80091bca053c6de808328dd02b630f80ac816b1e141934017802e058a042cb61080e4924303832d046a0ca48e7804709de1ba2041c29705320a9c0614073881a244c09a406ba726249c72f40658eba045202fc073281d016e026814080ab09b42248033091900f602c80130c0e01343c883f100be15bc2ec803d00b611f400384a102f211dc02a84d505f615cc196405b8c0e016a01ec0590026181c3c8937500b2013401e405f8ade4f3202dc433065d00fe47c8131139100f6316829a8067004c0f980590eaa00cc23e8477007e3b2488f91110c0e448401e860f0df21c6c2aa854b0e5e36c4a5589030fce375c2608ab105aa50e425d817515020744092403f8c0e00cc01f805b0aa2155402c847d0eaa004c0268157005a1b7431480a902ea2e2c24380e702f617bc08e87c70445016e3038731005900fe01987550c0e1be4016403d805a092c891403380b21d540f9847d08ee00fc257822f094200cc8b38f531dce431c8af843d0162016c14094c329d204e406c403380b2128425781f3002600cc23b847d007a3b748ac82071e8900f602c81f3002600cc307803f094208bc23e8755087618dc02f8ee11d5a196c01e405f80b207cc0098033094212bc02f84791e95017e31b843b00b207cc00980330c1e00fc11784af0eaa196c02f8f25007b0a0401e405f80b207cc0098207006500fe02c81f3002600cc01f875f08fa12b410e917d095e12847ab820722d500fe019847d1d92447c25784a11e66081c88b403d8c521be437e871b0d7a4f0a019c4ad224212b401984a122d100ce23b84ad22c211f4774917b0eaa013401e86150c2212bc826917f1eaa37fc86494c3006500f623b84ad22c211f4774917b0eaa01342578f55005200f401980a9219100ce058802900b610ec01981eb0b5233fc40587e7021a517c0fd9170806702c48fb803322e20fd408681fc807b45ec0cd81c10aaa4a1c87a86f915bd00ce14091f702e645c409c86c70fe100b63288300802701640f98033002606840e094e902724f3410884770992060c0b6803d06f2055c0168eeb22c6413c170917c805b11dc1bc860700be00b4771813d1dca04b4732402d8c0e00fc14e802d035220fc4238845026e201c48c808300b60194a5b8d3b218e45d48b782591a7e13cc1464065805a0a741a38c111a0201ac12c84f300ca3c92041d16122ba09448ad406b823e304202fc477206e412c743904d08f23c52009c60700b200cc0f9801308ee11f4142805f010a00342a980b5010601340068179004602a467681450376067c1428def016e0c4c19b848300d502de3d683ed081a0cac958862d0942072a05ad219009a05b423b847d063e1294257848305a6315c54b8a950b1228fa041c04d010a00340dd819f0bb202a40b680830d6a02dc19e833700320a1491387a30fae1244195862d24be0aac3058679093602d205bc6b5009a486415f8659072a0f1424a8b61016b12840218ee522ee45747a8847922e9021602680a902da05d4a748a810d8a08441068143016a155ca0f85dd0f4a33b404240b59b2a151c3d29227010b2874041405f809a02a4009847708fa15542a8817529d2050c41a820d04222d7ca19804d0d8a05b4142885b0316505402f925f010650246de4083a1ea3adc87990e908f23caa02fc21b05a5004e142804d0c52004c12480830e5e15540ba94e901822a04a54820d04da050c676805f0df9020e3148285049211dc23e804d0df2036c9c387790036189400681bb035e05e490c814500bd00ce02c81f3009a00cc04280b7016a424483790951fe218a423e847728460be474c9089125a2544041834704921c6c0cd838b020d02d605b8085009a11f405a900f209e412c7438629284618e4801837127ca46b448182210c0e413205ac477016e013405a917d21e6457c3148375284645bc28190c6816b11f405b8615018a43dc05a8eea818b11dc23e80b7009a18a41ba9423018a3b8c75b8ead0a063b72062c02d041502de04293cd01e2021e30381a10189021623e83210626021c0d0917d1dd642548bf80eb217d00ce02c81f3009a1b74042803324be18b418993410b6e2b049e6840528dd00ce0b686070dba01340c18161099207049e6817703d602dc01990030886412c7f89047209a06f48248639087e14643ae85c1208208542ac81e9131e3fea0f4c1e929e9) (q (ReplayFast.packedGroup 6 0x156003860f011a3a140278eaf007e0b0423b8ec529ce241c8f9934123f61a0c4d68ea70eaa3b1c37c9439298603349b186091b7900fe0468e8524be00fc9a08054807f181c031808d1d0a4d0454c82d5007d018e7678ec3000e023474289351336178c32e80d31d4e0c5401fce61007e004200ac0150122181c7678063012f001c0468e851d8604a401a82d51cc1024600386071d9e02447618935025200560468e8526822a643348015002102460468e850c0e497c35a82c1000e3b3c09a8477012205a47628ed10a4e34c4765865b0d5d024636793871bfe15542b78de4811b3b24003808d0c0e3b3c04882db000e11dc76284a51c1631f476340918c0e4f1a046cec30846001a043c6071d9d00ee01d899a80f30f4c421884123e61fac338406f8dce1c0c443406d89423ad202dc47d1d0a016c788901d096212bc2529023203e11dc003860f203640640e180f7013d016e02d86072045016e068867b065d00fe14a80d1268200fa003c06f00b6001c08190d4800f001c81082d700b7001c810806f08fa279c8864007a682001a02ac6691531001e2ec911f000e11f4a688ecc800f0154037806d21aa447c2ec9341000e002423d8555284e2a1c2a993f90425001e33d910d00de18642ec82ed20f2016c856832d23f60ccc00389151aa204d444e911b007211442548525224d016e18a805b1e6d01be88f85d91d9a4d04a68406d8bb2181c895805b1e6e001c09a806d221a00e418a8635215901b602d8f37223e11f492f83791d9a0b0418a9079024e42b442784772229016e2ec911f0246109202ac6072255012e0258147012e1e1a028d0210332405a026cb41164a137c4e54033994614742948fce805b00b40374013809a3d140198f1500261fd47a9404d80663c54026847b1cca0b64351404d802600cc78a8621089209cc1608d06806700cc7328f530026181c2a28f54807b4e84080403388f6004c2248027007a02941788f2b05da00cc9a08025192628f45b0888b017e25ea01ecf530c0e07b417282e700223cac14a8e64806700f402d80330e36066c02681a10026112412d91e900a20f241b78f570c0e3d540ba8b49233a3c9402a8f3280b7013401e80330e36066c795897b0d1a023202ac92301210136782804d0026112430384be809b00f4009804d00aa016c02880b90a3e3d3a02dc04d00aa3d4c01e862b058200cc38d819b00263cac1cf81a31cca061478f847b1e8a2fbc32a851f0a623d3c9f98557190215c42b68d1c80ab00f401980131eae14a44bd805180260bc41758e651ea604bc78f404d807a00cc38d819b0026142c73281a31e560f241b7804d1eae14a40288f25002a3c7c0c68f5280a3004c7ab852900661c6c0cd8e6503463cac1e4836f0072246c574404d807a142c73281a31e56004c05c85d91e9e147c4f9403d8066004c2248f1504e6188401e8f2b074e341a01ec607065e01440268e651eae181c0098f150c42112452784bf108e132444e803c809b3c540098f530fea0132028c60700261124019871b182a0c9a019c0330026112423d80271685013623d8f44807b479c7824033807a00cc0098e651e2a06747954033807a3c540098e65005e3d4c0f8804d1e0a00cc7ab8529088901367a980870c0e3d5478a804d1e661d7ca4085e50dd5013630380130892132425f403d802639940178449007a3d5c02686071eaa3d4c0288f0504b63d3c8f486bf27ee1d7c3ae8f3309923d42028c01323ce2db444b8f250fd604ec78f801585d60052026c19b007a399479581a31e0a004c2248e651eae01e4025804d28ae47a2026cf53002600bc289403d8506004c732802f033611243158f530c2600cc79581a31e0a012c11b817729ca3d3ca548a8102ea0d7412481391e4a09b467682810d8e50e45ab86f90d96077c2a5847f048e11d403684cd27320c447a58f1f01763c8a019c7311685004e0548033002600f424640139e7602a400986f90aaa01540ba40138152004c79d805b251611dc02686291ea63d1423e8e65006607cc3038f55003609b40508051014f15540ba40a18a9a05d2028cf251e5618dc21d860f251652ac2ab8f4f033606ec0d786c70a060d1c9468f1f1e2a3c8c07c82d100a24864050404d8c52013439881c1279a092437c80a70afd02a678280a9016e3c52054c6071e763c1423b8f4508fa39947a98f5501523cac1d5880912164852054c0c11ea63d543078f3b009e11f473280a903e64d0427789311e3e09b46c2875a818307cc79d80a901823c5423e8e651eae11dc7a280d90c0e031206ccf571ea61844795897b048903167aa8f531e764d041bc8f1f165a149c1448f5109423d2a060cf531e7611f423b8e6505c23d1205bcf3b1ea6181c7aa81f301520a4c42191f3016e3d2c4d68f52816f3cec05b861b09463d5205bc03703e60a4442087eb1e763d4c23b91ed1e8902a6015823e814718dc31c907c80f308047a9406388ae02a2013c47f0aa2028c2aa800927ae02549a0802704ae0614031860707060a646d387dd08624b5c116831f097212fc2da8495093601e44c2406388fe170c2aa847f004e06140518009012a095c9a0809d0582030c03180c121e600240c280b71fa605dc54080fd02ea4f8484c8dbc818300240c2809d0582028c38d85df1206242444e9393018203140038cf502e9) (ReplayFast.packedGroup 6 0x40b2014c47d1d1200a482e90590c0e11dc824905b207601b43078929034200ac7ba40298dba3a2430381bd016200ac014806d1eea01ac78b40b188ee412482c8929207501de73d8fdd05c211dc7e4406b8382276a027c125007a029ca1c40178da244ca005c763058900160058005002e438c80482db0c0e43949a08a99129a02943688f2901e2048416d80371402157442185e30fdd005e0058005002e181c8724017809e428c03582ed20da438c31c801680d7016402790a300120174049847b2602436421d90e3268218dc2a98097165a183c03a906d038e1b8429990e6809f016418a8f290097048c01dd3410361005e36a8220801711f4002ceb700da002c1898004801701b40058eb10c0e3afc752865d0076013c316804b001e0b5472f925f0d0a0b04503885709763a4c1988ebd1a1a34c448a8eb310264e6403b80d7018a07ac4888016809700ec75d800b1d62012c75a806b122a204c05884a51cbd02c60fc80311a1d01ae3038ebf1a1a3af2025c0050076181c240831f0975001601d8ebb0c0e3afc00a876300d63ad40588ec10c2e001409b804b001e3a94293941b1a06106c755855924963ae2002c0b11d82002c75886071d7e01ac75a803b1d76005474182b9001e00140b68eb8809702c409b800f062a012a09bc06b0076181c16a84ba8163181c75f806b1d6a00ec75d8015097602c400782b91d0604dc18a8ea4826f181c75f803b1d7600540358eb51d7a183c3b183cf0b96106c75583cd1d72054ca7640b18c0e00ec03584bb05aa01b617e881b0d4501ae00a803b1d76002c75886071d7e12940588e5e80973b043038ebf00763aec72f8685035900ee0058eb100da002c75884af1cbe00ec00780310c0e3afc75e860f026d00ee01d804b002a1b142aa92588097002c75884a11d6a3af42578e5f0c0e3afc02588371d0500ee0058eb1095e00ec7418e5f00163ac43038ebf106e01b201dc03b05aa01ac72f403b8076003c0058eb10c0e3afc76086171cbe00c42508eb5026f1a14561406b80163ac43038ebf08ee12847598ebd03ae3ad201dc00b095e3ac2005c00b0c0e3afa005c06b0892002c0a383130075002e00582d5089207fc16a881a807700ec00a406b8892051201dc449028a1864224806b113247cc00591f91d8208dc09b400b8892051401d814700160c4c00a403b889200ea005c00f1d62397c0058949113e20546738eb6807705147588643001e00ec18f8ebb002a14943b188b480773ac4254813f09523ad432d8ebd1d62052475c851f001e0b5401d8e8282930f942548eb50cb63af47588619001e331c44c91f3159504fe75a865b18fd002e72f8eb1006a1864294851f0a4a3b0475c8ebb0d9a3af42278895113e1f9c4508815029214c429f8eb30c6e119c09f800b1d06364c3fc801482931434a5c8559072e3ad20a3cea51cbe3ac432e82b0828b3a0c09fccf71d6104de72f81691d6200d475c84730a3e003c75e92ef0582175c2f187ba81631a14556404b8c1e11f42508eb503ae02c44d68eb3121a245448b890f1142204c43387eb1ba21fe4260800f009604dc749801115dd04de03b8645258a47bc15f82bd0d0a0cc41608350825f1a9433c40fba6822c52055d3410cb1029e1368061014e181c449854b00ba0ef41db8c5d0f22160c3a483f10fa21a6c1c9816b165a0cec98e8b3e814f0184303813e80c301840a3873105fa0172030c26d014e1bcc0a4814508021dbc303829b25ae04bc378865901f6018405581f50bb6152c09b41458c0e1bcc0a4829b25ae04bc0a2826d0fa2052c2aa878f0e9237949378134829709b405341498c0e05140278047097d051e23e847b004d051637986f1028a4d04055805d25ae19620a2c76d048d04be37886f3025d00863e58020825f1a4c09740c98c0e032205bc5f3016d007600e827c82131c94049410586861be2001c617000502f60cd81048047008c0da40058a32001205bc6030179015605b84cb00aa0422034c0691489050e5a2895b12be295c2088b0880b7016c80b413785560d9c0438ac9026e08f412181550a1a1d3c2e34065a6da1ec44b8842a80bb0df49a0805d1531017e223806500bd05060a08a9880c7018c1a68b6a828300541738006827b01c40ea926e8277353c50d413982aa2ed209bc3371591015612f805481ef37a407b4131a3da3db2097d3d70d39026e9eb809a809b17640264083a7ae020a096c5d9060504a62ec81da823b1764104410d8bb2084a085d3d703b103269eb80c881c74f5c07140bda7ae02f2084c5d9029503a62ec80e8820f176440240fba7ae03ea080d3d703c503562ec80d481fb17641ab40f9a7ae065207bc5d913e903ae2ec810881cf17640ad4061a7ae018206dc5d90ae503669eb810a818b4f5c57240c18bb232aa05fc5d914d102ee9eb8d7481734f5c50f40b78bb24b8a054d3d7170902869eb8728813f176450540978bb22e52048d3d7031102362ec8980810f4f5c30540638bb227b202ac5d9133d00fe2ec89f8802b001c02a86071d9e00fc0468e850c1e0bac74a82c1002a3b2457789031212242c48386d31182219c8f98ea7135a0c5476388f906a21394198822480ab00fc00380551d86181c7678129012e24d202ac0871d5e015476880070e4219ec9a08b4310b6224c5a2923f0eba272476584af11f1))) (q (ReplayFast.packedGroup 6 0x3e402a81290ed204040974029804612bc25880290fae023a016c47d003a12bc25880330f2200b4246403380460e4c007801d07de00a40558099025d008e007847d00d9007600780330092007422a84a509620ca423b8023018100ce078801d096212bca0f847d008e0bf40194047895e507c0b4837d0582154c23e80f1095e507c00d8099009a027c06a401d81e2003c25284af00be11f405884d9003a011c35180790229007602f8049095e1294007831908fa02c426c80f1017e03ac22a82f7003a0aac05c80b50b26163405040b5894a003c058805f08fa1364036802901ce0e4c1f78bd10d5502c623b84a5001e017c23e80f107de024c17e82f7072602c407580bf00521aac90480e68053003c17e8029085221b2058c093078a043c57580c680bf11f402f82c1095e507c00d80f1001e02c406a8553009a05a404fc15d013d02c6007805f00da026657a84af283e317202fc4b1095e003c04c801b283e03f402f86a28133026400d81e6813311f4007806d009211dc31484a50342038c060408f8482054203bc08100120052039c13f0d5501ae136848c809b1a8c17b816900da03c407080ef01560aa457a8bb5279a24c40398c5d01e64ef41828abf0a96346c288847f095e129422a8441011e01da014c06b0052003c07880ef01c205a402684a9013215442a980ad8242046c246409982d211fc2da809901261a8c26c80ed1a5208e41d8812c81330bdc1de8bcd07760d7c2ab8219085a258446c404d88fe181ca0f84b5009a045435183bd0776155c37c862f016101360b48043092a01e4694805913ce14947b84029801e03c407780e101a212bc252845508ee507c0b480290132013476f8e7b1d123bcc08a863c809b010c5b480bf0b2e013204ccd291d0e3b9c73b863d1db900a6a0f802900864c7c5b4813700f302fc02685950d5500a60b4941f0c0e045401486a3077a0eec0858121015a3f7c7ee811b00f1023e088804305ee0aac15480b8809f101ca614041808212a42d387770f0a1e04047804f099a0262047c4a9064d0106030835b0952169c3b687850f02050405a862b00824c5437d832d012a1b3ca7a828b061e023a05ac4a901690506250847e827b4d0409e413fa682050a031d34100c504ee9a0813a825b4d040964139a682081209bd341035504be9a08c5282534d04094410da6820432092d341029901c69a0807080334d0400c4121a682379205ed341017903769a080dc820f4d0408340d5a682035207ed34101f903de9a080f681cf4d04073411da6821062084d34112cd03069a080c0817f4d0405f4105a68236f204fd341013d04069a0926e81d34d046494097a682025a06fd34114ad03669a08afc81934d0458440c5a6822b52050d341177d02469a08a1a81174d0459a403fa68200fa043d34112b501a69a0895e80cf4d0459d402382ce02dc9fc83c5004501969a0869f0ac6019a023c40706f900f6007832880674d040748140801f03c49a0800f0c560c54023831f05aa0384019813500d2029c04386fb0d9a1b3c03284ef0efa00f2032d341293219646f2801d01220192043c1cf001d02162c9802080d3003c023943f2682003c6ff831f05aa00cc09a80e1062a011ca1c86f90d9a4d8c32c8de5003a02441e08065814a4aa409c4033801e011c18f8033287e1be42e29363122500ce0078047287e4d0418f800f014e00cc01ec1090cb21f5c01e4033a6820c7c00783150066021c9374033814e18ac0624025a6820092007d341062a011c18f82d501e2019404280a1001e4d8c6f280ab00e60074167810110b60faa007d34101420b5418f831501e20194042816900d2011c019801d010e003c6f287af00e604049f64033a6820b5432c924f019210c421787a5046600cc23e808a80674d0402c8c9f0066324c501838c81930bc4045d34105aa034404584af03720f9c0d540a1a6820b54191831f062a03c4032808502d201a43c883f1014e12bc0078659249e2d84178808b80b210b4019400fa682021c1a08de505d60a9c50e800e810f1ec4175842a810b4d0459680f100ca0b541be805d062a024c18f87b1010a057c927925f001210b41ef4065810e024c18a831f034a17c42fa837d0f6201949658def0f4e51ea043d3410aaa03c418a8047063e0c8c14c8c35010e0bac05583410dd20474003846f225a42bc03a907a810f4d04052831f186a155416a92a9098e19640788069062a0c7c8e787af0dd20fac4898007224652d4868406981e24d0418f8105249e037c9b1831500d2042498080c080d34d0418f8105249e037c14c8315008e0c8c06480c1010e01a423b83a080d3037c0348168810f16d4254919f078a0364050808b025e021a064d341063e041492780df05320c8c3c880c909520f140604105a682048432c9341062a4c0408280c082434d040b4831505aa03c40559301091a030409085531bc904862a8811a81bf4d0418f831501be0daa082c31f06d1037e9a080932602493c0604069a6820c54023831f05aa181c08b8069140604840829363283e155c29f80e101be324c53987c8820b0c7c3c8831505aa0412090c0690c0e1e4461a8105a7b615f2062d2650df502c69a0853f08e211a42a58b2d176a041408b402ba262183c26093f901260b0405294e71206242c3f38849237a2ec41489083030a) (q (ReplayFast.packedGroup 6 0x101403b8090800b001c00b80fb07de008c5a180050122007c61a810926da024a011d36300b9001630383ef000a001c00b80fb0d5600ec1308bf711da23d44128875004a01ec08c80810d46009c06f810900464db4186842f086238dc11882330f4a1e8c06c83e910460e3c11d934f041d009e6d38393075e03640c0837b036e0d541e883fb019100963558bf711de205c47488d711da20940cd860707de001c246801701f6021c034803b0276007408481eb1b4e09a41c98dcb034e08ac0bf817d02ae04ac0688031043e085c2c181dd04a604e200ec00500764db4062809301ea0ebc095843101a21e94197882304760a5c1434007802e03ec355803b04c22d840038cfd04da0e4c5a1809101be1f2c5fb88ed11de23d44128817003a008c9ae81a7045607dc09540238076046404086a3075e036404481ef036d0076136801701f633f404884070179005e20f801701220074055837d00460e4c00c8083054e354a011c41f0046123413686070026040406f86ab1122164c0b440138802004a011c41f0c0e009406f802307de004c0384025883e0df4055801d010e01a435580b31fce0e4c00c80c9020e4efa011c41f06fa007400b80910d560034132802311220e4c00c80a527f5008e2c88168803b005c00dc5550121005e355841f0076181c1a686a30036005c5e7401b8336107c1c9810501ba02aa00bc3ef027a004e083800480231c1c0b4400b82ea02b2004c49512ca320c2d38e1b03c217e4a6d4007880e029a002c03d0659000e2a482710b6205d400d85ad0c0e12fc00193250faa0c640b4800500c20d6c000847f195e02aa002c7890e8e045a001c2710b5a4c942d88175000604d430393830201000e13885b10241000600082c10b86000c23e80090aa6001400384b9001e03040894007800a00041608009038a06cc2aa854d037e170c001847d0196026c003800b005212fc00780f10aa602fc2aa809701d61b742a680110582019405780db0652013c07b810d00c60154042400b85825104089400782d2001c01187c905ca1312003caa305ca2572002c0010582001a000c47d08f61a8c04a860700020384007800513ce002c0098db7002e007482c84a9068a46dc821401d93ce003c00e8c7f0896178c32e88991ffa47cc18c85e900a1007629285171eee02a4829401788fa11ec35180950c0e0004070800f000a279c00580131b6e03fc01c801d002e3db401391ed120e47cc08d8682803b31fc2f18198802f1a8c05289db0001004e4f38db720be40fc8f686370fa6240c484819900721f9c44e8f790ad202a482290550952145c82d4005800601ec002847d00b21a8c00080f10c0e029423d80c300264764012843716c2030424a8043229a00ac8a740138952001401284370ee60302000c6a3013a0294001847b08fa01ec0098001000a005c17682990186009407484370182232405b80ba802f000c03d8001000a004c23e86070d46029423d801d002e40c48128f1329ce00bc48540179b6e0a3c42087eb23da005c79c401d9b6e40bc7a08a171086219401640018026181c23e84bf0d460294001847b13ce000400e8e0720be3c649c9889f005f219c016c027024600fc04683a506a500764f3860503261f4c07f903e8003004c303847d097212fc351809d014a000c23d804b05da00047968f471e42009c012801d01d1000601680ff0072000478e8efd004e22ac06793e101d1000607f80010c26172457786391206241c8d691f3054a1a0c1b78755004e03a4a3c86f91e6100b67978027004a03a421b8d8e803b10dc1b784c309820302009c60708fa12e4351809d014a000c23d8059002600d4013801d05da0a64016917b21e618d42eb80e92176195c06680ba805b24b4069401d80b2279c016400b801e0072003c24f0125000e0e48009020611f417782f1000601644f3801d20963fc41398cac800711f423d800305e20bbc08181c90c0e002c4ed8007063200bc8188feb205e01d47fc402f805e00cc7ff87bf1fed00ce07f80391eca01d47b1402f853e417c31a8ffc800f36dc0178033053e417c003844f0bae226432d91f3208617a42549058806700bc6db80331fee247c7bc4033806e00cc25480ff00723db463e8f6e806f00dc09a881d0a4a014201bc7630bd215dc48785250fd604c2019c04510763dd2017cdb720623fac812902f00b634c4577865b120e409c8f984a90bd240b2005c6071b6e279c4ed802f0632002c05180e48017454c003800b06da45342549138805f302c051802f0aba240c0009437006e46b4a058f8080070bc417781030392181c25f84b90006132435840038c0e36dc1c981930006279c148884710862104409886523e61fac01791531e821a0c09184e906a634e406b402f8146193a001c193004e181c6db83930d721ac40c782ff019a0fbc69b8003113e242c2278feb15de40ba001c1930ff6219c017902f1fea338c81e906120be3c647bb8cd900060cc466d9004805f00bc7f68cad204900be3e98f1320623fac09181e5007e0d4c5f2808c8053010437c401d803a074c351401d803a016423d8029058200b681b87d3209500a60178e87014a276c84d40238ada52e4099860300ad0076224801d03e61a8c0118393001e007402484b108aa11f423b802d0dba1cc407880e112624e84164801b0052) (ReplayFast.packedGroup 5 0x1407d8001283e154400181690b5e154c00540058002001406f8003091a001c2a88b4317aa05a2003c0010aa60242002c06b000e2d0c00280010aa600ec12f841f023a15240b4806f0115001e3ed8000800b01ac20f8001073a01c2000c6ab000a0304003800f00020364004801101be1534006401182d2002400080d9001e1c6c355803b04c2007c136801918861232006c08b02d207ac38388ed11a2061c34c806708b2125445c8b690b4e04fa004c169000203640488181001e1c6c07486ab0f963954713848d04da037a000c00f0e3600140608009001a004423481970e32151c000842c8023003c00494ac801b002400681210d56003c0b480df0e0e23b446685930e36002c00380050182181c224852f0a5a1b7427583f10aca014a006c0090d56003c0b4871b000a030401d8261001a09b424685910dce352c52e802111da1c0404588cd08d2065c2a3800109d610b4224852a801b0e4c6d3811c801305a400786ab0a9a002406f801f001a099407880fb02ca38c42468767019100260f586ab000e00140608607011600440338495117204fc00485a7279d004600781690d561c1c47488d70b26181c4cb893f091a03241378012801f001c5a1800f01f639640038b43001e03ec37a809100764d8c3518081014e1234355826101b204940c0816926b60972007c0071686029c246803b0d56001426f80c1083e003c1fb807107e6155406f84d10122019c0b4821b0e72234c47688e911a2217c46b854b0116061c276822705ea0d3406c856725fa130c3ce86a302e224e411483350189003e00380050076049c0008014800f1aac00780fb0022102c20080df0192001c5a181692102006a003c6ab001e03ec1f78005018200ec130871b000e223c1a692a50d4600640b880aa800f004420580df000e1aaa008c00f07de001406086ab007609842468011002e223c4788d4b02d1005e5a180fb254a02ac1be8171003100462468555001e03ec1f7800501821aac0b4859117a202ac1be81710209003e35583f9080e101409f400791e20042002c01701f61aac003848d000a008c00e9363001e2d0a00ec08700d20fe420280c91fce037a007c6ab002e03ec003848d000a008c3038c3501222fdc4778817004a01cc007801d0275003e355801701f6001c2468005004630d4048803b004a01cc06f8bf711d61d14160806900f6047c03f807d09e2080c5168067034605640e688c5155e0d5443c80d9075e401c0078946804b1aac00b80fb000e12340028023186a02446d38393145605a2011c08700d200ec351809326da03247f380df003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38400 : (runProg 6 (evenMask 217) (s38400,get4 s38400 0) p38400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h56 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7201,(R u1 Z3 1)⟩,⟨Z695,(R Z4914 u106 106),Z695,Z695⟩,⟨(R u86 Z1535 86),Z5988,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2533 113),Z6615,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z158,Z3593,Z7356,Z158⟩,⟨(R u49 (R u1 Z831 1) 49),Z5189,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6748,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R Z7685 u116 116),(R u79 Z328 79)⟩,⟨(R Z1046 u22 22),(R (R Z5520 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,Z6252,Z2108,Z2108⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4737 u26 26) u90 90),(R Z7837 u116 116),(R u15 Z518 15)⟩,⟨Z1371,(R Z5821 u106 106),Z1371,Z1371⟩,⟨Z2347,Z6480,Z2347,Z2347⟩,⟨Z3220,Z7058,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R Z7245 u116 116),(R u65 Z27 65)⟩,⟨Z723,Z5008,Z723,Z723⟩,⟨(R u24 Z1617 24),Z6016,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2551 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3642,Z7423,(R u100 Z185 100)⟩,⟨Z939,Z5243,Z939,Z939⟩,⟨(R u102 Z1955 102),Z6155,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),Z6777,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,Z3847,(R Z7716 u104 104),Z366⟩,⟨(R u86 Z1120 86),(R (R Z5562 u26 26) u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2146,(R Z6284 u116 116),Z2146,Z2146⟩,⟨Z3086,(R Z6929 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z577,(R Z4765 u56 56),Z577,Z577⟩,⟨Z1411,(R (R Z5844 u56 56) u106 106),Z1411,Z1411⟩,⟨(R u102 Z2376 102),Z6528,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),Z7112,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R Z7265 u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z750 79),Z5062,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6691 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3694,(R Z7571 u104 104),(R u65 Z226 65)⟩,⟨Z970,(R Z5307 u56 56),Z970,Z970⟩,⟨Z1977,Z6194,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6828,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R (R Z7751 u104 104) u116 116),(R u1 Z426 1)⟩,⟨(R Z1177 u88 88),(R (R Z5583 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2218 108),(R Z6323 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),(R Z6998 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1440,Z5865,Z1440,Z1440⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6559 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z7133,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R Z7291 u116 116),(R u1 Z103 1)⟩,⟨(R u15 Z767 15),(R Z5145 u56 56),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),(R Z6075 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2713 49),Z6720,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3745,Z7648,(R u102 (R u86 Z283 86) 102)⟩,⟨Z986,(R Z5461 u56 56),Z986,Z986⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6220,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨Z2968,(R Z6856 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4412 u26 26) u56 56) u90 90),(R Z7780 u104 104),(R Z480 u26 26)⟩,⟨Z1277,Z5726,Z1277,Z1277⟩,⟨Z2303,(R Z6423 u104 104),Z2303,Z2303⟩,⟨Z3196,(R Z7035 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),(R Z4884 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,Z5956,Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6586,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),Z7169,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7228,(R u1 Z7 1)⟩,⟨Z704,(R Z4934 u56 56),Z704,Z704⟩,⟨Z1542,Z5994,Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z6620 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3614,(R Z7363 u104 104),(R Z166 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5222 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1891,Z6124,Z1891,Z1891⟩,⟨(R u86 Z2783 86),Z6760,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,Z7691,(R u79 Z340 79)⟩,⟨(R u86 Z1053 86),(R (R (R Z5529 u26 26) u56 56) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,Z6260,Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6897,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4746,(R Z7850 u116 116),(R u79 Z539 79)⟩,⟨Z1388,(R Z5825 u56 56),Z1388,Z1388⟩,⟨Z2352,Z6488,Z2352,Z2352⟩,⟨Z3224,Z7067,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R Z7250 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z732 15),Z5031,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1644,Z6022,Z1644,Z1644⟩,⟨(R u113 Z2575 113),(R Z6647 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z194,Z3649,Z7434,Z194⟩,⟨Z949,(R Z5261 u106 106),Z949,Z949⟩,⟨(R u102 Z1959 102),Z6163,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),(R Z6790 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z373 24),Z3858,Z7729,(R u24 Z373 24)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R (R Z5567 u26 26) u90 90) u106 106),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2156,Z6292,Z2156,Z2156⟩,⟨(R Z3096 u44 44),Z6972,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4777 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1415 u26 26),(R Z5848 u106 106),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u102 Z2383 102),Z6536,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),Z7117,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7274 u104 104),(R u65 Z68 65)⟩,⟨(R u79 Z754 79),Z5072,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z6056,Z1712,Z1712⟩,⟨Z2656,Z6700,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z237 65),Z3703,(R Z7616 u104 104),(R u65 Z237 65)⟩,⟨Z974,(R (R Z5418 u26 26) u90 90),Z974,Z974⟩,⟨Z1989,Z6200,Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R Z6832 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4017,(R Z7756 u116 116),(R u65 Z441 65)⟩,⟨(R u24 Z1188 24),(R Z5605 u56 56),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6336,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3154 127),Z7008,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4823 u26 26) u56 56) u90 90),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1444 u90 90),Z5878,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2454,Z6564,Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z7141,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R Z7325 u104 104),(R u65 Z116 65)⟩,⟨(R u79 Z787 79),(R Z5169 u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1796 100),Z6087,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),(R Z6728 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3758,(R Z7653 u104 104),(R u102 (R u86 Z289 86) 102)⟩,⟨Z990,(R Z5500 u56 56),Z990,Z990⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R Z6224 u116 116),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨Z2986,(R Z6867 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z484 u26 26),(R Z4653 u106 106),(R Z7801 u104 104),(R Z484 u26 26)⟩,⟨(R Z1285 u90 90),Z5738,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,(R Z6438 u116 116),Z2318,Z2318⟩,⟨Z3201,Z7042,Z3201,Z3201⟩⟩,⟨⟨Z669,(R Z4888 u106 106),Z669,Z669⟩,⟨Z1496,Z5964,Z1496,Z1496⟩,⟨(R u49 Z2517 49),(R Z6591 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3319,Z7177,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7234,(R u1 Z12 1)⟩,⟨Z714,(R (R Z4968 u26 26) u90 90),Z714,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5999,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6627,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z175,Z3619,(R (R Z7380 u104 104) u116 116),Z175⟩,⟨(R Z887 u22 22),(R (R (R Z5228 u26 26) u90 90) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1896 u38 38),Z6135,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2794 86),Z6764,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,(R Z7698 u104 104),(R u79 Z346 79)⟩,⟨Z1075,(R (R Z5537 u26 26) u90 90),Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R Z6267 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6906,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4751,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,(R Z5829 u56 56),Z1393,Z1393⟩,⟨Z2360,Z6500,Z2360,Z2360⟩,⟨Z3228,(R Z7075 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z7255,(R u1 Z40 1)⟩,⟨(R u79 Z742 79),(R Z5041 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),Z6028,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2594,Z6659,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3665,(R Z7446 u104 104),(R u1 Z201 1)⟩,⟨Z953,Z5287,Z953,Z953⟩,⟨(R u102 Z1969 102),Z6170,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6819,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3864,Z7737,(R (R Z402 u88 88) u104 104)⟩,⟨Z1129,(R (R Z5572 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨(R u108 Z3113 108),Z6981,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z599,(R Z4781 u56 56),Z599,Z599⟩,⟨Z1426,(R Z5854 u56 56),Z1426,Z1426⟩,⟨Z2390,(R Z6542 u104 104),Z2390,Z2390⟩,⟨(R u127 Z3255 127),(R Z7121 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z7279,Z87⟩,⟨(R u15 Z759 15),(R (R Z5104 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),Z6064,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6706 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z247,Z3719,(R Z7636 u104 104),Z247⟩,⟨Z978,(R (R (R Z5424 u26 26) u90 90) u106 106),Z978,Z978⟩,⟨Z2019,(R Z6205 u104 104),Z2019,Z2019⟩,⟨(R u113 Z2952 113),Z6838,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4198 u26 26) u90 90),Z7765,(R u65 Z450 65)⟩,⟨(R (R u24 (R Z1205 u22 22) 24) u56 56),Z5658,(R (R u24 (R Z1205 u22 22) 24) u56 56),(R (R u24 (R Z1205 u22 22) 24) u56 56)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6344,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3166 127),(R Z7018 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4855,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1453,Z5918,Z1453,Z1453⟩,⟨(R Z2476 u44 44),Z6570,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3291 127),(R Z7154 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R Z7340 u116 116),(R u65 Z127 65)⟩,⟨(R u79 Z791 79),(R (R Z5175 u56 56) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1800 100),(R Z6092 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),Z6736,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3762,(R Z7669 u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1010,(R (R Z5509 u26 26) u90 90),Z1010,Z1010⟩,⟨Z2089,Z6232,Z2089,Z2089⟩,⟨Z2992,Z6873,Z2992,Z2992⟩⟩,⟨⟨(R Z506 u90 90),(R Z4669 u106 106),(R Z7821 u104 104),(R Z506 u90 90)⟩,⟨Z1343,Z5749,Z1343,Z1343⟩,⟨Z2328,Z6448,Z2328,Z2328⟩,⟨Z3211,(R Z7046 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z678,(R Z4895 u56 56),Z678,Z678⟩,⟨Z1503,Z5970,Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,(R Z7181 u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7239,(R u65 Z21 65)⟩,⟨Z719,(R (R Z4975 u26 26) u90 90),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6632 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3635,Z7387,(R u100 Z180 100)⟩,⟨(R u86 Z903 86),(R (R (R Z5232 u26 26) u56 56) u90 90),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u102 Z1901 102),(R Z6142 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2824 63),(R Z6772 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3823,Z7708,(R u24 Z359 24)⟩,⟨(R u86 Z1110 86),(R (R Z5541 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2142,Z6278,Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z6914 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,(R Z4761 u106 106),Z562,Z562⟩,⟨Z1401,(R Z5838 u106 106),Z1401,Z1401⟩,⟨(R Z2369 u38 38),(R Z6508 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),Z7108,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,Z7259,(R u1 Z44 1)⟩,⟨(R u79 Z746 79),Z5050,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6667,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3689,(R Z7470 u104 104),(R u1 Z212 1)⟩,⟨Z965,(R Z5296 u106 106),Z965,Z965⟩,⟨(R (R u102 Z1973 102) u104 104),Z6184,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6823,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z406,Z3875,(R Z7745 u116 116),Z406⟩,⟨Z1168,(R (R Z5577 u26 26) u90 90),Z1168,Z1168⟩,⟨(R Z2211 u44 44),Z6316,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3127 63),Z6992,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z603,(R (R Z4813 u26 26) u90 90),Z603,Z603⟩,⟨Z1430,Z5858,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6548,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z7127,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R Z7287 u116 116),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),(R (R Z5114 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u49 Z2701 49),Z6713,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3735,Z7643,(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z982 24),(R Z5440 u56 56),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2027 u104 104),Z6210,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6845 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,(R (R Z4401 u26 26) u90 90),(R Z7769 u104 104),Z460⟩,⟨(R Z1259 u26 26),(R Z5684 u56 56),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6412,Z2295,Z2295⟩,⟨Z3188,Z7023,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z646 79),Z4878,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R Z5942 u116 116),Z1470,Z1470⟩,⟨(R u108 Z2492 108),(R Z6575 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3295 127),(R Z7160 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3579,(R Z7350 u116 116),Z139⟩,⟨Z810,Z5183,Z810,Z810⟩,⟨(R u100 Z1848 100),Z6099,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2750,Z6742,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z314 15),Z3767,Z7674,(R u15 Z314 15)⟩,⟨(R Z1020 u116 116),(R (R Z5516 u26 26) u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2102,Z6244,Z2102,Z2102⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6882 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4705,(R Z7829 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨Z1363,(R Z5817 u106 106),Z1363,Z1363⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨Z3216,Z7051,Z3216,Z3216⟩⟩,⟨⟨Z689,(R Z4901 u56 56),Z689,Z689⟩,⟨(R u86 Z1528 86),Z5980,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2529 113),(R Z6603 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7192,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R Z7220 u104 104),(R u1 Z4 1)⟩,⟨Z697,Z4917,Z697,Z697⟩,⟨Z1536,Z5990,Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6616,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3595,Z7358,(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5191 u56 56),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1885,Z6108,Z1885,Z1885⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6752,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R Z7686 u116 116),(R u79 Z331 79)⟩,⟨(R Z1048 u22 22),(R (R Z5521 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,Z6254,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6891,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4740,Z7839,(R u15 Z519 15)⟩,⟨Z1375,(R Z5822 u106 106),Z1375,Z1375⟩,⟨Z2348,(R Z6482 u116 116),Z2348,Z2348⟩,⟨Z3221,(R Z7061 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,Z7246,(R u65 Z28 65)⟩,⟨(R u15 Z727 15),(R Z5009 u56 56),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u24 Z1620 24),(R Z6018 u116 116),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2572 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3644,Z7424,(R u100 Z186 100)⟩,⟨Z940,Z5247,Z940,Z940⟩,⟨(R u102 Z1956 102),Z6156,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),Z6778,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3848,(R Z7717 u104 104),(R u24 Z369 24)⟩,⟨(R u86 Z1121 86),(R (R (R Z5563 u26 26) u56 56) u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2153,Z6286,Z2153,Z2153⟩,⟨Z3089,(R Z6939 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z579,(R (R Z4770 u26 26) u90 90),Z579,Z579⟩,⟨Z1412,(R Z5845 u106 106),Z1412,Z1412⟩,⟨Z2377,Z6532,Z2377,Z2377⟩,⟨(R u127 Z3248 127),Z7114,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R Z7269 u116 116),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),(R Z5066 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6044,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6692 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,(R Z7612 u104 104),(R u65 Z227 65)⟩,⟨(R u24 Z971 24),Z5309,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1978,Z6195,Z1978,Z1978⟩,⟨(R u49 Z2929 49),Z6829,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7752 u104 104),(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5584 u26 26) u56 56) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6324 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),Z7000,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z608,(R (R Z4820 u26 26) u90 90),Z608,Z608⟩,⟨(R Z1441 u90 90),(R Z5867 u56 56),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6560 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z7134 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,Z7292,(R u1 Z104 1)⟩,⟨(R u15 Z768 15),Z5166,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),(R Z6076 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2717 49),Z6721,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z284,Z3746,(R Z7649 u116 116),Z284⟩,⟨(R u24 Z987 24),(R Z5485 u56 56),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6221 u116 116),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2971,(R Z6863 u104 104),Z2971,Z2971⟩⟩,⟨⟨Z481,(R Z4542 u56 56),(R Z7781 u104 104),Z481⟩,⟨Z1280,(R Z5729 u56 56),Z1280,Z1280⟩,⟨Z2312,(R Z6424 u104 104),Z2312,Z2312⟩,⟨Z3197,Z7037,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),(R Z4885 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5959,Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z6587,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3316,(R Z7171 u116 116),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7229,(R u1 Z8 1)⟩,⟨Z708,(R Z4963 u56 56),Z708,Z708⟩,⟨(R u86 Z1546 86),Z5995,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),Z6622,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3615,Z7366,(R Z167 u36 36)⟩,⟨Z864,(R (R Z5223 u26 26) u90 90),Z864,Z864⟩,⟨(R Z1892 u38 38),Z6128,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6761 u116 116),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,Z7693,(R u79 Z341 79)⟩,⟨(R u86 Z1057 86),(R (R Z5531 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2128,Z6262,Z2128,Z2128⟩,⟨(R u127 Z3045 127),Z6900,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4747,(R Z7852 u116 116),(R u79 Z543 79)⟩,⟨Z1389,Z5826,Z1389,Z1389⟩,⟨Z2354,Z6492,Z2354,Z2354⟩,⟨Z3225,Z7070,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,Z7251,(R u1 Z37 1)⟩,⟨(R u15 Z735 15),Z5035,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1645,Z6023,Z1645,Z1645⟩,⟨(R u113 Z2576 113),(R Z6648 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R Z7437 u104 104),(R u1 Z195 1)⟩,⟨Z950,Z5264,Z950,Z950⟩,⟨(R u102 Z1960 102),Z6164,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2850 127),Z6806,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z375,Z3860,(R Z7730 u116 116),Z375⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R (R Z5568 u26 26) u90 90) u106 106),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R Z2157 u44 44),Z6302,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6975 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4778,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1418 u26 26),(R Z5849 u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2384,Z6538,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z7118,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R (R Z7275 u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R u79 Z755 79),(R Z5099 u56 56),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6060,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6702 u116 116),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3708,Z7633,(R u65 Z238 65)⟩,⟨(R u24 Z975 24),(R (R Z5419 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1990,Z6202,Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z6835,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4037 u56 56),Z7758,(R u65 Z446 65)⟩,⟨(R u24 Z1190 24),(R Z5625 u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6338 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3162 127),(R Z7009 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,(R (R Z4825 u26 26) u90 90),Z612,Z612⟩,⟨(R Z1446 u90 90),Z5882,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2468,Z6566,Z2468,Z2468⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,Z7332,(R u65 Z117 65)⟩,⟨(R u79 Z788 79),(R Z5172 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1797 100),Z6088,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),Z6730,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3759,Z7659,(R u86 Z290 86)⟩,⟨Z998,(R Z5503 u56 56),Z998,Z998⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6868 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4658 u106 106),(R Z7802 u104 104),(R Z485 u26 26)⟩,⟨(R Z1286 u90 90),(R Z5740 u56 56),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,(R Z6440 u116 116),Z2319,Z2319⟩,⟨Z3203,Z7043,Z3203,Z3203⟩⟩,⟨⟨Z671,Z4890,Z671,Z671⟩,⟨Z1497,Z5966,Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R Z6592 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7178,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R Z7235 u116 116),(R u1 Z18 1)⟩,⟨Z715,(R (R Z4971 u26 26) u90 90),Z715,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6000,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6628,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3620,(R Z7381 u104 104),(R u100 Z176 100)⟩,⟨(R Z888 u26 26),(R (R Z5229 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z6136,Z1897,Z1897⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6767,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z349,Z3814,Z7701,Z349⟩,⟨(R u86 Z1107 86),(R (R Z5538 u26 26) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2134 u106 106),(R Z6268 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6907,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4754 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,Z5831,Z1394,Z1394⟩,⟨Z2361,Z6504,Z2361,Z2361⟩,⟨Z3229,(R Z7079 u116 116),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z7256,(R u1 Z41 1)⟩,⟨(R u79 Z743 79),Z5042,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,Z6030,Z1655,Z1655⟩,⟨(R u49 Z2595 49),Z6660,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3666,(R Z7450 u116 116),(R u1 Z206 1)⟩,⟨Z960,(R Z5289 u56 56),Z960,Z960⟩,⟨(R u102 Z1970 102),Z6172,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6820,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3866,Z7739,(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1130 24),(R (R Z5573 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2203,Z6311,Z2203,Z2203⟩,⟨(R u108 Z3116 108),(R Z6985 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4783,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1427,Z5855,Z1427,Z1427⟩,⟨(R u102 Z2394 102),(R Z6543 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z7124,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7280 u116 116),Z88⟩,⟨(R u15 Z760 15),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),Z6066,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6707 u116 116),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R Z269 u38 38),Z3722,Z7639,(R Z269 u38 38)⟩,⟨Z979,(R (R Z5427 u26 26) u90 90),Z979,Z979⟩,⟨Z2022,(R Z6206 u104 104),Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R Z6841 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4242 u56 56),(R Z7766 u116 116),(R u65 Z452 65)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u56 56),(R Z5660 u56 56),(R (R u24 (R Z1208 u22 22) 24) u56 56),(R (R u24 (R Z1208 u22 22) 24) u56 56)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6348,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3175,(R (R Z7019 u104 104) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z633 15),(R Z4856 u56 56),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1464,Z5922,Z1464,Z1464⟩,⟨(R Z2477 u44 44),Z6571,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7341,(R u65 Z128 65)⟩,⟨(R u79 Z792 79),(R Z5177 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,Z6094,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6737,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,(R (R Z7670 u104 104) u116 116),(R u15 Z305 15)⟩,⟨(R Z1017 u88 88),(R (R Z5510 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2090,Z6234,Z2090,Z2090⟩,⟨Z3002,(R Z6878 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R Z507 u106 106),Z4678,(R Z7822 u104 104),(R Z507 u106 106)⟩,⟨Z1344,(R Z5750 u56 56),Z1344,Z1344⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨Z3212,Z7047,Z3212,Z3212⟩⟩,⟨⟨Z682,Z4897,Z682,Z682⟩,⟨Z1504,Z5971,Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6599,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7184,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,Z7240,(R u65 Z24 65)⟩,⟨Z720,(R (R (R Z4976 u26 26) u56 56) u90 90),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6007,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6638 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3637,(R Z7392 u116 116),(R u100 Z182 100)⟩,⟨(R Z914 u90 90),(R (R Z5234 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1905 102),(R Z6143 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),Z6773,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z360,Z3830,(R Z7709 u116 116),Z360⟩,⟨(R u86 Z1111 86),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2143,Z6280,Z2143,Z2143⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨Z565,Z4762,Z565,Z565⟩,⟨Z1402,(R Z5839 u106 106),Z1402,Z1402⟩,⟨(R Z2370 u38 38),Z6520,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),Z7109,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z7261,(R u1 Z45 1)⟩,⟨(R u79 Z747 79),Z5053,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6036,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2606 49),Z6668,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3690,(R (R Z7471 u104 104) u116 116),(R u1 Z213 1)⟩,⟨Z966,(R Z5297 u106 106),Z966,Z966⟩,⟨(R (R u102 Z1974 102) u104 104),Z6188,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6825,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7747,(R u1 Z414 1)⟩,⟨Z1171,(R (R (R Z5578 u26 26) u56 56) u90 90),Z1171,Z1171⟩,⟨(R Z2212 u44 44),Z6318,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6994 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4814 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1437,Z5859,Z1437,Z1437⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7128,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,Z7288,(R u1 Z92 1)⟩,⟨(R u15 Z764 15),(R Z5135 u56 56),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1782,Z6071,Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6714,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3737,Z7644,(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z983 24),Z5449,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2028 u104 104),Z6212,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,Z6847,Z2961,Z2961⟩⟩,⟨⟨Z463,(R (R (R Z4409 u26 26) u56 56) u90 90),(R Z7776 u104 104),Z463⟩,⟨(R Z1260 u26 26),Z5701,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,Z6416,Z2300,Z2300⟩,⟨Z3189,Z7026,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z647 79),Z4879,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R Z5943 u116 116),Z1471,Z1471⟩,⟨(R u108 Z2493 108),(R Z6576 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3296 127),Z7162,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3585,Z7352,Z141⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5184 u56 56),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6100,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2753,Z6744,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z315 15),Z3769,Z7677,(R u15 Z315 15)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5517 u26 26) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2104,Z6246,Z2104,Z2104⟩,⟨(R (R Z3015 u90 90) u106 106),Z6884,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4714,(R (R Z7830 u104 104) u116 116),(R (R Z511 u90 90) u106 106)⟩,⟨Z1364,(R Z5818 u106 106),Z1364,Z1364⟩,⟨Z2343,(R Z6467 u104 104),Z2343,Z2343⟩,⟨Z3217,Z7052,Z3217,Z3217⟩⟩,⟨⟨Z690,(R Z4902 u56 56),Z690,Z690⟩,⟨Z1529,Z5984,Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R Z6604 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z7195 u104 104),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R Z7224 u116 116),(R u1 Z5 1)⟩,⟨Z702,(R (R Z4923 u26 26) u90 90),Z702,Z702⟩,⟨(R u86 Z1540 86),Z5991,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2536 113),(R Z6618 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3596,(R Z7359 u116 116),(R Z164 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5208 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z6112,Z1886,Z1886⟩,⟨(R (R Z2778 u22 22) u38 38),Z6753,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7689,(R u79 Z334 79)⟩,⟨(R u86 Z1051 86),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,Z6256,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6894 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4743,(R Z7840 u116 116),(R u15 Z524 15)⟩,⟨Z1376,Z5823,Z1376,Z1376⟩,⟨Z2349,(R Z6484 u116 116),Z2349,Z2349⟩,⟨Z3222,Z7062,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7248,(R u65 Z34 65)⟩,⟨(R u15 Z730 15),(R Z5029 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u24 Z1621 24),(R Z6019 u116 116),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2573 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3645,(R Z7427 u104 104),(R u100 Z187 100)⟩,⟨Z941,(R Z5251 u106 106),Z941,Z941⟩,⟨(R u102 Z1957 102),(R Z6159 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),Z6781,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z371,Z3849,Z7722,Z371⟩,⟨(R u86 Z1122 86),(R (R Z5565 u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2154,Z6288,Z2154,Z2154⟩,⟨(R Z3094 u44 44),(R Z6964 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4772,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1413,(R Z5846 u106 106),Z1413,Z1413⟩,⟨Z2378,Z6534,Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R Z7115 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z7270,(R u65 Z66 65)⟩,⟨(R u79 Z752 79),Z5069,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6695,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3699,(R Z7614 u104 104),(R u65 Z232 65)⟩,⟨Z972,(R Z5310 u56 56),Z972,Z972⟩,⟨Z1983,Z6196,Z1983,Z1983⟩,⟨(R u49 Z2930 49),Z6830,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7753 u104 104),(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5585 u26 26) u56 56) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2224 108),Z6327,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),(R Z7002 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4821 u26 26) u90 90),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1442 u90 90),(R Z5869 u56 56),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6562,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z7135,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z113,Z3547,Z7295,Z113⟩,⟨(R u79 Z785 79),Z5167,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1788 u36 36),Z6079,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6724 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3749,Z7650,(R u86 Z287 86)⟩,⟨(R u24 Z988 24),(R (R Z5491 u56 56) u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),(R Z6222 u116 116),(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨Z2976,(R Z6865 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z482 u26 26),(R Z4621 u106 106),(R Z7799 u104 104),(R Z482 u26 26)⟩,⟨(R Z1282 u90 90),(R Z5733 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨Z3198,Z7038,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4886 u56 56) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,Z5960,Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z7172,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7230,(R u1 Z9 1)⟩,⟨Z709,(R (R Z4966 u26 26) u90 90),Z709,Z709⟩,⟨(R Z1549 u90 90),Z5996,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2541,Z6623,Z2541,Z2541⟩⟩,⟨⟨Z173,Z3616,(R Z7374 u116 116),Z173⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5224 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1893 u38 38),Z6131,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2792 86),Z6762,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R Z7694 u116 116),(R u79 Z343 79)⟩,⟨(R u86 Z1058 86),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2130 u106 106),Z6264,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),Z6901,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4748 u56 56),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1390,Z5827,Z1390,Z1390⟩,⟨Z2355,Z6494,Z2355,Z2355⟩,⟨Z3226,Z7071,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z7253,(R u1 Z38 1)⟩,⟨(R u15 Z737 15),(R Z5037 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1651,Z6024,Z1651,Z1651⟩,⟨(R u113 Z2577 113),(R Z6651 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3661,(R Z7441 u116 116),(R u1 Z199 1)⟩,⟨Z951,(R Z5265 u56 56),Z951,Z951⟩,⟨(R u102 Z1967 102),Z6167,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2852 127),(R Z6811 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3861,Z7732,(R Z400 u88 88)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R (R Z5569 u26 26) u56 56) u90 90) u106 106),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2158 u44 44),Z6304,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3107 108),(R Z6979 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z593,Z4779,Z593,Z593⟩,⟨(R Z1420 u26 26),(R (R Z5851 u56 56) u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2388 102),Z6539,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),Z7119,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R Z7276 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z757 79),(R (R Z5102 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6062,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2669 u56 56),(R Z6703 u116 116),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,Z7634,(R u65 Z239 65)⟩,⟨(R u24 Z976 24),(R (R Z5420 u26 26) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2015,Z6203,Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R Z6836 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4039 u56 56),(R Z7763 u116 116),(R u65 Z447 65)⟩,⟨(R u24 Z1199 24),(R Z5640 u56 56),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6340 u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3163 127),Z7015,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4835 u56 56),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1447,Z5886,Z1447,Z1447⟩,⟨Z2469,Z6567,Z2469,Z2469⟩,⟨(R u63 Z3271 63),(R Z7145 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,Z7333,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),(R Z5173 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1798 100),(R Z6090 u116 116),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),Z6731,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3760,(R Z7664 u116 116),(R u102 Z291 102)⟩,⟨Z999,(R Z5506 u56 56),Z999,Z999⟩,⟨Z2084,Z6228,Z2084,Z2084⟩,⟨(R Z2989 u26 26),Z6870,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z486,(R Z4660 u106 106),(R Z7819 u104 104),Z486⟩,⟨Z1287,(R Z5744 u56 56),Z1287,Z1287⟩,⟨Z2326,Z6444,Z2326,Z2326⟩,⟨Z3209,Z7044,Z3209,Z3209⟩⟩,⟨⟨Z676,(R Z4891 u56 56),Z676,Z676⟩,⟨Z1499,Z5967,Z1499,Z1499⟩,⟨(R u49 Z2520 49),Z6594,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3321,Z7179,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7237,(R u65 Z19 65)⟩,⟨Z716,(R (R (R Z4972 u26 26) u90 90) u106 106),Z716,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6002 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6630 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3632,(R Z7382 u104 104),(R u100 Z177 100)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5230 u26 26) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1899 102),Z6139,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6768,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z353,Z3816,(R Z7702 u116 116),Z353⟩,⟨(R u86 Z1108 86),(R (R (R Z5539 u26 26) u56 56) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2135,Z6271,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6910 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4757,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,(R Z5835 u56 56),Z1399,Z1399⟩,⟨Z2364,(R Z6506 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3232 63),Z7081,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,Z7257,(R u1 Z42 1)⟩,⟨(R u79 Z744 79),(R Z5044 u56 56),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z6031,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2596 49),(R Z6663 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3668,Z7452,(R u1 Z207 1)⟩,⟨Z961,(R Z5294 u106 106),Z961,Z961⟩,⟨(R (R u102 Z1971 102) u104 104),Z6174,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6821,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3868,Z7740,(R (R Z404 u88 88) u104 104)⟩,⟨Z1155,(R (R (R Z5574 u26 26) u56 56) u90 90),Z1155,Z1155⟩,⟨Z2204,Z6312,Z2204,Z2204⟩,⟨(R Z3119 u116 116),Z6988,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4799 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1428,Z5856,Z1428,Z1428⟩,⟨(R Z2397 u106 106),(R Z6544 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),(R Z7125 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7281,(R u1 Z89 1)⟩,⟨(R u15 Z761 15),(R (R Z5111 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6067,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6708 u116 116),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3724,(R Z7640 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z980,(R (R (R Z5428 u26 26) u56 56) u90 90),Z980,Z980⟩,⟨(R Z2024 u104 104),(R Z6207 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),Z6842,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,(R (R Z4314 u26 26) u90 90),(R Z7767 u116 116),Z455⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6404,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3177,(R Z7020 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4876 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,(R Z5926 u104 104),Z1468,Z1468⟩,⟨Z2478,Z6572,Z2478,Z2478⟩,⟨(R u127 Z3293 127),(R Z7157 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7344,(R u65 Z129 65)⟩,⟨(R u79 Z793 79),Z5178,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,Z6095,Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6738,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R Z7671 u104 104),(R u15 Z308 15)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z5514 u26 26) u90 90) u106 106),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2095,Z6236,Z2095,Z2095⟩,⟨(R Z3012 u106 106),Z6880,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4681 u56 56),(R (R Z7827 u104 104) u116 116),(R (R Z508 u90 90) u106 106)⟩,⟨Z1349,(R Z5751 u56 56),Z1349,Z1349⟩,⟨Z2330,Z6456,Z2330,Z2330⟩,⟨Z3213,Z7049,Z3213,Z3213⟩⟩,⟨⟨Z686,(R Z4898 u56 56),Z686,Z686⟩,⟨Z1510,Z5972,Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7185 u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7241 u104 104),(R u65 Z25 65)⟩,⟨Z721,(R (R Z4977 u26 26) u90 90),Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6008,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6639 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3639,(R Z7395 u116 116),(R u100 Z183 100)⟩,⟨Z917,Z5241,Z917,Z917⟩,⟨(R u102 Z1906 102),(R Z6144 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),Z6775,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z364,Z3842,(R Z7714 u104 104),Z364⟩,⟨(R u86 Z1112 86),(R (R Z5560 u26 26) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2144,(R Z6282 u116 116),Z2144,Z2144⟩,⟨Z3073,Z6920,Z3073,Z3073⟩⟩,⟨⟨Z568,Z4763,Z568,Z568⟩,⟨Z1403,(R (R Z5840 u56 56) u106 106),Z1403,Z1403⟩,⟨(R Z2372 u38 38),(R Z6522 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3241 63),Z7110,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7262 u116 116),(R u65 Z62 65)⟩,⟨(R u79 Z748 79),(R Z5054 u56 56),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6038,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6671,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R Z7472 u104 104),(R u65 Z221 65)⟩,⟨Z967,(R Z5300 u56 56),Z967,Z967⟩,⟨(R u102 Z1975 102),Z6190,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2912,(R Z6826 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7748 u104 104),(R u1 Z415 1)⟩,⟨Z1174,(R (R Z5580 u26 26) u90 90),Z1174,Z1174⟩,⟨(R Z2214 u44 44),Z6320,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3138 63),Z6995,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z605,(R (R Z4815 u26 26) u90 90),Z605,Z605⟩,⟨Z1438,(R Z5860 u56 56),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6556,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7130 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,Z7289,(R u1 Z100 1)⟩,⟨(R u15 Z765 15),Z5137,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1783,Z6072,Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6715,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3741,(R Z7645 u104 104),Z275⟩,⟨Z984,Z5450,Z984,Z984⟩,⟨Z2029,Z6218,Z2029,Z2029⟩,⟨Z2965,(R Z6849 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R (R Z4410 u26 26) u56 56) u90 90),(R Z7778 u104 104),Z472⟩,⟨Z1273,Z5704,Z1273,Z1273⟩,⟨Z2301,Z6420,Z2301,Z2301⟩,⟨Z3194,(R Z7031 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),(R Z4880 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z5954,Z1478,Z1478⟩,⟨(R Z2504 u104 104),Z6579,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3297 127),(R Z7167 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z146,Z3589,Z7353,Z146⟩,⟨(R u49 (R u1 Z827 1) 49),Z5186,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6102,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6745 u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R Z7682 u116 116),(R u15 Z318 15)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R (R Z5518 u26 26) u56 56) u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2105,Z6248,Z2105,Z2105⟩,⟨(R (R Z3016 u90 90) u106 106),Z6885,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4718,(R (R Z7831 u104 104) u116 116),(R u15 Z513 15)⟩,⟨Z1366,(R Z5819 u106 106),Z1366,Z1366⟩,⟨Z2344,(R Z6468 u104 104),Z2344,Z2344⟩,⟨Z3218,Z7056,Z3218,Z3218⟩⟩,⟨⟨Z691,(R (R Z4907 u26 26) u90 90),Z691,Z691⟩,⟨Z1530,Z5986,Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3345,(R Z7199 u116 116),Z3345,Z3345⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7227,(R u1 Z6 1)⟩,⟨Z703,Z4933,Z703,Z703⟩,⟨(R u86 Z1541 86),Z5992,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),(R Z6619 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3613,Z7361,(R Z165 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5219 u56 56),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1887,Z6120,Z1887,Z1887⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6757 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u79 Z335 79),Z3795,(R Z7690 u104 104),(R u79 Z335 79)⟩,⟨(R u86 Z1052 86),(R (R Z5528 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,Z6258,Z2122,Z2122⟩,⟨(R u63 Z3036 63),Z6895,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4744 u106 106),(R Z7841 u116 116),(R u15 Z531 15)⟩,⟨Z1382,Z5824,Z1382,Z1382⟩,⟨Z2351,Z6486,Z2351,Z2351⟩,⟨Z3223,(R Z7065 u116 116),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z7249,Z35⟩,⟨(R u15 Z731 15),Z5030,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,(R Z6020 u116 116),Z1629,Z1629⟩,⟨(R u113 Z2574 113),(R Z6646 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z188,Z3647,(R Z7431 u116 116),Z188⟩,⟨Z948,(R Z5255 u56 56),Z948,Z948⟩,⟨(R u102 Z1958 102),(R Z6160 u116 116),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2847 127),Z6782,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3854,(R Z7727 u116 116),(R u24 Z372 24)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R (R Z5566 u26 26) u90 90) u106 106),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2155,Z6290,Z2155,Z2155⟩,⟨(R Z3095 u44 44),Z6971,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4773,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1414,(R (R Z5847 u56 56) u106 106),Z1414,Z1414⟩,⟨(R u102 Z2382 102),Z6535,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),Z7116,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7272 u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z753 79),(R Z5070 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6054,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),Z6696,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,(R (R Z7615 u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z973,(R Z5311 u56 56),Z973,Z973⟩,⟨Z1984,Z6198,Z1984,Z1984⟩,⟨(R u49 Z2932 49),Z6831,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7755,(R u65 Z440 65)⟩,⟨(R u24 Z1187 24),Z5593,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z7006 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4822 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1443 u90 90),(R Z5870 u56 56),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6563,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z7136,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,(R Z7304 u116 116),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z5168,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1789 u36 36),Z6080,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),Z6727,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3756,Z7651,(R u102 Z288 102)⟩,⟨(R u24 Z989 24),(R Z5496 u56 56),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6223 u116 116),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z2977,(R (R Z6866 u104 104) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R Z483 u26 26),(R Z4637 u56 56),(R (R Z7800 u104 104) u116 116),(R Z483 u26 26)⟩,⟨(R Z1283 u90 90),(R (R Z5735 u56 56) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2316,Z6436,Z2316,Z2316⟩,⟨Z3200,Z7041,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R Z4887 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,Z5962,Z1495,Z1495⟩,⟨(R u49 Z2516 49),(R Z6590 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,Z7176,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R Z7231 u104 104),(R u1 Z10 1)⟩,⟨Z710,(R (R Z4967 u26 26) u90 90),Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5998,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6624,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3618,(R Z7379 u104 104),(R u100 Z174 100)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5227 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z6132,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),Z6763,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3811,Z7696,(R u79 Z344 79)⟩,⟨Z1063,(R (R Z5536 u26 26) u90 90),Z1063,Z1063⟩,⟨(R Z2131 u106 106),(R Z6266 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6905,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4750,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,Z5828,Z1392,Z1392⟩,⟨Z2358,Z6496,Z2358,Z2358⟩,⟨Z3227,Z7072,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z7254 u116 116),(R u1 Z39 1)⟩,⟨(R u15 Z741 15),(R (R Z5039 u56 56) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),Z6027,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2593 u116 116),(R Z6652 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3663,Z7443,(R u1 Z200 1)⟩,⟨Z952,Z5267,Z952,Z952⟩,⟨(R u102 Z1968 102),Z6168,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,Z6818,Z2855,Z2855⟩⟩,⟨⟨(R Z401 u104 104),Z3863,(R Z7734 u104 104),(R Z401 u104 104)⟩,⟨(R (R u86 Z1128 86) u88 88),(R (R (R Z5571 u26 26) u90 90) u106 106),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R Z2162 u44 44),Z6308,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3109 108),Z6980,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4780,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1425,Z5853,Z1425,Z1425⟩,⟨(R u102 Z2389 102),Z6540,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),Z7120,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R Z7277 u104 104),(R u65 Z71 65)⟩,⟨Z758,(R (R Z5103 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1735 u36 36) u38 38),Z6063,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6704 u116 116),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z244,Z3718,Z7635,Z244⟩,⟨(R u24 Z977 24),(R (R Z5423 u26 26) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2016,Z6204,Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6837,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4174,Z7764,(R u65 Z449 65)⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u56 56),(R Z5650 u56 56),(R (R u24 (R Z1204 u22 22) 24) u56 56),(R (R u24 (R Z1204 u22 22) 24) u56 56)⟩,⟨(R u108 Z2278 108),Z6342,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3164 127),(R Z7016 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4846 u56 56),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z5890,Z1452,Z1452⟩,⟨(R Z2475 u44 44),Z6568,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3274 63),(R Z7152 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R Z7336 u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z790 79),(R Z5174 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1799 100),(R Z6091 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),Z6732,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3761,(R Z7667 u104 104),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1004,(R Z5507 u56 56),Z1004,Z1004⟩,⟨Z2086,Z6231,Z2086,Z2086⟩,⟨(R Z2990 u26 26),(R Z6871 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z496,(R (R Z4661 u56 56) u106 106),(R (R Z7820 u104 104) u116 116),Z496⟩,⟨Z1341,(R Z5747 u56 56),Z1341,Z1341⟩,⟨Z2327,Z6447,Z2327,Z2327⟩,⟨Z3210,Z7045,Z3210,Z3210⟩⟩,⟨⟨Z677,Z4894,Z677,Z677⟩,⟨Z1500,Z5968,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6595,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,Z7180,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7238,(R u65 Z20 65)⟩,⟨Z718,(R (R Z4974 u26 26) u90 90),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6631 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z179,Z3633,(R Z7385 u116 116),Z179⟩,⟨(R u86 Z902 86),(R (R Z5231 u26 26) u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u102 Z1900 102),Z6140,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6769,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u24 Z356 24),Z3817,(R Z7705 u104 104),(R u24 Z356 24)⟩,⟨(R u86 Z1109 86),(R (R Z5540 u26 26) u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2141,Z6272,Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z6913,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4760,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1400,(R Z5836 u56 56),Z1400,Z1400⟩,⟨Z2367,(R Z6507 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3235 63),Z7107,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7258 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z745 79),(R Z5048 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z6032,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),(R Z6664 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3670,Z7467,(R u1 Z211 1)⟩,⟨Z964,(R (R Z5295 u56 56) u106 106),Z964,Z964⟩,⟨(R (R u102 Z1972 102) u104 104),Z6176,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6822 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3874,(R Z7741 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1167,(R (R Z5576 u26 26) u90 90),Z1167,Z1167⟩,⟨(R Z2210 u44 44),Z6314,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,(R Z6989 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z602,(R Z4810 u56 56),Z602,Z602⟩,⟨Z1429,(R Z5857 u56 56),Z1429,Z1429⟩,⟨Z2401,Z6547,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z7126,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,Z7282,(R u1 Z90 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5112 u26 26) u56 56) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6068,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2700,Z6712,Z2700,Z2700⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3733,Z7641,(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z981 24),(R (R Z5430 u26 26) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2025 u104 104),(R Z6208 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),Z6844,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R (R Z4380 u26 26) u90 90),Z7768,Z459⟩,⟨(R Z1257 u26 26),Z5683,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6410,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3182,(R Z7021 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),Z4877,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1469,Z5938,Z1469,Z1469⟩,⟨(R Z2479 u44 44),(R Z6574 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3294 127),Z7159,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R Z7346 u104 104),(R u65 Z130 65)⟩,⟨(R u79 Z794 79),Z5179,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6096,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2745 113),(R Z6741 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R Z7672 u104 104),(R u15 Z309 15)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5515 u26 26) u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2096,Z6242,Z2096,Z2096⟩,⟨(R Z3013 u90 90),(R Z6881 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4689,(R Z7828 u104 104),(R (R Z509 u90 90) u106 106)⟩,⟨Z1355,Z5752,Z1355,Z1355⟩,⟨Z2338,Z6460,Z2338,Z2338⟩,⟨Z3215,(R Z7050 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4900,Z688,Z688⟩,⟨Z1516,Z5978,Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R Z6602 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7186,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,Z7244,(R u65 Z26 65)⟩,⟨Z722,(R Z4988 u56 56),Z722,Z722⟩,⟨Z1606,Z6015,Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R Z6640 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z184,Z3641,(R Z7396 u116 116),Z184⟩,⟨Z937,Z5242,Z937,Z937⟩,⟨Z1923,Z6148,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6776 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3845,(R (R Z7715 u104 104) u116 116),(R u24 Z365 24)⟩,⟨(R u86 Z1119 86),(R (R Z5561 u26 26) u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2145,(R Z6283 u116 116),Z2145,Z2145⟩,⟨Z3082,(R Z6925 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z576,Z4764,Z576,Z576⟩,⟨Z1404,(R Z5843 u106 106),Z1404,Z1404⟩,⟨(R Z2373 u38 38),(R Z6524 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3242 63),(R Z7111 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7263,(R u65 Z63 65)⟩,⟨(R u79 Z749 79),(R (R Z5059 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6040,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6672,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3692,(R Z7473 u104 104),(R u65 Z225 65)⟩,⟨Z969,(R Z5304 u56 56),Z969,Z969⟩,⟨(R (R u102 Z1976 102) u104 104),Z6192,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2920 49),Z6827,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R Z7750 u104 104),(R u1 Z424 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5581 u26 26) u56 56) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2217 108),(R Z6322 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3139 63),Z6997,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4818 u26 26) u90 90),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1439,(R Z5863 u56 56),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),Z7131,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z7290 u116 116),(R u1 Z101 1)⟩,⟨(R u15 Z766 15),Z5144,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1785,(R Z6074 u104 104),Z1785,Z1785⟩,⟨(R u49 Z2712 49),Z6719,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3742,Z7646,(R u86 Z281 86)⟩,⟨Z985,(R Z5451 u56 56),Z985,Z985⟩,⟨Z2039,Z6219,Z2039,Z2039⟩,⟨Z2966,Z6852,Z2966,Z2966⟩⟩,⟨⟨Z474,(R (R (R Z4411 u26 26) u56 56) u90 90),(R (R Z7779 u104 104) u116 116),Z474⟩,⟨Z1274,(R Z5706 u56 56),Z1274,Z1274⟩,⟨Z2302,(R Z6422 u104 104),Z2302,Z2302⟩,⟨Z3195,Z7033,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),(R Z4883 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,Z5955,Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),Z7168,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z152,Z3591,(R Z7355 u104 104),Z152⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5187 u56 56),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6104,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6747,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7684,(R u15 Z320 15)⟩,⟨Z1023,(R (R Z5519 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2107,Z6250,Z2107,Z2107⟩,⟨(R (R Z3017 u90 90) u106 106),Z6889,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z517 15),Z4733,(R Z7832 u104 104),(R u15 Z517 15)⟩,⟨Z1369,(R (R Z5820 u56 56) u106 106),Z1369,Z1369⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨Z3219,Z7057,Z3219,Z3219⟩⟩,⟨⟨Z694,Z4910,Z694,Z694⟩,⟨(R u86 Z1534 86),Z5987,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2532 113),Z6608,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,Z7200,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38400 ok38400)
