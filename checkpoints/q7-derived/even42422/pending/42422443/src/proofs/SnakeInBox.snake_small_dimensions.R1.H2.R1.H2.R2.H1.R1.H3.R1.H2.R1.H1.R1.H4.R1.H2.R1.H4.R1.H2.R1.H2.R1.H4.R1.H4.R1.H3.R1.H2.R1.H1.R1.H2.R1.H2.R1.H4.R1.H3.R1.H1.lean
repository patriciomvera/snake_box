import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s38151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 6567788569145960087572) (lf 57349)) (node (lf 8191210140627507527822) (lf 6420169578360718196752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 954876376337989672) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 12819005460) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3490121) (lf 107763280150566) (lf 11476787339)) (node (lf 12684976269) (lf 8264843990133075312664) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222074355730) (lf 837769591349788726) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 1044940129527726140) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013756563) (lf 3277173) (lf 9002893914660080746552) (lf 12013756563)) (node (lf 2007189) (lf 9150593950447406153752) (lf 2007189) (lf 2007189)) (node (lf 138003542139091) (lf 981901273039798336) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 5460866824533992112136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 136347495456808) (lf 127556637229126) (lf 12550643867)) (node (lf 1548475) (lf 8855419025868775440412) (lf 1548475) (lf 1548475)) (node (lf 17248821469) (lf 8265123247394833252438) (lf 17248821469) (lf 17248821469)) (node (lf 2105595) (lf 115457848393736) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 97866467393556) (lf 1409359877)) (node (lf 15100813465) (lf 981863889644093456) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212802) (lf 1135024762163740712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722662989) (lf 882810541734133802) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887797112474236461060) (lf 3293523) (lf 7453313361573549899818) (lf 9887797112474236461060)) (node (lf 1071961176664260774) (lf 1134990677302902808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 8855401025763917086774) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 1062972120760156228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 3473789) (lf 9003074058645175894072) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1116978477548240924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294605) (lf 117653516157000) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 7748299118475156291592) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 116553870213155) (lf 129756465823826) (lf 51129237020685)) (node (lf 1564855) (lf 1080959575597105192) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 860288693024784392) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 8117234002149041668108) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 8707745989688981749780) (lf 13355835527)) (node (lf 127005338427527) (lf 9297996761853464100880) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249052438445024641036) (lf 9150422825756193669166) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211047) (lf 11945893938) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 3277149) (lf 6936804531906789441586) (lf 13892722831)) (node (lf 1369155863667130384) (lf 8855274908481676066840) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 134704470319253) (lf 1008908577555447866) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 990902975072010314) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 954870333050617872) (lf 8707854098070271393852) (lf 12282159251)) (node (lf 12416639129) (lf 7822257242551085383708) (lf 12416639129) (lf 12416639129)) (node (lf 105180088500219139439820828) (lf 981897974504865868) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672658419804) (lf 7231925392399170682888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 117660831105096) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 954865381221548072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 860268902083624972) (lf 16040927463) (lf 16040927463)) (node (lf 1157563659344281824) (lf 8560117989505461846028) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 129752305074196) (lf 84122371432583)) (node (lf 57728185999369) (lf 1008885487811264528) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079569) (lf 1008901980485681198) (lf 16175079569) (lf 16175079569)) (node (lf 16040911023) (lf 14966784056) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520417976457) (lf 3309929) (lf 134152364916786) (lf 88520417976457)) (node (lf 1515699) (lf 927825091357147160) (lf 1515699) (lf 1515699)) (node (lf 135804116066455) (lf 136347495497792) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 15570108511) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520954912905) (lf 1008913529384468508) (lf 120959433146436) (lf 88520954912905)) (node (lf 102816351084699) (lf 1080949679992668188) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 1117015860944044108) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527037) (lf 8117414143935113560072) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 188431) (lf 981901280086278228) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 5100863528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1044940126306500620) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244301) (lf 108861046964236) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 9002758786880050085908) (lf 90119)) (node (lf 4362346525) (lf 8264843985735028801552) (lf 4362346525) (lf 4362346525)) (node (lf 50032947060747) (lf 1117005965339246632) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906726091) (lf 990873288258060308) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3375437) (lf 8707755006783841157158) (lf 13624500363)) (node (lf 1941693) (lf 783709901133512728) (lf 1941693) (lf 1941693)) (node (lf 133605361361107) (lf 954863182198341686) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 1099000917242314812) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 3375481) (lf 111063023042616) (lf 1220629)) (node (lf 31339772796951) (lf 783712100156768284) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855819) (lf 1135023662652096576) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 7231754255613330292744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 954870335063883822) (lf 9003002008747719229510) (lf 12550627467)) (node (lf 16980091067) (lf 9298167905236374257692) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 9298239996915272777818) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 120955406614536) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 101165002326036) (lf 4630683653)) (node (lf 352291) (lf 1134986279256391696) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 1135026961187029032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 12819185706) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537279629) (lf 3359063) (lf 8117414162626811232298) (lf 10537279629)) (node (lf 4362461225) (lf 9150368770466037219352) (lf 4362461225) (lf 4362461225)) (node (lf 64327672045637) (lf 102259682181178) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 13289119814) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295474325) (lf 3383707) (lf 8707746011679214305340) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 783712101901647900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 138546787221576) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 9002677715489687502856) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 119859854393408) (lf 129757136912476) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 100059853537320) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 882810539452432392) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 6789149493632830849036) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 8560181044298291658772) (lf 7305658333200028598407)) (node (lf 126455515504774) (lf 1008885487811166224) (lf 126455515504774) (lf 126455515504774)) (node (lf 12322848423038629232654) (lf 954858784151830574) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449960495) (lf 1044940128856637490) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706439) (lf 3440993) (lf 7748479285549995622450) (lf 13892706439)) (node (lf 63225878470707) (lf 83567984508952) (lf 63225878470707) (lf 63225878470707)) (node (lf 1098999269653364932) (lf 9298113878533520130106) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135043461982863572) (lf 1062972121162809418) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429905047) (lf 107212584779800) (lf 8117459212916736180292) (lf 14429905047)) (node (lf 136351858475160) (lf 9297996768450533867548) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709890977949) (lf 1008922871206674508) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 6936804508817045258248) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730829) (lf 136352529055816) (lf 121508719730829) (lf 121508719730829)) (node (lf 14228693186) (lf 1116994970222805032) (lf 14228693186) (lf 14228693186)) (node (lf 16040911047) (lf 1004403881369075724) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 7453331359479384997900) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10201669766) (lf 3260741) (lf 9003001981259928535060) (lf 10201669766)) (node (lf 10994736874783047434250) (lf 8265069165716397735952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429406352) (lf 9150512897748741242926) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 1098983324787834936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 720655664502898824) (lf 3260781) (lf 7748479288848530505784) (lf 720655664502898824)) (node (lf 1466517) (lf 1080947480969445400) (lf 1466517) (lf 1466517)) (node (lf 1108007568553853078) (lf 117653516156992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 15839518828) (lf 16577650871) (lf 16577650871))) (node (node (lf 720660063086346376) (lf 13086752808) (lf 8560280149878373056580) (lf 720660063086346376)) (node (lf 9224227824150620029098) (lf 981870486714155036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 8265096221399022469198) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 7453367386077380771848) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319055) (lf 1117009268907638868) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 123151745351720) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820872) (lf 1099000914021089292) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375377) (lf 8560199054298754662412) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 7453250299084138692628) (lf 1138823)) (node (lf 6509830169) (lf 819734300642836496) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 1008922871206674472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 882796792805621798) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143932939) (lf 3359055) (lf 9002956955159259398182) (lf 42333143932939)) (node (lf 1433647) (lf 83567715876888) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 1135007169977516086) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 3473785) (lf 120958627840056) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 85766739132444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1135026961187029056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410180968632) (lf 76974940848136) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1286173) (lf 107214866546746) (lf 129755928952906) (lf 1286173)) (node (lf 16980091037) (lf 819750793317302312) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 1826879) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 8560280116893024223240) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 8117414150532183326740) (lf 4764803079)) (node (lf 30239724199943) (lf 7822203192758487072784) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625469003) (lf 1117024657037197352) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314358860) (lf 1044940128319766570) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301739535) (lf 3490135) (lf 8560172049193664806954) (lf 5301739535)) (node (lf 7583834159) (lf 819738699897421848) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262509879364) (lf 1080966172667019322) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798484) (lf 1062958370959122502) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1677910023) (lf 13086752803) (lf 8117477222917199183932) (lf 1677910023)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 1117009263874179144) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084845) (lf 6936741458422261956616) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736230924) (lf 131954482479168) (lf 134156257230956) (lf 85837127663781805736230924)) (node (lf 680003) (lf 954863182198259752) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 12818907144) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 93467883945996) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 40133852209159) (lf 3277117) (lf 8560199058696801173524) (lf 40133852209159)) (node (lf 2751782921) (lf 79169938063376) (lf 2751782921) (lf 2751782921)) (node (lf 16040714443) (lf 1116988373153087534) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 882810542673657912) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973581) (lf 3539297) (lf 7453376416366379712562) (lf 1140973581)) (node (lf 12550856883) (lf 1080947480969347096) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 9298239979323086733370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 14966997074) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 85764591607836) (lf 8117477227315245695044) (lf 84626873552489231146975240)) (node (lf 67624059232307) (lf 954848888547180572) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218709) (lf 981902372551442508) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180221) (lf 8117396129536604045320) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939724) (lf 117660831105100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630151028807) (lf 113254932676648) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 882810539720867852) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 3211591) (lf 7231952430489609371686) (lf 2885787659)) (node (lf 15772016811) (lf 9150666003643397701648) (lf 15772016811) (lf 15772016811)) (node (lf 47834460741651) (lf 9298140893534214635566) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323242088) (lf 1004413780195098684) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422773267) (lf 3285391) (lf 8707709980683172020280) (lf 3422773267)) (node (lf 12685090965) (lf 9150512885654113337368) (lf 12685090965) (lf 12685090965)) (node (lf 67626206978123) (lf 136347495530560) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 1044956072647655516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 828750302635262088) (lf 113262784528424) (lf 9003056050843736145988) (lf 828750302635262088)) (node (lf 1548349) (lf 1134992876326453276) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 8265123246295321624660) (lf 1827031) (lf 1827031)) (node (lf 9445872510601273245884) (lf 8707745983091911983112) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269903) (lf 684626310882066448) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 113254932774952) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355549880550) (lf 860288693830090772) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178773) (lf 120955675049996) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 8560054943508725055508) (lf 1597579)) (node (lf 10805813401) (lf 79169937801232) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 981902372551442472) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 14966636582) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 3490127) (lf 134151559610406) (lf 81000833945388945089052676)) (node (lf 61026049777679) (lf 981868287690604568) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 1008906378532192310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 3219847) (lf 8560280143281303289912) (lf 10268876947)) (node (lf 101717107859607) (lf 963856087935942684) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 1117024657037197376) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 6567707497755597504520) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569883) (lf 5100797987) (lf 8707908148962381332554) (lf 51131384569883)) (node (lf 516155) (lf 95662612267048) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 666607518017028104) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 9003074032256896827400) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3326259) (lf 7748515297854340235284) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 819734302119346192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 819750794793762862) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 1004403883919212594) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301985295) (lf 3440987) (lf 129753781469226) (lf 5301985295)) (node (lf 7583637521) (lf 8855256894083166552088) (lf 7583637521) (lf 7583637521)) (node (lf 134705007206611) (lf 1080966172667084858) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 13557555274) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 107212047712272) (lf 127555966140476) (lf 10268893331)) (node (lf 35737953443865) (lf 9150404801462079504412) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556749) (lf 1080987063388209224) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329366109) (lf 93467615510536) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186381) (lf 138551552344128) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 1135007169977434152) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1044940126038065160) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 7231952416195958210572) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40134926016521) (lf 3440961) (lf 8707809040083765051412) (lf 40134926016521)) (node (lf 57727112241161) (lf 927820693310636048) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 981880382318772270) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 1004413779926663224) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 111062620389426) (lf 10035172900632860393480)) (node (lf 16308986035) (lf 954846689523990552) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248672278) (lf 116553870278720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 14765514844) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345598984) (lf 107212853313564) (lf 115461874925636) (lf 10330428900450345598984)) (node (lf 94905178124558541550665770) (lf 1116978477548437532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520916) (lf 1080983764853276748) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224653533) (lf 7305757404690416893960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270359) (lf 954876383787122766) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848834) (lf 123151745286184) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500755017) (lf 12818939916) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260681) (lf 8560172032700990390284) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597722763) (lf 3342663) (lf 103365233573926) (lf 9597722763)) (node (lf 1053944579064422538) (lf 6862891440528599253016) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438020456222141603906) (lf 9150666020136072118318) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 14966816828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 3482023) (lf 107764488110136) (lf 12013707411)) (node (lf 16443187349) (lf 9298122867041077215256) (lf 16443187349) (lf 16443187349)) (node (lf 104575551798932480008470554) (lf 1080977167783411776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710259417144) (lf 1062977068226936936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107127827) (lf 131948911853603) (lf 8707773038774536716358) (lf 6107127827)) (node (lf 68723839311901) (lf 8855392004271011168284) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585320401457348640) (lf 9150593983432754987092) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1007727) (lf 111059801817096) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 8855121781696298680336) (lf 1564823) (lf 1564823)) (node (lf 1477237857281687620) (lf 123151745384488) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16644964585) (lf 891817739512496148) (lf 16644964585) (lf 16644964585)) (node (lf 3326229) (lf 8560280119092047478796) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 7231871355800711905300) (lf 90117)) (node (lf 1318945) (lf 6862891436130552741904) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 981897974504865832) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 9932890132) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3162443) (lf 8560172046994641551398) (lf 13624270987)) (node (lf 15906349227) (lf 8855139800492854706200) (lf 15906349227) (lf 15906349227)) (node (lf 120410953392339) (lf 9297996782744185028662) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 1062954528037240892) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3309941) (lf 108863999754296) (lf 14161240211)) (node (lf 1098981675520901268) (lf 9298167903037351002136) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510733439131) (lf 1008922871206674496) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 6272523563778688778248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 136352529055784) (lf 129755660517446) (lf 14698127515)) (node (lf 12685107357) (lf 9298140883638609985564) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 9150593984532266614870) (lf 15101304993) (lf 15101304993)) (node (lf 2105591) (lf 8117513223126915891208) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 8560090972305744085012) (lf 4630585349)) (node (lf 15100813457) (lf 1008885487810969616) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 1008926169741606952) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930637) (lf 882798991828877354) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 3375445) (lf 101166478721066) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 783709902341521432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 9150593966940080570422) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 10537345173) (lf 3506557) (lf 7453367414664683094076) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 1134992876326158364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 123151745384520) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 81372987424776) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 116553870237760) (lf 134154512400466) (lf 51131384569877)) (node (lf 1564847) (lf 1116988373152940072) (lf 1564847) (lf 1564847)) (node (lf 133056612319426) (lf 846751500964691976) (lf 133056612319426) (lf 133056612319426)) (node (lf 8658067569) (lf 8559955859918876213260) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 127005875298439) (lf 79169669562384) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124504285601153036) (lf 95662343979054) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211023) (lf 12819251250) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3318163) (lf 101167015591986) (lf 11745222795)) (node (lf 1369155863667081232) (lf 9150422813661565763608) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 134705007206597) (lf 1080966172667117626) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980582645) (lf 1004423676739420234) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 7453376426261984362564) (lf 14429642899)) (node (lf 16711622839) (lf 8264979100320919928860) (lf 16711622839) (lf 16711622839)) (node (lf 105181121531399715726983196) (lf 1008919572671742028) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658419772) (lf 97865662087176) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 119859854393416) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681079912863791333380) (lf 981886979388424232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1004384090159480844) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 8707691942095406694412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 83572548509830) (lf 3178821) (lf 134150351650836) (lf 83572548509830)) (node (lf 1400875) (lf 1080943082922934288) (lf 1400875) (lf 1400875)) (node (lf 16107962574) (lf 1080959575597350958) (lf 16107962574) (lf 16107962574)) (node (lf 16040714415) (lf 990896933730746424) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 3342697) (lf 7231970454783723536440) (lf 9731940489)) (node (lf 1548467) (lf 963853888912982040) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951430) (lf 138546787188800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 15571083368) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 107214061027368) (lf 127556503011396) (lf 101715094446217)) (node (lf 138001260109995) (lf 1134992876326420508) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471708) (lf 1135030259721961548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664395965) (lf 8560136001704948105224) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614215221262) (lf 1008922877850550356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 113254932742184) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 1062954524816015372) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 8707754992490189996044) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 6567806583544469602324) (lf 155659)) (node (lf 6509830173) (lf 8855139796094808195088) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 1135020364117164072) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 1004423673115541524) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 111061815083046) (lf 7453250302387237781643)) (node (lf 1941645) (lf 819738698689347608) (lf 1941645) (lf 1941645)) (node (lf 120410819158163) (lf 1008906378532094006) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 891820491177246788) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 3408249) (lf 8117477220718175928376) (lf 15944596496403)) (node (lf 65424767508531) (lf 819740897712603164) (lf 65424767508531) (lf 65424767508531)) (node (lf 120410684874907) (lf 1008923970718318656) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 7305541231908302716936) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 1080971124630487086) (lf 115462277578826) (lf 14698111115)) (node (lf 139100906021021) (lf 9150666010240467468316) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 9298276025712291807322) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 127552476479496) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3178801) (lf 8117396136133673811988) (lf 1105927)) (node (lf 417827) (lf 783705504295010320) (lf 417827) (lf 417827)) (node (lf 51132458688581) (lf 1080987063388209192) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429734148749317144652) (lf 11409285162) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 85771571798154) (lf 3408215) (lf 7453367404769078444074) (lf 85771571798154)) (node (lf 3154452497) (lf 9297942723055982067736) (lf 3154452497) (lf 3154452497)) (node (lf 51132995510293) (lf 927843783054721082) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 13288333382) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848893111279762) (lf 3408255) (lf 108864268189756) (lf 954848893111279762)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1080977167783411784) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 7231871349203642138632) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 123158389325888) (lf 134155183489116) (lf 85837127663781805736280084)) (node (lf 565315) (lf 100060390408232) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1004410478170505224) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 7231871351402665394188) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3522875) (lf 7748542319452104507412) (lf 1122313)) (node (lf 126456052375686) (lf 1080943082922835984) (lf 126456052375686) (lf 126456052375686)) (node (lf 12322920488879339945998) (lf 963865983540789294) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927759) (lf 1062972119552196658) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892968591) (lf 3473761) (lf 103366038880306) (lf 13892968591)) (node (lf 11289668611578869858322) (lf 927825091357048856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 990909030104334484) (lf 9298140900131284402234) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 1099000918181838922) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 107212584845336) (lf 8707755023276515573828) (lf 7896026202252887867526)) (node (lf 1531963) (lf 85766739329052) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 1080980466318344268) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 7231952413996934955016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6936696433977169445004) (lf 138551552344136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614018) (lf 1135009369000722472) (lf 1614018) (lf 1614018)) (node (lf 16040911015) (lf 860290892316508172) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 103363488743436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10201727113) (lf 3293509) (lf 9003056024455457079316) (lf 10201727113)) (node (lf 10994736881380117200906) (lf 8855391997673941401616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16107962512) (lf 8855392014166615818286) (lf 16107962512) (lf 16107962512)) (node (lf 7584211053) (lf 882810542942093372) (lf 7584211053) (lf 7584211053))) (node (node (lf 1204243) (lf 3309933) (lf 103366441533496) (lf 1204243)) (node (lf 2007219) (lf 1116976278525280280) (lf 2007219) (lf 2007219)) (node (lf 9076798001593970114710) (lf 119852807848000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 16376127604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828750302635278484) (lf 13086818344) (lf 8707854102468317904964) (lf 828750302635278484)) (node (lf 9224227824150620029082) (lf 1008892084881031196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 8265105228598277226574) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 7748515291257270468616) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564833) (lf 1135023667417153620) (lf 1564833) (lf 1564833)) (node (lf 1035941177349128326) (lf 131948912115752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807456308923179341512744) (lf 860280997248581652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408145) (lf 8707773006888699510796) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 7748398204264028389396) (lf 1204359)) (node (lf 4362346513) (lf 837748699420753936) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 1080980466318344232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 1004413778718703654) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3408207) (lf 120957419880486) (lf 42333143965709)) (node (lf 3154468903) (lf 83567984312344) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 100060658991158) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 13154902084) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981044251920580612) (lf 3506553) (lf 127555697705016) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 85767007567900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 1080987063388209216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 8117197971152999383048) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 107214866579514) (lf 134153975529546) (lf 15944730714125)) (node (lf 16980091037) (lf 837765192095219752) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 1564767) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 8707854069482969071624) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617368583) (lf 3227955) (lf 9002857866071852417044) (lf 2617368583)) (node (lf 56628540203047) (lf 8264925050528321617936) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 1135039055815114792) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091627) (lf 1062954526829281322) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723147) (lf 3539287) (lf 8707755008982864412714) (lf 5301723147)) (node (lf 7583686673) (lf 819738700165857304) (lf 7583686673) (lf 7583686673)) (node (lf 12544308438262509879316) (lf 1116994970222854202) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250566740) (lf 1062972120894373958) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3691192343) (lf 13086818339) (lf 8707773033276978577468) (lf 3691192343)) (node (lf 31339772715033) (lf 819740898383806492) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057741) (lf 1008923970718318664) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084797) (lf 7231889363602151653384) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86322065875085) (lf 136352529055808) (lf 8707908158857985982556) (lf 86322065875085)) (node (lf 1614019) (lf 1008906378532012072) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 9127583752) (lf 7449944167) (lf 7449944167)) (node (lf 8657838145) (lf 7231925394598193938444) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 8707773011286746021908) (lf 40133852209157)) (node (lf 7046766631) (lf 954842291477479440) (lf 7046766631) (lf 7046766631)) (node (lf 13893197967) (lf 1135002771931004974) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 882806688410271800) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973577) (lf 3162467) (lf 7748524321546269409330) (lf 1140973577)) (node (lf 12282388627) (lf 1116976278525181976) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 9298276008120105762874) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147447) (lf 990907373118521426) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330320810210796666888) (lf 85766403588124) (lf 8560199085085080240196) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 963856087936139292) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890928797) (lf 1008923970718318668) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 8560117987306438590472) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414155484147122316) (lf 119859854393420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 43435608825863) (lf 116553870213160) (lf 43435608825863) (lf 43435608825863)) (node (lf 9076870068535266164902) (lf 1004410478438940684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 7453367388276404027404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033271307) (lf 3227975) (lf 101166210285606) (lf 5033271307)) (node (lf 12550758539) (lf 9298239956233342550032) (lf 12550758539) (lf 12550758539)) (node (lf 63228026200147) (lf 8855446057362144362542) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192107241) (lf 945860937725395004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570453523) (lf 3375473) (lf 9002857885863061717048) (lf 5570453523)) (node (lf 16443220153) (lf 9298086838244058185752) (lf 16443220153) (lf 16443220153)) (node (lf 51133398212635) (lf 138546787221568) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259515496) (lf 1062970465587028060) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 116561319460904) (lf 9003074065242245660740) (lf 1269787)) (node (lf 35738222026781) (lf 8265069172313467502620) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 9150566961834990714964) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 9002893888271801679880) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 684626312492679184) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 116553870311464) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880550) (lf 860290892853379092) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227925) (lf 127552744914956) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597587) (lf 3211559) (lf 7231925398996240449556) (lf 1597587)) (node (lf 10805813393) (lf 927820693310341136) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 1008923970718318632) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 1062972118746890278) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887797105876965343236) (lf 3162451) (lf 8560280133385698639910) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 1008889885857480728) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1116992771199696950) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 1044942878508122180) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108257235091) (lf 3375485) (lf 8707854095871248138296) (lf 117108257235091)) (node (lf 135802102669479) (lf 981870486713860124) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 1135039055815114816) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599027) (lf 6936642379230459625480) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537319477269) (lf 5100822592) (lf 9003074068540780544074) (lf 33537319477269)) (node (lf 516151) (lf 954858784151683112) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1004384089891045384) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 7231790286609372577804) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 107762072190996) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 9150404794865009737744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 837765192497971246) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 882810542271004722) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9731956875) (lf 3473755) (lf 134151828045866) (lf 9731956875)) (node (lf 7583834129) (lf 9150404799263056248856) (lf 7583834129) (lf 7583834129)) (node (lf 121510330785941) (lf 1135009369000837178) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576213) (lf 13556768842) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893319) (lf 878297594512916496) (lf 129754989428796) (lf 10268893319)) (node (lf 66524816023593) (lf 9297978754052024352796) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132995575837) (lf 1135030259721961544) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329366077) (lf 8117333079141820743688) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230797) (lf 13086851144) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 102258876825640) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1044909887320743944) (lf 7449927719) (lf 7449927719)) (node (lf 17249018097) (lf 7453313345080875483148) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40134926082057) (lf 3473729) (lf 9002956945263654748180) (lf 40134926082057)) (node (lf 3825541129) (lf 954842291477512208) (lf 3825541129) (lf 3825541129)) (node (lf 16175079631) (lf 1008901980485648430) (lf 16175079631) (lf 16175079631)) (node (lf 16040943823) (lf 945860937456959544) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 3342691) (lf 120958225186866) (lf 79724190736521)) (node (lf 16308920467) (lf 1008889885857742872) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248573974) (lf 119852807815232) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 14764728412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345582600) (lf 927848736091652124) (lf 8117513256112264724548) (lf 10330428900450345582600)) (node (lf 94905178124558541550665754) (lf 1134992876326354972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 1117012562409111628) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653501) (lf 7453331357280361742344) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270351) (lf 963883583041880142) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 131948912050216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 9396019212) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293449) (lf 8707745985290935238668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10403029131) (lf 3375433) (lf 8117414160427787976742) (lf 10403029131)) (node (lf 1548459) (lf 702645109048705048) (lf 1548459) (lf 1548459)) (node (lf 102157552558725185994768402) (lf 9298239972726016966702) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177961) (lf 990896933999181884) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161191059) (lf 3506545) (lf 8117450199120411656248) (lf 14161191059)) (node (lf 1548437) (lf 8265123213309972791320) (lf 1548437) (lf 1548437)) (node (lf 104576584825608357357961242) (lf 1117005965339246656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710125199416) (lf 1099005865245966440) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 131948912074792) (lf 115462009143366) (lf 6107389979)) (node (lf 1423205656265465914) (lf 9298113862040845713436) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 12987084341976450695200) (lf 9298167936022699835476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 8117477194329896861704) (lf 974959) (lf 974959))) (node (node (lf 1826967) (lf 9150269686876188377104) (lf 1826967) (lf 1826967)) (node (lf 1477220814650114056) (lf 131948912148520) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1925227) (lf 909832138022010900) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 8707854071681992327180) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 7748380189865518874644) (lf 155653)) (node (lf 2214830105) (lf 702640711002193936) (lf 2214830105) (lf 2214830105)) (node (lf 43435877294091) (lf 1008919572671741992) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040960235) (lf 14966489108) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3244363) (lf 9002893904764476096550) (lf 11476885643)) (node (lf 15906201741) (lf 9150287705672744402968) (lf 15906201741) (lf 15906201741)) (node (lf 133605092925651) (lf 100060390490166) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255348851) (lf 1062972120223285308) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161436819) (lf 3342709) (lf 8117459206319666413624) (lf 14161436819)) (node (lf 1499191) (lf 9150666008041444212760) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 1080980466318344256) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 6789032397843495747592) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 107214061174830) (lf 134153707094086) (lf 12550627475)) (node (lf 16980091067) (lf 8855446047466539712540) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564941984) (lf 8855446081551400173658) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105583) (lf 8707809033486695284744) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 6936804515414115024916) (lf 1409392645)) (node (lf 1008894837687255184) (lf 1080943082922639376) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053955576127045770) (lf 1080983764853276712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792429645) (lf 1004413778987139114) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9731940491) (lf 3424597) (lf 7453331375972059414570) (lf 9731940491)) (node (lf 1071961176664227982) (lf 783709903146827800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 9298276005921082507318) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 1099000917779185732) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108525703317) (lf 3539325) (lf 107764756545596) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 6862972507520915324956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 131948912148552) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 8117233999950018412552) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 116561319460928) (lf 9003002015344788996178) (lf 51131384569869)) (node (lf 4362575929) (lf 1135002771930857512) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 860290892048072712) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 8707529812508821061644) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 7748524305053594992660) (lf 13355901063)) (node (lf 100067236438150) (lf 79169937997840) (lf 100067236438150) (lf 100067236438150)) (node (lf 12249124504285601103884) (lf 95662612414510) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584210991) (lf 11946156082) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3375457) (lf 7231970451485188653106) (lf 13892706443)) (node (lf 1466419) (lf 9297996766251510611992) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1116994970222952506) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114389) (lf 1044946177043005514) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159239) (lf 878287699444989976) (lf 7748524331441874059332) (lf 12282159239)) (node (lf 136901614297241) (lf 8855274910680699322396) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890978005) (lf 963886874261880908) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 8707664918298619166728) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 123158389325896) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 1008908577555300392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 860280996711710732) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 7231970430594467725324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 83572548509830) (lf 3195205) (lf 8560280123490093989908) (lf 83572548509830)) (node (lf 32438747488267) (lf 1116971880478769168) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034073232) (lf 1116988373153185838) (lf 15034073232) (lf 15034073232)) (node (lf 8855513644349823500462) (lf 1044940129259290680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 3178861) (lf 7305757431078695960632) (lf 10805715085)) (node (lf 12685041813) (lf 981868287690899480) (lf 12685041813) (lf 12685041813)) (node (lf 999917328870719638) (lf 113254932774976) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 15839256684) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715631349897) (lf 107214597963816) (lf 129755526299716) (lf 101715631349897)) (node (lf 138001260044443) (lf 954848888547278876) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 1117024657037197388) (lf 794719) (lf 794719)) (node (lf 139104127525053) (lf 8707709954294892953608) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319067) (lf 1080980466318344227) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 116553870278696) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129453998121) (lf 1062972117002059788) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293453) (lf 111060070252556) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3490077) (lf 7231889370199221420052) (lf 548875)) (node (lf 2214797329) (lf 9297861653864642740240) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 963886874261880872) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1044940126843371540) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3457357) (lf 8560199068592405823526) (lf 1155085)) (node (lf 15906349197) (lf 837753097467265048) (lf 15906349197) (lf 15906349197)) (node (lf 133605092909203) (lf 1080963973643763766) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 909834889686761540) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944596496389) (lf 3424633) (lf 8707773031077955321912) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 837755296490520604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 1080981565829988416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933496) (lf 7453115184498247565320) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 954870335600754742) (lf 120959835799626) (lf 14698373275)) (node (lf 1548445) (lf 9298239962830412316700) (lf 1548445) (lf 1548445)) (node (lf 827427) (lf 9298240000213807661152) (lf 827427) (lf 827427)) (node (lf 2056431) (lf 129751499767816) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 9002839851673342902292) (lf 1006706695)) (node (lf 1368103) (lf 783705504831881232) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1117015860944044072) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408012) (lf 14966669354) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1171471) (lf 3424599) (lf 107763548586026) (lf 1171471)) (node (lf 7583686697) (lf 6863008534118911098904) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045589) (lf 954865381221597242) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 14966898758) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 3441023) (lf 8117459208518689669180) (lf 1237015)) (node (lf 35737953558569) (lf 8855220867485170778140) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767885) (lf 1008922871206674504) (lf 53332555767885) (lf 53332555767885)) (node (lf 9298289549712696230074) (lf 91268592222216) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 131948912050211) (lf 129757942218856) (lf 85837127663781805736280076)) (node (lf 581699) (lf 100060658843688) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 891817738707189768) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 91268860657676) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13745036271623) (lf 3178813) (lf 111060607123476) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 1116971880478670864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12322920488879339913230) (lf 1008901980485582894) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927727) (lf 1098983324385181746) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 3490145) (lf 107764085456946) (lf 7600842263877932630150)) (node (lf 11289920813158002606098) (lf 954846689523925016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364884) (lf 8855446063959214129210) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147507) (lf 14094426194) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 954870333587488792) (lf 7748542345840383574084) (lf 1253401)) (node (lf 33539064487979) (lf 85767007764508) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 1117009263874179148) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245789) (lf 7305739390291907379208) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117288054694580748428) (lf 113262784528460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 4832362536) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 846753702135431180) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 8117414146134136815628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 3342661) (lf 8707628905994274553894) (lf 1138699)) (node (lf 12550791339) (lf 8265105194513416765456) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 8265123225404600696878) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 882808887433527356) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422724115) (lf 3342701) (lf 8117414170323392626744) (lf 3422724115)) (node (lf 16443138197) (lf 1134990677303197720) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 123151745384512) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 16375513183) (lf 2039929) (lf 2039929))) (node (node (lf 828746454143238280) (lf 5100822568) (lf 9003002007648207601732) (lf 828746454143238280)) (node (lf 9224227824150619963546) (lf 1080949679992700956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 8265123242996786741326) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 107761266884616) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826977) (lf 981902379597906006) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 136347495497768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 765693306889125908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457297) (lf 9002920912068589207564) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 93468420816916) (lf 1597575)) (node (lf 6509830161) (lf 79169132494864) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 1117009263874179112) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 12819152934) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932933) (lf 3440975) (lf 127554489745446) (lf 42333143932933)) (node (lf 7449468971) (lf 927825091356852248) (lf 7449468971) (lf 7449468971)) (node (lf 8929188018558074372242) (lf 1116992771199664182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 13154115652) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046450943836164) (lf 3539321) (lf 129754720993336) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 927827290380107804) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1117015860944044096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 8559919828922833928200) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025429) (lf 954870335869190202) (lf 8560280153176907939914) (lf 33537051025429)) (node (lf 1564735) (lf 95661806960680) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 860264503768612872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 9003001974662858768392) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 7305793440084505690132) (lf 4765048839)) (node (lf 56628003266567) (lf 8855220860888101011472) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928551710733) (lf 1135043453861691432) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177963) (lf 1062972119015325738) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154239495) (lf 3359067) (lf 111062083518506) (lf 3154239495)) (node (lf 4362412049) (lf 7822239225953552613400) (lf 4362412049) (lf 4362412049)) (node (lf 12544308438262509764628) (lf 102259682246714) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028083) (lf 1098987173548294214) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 116561319460899) (lf 115461338054716) (lf 5838675991)) (node (lf 66524279136297) (lf 819740899189112860) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555702301) (lf 1008926169741606984) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558125) (lf 7453250292487068925960) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386186389) (lf 138546787123235) (lf 9003056064037875679324) (lf 103914386186389)) (node (lf 1630403) (lf 1080963973643681832) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 14966390792) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 7305712370893166362636) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 115458653700116) (lf 22541666230281)) (node (lf 31338833174537) (lf 1080943082922901520) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714439) (lf 95662612480046) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 891817741928415288) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 3228003) (lf 108863597101106) (lf 1140957193)) (node (lf 16308953267) (lf 1134990677303099416) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 5100863552) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1062964968028889170) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330428900450345598996) (lf 107212853215260) (lf 8707773037675025088580) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 1008892084880932892) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 1080981565829988428) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 8707691939896383438856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615890572) (lf 123158389325900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687899719) (lf 117653516058664) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 945860934504169484) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 107761535320076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2885804043) (lf 3260743) (lf 8117396146029278461990) (lf 2885804043)) (node (lf 15772115115) (lf 702645107438092312) (lf 15772115115) (lf 15772115115)) (node (lf 50033483997203) (lf 9150593962542034059310) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194349) (lf 12819333180) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 3441009) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 1515669) (lf 8855392002071987912728) (lf 1515669) (lf 1515669)) (node (lf 67626072694859) (lf 954876376337989696) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515448) (lf 1062972122370768988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959660571) (lf 117660831105064) (lf 111063962566726) (lf 3959660571)) (node (lf 68723839311931) (lf 8043735265026314502172) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 9298140914424935563348) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 7453376393276635529224) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 684626313297985552) (lf 1826971) (lf 1826971)) (node (lf 57729259986953) (lf 117653516156968) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108036326) (lf 882810540257738772) (lf 16108036326) (lf 16108036326)) (node (lf 3277077) (lf 129751768203276) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 106662426919046) (lf 3227943) (lf 7305712375291212873748) (lf 106662426919046)) (node (lf 15100813469) (lf 954842291477217296) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 1080981565829988392) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712141) (lf 860288695306485802) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797112474236461066) (lf 3195219) (lf 8707854085975643488294) (lf 9887797112474236461066)) (node (lf 131403384971431) (lf 1080947480969150488) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 9150539923744552026166) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 3391869) (lf 9003002001051137835064) (lf 10537312403)) (node (lf 135801968418983) (lf 1008892084880736284) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1135043453861691456) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 7231790284410349322248) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521677) (lf 13086851136) (lf 120960372670546) (lf 51129505521677)) (node (lf 516143) (lf 963865983540641832) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 860280996443275272) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 7453151215494289850380) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 8117450179329202356244) (lf 13355786375)) (node (lf 100617059360903) (lf 837748699823554576) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468941) (lf 837765193034842158) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 891817741525762098) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3490139) (lf 8707854088174666743850) (lf 9731956871)) (node (lf 1369129474180055056) (lf 9297978751853001097240) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 134704470319301) (lf 954865381221695546) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 14966931530) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282175639) (lf 107212047908880) (lf 134153036005436) (lf 12282175639)) (node (lf 66524816023577) (lf 837755297430192156) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 1117024657037197384) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 8707628889501600137224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 113262784528456) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 102259413696552) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1062954524547579912) (lf 7986798631) (lf 7986798631)) (node (lf 17249018081) (lf 101164465455116) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79791760605864921497911300) (lf 3506497) (lf 120956211920916) (lf 79791760605864921497911300)) (node (lf 7046897705) (lf 963849490866470928) (lf 7046897705) (lf 7046897705)) (node (lf 15101190289) (lf 1080959575597318190) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 12819300408) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 3178857) (lf 127555295051826) (lf 9731956877)) (node (lf 133602945163411) (lf 1116976278525247512) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 123151745351744) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 14967079004) (lf 16712130775) (lf 16712130775))) (node (node (lf 84122774184073) (lf 954870333855924252) (lf 8560235113882099269700) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 954848888547246108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9298167940976811344028) (lf 1135026961187029068) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224522429) (lf 7748479262460251439112) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 981897981551394894) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 136347495432232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 14966423564) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326217) (lf 9002893890470824935436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476770955) (lf 3424585) (lf 7453367402570055188518) (lf 11476770955)) (node (lf 1400973) (lf 702645109854011416) (lf 1400973) (lf 1400973)) (node (lf 102158438002440724053245970) (lf 9298276001523035996206) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 990895278490615868) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013723795) (lf 3178869) (lf 8560172056890246201400) (lf 12013723795)) (node (lf 2007229) (lf 9298140881439586730008) (lf 2007229) (lf 2007229)) (node (lf 104576584825608357357895706) (lf 1135020364117164096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 1099008064269221996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 131954482479144) (lf 8117513257211776352326) (lf 10537361555)) (node (lf 1423205656064114716) (lf 8265105201110486532124) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12987084341976450695200) (lf 9150666041026793046100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 8560199052099731406856) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 9297843639466133225488) (lf 1564815) (lf 1564815)) (node (lf 1477237857281687560) (lf 136347495530536) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449976939) (lf 1004413777510744084) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 8707908114877520871436) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 91269397528596) (lf 286725)) (node (lf 2214830097) (lf 702640711807500304) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 1080977167783411752) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846266603) (lf 990896931314827284) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3293515) (lf 108862791794726) (lf 13624369291)) (node (lf 1548429) (lf 9297861658262689251352) (lf 1548429) (lf 1548429)) (node (lf 118211795902611) (lf 100060658925622) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 1098983325056270396) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 8560181064089500958776) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9298239960631389061144) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1117009263874179136) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 6936606350433440595976) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 107214061240366) (lf 8707854103567829532742) (lf 14698111123)) (node (lf 12685107357) (lf 9150593952646429409308) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 9150593986731289870426) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 9002956938666584981512) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 7231952420594004721684) (lf 4630618117)) (node (lf 319523) (lf 1116971880478474256) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 1117012562409111592) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630630988) (lf 945860936517435434) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537246859) (lf 3539285) (lf 103365502009386) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 8855220865286147522584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 102259413745722) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 1004413780866187334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295441557) (lf 3359103) (lf 8117450201319434911804) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 783712101364776988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 136347495530568) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 8559955857719852957704) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 117660831105088) (lf 127558113624156) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 837769590141796392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 846751503112175624) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 9002677717688710758412) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 108861583835156) (lf 13356032135)) (node (lf 126456052433063) (lf 954842291477413904) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 927837185984954414) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 14966734898) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222791) (lf 3408225) (lf 7305757427780161077298) (lf 11745222791)) (node (lf 32439284424723) (lf 83567716073496) (lf 32439284424723) (lf 32439284424723)) (node (lf 134705007206549) (lf 1135009369000869946) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 1062960575552520266) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 107212584583192) (lf 108864805060676) (lf 14429642887)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 981901273039798348) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 9002812823478508863496) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 131954482479176) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 1080966172666970152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 860288693293219852) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 7305757406889440149516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9664798854) (lf 3227973) (lf 8707854076080038838292) (lf 9664798854)) (node (lf 10994736881380318601250) (lf 1134986279256686608) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16107815056) (lf 8265069182209072152622) (lf 16107815056) (lf 16107815056)) (node (lf 1974385) (lf 1062954527768805432) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 3244397) (lf 7453331383668640809016) (lf 10805715081)) (node (lf 16443220147) (lf 1008889885857775640) (lf 16443220147) (lf 16443220147)) (node (lf 1108007568553951382) (lf 116553870311488) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 15838576735) (lf 16577781943) (lf 16577781943))) (node (node (lf 6789122479188201341064) (lf 4295295011) (lf 134153572876356) (lf 6789122479188201341064)) (node (lf 7010609527555859234970) (lf 963856087936237596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 1135039055815114828) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 9002857859474782650376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319063) (lf 1080980471888609364) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 119852807815208) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500509225) (lf 1098983321835044876) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326221) (lf 8117477196528920117260) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 7305676346494193844244) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 783705503087001616) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385855918146) (lf 981901273039798312) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 1062972117538930708) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 3539277) (lf 115459861659686) (lf 42332338626571)) (node (lf 129754989936780) (lf 83567179005976) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361344659) (lf 1116992771199598646) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896691) (lf 909834883244310596) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 3449251) (lf 115461069619256) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 85766202261532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 1135024762163740736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315186360) (lf 7748263089678137262088) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 107214866481210) (lf 127556905664586) (lf 8043618171440365453450)) (node (lf 2072765) (lf 9298275991627431346204) (lf 2072765) (lf 2072765)) (node (lf 876647) (lf 9298276029010826690656) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3326257) (lf 103364025614356) (lf 2617319431)) (node (lf 30239724216359) (lf 783705505100316688) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 1135030259721961512) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 1004423674591936554) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3154255887) (lf 3473751) (lf 8117450191423830261802) (lf 3154255887)) (node (lf 4362461201) (lf 819738699360550936) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 1008908577555349562) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 1044943978019749958) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677910035) (lf 3506559) (lf 111063291478076) (lf 1677910035)) (node (lf 35737953558553) (lf 9297942725255005323292) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057749) (lf 1080980466318344264) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 8117315064743311228936) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 131948912074816) (lf 134155988795496) (lf 85837127663780156267462668)) (node (lf 614467) (lf 927841584031383592) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 945830694914506760) (lf 7852564549) (lf 7852564549)) (node (lf 8657969249) (lf 8560036924712169029644) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 22541666164743) (lf 3244349) (lf 8117477200926966628372) (lf 22541666164743)) (node (lf 3825541159) (lf 1134986279256588304) (lf 3825541159) (lf 3825541159)) (node (lf 13893198023) (lf 1080959575597252654) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 860290895269298232) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3514795) (lf 8117450195821876772914) (lf 1187857)) (node (lf 11289920815357025861650) (lf 1008889885857677336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 9298167921729048674362) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 14093639762) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759285257) (lf 1116999920173121560) (lf 111063828348996) (lf 31337759285257)) (node (lf 33539064487963) (lf 927827290380304412) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053766813) (lf 1135023662652096588) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 101164197019656) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414157133615939732) (lf 116561319460940) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 5100797992) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1004406080392364044) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 8707709956493916209164) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006739467) (lf 3162439) (lf 6936804525309719674918) (lf 1006739467)) (node (lf 11745452171) (lf 8265123208911926280208) (lf 11745452171) (lf 11745452171)) (node (lf 50033618231379) (lf 9150566940944269787182) (lf 50033618231379) (lf 50033618231379)) (node (lf 8657969261) (lf 909832140706365500) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570207763) (lf 3211631) (lf 8560136028093227171896) (lf 5570207763)) (node (lf 1548473) (lf 8265069170114444247064) (lf 1548473) (lf 1548473)) (node (lf 51133398278219) (lf 131948912148544) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122665) (lf 16376389748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 828750302635278472) (lf 13086851112) (lf 8707908145663846449220) (lf 828750302635278472)) (node (lf 9224227823600260169882) (lf 1116978477548535836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 8265105231896812109908) (lf 1827035) (lf 1827035)) (node (lf 9335178535360133824700) (lf 8117450172732132589576) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269911) (lf 1008926176385433690) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 138546787188776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 860285395295158292) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 115458116829196) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 8117333085738890510356) (lf 1204363)) (node (lf 6510092321) (lf 79169669365776) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1135023662652096552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 11140849702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3457359) (lf 129753513033766) (lf 9887580933094851559428)) (node (lf 3154436111) (lf 954846689523728408) (lf 3154436111) (lf 3154436111)) (node (lf 8929206032956583854226) (lf 954863182198439990) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 14966882372) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 3187075) (lf 134152767569976) (lf 86321931657363)) (node (lf 101717107957911) (lf 954848888546983964) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1135030259721961536) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8707493781512778776584) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 13086818368) (lf 8707854105766852788298) (lf 33537051025421)) (node (lf 532543) (lf 95662343831592) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 860268901815189512) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 8707908112678497615880) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 7453367392674450538516) (lf 9597689991)) (node (lf 56628540137479) (lf 819734301314039824) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468997) (lf 819750793988456494) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484331) (lf 1098983323848310826) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723143) (lf 3391835) (lf 127554758180906) (lf 5301723143)) (node (lf 7583834153) (lf 8264961083723387158552) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785989) (lf 954865381221662778) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 1004418179181199434) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 120958896275516) (lf 5838921751)) (node (lf 66524279136281) (lf 8264961085922410414108) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 1080983764853276744) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558077) (lf 7748398197666958622728) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506572230805) (lf 138546787147840) (lf 9003074085033454960744) (lf 121506572230805)) (node (lf 1663171) (lf 1116992771199516712) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 990866691188293640) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 97865930522636) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 8117513229723985657876) (lf 40133852274697)) (node (lf 57728185999399) (lf 1134986279256653840) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165199) (lf 927837185985019950) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 909832140437930040) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731785) (lf 3260771) (lf 8117459203021131530290) (lf 2214731785)) (node (lf 12550824083) (lf 83567984574488) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 113254932742208) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 1062972121699680338) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428896601853558792) (lf 107212853280796) (lf 9002920942854914785348) (lf 10330428896601853558792)) (node (lf 94902964506261946789871642) (lf 1080949679992602652) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053717661) (lf 1008926169741606988) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 7231970428395444469768) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 138551552344140) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 119852807749672) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 1004418175020449804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 8117450174931155845132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033517067) (lf 3293511) (lf 7305757421183091310630) (lf 5033517067)) (node (lf 15771984011) (lf 6715317487938654404632) (lf 15771984011) (lf 15771984011)) (node (lf 50033618214931) (lf 9298167915131978907694) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194345) (lf 12617244732) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094675) (lf 3457393) (lf 7453367412465659838520) (lf 10403094675)) (node (lf 2007225) (lf 9150539907251877609496) (lf 2007225) (lf 2007225)) (node (lf 104576584825608357357961290) (lf 1008919572671742016) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466164280) (lf 1099000919389798492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107144219) (lf 123151745089571) (lf 8117477228414757322822) (lf 6107144219)) (node (lf 68723570860061) (lf 8265096193911231774748) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922204) (lf 8855446078252865290324) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007735) (lf 108860778528776) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 7822104113566684741648) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 119852807847976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16644907238) (lf 1004410478975811604) (lf 16644907238) (lf 16644907238)) (node (lf 3293461) (lf 134149814779916) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 7453286327881157722132) (lf 872488965)) (node (lf 10805780625) (lf 963849490866176016) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768011) (lf 1117010363385823272) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930661) (lf 860290894329774122) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887797112474035109892) (lf 3277139) (lf 6936804527508742930474) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 1116976278524985368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 8265105215404137693238) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 1062957277017636932) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 3416479) (lf 8707908139066776682552) (lf 117108525670547)) (node (lf 135801968320663) (lf 1080949679992406044) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 116553870311496) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 7305577260705321746440) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 113262784528448) (lf 127557442535506) (lf 33537050976269)) (node (lf 1564859) (lf 1008901980485435432) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 860285394489851912) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 81373255860236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 8560172037099036901396) (lf 11208351879)) (node (lf 127005875364007) (lf 837748700628860944) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601153092) (lf 8855274920576303972398) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211051) (lf 1004418177570586674) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 3539291) (lf 8707908131370195288106) (lf 11745239183)) (node (lf 1369155862459121680) (lf 837753097870065688) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 117112149942421) (lf 981886979388571706) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 990902981514461258) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429659287) (lf 107212047974416) (lf 8560280145480326545468) (lf 14429659287)) (node (lf 66524279021593) (lf 837755297698627612) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718491165) (lf 954876376337989708) (lf 68725718491165) (lf 68725718491165)) (node (lf 68726792364093) (lf 6936777487219280986120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 116561319460936) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926681115943860034904130) (lf 102259682132008) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 1098983321566609416) (lf 6912794663) (lf 6912794663)) (node (lf 17248952545) (lf 8117396131735627300876) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79791760605869319544422404) (lf 3522881) (lf 127553281785876) (lf 79791760605869319544422404)) (node (lf 7046766601) (lf 981863889644388368) (lf 7046766601) (lf 7046766601)) (node (lf 16174932113) (lf 954858784151928878) (lf 16174932113) (lf 16174932113)) (node (lf 16040911055) (lf 12348809272) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956873) (lf 3211625) (lf 129754318340146) (lf 9731956873)) (node (lf 1089973376620322962) (lf 1134990677303164952) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 118211661586583) (lf 131948912115776) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 15570821224) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 963877533110681628) (lf 9002956971651933814852) (lf 101715094462601)) (node (lf 94905178124557991190806554) (lf 1008892084880998428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520860) (lf 1080987063388209228) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 103363220307976) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 963886881576763476) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 138546787123240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1004423672578670604) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3457353) (lf 7748515307749944885286) (lf 13624254603)) (node (lf 1941675) (lf 8043483061248158040088) (lf 1941675) (lf 1941675)) (node (lf 102158438020455122562727954) (lf 837769590544482358) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 1004423675799896124) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 3228021) (lf 8707746009480191049784) (lf 14161207443)) (node (lf 16443220117) (lf 8855446045267516456984) (lf 16443220117) (lf 16443220117)) (node (lf 121510733439179) (lf 963886874261880896) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 1099008066416705644) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 136347495235619) (lf 120959567364166) (lf 10537361547)) (node (lf 1423205656265465884) (lf 8265123215508996046876) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1585337444088922144) (lf 9298239993616737894484) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 8707773004689676255240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826959) (lf 702640709391581200) (lf 1826959) (lf 1826959)) (node (lf 1477237857281671176) (lf 138546787221544) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742795) (lf 945860935041040404) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 9003074034455920082956) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p38151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c05d8200a5e705d42b492ef08de22d445b8929123e201445581ab03b21362978c7ab0a622abc10588d10356203e430880ea5df05ec38c846f09f54bb610f8166a5d71c841b4457f8aca15fa974c5c70bed4b9e8039079033e3eb2972cf5f1e22067c79152e3a2c6417c25591a6a5c3195432985a2a5bf0e8409e8320a5bb082c29885650f5615ec37992db91922436487890c955f159410585310af52a2e55792db151e0cc454552db867a0cdc5d44aaf867e0cd419d8aae928f4b6c4a3833d12d14b6e19f833b12914b6605481d29e373d8c78a819f1e4d3c4e78d8f13034606947804f139e4a067c78952d78b8e17ca78dcf1b1e0e06847b04fed885a10ec7f651a5a0d245b425291a495a70eac0148113250a0f1224ac69f09292aee5698abaa5ab0ee41d984cea5a705fc05381caa1231edc31c8768a013402484884a521094b46110816a892b041424a494f930626cc19c894ea59f0edc30a85a2a59b166c00a824aa59715b411087b90b090dae1cf836aa59308842c24c8f8c0201c42ca826911b620a6429882895a72b4c19c832f176d2b4e5ee8333191d2aee55d8a9f065a2b4a963c0fb092d4b1600a8062a5874af4960c03b04954afe2b7857109214af62e785cb0f394aee1368368859b08ac16652b9894a3db295bc21902cd4ad61dc80fb09293316390836a96df33c45b783731989492e3db924aa5670ee424a4ab195620cb456352b18c6e168a957c5b7006217b402f92ad91c21f6e46187daa38f1e5c3ca91c6a5570c9c09e814500d14aa62e3824686db0e7c1b652a7873e1c841b652a583020742152c3a305494a8e2d485eca5430a8494fc6610cba168a1e0c3ab07814a6e114807104d53fee7fd916307ea451a7fdc3f707e646027f5cfeb25363f5c2168ffaa5373fac94d842b1fb54a761fb85a907894a6e2188feb9fd63f9c21b8fd2a5331e2c3c0870e9ab335646b3851d1abd4a5e3d18744a52b04fc2735293886610bc8b55291804e4a2a947c1e503de05a2946c22900ee09aa945c5ad078d21ae461886aa51307940f7816e8fef230c3fb5287867e1aba942c86d0ff3214c3fc5283886e10e478b48cd8b2e166439648078f660dcc104817b0732231446388cd1252247c4678843100e217492781ab23720b14084832b060547562e891d4a5031e9c1d3457d8aca1ebc2be41bd8152029c0de803f003948ae2d5922aa4ff20c43f8527da4ca1ed43ce527b8dfe1c143ce527980ee09a2418c917106128ae15682b7145505c62d186b50c7505b60b681e702e149de09384d2a4eb041424c431187360c42939c7d710c949c601183c285bb00748ed82dd064949be03f8422a4db15942be81a924d7231c934c91f100d499e09f816ea4cb1c7438d85a2a4c701fc21252618c22108439185a2a4bf1c0c2f9525d8e3e153c3b6525b82ee13f292cc07f084d495e39184890a2149561c9876ea4a72174928c8cf1199493e38c817b06b549361cf87292497194c3ce52498ada154c2c252478ade0e7c395879c83ab1b043b541d383a607940ea52278b2a489c3175245895e03b408a524386720ccc64352418b7e00d41ef523f843e05ba91ec0850b36165c13c923b830a00723ebc9190fad48e60718066a46f17fc884523581c602aa388c7210f391c3638887830e1948ce3db8766a46322a449487faa45f1ce421e862ea45b1f14431522b8e7618ba914d0c305d240a2913c8e5122e234a912c5ff0c55488e300862aa44308640b5521f878618bc90ec86711cf241c473521b8526428a90cc73b0d611f363e689010d61485e37481490649485606a809a9107220c48b8862a42703547a7521182c20574100520f8b5e00a425783c6a41b129c0778114a4171ba40a484e6a413082c0f1857b102224a446247f591e21fd2903c6fd0e021e72902c1a1087a0282901c1350da2056437c92019002233c48951ff8cb20a928fec39b02661b4c18991fb8df220ec4948908a0671c7c288502d876e40b218cc5c7063218c6021824a8c5b18c42c4862ca05b18540448424a04b40b481982f7204940b617e82ef205947d63948368800f001c00291f4a3f303dc07a8200a3e320c448b88fc903347c440c51bd87460a8a3b8c5730cc611620dec1b3037a029c10080f523791dbe3b787810ee146f6055801d036606f48de51f7808a00728fac6890599221e09e834102cd21de46188769043221c410486f922e220a3e2c7c510dd47ce43791f1922e2372446c8f9111947be48b8820a3db001c001860104d147ae09f8200a15718042ff90aa913f1f3444f48df8b6e0f723e4c7c911bd47a633d85f4906b1f3441a48718f9221c23e8c7d1104d479e31791e59106221e48b88e49037246440d429f87460a7a1e5c3b307951f463e88886a3c7245c40c51e19066208e4838822a3bf232c3f6c8f90fd947760a181470039476e0a281410039476609d81390039475e38f81830a214756023824aa3a7210c494891aa3a343e424e910ea39f079c0f781d0a39b05fc0c18426a397472c886843b21ed472e21a842f21fd472621d9122a38f06dc0e08200a38b07a40f881d0a3870fc41fb8f76a3831e243c0818106d5250e4a189b1127a0acc4c24943a382262c1578942a3830ac415d893aa37f00fc8dec043040146ee8dd8ff5087246a28ddc43b086e3fc28dcc217074d) (ReplayFast.packedGroup 6 0x18ac47291ef1062234c13482cd0daa193446b538b843e03a29c4c13d06494e1e05f938584da46f29c1c6230f4614fc0bb871508061d1c9b384fca7031d1c492c80f12494dfe0bd871906b94df60bd84fca6f707a40fb8168a6f304f41935377807609229bac5c704914dce09a8158a6e3060c289536f8c86112a9b6c5d107d94dae0bb852b26d31c5427e53679102248a9b2c219024a07329b1c18d0e56144a9b0c10f03554d7e3c984e882a7054c401c803117d4d761ae826323791fbe3f7885ca6b702fc8de53598aaa4d1a9abc0bf26754d5609e816aa6a706b49a8d26b265d4d3e38f8512a69b00d43e18862a697088c2c25349900221729a3c21d0b094d161e783fca6874aac033534182ee1c5499fc46f09f54cf605f826d267719648de53398cc646f299bc5c725814cd62e285f6a667227c434531d8e2a13ea981c1f702dd4bd699792f38e8e4bbe47888c6a57721ac40a48299052205a957c13502a94aae01b803904014a868ed8324a53b1f3c40a529383c6236a948c01100c54a2e2d79318a5031c5446f52798f4a14dc99752718cb20a82936c84b11a149863a285ab0e8d496e29292f2991f08a464748078a3e201a16ec3a105b948262b29208a43f0eac90f524b87424aaa922c3a3254148be1fa92aea40b082c936457b8f5615ea8fec025240946e62d5922e95770cdc8fe4a2b873e4c724a7c56d2605251e2b792f4925f159c977492d886a4a4a495c43b252124a6011929c924f1c74925491f928e253a48ec3a3257524665458aba922f0ae4515490f872e4a02483c3ab251524061d5927091f3180c93c48df8ace496a467c3ad11bd230e1db9260917b00a492241d58f6a0752165c22b0595099e114826684d708a41354269845209a220bc3af082d0f661d683d887bf0eb41ef431387360c4a11dc227047508e6113823888270ebc209430f87360c3a186c39b06190d661cc8358859f08ac1674861872e46e21d3c397074d0f0e1d583c2877f0eac1df43c787560f1a23ec3b108f90f6e1d683da87bb0eb41ee43e1875a0f8223cc3b108f112061d8848088f70ec423d44f98ace13e227ec56709f9112e2b5844a89ef159c27b481390c2204a42fc86110bd212e430884a90832184420480390c2200a0f1c8cf03c52036467880c9133233c44c4881919e22f23f7c8cf0fdd214e46788809003233c400400f90a6003a417c853105d1f9e42987e68fbb214c3ee483990a620e23e7c8c30f9d1f9646187e49143230c45048f791f223da44bc8f9112d21fe47c887e914b243c45248ad921e22b243ec90f10f923c648f891c916f247c45b488b923e222a422c91f1089235e49488d68fa724a43e948b5925222d2454c929115122464948890908724a4421483b925220ea477c8f11201230647888c090a323c44284885920e2212427c907109d20b6483882c8fc3241c3f0465192321942469c91711a51f0e48b87c29137245c44d477f92561dfa46dc92f0efd2366496877e91af249c3bf465191de19422cac8d70b29235646a859491a7234c2ca481791b6165240ac8d90b29078e40a81e29027205c0f148119026078a3e9c81103c5003e3e9800e8f9f1f3c00747cb8f96003a3e3c7c7001d1f0e3e1800ea66313141e4435f87320d7a1abc39906ad0d6e1cc835a86bb0e641ae44fb8ace13ea26bc56909ad13662b484d889b715a426d44498ad61122226c56b089910461d78410882b0ebc20a440f875e103a23fc3b108fd4cbe2b2857a8aef15942bb45798aca15e2982c21726094bae1cf92eaa06715bc81952c98ada4b2294ac571252933161cf8cc4a58f0ee4963528d8c064a32937c3b724dd49d634f9274a4b30edc92c520f8756483a924c21d2491493e1cc924ea4c70edc9315241875a490292bc56f24ad47fe1d191fea3eb0e7c8fa51d78a9e475a150c3a305410a9e1d182a688b315cc22c450d8ade14321e4c3b3079110a61db842888470edc2114421876e1082191c3a106450c9e1d0832686530e841944491877212421b7c39f06dd0da61cf836886cf0e7c1b3449987721262249c3b909250fb61da83ec89d715c427544e98ae213a2273c57109cd0c861d08320864b0e8419243ef876a0fba1f5c3b507d50f9e1da83e687d30ed41f44425876e1092213c3b7084d125e1dc849689c715c427144e58ae213922c2c56d0b0914562b785148a2315bc288450f8ade143a289c56f0a2547361db91cca61f0ed49875307868a4c1a95fc3b9257d482e2b8920aa42f0e8490b532da4fe0452995c03f04914ca60aa932791921ffe48787fe8547091412585cb05454c9601483c4a647045494283c49163233c458483d921e20f2990c03f04014c7e32c8680a63b09b41b3531b8302072a98cc6af262f0f1498ac86b120540260768ad2a00b401480453138fee240a988c03f26160922987c0470ba20fba986c7210e360b7a985c0c7018600721e2c3ab07894c262cd801504914c1e1d086df027a0c92982c5650f6615ea981c5510b094c063d98531021e2abc93592faa5ff4bfc25384a320754bfe82a84af22b12ac697f8ab115220cbc5d54ab186722ac297fcac7190a0ccc5e644958772125283fd081095e401a802d2ff200a12bc83f52ff894e128c80152fd874602fc8ff52fb84120dcc97cc17503554bde253915aa2bb12bc253915ca5eb)) (q (ReplayFast.packedGroup 6 0x37d4706c3010e1136b61f883f71b5936e6a808e9b0b5e16b477d8ef905ee36e413f8e309b73540474d85af1df6537475794a11b720fcc011858b1cca36e40fc839f03d60e8417582fd060239247408e0d02ce0d340a780ed157e2ab4167832d106e1f6ca7a5501a94207e41cf81eb03e60e841d185a50b52169c74f8ea31b520914123830129c20a2c008859705ee0bf46fa81671c7637440e582791ca239ac0a7819f1c420d3453c54ff8b2e18eaa7ec13528a248069008154a9f70aec1598c48993b0cb464e54f98c12498aa7bc4ff092140262579008a9eb00c402f54f390ee53cc21254e1873e0e841d18245048e004ca7054f3888e0f72a78c071013553be2169224a9db0e7c1d194eb8c2a022413c54e98cda17aaa73c8b111b53b1e2db83ad0f8a234c46786030c02111c2128ec6a9cb180c20954e38b2e1092a70c59905bd537e17b870706911f6602f87d90fea044aa6ec3a10746536e2e880470499536621084230b2e004412654d78c124962a6ac49b0791534e03294d1802202aaa67c44f20590f662db83d8a99b13fc92c54cb807a0fb2a64c0770c061052400c83f10020552a63c6930d91531626183c8a9870e7c1d094c1820a1a7c16f54bf8c1218eaa5ec003000a09ac8f082cea9771a2407694b9059a20dc41887f711fa044c19e86aea9730cc419794b8a50f1a2407694bb059a20dc41887f711fa4a1c08954bb86660cd4a5cc11326261abaa5bc66d0c5552d61a6929b8c024a6aa59c3f50b6e0f7e01883dea9630fc42db92a2a95f17141f654ad8d1a03cc23e54ab8f121e5c38554a98d121abaa53c693258d52961a394a3824e05aaa50c3a10746527e01d8244a93b0e6438b88d68d331a7434c549b8e2e1d1aa02c01d26165012a4cc093040e06b2a4bc6bb253d5256110813f0b0a1e0c27454938da21bcaa48cff3033e417a9e5c0b92795523e21d903aa91b04fc0b4548b8f061e4c340548980ae3db2a43c6d1026a136a8fbc201289e47daa42c7b50d821c2aa0ac7a52829520e3de870aa90302ec05e801ca8ff154ca3ec7bd268d51ee0bf817d28f3018400e547782ea1c5c1ad52a787124a9aa3ac6e7065151ce3d2851d265d51c610a857ea8df1b5c09b8312a8db14dc0d6546b826a1b4426c4749a5de1d229c0c3772701507e1bb941ea8d32324465890d11ee519ea3386f8a4db49b499754678ef619c2a32d1db003a0b4c1925463a3ba13a2a30c20b02ee147c9a9543b8ef219c28ddc33728753fae19b81330da60c4a496cfeb125a46ec8a7545f807601a2a2ec90902ea0ddc38b9432a8b7178461a5459829213aaa2bc51d150d515638a92f4a8a708440ac54518da21bd2a1dc1332875513e08180ff040151365e38c33276e2c7a7fad1911fea10bc8b2544b8bca0ff25c1c5330a6a146c5c154498906138a576caed0a6614dc53e4aed95da14d4543544788b2118aa22c1290395510e31191aca88346ec8b0543fa71204f4172816aa87b14cc29a852d16f550ee3d593a384224e8aa1cc1810706072aa1bc39f030208029edc05727b550d60928168a81b04dca0653d787164f5aa19c84306b950c638c937ca54b155410e92a482630604098542f826e1b5c0f1883f062150b6063823d0549046e08d801c82a3120c27340d382ea0e6410380d3034e034406a88110ffe0542069c809100a1ffc3e980d302a108ee017823aa857119ca08c663282150a60fb8328a84f015c0ac5279841649e2a12c7150e8d508e400883ea84350240d5541f8c464e02a0ec8971195506e1c392a4823f05f408f81cca83314bc1089414a82f05242745415a65e4bbc3a252f58f4a4bd2a09d30b0549143e1dc83b70a1d504606582a4a81f06040e7540d8dae0c429d4d3a91129502e0c38200924b24940d65409901a21229c0c1750e2e4e040d654078ffe2042a02c26f2379500e1cc88430fa60d6c09682c5064950061e683fca7ff120c905533981964ce2413c09b0fce21b23e7c7cf104d4ff63e48864a7f71ca413a836ca7f34aac00e53f7a27a40bc2579124a7eb4aac03153f38b9a0fb2993c20b021e4c9c55753f1830615240e853ef915a23229f6c10f03514fae45b88c6a7d306b49f3c80d10b94f963c69384a7c722a4462857ea7c3086c00e817d022e072a9acc7b926b104c613692a6825f04c409782cd106a1f2a9dac17527694f7e0be817f00394f7609f84e8a76b0ddc9da53db826605629ecc8b711254f5e0c092a6a64f4c9c0ad53d58f061e2c3b653d38fce23b29e8c7b90e421db29e7c6e10f394f3620193cb8c9e112a34cc6990f39494642e92510afd4eee0c093baa7931c7c2a3876ca78f09b49c281f1254d4f160ba837303594f0e43e83fca783081c93c864d86ee19329dfc7a5265d4ef613687810f0a0db40f89384a77709b49c293b98f1a0db29dbc175276b1c5c1ae51eb8ae247aa9d9c747276323c442b53af910213ea9d6c87f11954eae08b801ca75322b426d53a7815a077c9ae53a5842a015c9d1c57f264e05629d0c5470b094e7e38c840309f94d261d3934902b14e768ed8326a73702e422653998e5614529cbc10f02a94e56052801ca727145428984830ac54e461e7938f8dae4e3609b84da8c9b1c5c0ba83990a6e1e941058565118a231c421926911e20d741ad81ab035a1d1c3a2926100e2180434480ed0126) (q (ReplayFast.packedGroup 6 0x167424c4e3d9c7a21b2638c2b118e110a617d876c816f15bc2b980890c2a10a2059c0b3016e1f0aa79c90d0df11d0e9d88742a9e315c42b79458a9d310e41e34b0382262bf698986b095f704a40e74a7f94fe2c0c57d853715f92c0e28f852b160553861498238a9bf03ec24c54dd8ae215bca5c52bf8d264afaa5ec1cb0ab552e607d84929c431a2407683c510c621b443488310ff23882a2cc3b924e9515e2b7857327fb1824210536d807a0fa298cc4db07ea1be2952c72b031a0db2951c37906ee2afa93fc5ff1c1b16b4706468b8d161c5c167522f808e4db290cc5650a5e1aac2bd92db0de933161c28cc494ff29fca2b8a80a3cf1eec38747118f6e1c4277ec0ed0d12044c77dd27f059d3b1e9fe85ea9d6b097ca744ea3806a08e26d6c073086636b274fc2cf23c24a6a74dc59308fd0b1e33d863b0b2e181c302927b058d3a362e283ea9d1704543fa87e29ce711b428b8e729d0f067c9064e818e3e1432739c50d09de10cc6a34e6b89de351a734c73d16f5399e30484249cb71854213404d809a025a72bc073086a026a72ac5590306158a728c1830a29392603985ff1c91393e2db83f500620f72726cdff033e240c3fb920c9037206c3e34e49886a104a71ec7f9022538ee37494589c6f00442124e3380e617fc21a91e70825389e1c592a4903b09cc0c48366857f08e415f882d103938864778e1f859e22f470ec3770d6137ce3d683a71baa1bd26f8c0f31be137162e28dc49be31a3423f4de7885a17fc317400b80160b3a6f1c29304cd375642f89149ba323bc4744817859e20e440b4dc7906221326e2c44f07cd00ce11380750066003a641c59d0d9132061cf83a118fe320c1bc8b30966b2cd46438373190137066e282e91c76530c132822705c60b846f18dc11ca237c472d8dc71c9e0eac257868701de09f46ff8e1d11fa240c300889b11a621ac23e85b10b7e483c26a8e55085a0f9c2278e569b83378c1718dc505d60ba471d94c31b823744735827d1b7e38826e0cdd51b8237cc13e8dbf1bd537563c486190f221da46ea8dd904ca09f46f38e1f0e76093c1d28bde9bcf03bc34384af005209941d1824f0526379ca5c8b949bcf0e841d18b909bab3754739827d1b7e389a6f1c2e105c60bac6f38e871cd209f46df8e369b8b37146f182e11cce0b8c741827d1c6636fe1d28265049e0e8c6df4dc5851637141708dc69b8b0b8c13f8dc504ca0e8c6e5824f05260e945ca4e3b9c7616bc2d58dd105163a7a71dce3b0b5a0bac6f3828b1df938ee1758ea29c2b005c0554e0d878e381e90e862a9bff129c34392189bf7128c3574df58de21aba401c80302b136fe1498b949b7318048dc4dad89de10526d4c05d255a17aa6d0c34d2979367e2db85ea9b2f23ac3f294f09b2b1a4c95942659c2a0e841d192a904c9238e2ce8278919f008c1e2927300b90b1e33d85f084cb0f2c70a82651dbe36e4a5094dd07420e8c122824729c200ac00880130b2e16642d882c71b5236846cf8dad05ea0bdc6cb8dbf005203b425788cf029a2b4a163c39f07460e841238597048a004413c85b1005653841328edf1b7253741638e8b1ca238ec71083ad07ea0bd417b82ef045637d47518e6b01da1a241a682c9059e3a34a798836858f099476f8db9058e238c72e83a10f121e5ca6f48cf919e08ac1d5839f074609e41d086891b2a0bbc1a486ed2632126c25784a9094637cc7038dff092e13fc6fd8deb069a0b226cac6a3073e0e8c13c8e551c3a37c418184af05120f147638862919f08ac1d5839f074609e417a830105f6395470e8e691c9e1a241a682c91cae10942138447119e21e43e2883910c60b3c1e280f30952396c27f8e6291c708ac01194dd294236b41d5839f07460e841238597048a004413c85b1005607e40f5814d11c6395470e816706020bec7348e4f0d120d341648e57084a111c46788790fba097c02f48e3a94207e40f588dd85ea05a2164c60310524a32163d4e11c85099676f8db9294253743c483a10f2e0e8c1958e49048a091ca70802b0022165c2d882651c7a367c0118261058e48bc0a6814f123238346f742c7865607e40f583a10de22a2c7408e4c84cb0e7c1d182791b5a0cac0fc81eb074208ac6ca802304c23a6ca7a8efb04ca017c3ea87dd11c64a8c3788a8b0662059c5dd83010592379c75a8e3705163b1a132c261004608ac1d5832b073e1e241d08797074605340a78337065e24649518b9517761c2446e82c706021f0c1328deaa9eb0e845d54efb84c2008c11583ab065607e41cf81eb07423bec02f87d50fba238c9518a8b0662059c0918bbb161e0b1c04887c29df70984011822b07560cac1cf878907421e5c0a6814f066e0cbc48c92a317761c2446e82c706021f0c0388dea9d5f0984011886d10ca1f743e4805f066e4a8a74dc02307420f0c5e78bad10da0cbc3ee805e9b2b367474d8d95073e097475782891b4a0e941a68bba9d5f1e6c3c486811b7a19b421d8bfa9d370e7c3cd878905160a1c3408dbd1b4a19b41a6825d178d392676f94a11b520984a6e8e8b07ea00c42db8db9073e0e841d18245048e538400885971c7609e41158e211c923a6c2f6922f11ba008400f8df51ba20c041458ea30d123b1a74dc32b03f207ac1d086f115163a8c740c30102cd3926195878907421e5c0a6814f1232) (ReplayFast.packedGroup 6 0x502e27f8426809b0ebc039804d0f854f8e3749416a78b17042e1879ca6bb1b4c1885321870e4afe13692a4a55f01f403c91bc8e931ebc311874924f149d600b80e5038a02aa91ac2192869448e02d833328a53bfe02283e89def07bc0f381cc9deb18142d14ed78b920faa765c79b0f2615c40a384e91d8701041004eb7895212bc8324eb3a57a092c09d93209d4b15cc06082009d373a6c21b842d22613a6e893843122453a16298905c9cff1854044854f084d39c632d85a29cd7190c2264e59810e141c2134e4b8f0a1e343b34e3f8f6a1c1a71ac21f128e51e4717c56f281538b6362870c9c3705cc0f8935c9c2724bc9f585789c1f082c0d54e0b841606b2703c209278937f63d594509bd31a241664dc98f5608449f1946a8bd30fc499240998796175421482eb29be026474b8dc90d0616a456980eb0bd203bc0768e3e8bd315c42b780b78d26126204ccde91d2e3724a6f86831c0e36e42d48029078a21943e4886d0fce3b742f48667013237f40718ddd00e201cc71680b71d79026633380291bfa033c0718ddd034210e404c4e079d2e3724a6f86830b5200a41e288650f92381c2f4ce130bd217ac19f82f71cc1381e7688e970212381c2658edd0ade19b4774881528ae3af2703cde91c32199c01d879903fe19b4774875f0c76165c30591bd049137f62b6857308d137a674b8dc929be36d412f94e89bcb038c2324ddf81de1a3456983330599375e45489089b9f13bc74d8dac9b9353546e48e97095e3bba6e4cdc90936544a6e4d4d5094a3a5a6e1c3251231363e03e92349b171294a804d8980520f14431883101da0b347f58ad29af3219c47386269ae7478c3ea4d5984520a4c47c4d118ae215cc9b64c718fba21e240ac49d085639aa25fc8d5102a239c43586270d560efa214ce05097e0a2c21484bf038e1e3c3c3856d0ade156c2af84c71c3527963b4855e8d070fc474b44bf833a3772214c78f0f0e362c6c784291b1e362c25f83010d063bfc77b873f1c0d1a0e34187390e7a3a92341cef50e760bec73f44bf9b1e362c0ce8ee30f321e3c3c381f50d021a0c25f8ddf1dea0a1c13e866d1cfe38bc1b68d1b19a20e941a68d728d071e640ff856f1b1219b46f2827d237a31c468844bf8ae215bc6ac866d1bca2794143827d2a163a1471a8ec91b8608a41d783b924ea12fc6bc8e4b1d421a0c1a685a9059135662b6856f1b1a146c6ac4dc39d9213bc76b4d8f9c16362c707819d1b863b8c3cc878f0f0e15b42b7857324de37f421882870eda1a043368d589b17067470283011b160bec771878f0f0e07b40fa879505d20bd41b587090516373c0e88de91b921bc45b74d8b9b160a2c6ef4d8b86020bec3c787870ed6363c2158ee30f2a15bc17a87090516374c6e78de91b9212fc39e86f11bae13bc6c54d8fa8ae0bec771878f0f0e15b43ca856f1d8639c418082f50ed63b2c3848e590e7a1bc46c7851b1b15356e079868d102d06760ce94571ab638126dcc4b9257d356e7718ee9033a0f2c6dc84f31d663b443438d5a9d673a5c05b8e2d075613cc2d282290c023b441808eef094624ac43188d31c2716e42db94de9b730f2c05b8d5b1c5a3a5c76e83ab095236e490e892a9ab70c0477749e58ae215cc2dc85b71ab506760ce8e0513ca009c9988e9693cb27947098ee89d4b0bec7424e139c263a262b6857308c5389607982ce9c270674702808d0ada07b40fa856f05f618e42ac94450abd381e17d8e8893cb38140ce8ee313ca381c24d84c5098e3b2c7598ea49c0f4abc1808eca93cb1e643c386190d023b8c2d2819d1c0a13cc70394b71d6e384c1d886870cda0f24748843b09460f1c4f2886310ce234c47386010c5a389439d827b1ce152de77192af8b4a17fc21a92af0fce23b4a5b52af886a01cc2b6856f013e06442ad4e079c0e17fc75e4e07833a3814262849b1dc6169427992af1d6e3a441d8866d0876381c49552af833a3814262849b1dc63a5c759c4350cda49fa757c1910e5e1572753c3f7120139ce2dc802f04b208e270dc2fb0ed1356e759930f1c352b961fb8eae89e712eca6e419d9c0a543c76e84f31d7a067425f87870f2a1c1c219856f1da213bc6ad419d9dba543c2798ebd086612fc77185710ade3a9c7398eef0dde3b442779515033a35442bf856f033a0cac46487ff2a2e4abc57255178ade04945b481a505f639e20cec19d04222da40928ae4aa2b15b42b78d569ce73bbc3c78ed1093e39ca753ceef0de23982709c5710ae616e42db8e13261e3a9a71cc47707ae1f0a6b9c2e905ea38e2279cd731d2d13c627984f1252535ce3ca950f0f0e1c1c76e8ee31dde35cc37882f51cc153a601883f10b5215b42b98465019e233aa6fc5710ae638649878eac9ae735cc7774d798ae215bca6f4d73804e16a42b6856f095253a443488ef2a2a13246b98d790a3a1acaa8ac4a90b5215c42b780fb09321a0c35755118ada15bc2929510aa274afc76855118a62355aa87c3011c09543639f8de6aa1715bc2b9926e91b3243446c55098fe20452a83c75f0abd4ede3438afd2419212e96d86f88d171a243fc85af075622f407686b10d5e08140bb868b059e0b3429584fb06ee04cc45c88bf107a212c4098feb00664edaa82c8ad1021540e09a82110f4a4ca499747cd8f9a21a2a80c42f078d12fe25f94dca9eb)))) (q (q (ReplayFast.packedGroup 6 0x43c978484bab661b444255625879e58942bf56278b8217d2b12d41d273557de08c8166abb70d04aed4dd584120de44878dd52bed588e0bb87d28ccb16642ce8664a63304d4368820f0f5a0de4487934910b222b44869318ac4315ac9cf87192c0506ae10281ab074d587e087820f06f214f448781ab90b221743ff880d035556d609986d32b69495e2a592569b8f371c1be561d864a0c8c0a28248ac3704cc9945619824605b2b0bc1ef20655856361870aac27043c1de903aac23167c3324d5b8456356ab07c6bb0ecd58362a28584ac1706041c1960985a20daaa98c6c72a614b6e96d86f6ac0f081499788c9118e1ffc93481ab83560552b02c91b0e89580e45b877eac030b8c3b455ff8b8217c2afec6c50e1539c632f8e70abf71a8c26755f985b20daaafbc7a10d561bd2afad5e50b453f3e8998fcf225157ce81d904707e63c8aaf8c79b0f3247e409555efa0c219b482f55eda22a43e421d8fbcabd70bdc3b455e9824e05b2af3c4e709c6051c1f555e587720ed427155e387721a7c2d155e186824e22aefc2d506491dd636b81370f1a1e4c456883d0ee957761a3870aabb70b549c453298422043c9948aaeabb31e143c986b906861c2aa47c71902f613eaa06c51709a51dd626c940d08da0b143504485890a4a5237dd061291e3e7a37bc6fb0eea1bdaaebc3cf228d57560498fd4aba31e94ae855d386ea1c5c3558744aba314cc2bb4e0b9c1615e2acec4e92b3a138aae7d41d279957369cf95cba7b24f32ae4c51503de13aa891c1332245571e10881332b5d571605c93a9826e4ea2ae1cc510d563122ae0c71706b156fe19e9250a7530f3c36b93a8ab7b04cc3d293a2ab7714e4adcc3bd0889506610892190d561ddca0c55b78a9e4dc2adad2010de956ce3d5857eab63005c00980ccab5f4ca42bc55ad85a2284aad5c2d1242d56a60a48328aa3f04dc26c54b3842208345114e0ba4d6382a638c031296631c402e4ea38bc2547a40fc81f1d45569e0f28510a7534ea422655a58a42100c8a855a388de1362918c1352b1a48c40ac55a18a6e0de4929556f8f521784338956f268956061089580ab3f0cc4050559d8286125aacdc3bd1fa956661de853b1fad565e81d904707e2417aac6c1352b1956561688cc4ab270774902535d80b63e2a3ebc13326b91f1e02e87d70f8d5646162935cab1f0ef429d8444ab1b0f3cac5c6d109b556263d7857eab0f04cc0aa51c383c211327fdcffb23854ab62f095809b3f00c49568d9eab0b47e40a555838da60cdc37c55818f5e546c2bf557f9f1619b47c6557d8f664e8aabdc1010401472e3d793a29f77472c7e18fb9085a3eeaabcc73f0e764472abbd5771efe10bc78b5577885a3de21f0c5bf07c155d62168906aae706340c28496aae30524193556f90a623eaab6c7ab042a15fc8efd1df01b13a8e2df8ea2a3f747eca37483b90760c4aab5d1991ffa10bc8b7556984120de44875567a35a3fcc21d9162aa9f553c0745565916e215a0ebd44f092d06c60bb8925284906be7c6916507e6460a0adc1af03ae06c20abc15b03b2055a0d5c1dd0355558e40c80470cc63b5a000c001078555865ed83311769557e3d69348aabb0cfc568555b953a2f6c1978bb4aab33fec79c511fa23e3d541fb90fe9ce71eaca944819808e09222f5c5b91ce620642f555318f1a1e14a9855578da64862aaad41d0afd470e7c591c31ed9554e3ea805caaa3198c231506ba07e3adc835554f8446118aa79c3a729e62162aa6c7850f261c3aaa5c01100d155263d095478da604cc9495545807600e419455438f5608442bf5241885a240243bc1332745207e40f8877248155060af84e8a7874f0c44a553f89b622a443d53ada75a15fa9a4c20f269154f648489151076217c18981d9074d49461079250aa77217c1d35539a65215faa9bc3cf09b554d610b9250aa6707dc0745253a60a494c43052518f66494443052ada55a0172904c175241154c62a88766aa5f154c234552da89e1262a95c7850f261c1aa94c84b0afd028636986f8813b0284001809ca4e7008c93952bba576483aa93c03d1d1949ce02e92731201549696d857eaa3f1ea4a8f55238da6236646c86f8aa431154231551f8da619c437c88f5921a23d2a8ec0bf053d546e46588f70ce13f267e4842d1f893f3e2178fceaa031b4c41d9500a33707940f880e89fff45cc8cd842f1ffd546601183f7005e39cc6b9805caa2f086c0e5551588a2498aa89c03d07d5544634480ed059d3b1e76383c2aa1b009c93f550b81da37a2a80c9090de953a60be81069ab70ec46ad53b7894e4eda164c3af059150be2b4942e85bb168416e521f8b5a487a6fac5a71be9384e28c8e12a9ab16b4a864d8b8052362a90cc7a1243139362d58e4ca4ff10b493f4eb58b4a3ad2a2ac51d28a951b6105946ca8331e94a0c543f868250fa9edc20d27b54b0ea5092c2a96f170477a54a7804e54022f4c5a90bd11c461cf87109d0f00947434de78b5a379a9e6c0b927994eee1c393baa73f05ec9cf53418a4a4d022bdc5650af52aee3d58abaa8ef14eca88545786ee51da098c38902614fc610e93f0a8a7088493354458f72253a495c3ab125524a61d5892891f308a447c48618f662182a1ac4c1294d475e2b791d6a82f02c4109890f0fde0362753c5a91d4d09a6038860104d1) (q (ReplayFast.packedGroup 6 0x3c7479084a31e513e1eb8684af094a3e1ab86cf73094e3daab4ec54b2d3954c625d967a99431a1c358494b929654c46505703894649faa98c5c10f1a0e3c8488ecb8d8617da650d62712970a2c6508461071e02a4b8b83cb1ff60e3c3c690910d8e09f417b83012d5e5c0c4a54ca185161e343c283cb01ca3b2c1c787690d7a3fec65092a18cba1984b8685a312d60adc4cb4ca185160f2c0728ecb014a3fec3c2878d071e1db428b87690d861b1c35e863d0f26262ca9884630a8e567413e82f705d65ab497592a11562599c650570785f205a24a5c16d129554c61c797069d971e343c283b50b9211542319531071e57d43b686651d95382e1058e0aae470ab455157219a260ab4626571fae36494cb8e82b116120dcc5c9571d978e0dcc58f571b98560ac45cf498bae36262c4d882ad1309262e15b82a913155c6e4be8963056225a2b8ccb97179a0ac45f55717876a5c563c687850ed25c4e35e92e0aac35584618571197b22c741b98bc49943328466f570fa0e6444c12c8f4eae1b271c94f570b8d8638fa4a5c991129627144df89972602255a765c3e71dae5bec69e85031d955c262f385e51ac95aae2d285ad22c558d63c287932c2942268b291b10946468269eced72df6004c24b4d37806200bc8444d2b805212bc9454cb98d3e5aaa650c3971a7a32846958d251a6e588465c4b89971258d2b83c78d0f0a1da435e8e70ad1f082cb47541da83a4f2ab82c51f1a8d5c0e3c68785070a4a943b4876d0d8e156ab80c3372b6958d6b319634adff1e6c3cc96fda89e124ab7dc7930b92579cb2a56f98f361e640eb5057a0ae128c81e4e0f82ee147c70756298f1a1e4cb1456f781f204aa742c10f1d094fb610293ecadeb1e143c986c30e115bce015802f2c7a41cab78d13d0de244e226bc6d109ad2e26b31820f04122a025a1cb8906ea0de45a14b89999e0dcc5c456ef820a133ab76c26d03020e1c1b656eb871e09b416c92eaadd31c540bb852b09f55b9e07d86a0adcb110c44588c6abeb0e3c3c687850ed2334e35e929e971f05442af448b830e122a15fc5bf057d2d1e5c7837506f22d1a5c7cb8f06e6334a244c4890ac549761c9925caa4b1214afa4dfd8f5654946fe56e3947a293ab70c7850b0a151cb6d56df87e63f52b6ec1ef03ee022c8ec56db8c1a1144210565b8f361e6430782792cb6020410056d98a961d9ab67c2152d9d5b5e10593b524db14dc3d2926cadab1aac2979414ada73fdc21a9192ada315249a353678f4e0dd49cf936729355b3e049853526a55b3609481d2a6c314f49b056cb8212055251eca03140a0ddc51e56c98c46526a8e9d1d327695b1e2a8876aa6e315249b856c5a1c643c421690e6ad872154b40568d8f5a5a32b60cced0a7e345a6bac53f0a5214ec6ba560f8aa2583c9704a0386ea0de450156bb879a38eaa7dd4fb2d763412b5fc78d0f0a1544b3c56bd841e081450256bb855e31aab5cca4714d60ac451856b78c0a18eab5ac38106d956ce10a95b2ad67085c2bf56b18f1a1e1414582870ed103f607e801ca3bf477c99756af8f1a593c97056ada3b205ba425c7ab10955aae0828496ad531e343c983812c6f0b44b1b836aad4f1b4c19894f287c300d41f056a5842a39cab51d4d107d55a864c382af132d0f961f28048ad370fcc8c2541f8f46507ab49d69b2d255a7e5218a55056228b2b4ec499099d5a6e15d82b318855a6607d84c8ad2f3d7c06a8fcaad2b0b54350569398ba0abc66f4e258d123892b07c78d0f0a583ab48c38d023a072aae4c78d0f265722b47c1751c155a363d08d16ad17440c88983f121f15a2621584391fd10afe01a82be987b0dcc61e557b87020b4440e40fd8f361e6407e957aad0f09cc04556858f620e9ab2dc0852cb54eb69d683fcad07188c95656818f5a0e9a657cb55195e0ddc68b567f8a3e33aab3ed67d16e22cfe1ba8b3eacfb56841b98cc6acf703ec09556798d8e1daab3bcfcb225e59d62179124861b04cc1864b3d86ea2cf2b39c42f208159c631194548917122c28a566f8c464bd2b36c7ab0f5a344aa79c7ad29e5122e289848b0ac559ae05e8048acd319b47f98435231d599e88a866d2225599600f80211f3d2e0629a851b1701328636886d31941598e10b820b042229eab30d1611f120fcc8bf565fa12e0a4c85c565da27244941fb8f5eacb7183c13c4ea59d4a118ab2cc21b015203a2b2bd34b08c559562e483e6aa67079ca995653817a0514024564999f2313c05c9648aca3346c5ab837719612ca65948b4aac9f0e3c35e9090ac9b10b49395463abca518ab1acacf040a2d525b0c6952c692ca65b082b11651592e147836b04f158462cd9610ac7b1e6c3c687990f0a58f28c4c60d084945b68b691b507e24622b24ccf91a1a32349d48cdeac8f030423156218f5a5882b22c07b00f20802b21c04107d5470e36883cf2386136ab20c5e717b558fe29a8bf2aa83544caa0553baa7622cab1ed2bd049958ee2528928abef4764afb801cac730b44662963783de0c92b1ad5e3099d58ce1fb8f10ac63005c095562f8446253ab16c33d0a6a494ab03c10f0a7a1e94b035319867a4c62b11c33d2c3d56beb1187faa3a7474ca4d546d8a6256ba9a8c53726a251b2900c6d1026a480437c562b866e3a8a902c53524094bc699481dd25e158a635e86a0a5e3) (ReplayFast.packedGroup 6 0x23d610f812328f6072a379d561176e5d1c3d485e10da619c447a86f29f5f093c12e90831f5e10bc84652adaac25c6cb9892ad2c9f2e8c1588bdc9bff16ac6ff4e4d804a3932635c27318d5592e0e39530ac931eacb4655f1841a5af2aefc7a92cd9576e38d964eab6f19ccaff55718dc6577a3ebc3370fad253e110894ea737193c9cd55218dc6576aa8ac71f2b6d12163708484a87f1ba4ab848198ba220629f0c60d2a2912fe1d584be809b007c02644f18ace13c28fbc3b523ed377e2528dde9c730eb471c48178456205a765c06127c104be099812e9d671dd41c785c12dea247c3c687850f263acc3b486c7079258040349545002a00f448c97152bea326a759c38f0b82247caa587752dea1cbc3c287930796037c07180e71d964d2c9ac845d2d7e1d7c2a396112be201a4a3180392dfe5d3c8148eb31f7a067c8754ecb879618e41c785c12dea1e4c23195210cc64824925891919375a2c62e45c18f1a1e142e095eb1d961da264ac78d0f0a1e4c9c4813d287e05ac1768768990b5cec64a8c8519e13256196833b1935321619a8c8697572eac64a83350676321264acc95065a3382aa8c6750b9655449bb562188aa3b5aaf5c6732c4d2bde19c833b15ed4c5e15b82b117312baeb92931715d633c298bc33b067e2b22975d21d077d45761db95f529d540168b08ff1085e463277ec24f04ba4252759d11722263ef487c9029221e169c01393b695d70ce45754ea3802601a23bac7750c7257aa3bac7752bd535f66be8b129ce333bc661837316d935f65df8373179d30fe30684208eeb247c1c78d7d0cc61dd410d80a92dd6058c03092d313164f823bac91f1afa198c3c2845d01820f2c1c787932c4e5c2c30c832b0f361e3431e96f32dd6058c0af83412a424f744c58e711c6a1af43b585170ab60b8413f84cf25d611b4b8f8c731d6630fc0ed97530eea179c68c4d7d923e58441e5838f0f26589cb85861906561e343cc87850c7a5bcc23182232d7e4d2c06f80e30a2e1d7c2a3964b029a058c1a093dd25865bfc170827f25d6547475193171dfa094c2f285e7200a35f277ecff320be42dc86e91af004a45741a68efca62f44e412990789d474c5c5db974707361b4c7519649180e2f1cb108c24ac971e4cb25572d8202063ab79c78d123e1e143cc96eb06824b0c13f951d18b95bae3c996272e16247cb25c34905c255140345635add64a7ab08c03d1dad3176b8c961118ba0aa466f5611855a0adc621531797f62eb47518bfc98c70aa4631520980765c32288c1ef0a213bd629485351ae134f6043850b031d31ae0c496b48d6716bc01484af262e1aca4a5c2a9056e31aa48fc78d1296247c32986590cea466c1c796af2c020064b254b29871e4242580c33b1601247e4a58785071e247c11196bf19821174332961116523bd49a585471a7a48244a5891f0446330422e8665071e5afc3c2934b0a8e34f41e49627165258d4b7096111dea033c7fd973512323d3c7de9113221241cc87c96f304b216a4b965735923e252c22e82231982199459487932c223bd4a998326aac70cc45d84bb798122edc60f95c517453bd62e58ef52eb52ca64a5891f0446330422e96110cca0e3cb5f87852ac60d04594934b0a8e34f4904d53301d205a4b3580bb2411558eaf5891f129611743c2822319821994b1387932e160d24b08879b0f1a1e6477a92bd2a664b9617083289d4b0c040b64ca3ae6a0cb419d8ca2923f252c48f821f0f363a92904c11900393ace6398c3f1d660ab4ba9820b164d30fe15482b724a62cb41b98c3e9d6734646468d0d16ae32c4b36839b026e4822660c0bf01d12ca610f879b0f1a1e643c2919b1d6527261b98cc0923f5d441c7878d0f0a4b943b496270d8e1b0c59483c92ec2172cab18ffb2eb6247c4e489c70bc6444abadc78d0f0a0e3c3b495f52eb55d863c9960106462464b87575bae1a5d74021975aa5cb5d444a587932c4e5c2c59484630cc6262c97295332e9e5d7e889949184a641ca972c6630f265c34bae8e710086577a594d6272ea20e3c4a5879b1d4a5484231821b0cc60f2c7fd8b2905ea4b9412f949122715d762e58246aeb71e4cbacc2eb06491dd631e85792a36232464687751a195d5e13696b49917322c1998aceaeab32341998ad0ae43444c12f8f4e98e75c8415482b718e55d4e156951b0bc63142414c603105223e2ba8d6270796548423186631ff65c62b8fd71b2e6215e4464971f2e8e22b45ee8bd50da6547aba7c7931232247caef83270b964ac2ba6cba706e62c2a5d5cbcd17da0cc45d5574b979a2fb419e8a909d4b466ca998ea4ae375c6c5ec5749953a2a3c1588a88ae8f2ea45c882b117695d1616892eaaa371ebca8d932eae875c745ed50a18bfe1804850574180b62b42b9fca93179e0cbc5d6573d821e06aab9dcbfd179e0cc45d656018f1a1e141759600abd71e343c282ef2bd551b6105810f28d95ce6a99923eae6f54cc0b457359a2a0cd4645573397b22ecc1988c2cae63085c1058b0e9e2b016c0ac4f0b9e123c2c1f88f14ae5f179c2f28d7ca9cb01dca72572d885e49cab95c2931f0d5ca68ec92ecae4f2e6c5e982b118255c965498bfd067a2f3ab8bc8ef10495a563c687930b96092cb869695253d25964c18965066225a2b86c5cb04915466011928a9f0f0964a8c4f299f0e))) (q (ReplayFast.packedGroup 6 0x133ac03c381257d60161cd81331025600e0f7836ab003146c20197fcafff1b8c16a8328affb4cbc9f584fcabf31c94afc56c98f465b22bfdc5a907ee233abfcc0bf2a3a46f410086610c61075e065869703ad5fde361870cafeb1b7c38757f38a021242bf8c99d00395fbe07982ccafdb1e4c9048326ab0b561410053178f1613aa631cc63179e31141568cee98c74c5c6318bfaa36f16b42d485af236d5faebf2863aafd316a42d791aeafcf43e488784a52051557619d955c960b2c1419c8d18afcb165c2f95185a30a451abf1c59b0be55f862cf863aafbf0e3414757dda3b251ec10057dba7c62064a1f57d987461efc32c879cafaf1b7c19257d585a60c82be9d3df0395206e97086808473206c11c423184621f0a598c265073e0e84586822f16615f46012819f013d5f3e1bb8ca8af9b41848b284a5234157161a09378aa53193cae2483b8f56179c19a822f014254a448481d910755f2e9588768abbb1b0caee57c98c0218babe3cb651a9e14dc6a457c5845201c43e14da981aa36a2413c827120137962b685731bc946168c284a322f5129e07784a70d0e11faa0ac53704165052be1c183043a15240e757c18a4624babdfc6dd09c55ef645b88aaab5f56bc0aa46b78d6e168abddc21b015207429a9c20b26a55ee62e283e6af6f08640b457b585d60daa492c9250e894ec63a293b12d015ece2f08ee0af630cc46ea57af831a1cac1b557ad91ca488aaeec7b52bb9061e0c5818700394ece9d983a6a7cf4f9c1d357ab83e21452bd4c71f0a294e660c693988e471c8c39385a288f316bc23c57a7810e109abd2c5c30dc2168abd1c07f015510462b5856708215e861458dda882f15ac2b380770c06105abcfc7bb2ec15e763de9760af37004c095441190e61f1444288630822000c1e1533389764b1a23cc4a3078a4ccc2b385690d0e11e2bccc07f0039103e2b585670bfe103a1ecc56b0ad20f6223dc5670ad203bc23d579781f60072bcac6dd25294fbe01883da8bdb0cdc2f642cd8d1a0b328f1c503092e124c37093dc95cb018491f405d803e017211dc5b9005e218c57291e30475136eac493ef09b55e4e3de92c8af231cec2d58628905308a4414578f8076019abc6c3a10dbe1e72bc5c6cb0f260c4c11682a4af1318d42d14e5b8112396abc1c0472f055e1e2f785a2a37f46fc12657859faa3f841f88ff2af0717441f557818dca13a2bbfc5970bed5086a2784cea81305d49da94092931419e0ba94212769410683390410856414abbec0110186092c8ff577ba05a351421246978d361a5c3ce57798dc21e7434d84ea9ccf399c8168d45818646f269fcd1f1a7e0f3c6a257779d1a1714b21804723fd5dd601f97738b8e092abb8cad714a201545f0576f8d221a3c3ce4e61823a4c2a707c3791c1d39767308e5d04015db611087b9242e482c2c2854719715dae36d86d90b455da68879117094643e2bb3c13d04421b7c983834502d60bb4a415765868e17e2bb1c34526f15d8636e8706a84f0834a134cc3977e0adc66151cb80b6472abadc6c11c7d5d4e20d8458aea31ed43b3574f8d6a38fab9dc4df008a0fb2b9ac6dd09d15c962d788bd0d122bf2b7fc5970b3a125c00983eaad735bfc5d08a25055e2f6aa7dd4fb2d715c7eb008be4acab0f9cb2a971b8b9a1e72b4fd3c50be15a6e8b3969b1f1d5a4eb49969eadff5bfc15d82b1141d5bfe5ca82b314295bd691782a50cc65952b79c7bd0b095bae08b83a3261608040bf93aaadc30074985803b05495afe5ee8a27057630c205bc4d3016e132ab5ec38d0246074ab4ac13d02cd45f63c98326a08b41148be84ab22895a463498490ad1b16642f847ef842603643f783a6acdb1664b215669807a019ab00cc150bc2304aafac1e903e202a4b489480aadf184421055518f1a1e0434052c38f021e2c38352ad8d864a861c7876ea2bb17bc932508d81323b8a838c5c50be936a6018866d0b4a097c2db83f51b5123ee20186430f46188c29387150ce223ec440889909fa077c2254eb396122c7c1588b0e9cab09741299070995f0dd45864c9b9caa545c2b14ab786720cb455b4c95961e2f7c1bb8bba971b0dd45c64b43968632ba5dbc7af0f4a346a4b2cd851b1a14ac5c2491f98e65c6a3bacd3b19ba0de45af40fd976e1e143c6838f01fa1da435e86c70eda3acc10f8775051e0c04b00816b03de04e409f9517198a4acc8ae8515123e11842ad491f976e03f41c7828f2c021dd4759821f0f0a1e343b4830102d607bc662915d123e0184b108c950d8e0f242e096f512ca3174b458c851fea559cb34825d2ac1259607e838f0eea3acc10f87850f1a1da448f80612c421e6464a92c30d8e0f2435e85c12dea57d4950968b1dfa25925dbc0e3123d1bce8ec8e3481fb1dd41c785c12dea3acc48f804b00c2087c3c2863d0f26186431c83cb01c6037cb1093dd211a161422e894f2dc21d7c2a396ff193603f490493792ade2eac5db86f30de2554207ec3cb19360e3c2e096f50c7a03f494f92a1255a55be12e9551a272467c7f9918f235e458c1d2842f0946339a956c97112ea25f4ab7898299370e3c2e08c9b071e170407e968b254103f62d096292d2a03f4137829ea11b0e3c48f80e31d660184b1083cb0c7218643ba85c12dea18f43c984632aa2198c9bc8c9b1756262c47a8efd2559) (q (ReplayFast.packedGroup 6 0x292e2d79008946b16746d44917922e292c51a51ed857233ba517c2b5055228ba525c2ab0552292a51aca35056a313a775c28b1f793b9690d90729dbf1a241674ed982425082766c0a72c613ae650a833114213aa65ec8331176539d6734906305f644f2734c30105fa40ba724d1af05fa44e2721c2fb2271002e1a6800b04d538ce40c91d52672485c9874e298ebe18ea700c7bd0dba1c3a6ffc0bf054937a636e84e69b83171c6e04de3ab12232443e944a9bb31b4c46d4dc58bc259026e0c13d0c6136fe37495a89b6309d4394836e9b5309c49224d9385ee0bac90b45bd897216f2652c01f1b5132063088505084d2cee22797829663396c99c8422964b020c229842294ef1414ab74a4f84964aa401f91bc919f0f2c86648a1852608e2410c44f07d516f634984ff092d13d636f9762896f1c3c3868789286a061c10043958c5e2084946423782ea0ddc0d641b18a5606c2118c231046b28a415d8bde84630adc15c8a4e801f08c4721800f05d23802007c2371cea003c76c82311c86530c76687910f1207ac0f98109034612840e782eb1dd61dac2668e68801f08d41188e43001e3a4c0fc81fd0f1207ac0f983a10f2e4cc427a4235801e53147494231801e3a4c118933104ca07ac0f981f903fa08c417a8e5d060e1e5c3c483010e163bac11b8e750f220e8476c876b0e7a3294648833b177108c611b8e7504ca089c3c8839f0f1207ac0f983a10746380407682351db2073c0d183951c5253ac13f827d1d723b943b68dd9075e01cc39f8025059a2cec59782310fbd0e56132839f0746233a11ace0101da003c74982371cea09941ca827d298a0f247148eeb093612dc1a686891d9a0b3c41b88331142208c6f8823509da3b94a6b8d591d710e5670082371cea07ac0f98dd90396067c1ca82371cea09941cf83a30b7a09fc71488cf869a0a4c59245bd9dd639d413287910f120e841d18ee50ed21cec5918b3b045e2cba1cace01046e39d46ec819f03d607cc0e5826503f20e7c0fe83a105ee39740b5830714ee2ccc19c974c859b01cc0d28433013d08de0fc81fd0f1207ac0f983a10f2e0bf417d82ef0729003e0078ee5051216f472182cd1c0208dc046800f1dca09fc714839f03d607cc1d18e750396067c1a68b31164916f616681f903fa1e240f581f307421e5c17584f585c20e5672e816b0e162462166c00f1dca09fc71482fb1cea07e40fe81eb03e60bd46df8e5c846f003c772828b1bb100ce33d863a801f003c775803305d6390a019c00f1dd600cc7148237104a20d417e8e75069a09940fc81fd03d607cc18082f71c0239740768307059508de0198e29001e3bac11a82fd1ce908d6300826504670d346f14033801e3bac0f581f3006608d4119827d0602072a11ac02704fa3762119c00f1dd60c040198e7507460e7ca758eb91c0203b413e842d0bfe3764039819f013e1f7c3f187e710de1fd44768415022a379ca6a84ed09361cbc2b08ed88067003c17e8eea801f003c2518ecd2986390c2578e0109523b64351861904ca07e43c881fd0f1207ac0f982fb0ed239d40198dd904fa071c71482f5069a39741838c808067003c2578e0109463b3417d8e750e76530c72185ad087600cc75c94ed1c525f2441094b48067003c2578e0109463b3417d8e75004e10ec39d87910c321e2435187692986390c34485ad0756099411381f903fa07ac0f983a10bfe01cc6f38e33244e487c475844705ea16c42df87e51cba3aa4a89809b060e36c40b780571579003e2d683ab073e0e8c0198e2929d63ae42ff842d04fa3764013892b00e6218c436886910de1fe447784151c92111c0078e01113617fc13282271b260e540bc8e4329863b3434380ef08fa328427a8e3911a61abc08986d1290e1cd42dd94e682f320c4113868901da234c3e182371bd1003e13282271b260e541748e430d12234c2df85b90b7a16ec7548edf2a4e36c4017800f01e605e435786b10f421cc439c93af11b500ce2d6826503f21e5c01991ed09ce3b34119843b085a10dc6ec8eb91db201fc0e380ab019e038c6d8802f04a2233cb9583f31dbe371475440338c0216b46c98265072a3804166892b006608d472142cd9c0218042d683bb0756364c13283951bb23704721868901da00cc907842d086e605c76682cd11fa37fcc0a42cd844e20c444d88d3059a0b3c6f894ad0b7e16f41aa937d2f7a4e32019c0ed0d1200a41d5822710c621b4434883111a61fe401988ef1bd20b3c2dd88bd02261abc358817506aa0814aa4581781da1a2430085ad0756099421684371d723b6403f84ff0846113c75485bf102e0d34c0ac2871ce947b607d91ed087610b421b8dd91d723b6427f84bb299a570e2ce8496a3db16b48f68264846716b4132823323db60541e3829323da47bc47295c2b02b219c47395c38c0248ac17d8e74846708d472180f308da1a2430086a30b5a0eec1d58265044e0e8c70084cf0052483c431886d10d220c446987f911de0b342dc85bd117a044c6ff86af194208cc18382050dda53ccae142358c0216b41dd83ab04ca089c17494c31b823804766802700e224ac077868710c61f0c8f788d3046a09a2c09c5990bed4f3e2b893ceb023117c816580f8d320b7ac06c4030e3205ec9cf97fd1176076c44b844a86af05d41ab580b83ee1392c04c4d32816) (ReplayFast.packedGroup 6 0x2314c17857717a6146c0a88bd68de700f422f83eb0b9a16649b683cb08c2038c06f961107f6087c7d78d11079a0ed43e08cdd19ae310c9cd8891118a2e04379881a97031e243db91eb19c64f7c93c8b4a8f8300f422f83eb0b9a165c9b6813f0796118407180df2c220fec10f8faf07de344402583cd076a1f04340879f0f121edc8f58e3527be10842af892d19da33c45a6820b1db11f0623080e301be19f4379c21f04fe18e43798265049e094c6208e3105263112379c13f043e1e748f58e35119a60d491d43fb87f611841fd821f1f5e2064688803d076a1bccb10845d07964db41f58c630b2e173425bc4b70c76511472a894a8de70fec22e8c6318ba0fec10f8d11007a0ed49b683eb1dae165c2e683cb096e18eca2287b90b0a1d3c3ce8e93077a4c3c60944b781be4a542cc813f043e003ca278e35096e511424b44b781c6037c94a8597027e087ca278e35003a1084c1a858112590fee1fd8c6307de012c1e6845f096e085c3d986f30552319476c8c548de72fc45cc955527350fee3e08397043e3ebc1f78d11007a0f341da83fb2c221a0406f80e308be0f2c9b683eb027e165c2e686f318b62e045cf8c2d180a18e43d6856b2736193c6178893113222dc62b8c23248e38d45e283a10e2e37645d94c578806149c38a939f11be2f14a1b8b1c970304fc10f82a918ea319c31c833b0bce31048f58e3527be1084636855f1656100c29491948de700f41fd96110f823ebc22f83eb0b9a4db409f86810796038c06f821f07de344402583cd076a085c3d986f305522e0419d8c4123d638d43ce81730e263b6462b980118b131060f982651d26094c6f08e65087210bc0b1828905ee3bc476286390396486a5c0c7b3042e1864634863918fa14cc99788c711e22e041cf8c4118df0dd4a4d4b81827e087c8f58e350f3a05cc637871330011bce01e96111f5e117c1f585cd26da04fc34083cb01be087c68883b5001e47ac71a879d02e61c4c3798be330022f9a379c5cd0f3a00f402583cd076a15fc46488c510fa2244c1786f3252a513c00e9835024e6052379cc0127362e6a1fdc91f001e0f3402583ef18ba31e4a9282170f664eb42f0857f118a22445d0939b180e0304464887d07f6231c93488b5115a087c688803d076a1bcc5c091eb04025084096958a970305cc0c393df03122e0461296011d651bce10f97dd003a47643798eb304022e046128173030a58065e38e070e3210bc27e5525ac9e30c263cc7b3042e0adc1548c791db3179c9d647c181c65d1c48f821707de1f0462e879f043e344401e804b079a037c231844f18c63b641f683cb2a4a58042bf55258b321e24a928201242204e4b28892d0eae5a72a92d23d2a4a1d543ac9276aa4b24b43ae828e9db31e2410f80df23d604fcba383ef0f82118c1f18c63089e247c10b8c5d0f061e7c688803d00960f341da8ed90c6e549471a93df16ea4cbcb00c8c910fa0ff4c17894b2c012dd628d85350a5a2dd276cc3cb0f12087c06f91eb027e24b471a93df0eae1d742ad828f010a3b6400e574781c61edc3c48783043e344401e83b50cfa037c22f936d07d60f2c09f91eb0b3238d49ef923d0abe139ca2784972e8e058cc1484d2ae8f04fca514c5b98b60aa45f44faf87de4cd2457cc551872448c55244b798c20aa45fc43ef87de41c401e8069068e5d1c3da803d00d260dc1f780e301be039c40c8d11076a22bc25b936d07da113c2cb8c63079618ec7d78fbaae8f60dc38382f70e1d4e3629b820b25e922bec1b83ef01be039c40c8d11007a012c1e683b509ea5d1c62e84b726da508422e86d718c6247c9c688af115221fc462982f2ba2609ca429726896f5e5409f84b702d560de2e686dd299560ce280872c87df00f422f952707de60cc1a391e69d7f10e42178ebeb06b47ac3ce8189119960ce01e8068b06314cc2968c16b05f0ef41fd582d8a121342c15cb9527362f42b08c6572c2160a617e828eb04f2e9461982b117bd181630286070f3960965e782af1731608ead089feb0430b846df581f8cce47b415d8a18ae9b5d3415c82b713e560765ee8bc906ea30d2539ca73056a346a523c2b7148d606e1c681d293f327e454e4d7796f234146bb95a11afd60663c086a0b02f09fc9ad58158e961d3c26956518eaa1d642694cd18dbe52125c6c7b50e1d182e302860b26b52d16b288b8d168a0de46684b8d86e62e32bb1d41123125d8a531c2b7056a298a8f6ca4523da2f3abb1d02d054127e64fc82b515a15d364f88a8f05762a72b20c1431bd1020e34984968103020404186168d6b1ad42d155a9823205aa538ca712d7d55be10c96eb02d529c653882b9056e2932538ca71056a3462aa4c1e902d553568ea82a494d729aca6a8c12a9cf504481654d5856a3412a61c2b905762f4aa25c2ef051d508660e8b9d05622f52987c2b11735421683084af2361420e7f784a31fed0fbe2e686dd07dd39568428e55261e41fc84a82f504ba41ca72ad085275e420c83f82f51ca94ebe1299162a10b4ebc842824f04a643f417b9170a10b420c84282f71ca94ebe98790952132097417b9072a61f093c129921fa43e4c3c8d782f722254c3e257905ea43f0bd48894fad84a63eb24a5c94b18920ab46824a3194620aac1548a469463312415a8a30a437158c2af8da989fe133a245c48b0abd))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac1da83b913a626a4201939f02f622ec45f8813112e04b4224899709ca0f3c4d349dd812608da4edc3f3132d27662ba894108c9275627789a8932b26544b441319282267c1dc91d7026226a44c7851b3019274e2a484ee932b26c415c893c92bb0ddca4d495b8c465fc24a0c663128125164c78715273226a24a0c3b5076e032c22c493b927a252402a8968927324e415a82a9127524e649c82af12c5074649b81d1128a16864ad85a112ba13bc0918c7903e226244a0495d802a0ecc1da80692cc116864ae85a1131b1b74af24989876a0edc32b84588b43256c2d083b307721b244b0d19d22c2128c8d5495f827e13924aec6390f6e1dbc3b6878d12ba0ed41db846508b207c40f48301039d257618092d892b713bc4ad89ef0a4227524adc4ef0a5a14644e94945926e25140e8494d877a45824a2c961128a14b44ac4945876645841de8958926f074400d801507660ed423086f3126e255c4ad895f292a01944a2812b00ae25344ae8f6f094a3c924aec4a1093a3c724adc95708c200641d983b5076e116c4ac80ab12b60ef41e78fd1229210cc8a1494d87660ee47908f8309563daa4a0c3b3077225041de894d12ba27744ed852108de456a4aec3bd07660edc1e795a513d925361d983b5077245248a284a1206925061d983b50772274c4e689d108de0f3c82244ef8306143a0e8c95d03a206040c1899513c225044c4894d13c626344d2863909dd26364a689e312824d64bf0898987660edc49689ce929b25040e8818313c206044ca871903e205cc1d983b5076e273c49689a5042e1ecc4a689eb0c72279cc0089d908b2198c1588988929b0dd46334941815225044d282b512e507464d281d113c65eec4a086f318d913be30c89eb139e5f84293936708b627620e8cc79129a074463a89df132a5654662898d134a13bc63487b313d131a69eb82850edd27a635186c313d2540467c49df934a143c4f089df0a36273a4efc7b30a1e278438c817b073231e44a68c75042231a40e8856713be4cbc46288b50fa64df4686878501fa1db44a08285015e02c44c4933913b131a61da83b9026604d463449df8e3205ec1cc82110ace0ed41dc878b0f1a4cbc46288b526fa34343e9812d026a13ac4ef4d0d876a0edc056845913b2100c4e74c7598f2253428789e113d6147463a8995134a0dd427792528ee3032c3b84c7598ea269267cc2c505a21f5c4c64c7593d631e44a697bb18e931e610c8123039d31d64a0850f13c213bc63a8109039e07a415793bb131131d628e83b50772540c4ef980b076a0ee428e950313be38ec4c68133042e51cc46482af107a5794bc5898889df0ce44b941d18a1e27848e781d303a20424091821b043a25344d2894113c613bc4ca8c7513d6147463c832b067a0cbc4f4898d18fb0b44beb4c79876a0ee4a8184e513bd31d6662872105da1dac3db8c6d8576279a633c3b3076e319a277c1d1043a278c28789e107660edc63684ef13d6319e28e8fcd224e44c421789ce89df31b40e8821d13c626943d9821b1282074c091894d0406471428789e118ce0edc1dc86c305f227a419e925321d213bc8734c6d83a208744f189a50f66086c4a081d3024625341018109238a143c4f083b507720dd44f58c670d461b0c4f4833d2b6a53f4634c98d1c76277a633c71902f60ed41db876f0c72273c4f39801056627643b88988903716642f7881a98cb1c549a087a10d5622d4b024c598d36124262bc6d1067a51ac6eb86f483b7076c5fc4c4f94c20ad46764c4b867e0cec56a41cd86ea5b520bfc1cd02fd2e06c0f8bfa839b344401e83b52cd201a405f96f5027e2e040e697829703504476b82a4839b4ce433191d51702073427345098f3a142443f4c478eb21d3c3ce4b8f971e158a620c8550eee50ca5c0c3a3043e0804a2780852dc128be5178c45055629120bfc03d02fe019a43fc697092d20eec128a188de71efc9a344b7973e0abc5ec43fd88b6544a0bfc03d02fe01a21fdd5a11621076e58995a117fd07661688328839b173437494ca82ff0fec0ed817f039a117462641cd839a1eac0bf81db01821bcc1fd821f1f5e012c1e683b518ba37146278b8107fa0764593887f189651ec465844f188a0f2c8f585771d8a10ac749417f839a05fc0ed80c10de60fec10f8faf00960f341da82ad18ba371422e8c732bbe3b641fe81d9041621fc6868b57119602a4a3d8577089e318c1e591eb0a2e378475f8e9287df1b4c41d41cd87de0fec3798c4102ff076c227845d01c6030437983fb043e3ebc1f7804b079a073462e8bdb2a4a3714631891f2bbe12dc1fe81d92e6221fca10817f119647ac2bb8ec5086637825c0c20b096d21ee0c49686896f1ebc2f093ac839b076c22e80e30de60fec10f83ef007a012c1e683b518ba54946e2891f2bbe4eb41fe973110fe51ec9d581cd1196145c2bb41d98da237149d683fd03b254fa0edc03d07d6173476b936d0de60fec7d783ef1032344402583cd076a2e0425b891f18ba3104aef8ed90bce076c1fe887b1122311c627939b19f1311e1568e6b188d310668c82ad18a112de2cb821f18c60f2c25b4b818de60fec1f7804b079a31745ca952517a237143e0d3c327351bce1fd83ef007a012c1e6845f08c24db41f5813f0b9a1bcc5ec8b9517ba2f345e88bcf0f564e6c44a889110fa) (q (ReplayFast.packedGroup 6 0x13bc0e584c72da513be23a89ab026226143d28215132e02bc04691df00b225a2222c1d10407186423a89ab0f4a04c44c283b3076a24dc0468897127a02bc10a91df009659844cb41d188ea26ac4ce853311f626c43d2838712aa204c0988985040613bc4d486a7118a231c44888f1279a1d1c4cf837108be262449e8997015a07c40f491c5042a07440e7808d024a477c02b894884071cbc23a820309da15644ce838712aa1a9c09484448d4f11d4ae889aa888b11d44d585330f4a204c1d983b9118e23c4afd8740840711d44d5899d0a661e941c3895510260edc1dc89a9273239442a681830f161e044d28203265e4bd44638371111623c43a086a30d561a9c4d98063011a071cadc84451a56128c145905880c70e1c4aa872f026200541d983b91246545c0e5821900c624ec79449238032167c13c828f00660bd4384420388ea26ac29987a51026080c1088949132e15dc463888b11e256ec3a3808d070e25540c183710246072a47dc6670262262a44bc3870152255223ac38712aa274c4d4899d112e154c4d288fb08b6267c201847491f70e1c4aa88970aa6267439789b12fc2188c4d2838712aa0ecc1db83b92f9a071c7fa4897933a0e1c4aa872f0de626c4bf08623070e25544e989a90a4e04c41db91970806267c22d845d1285204e1db83b90e2e2512310c53704161e949a093eb265d0e1e39783872fc218841ff846112790ffe09883ff1309188639783872fc204c44c2862108be143649e83ff855625a21c3c3870a1a18841ff845f136118864d5820b0f4a267429f8131130a0edc1dc899f265e2314463889124d223c49e693cb13524e644c78237086a2572286c3871356082c3d2899d0a7e0644397801907660edc1dc893d015624b4997855f118e4e6493489dd131d0ffe1c389ab04161e944ce853f03221cbc098898507660ed41db83b90c8a188c2be951b118e23c44cb895d131e4e642af918707e245aa1c3c131130a0edc1dc838706ee263c9cc83ff133e116c4d882b308ba24f21ffc9a9133a14fc09889850806572c9404387933a0e1c4d8845b133e26740c8801907660edc230893d0156265c049892d112e100c4d485452b3626921c3c131130a0acc49e838708ba267a1c3c131130a188c32287a30a7e0ecc1db83b9270626a49cc898f2d92248c490889911ee4e6c338899707e24592098c3b3076a0edc1dc8941070e04c41ff899f12aa26e440989b10f4623ec310898f0e2e2674bf0853f0c464e0c8e989a9271a098c4d5850d26b6265c2a295c9134a269c1de83cf2295188647d83ff026226e440989b11282267c4aa801b002a00641db83b9273218844d448fb870e04c41ff89b912aa02fc1b88377131e4e1c136829f0f1a0da416892cc902704c41c383ff12aa11844d5935704c626e4b6b933d131d18869c197f087ff0ffc1c380fd302d0ffe09889551282267c1c383ff133a0f4c4d484030a5211cc2a889a508eb26741d983b7132a265a239c3b3076a0edc49b915122ee038c4ed8f7a87a7151c40943d192620ea41d983b5076e0ee449b85510a8e26944d483bd0806450c8aa914d1fa60f4c1e8861d0c4211cc23a809501224a721ffc01b002a0064bf889ab1282118c09889550a6a082c1c383ff131e25044cf8579118a22d49cf89a91026152c4d2838f01fa1c7c2b783a30f6e4c7c848879d0baa1a8c90386cb25ba26ca1ffc0fd270d04c61c380bf2776263c1db88fb2a2a26a4098899d1282267c05489370a2e4e7c45c887d0aae26942aa821b1982012c4cb8463077a1edc98f85d507fd04c647d813126b226aa098c941133e23ec31c89b10c8626743d7813091f726e44ec97e113be26a44dc89d9136225044cf83b3076a0edc4ce8623080623ec8bc915507e2265a4efc9b913b225044e9846293b30e1c05f93bb131e086c0548cc1009625044cf83b7077211844ce89ab132e14ccae888c9118a21f445a939f135213bc728854d0f162694c1783cf2bca269a4cac3bd229d24de1d983b7125a2672287c3b7077226449cc89c28a1b0edc1dc850f0a1a07c43c691bc90270edc1dc8e8089d71c5c1bb938c870f0e1c32c899488934dbc9ec88de870f25044cf893d076e0ee44ce89d9135611244c793991352100c27588970126255410e8387030209b4a1c82e906cd13ae4a0899f132a27644d58449131e204c4ce83b9076e4e644d4840300320ecc1da80ab270a154cb7681f7134a1e2c27589a708de45341de8996912f0edc7f24813933a0ee41db93991352100c49e8813112e277c4cb489780321bcc0554813811a024c4aa821d283511264ec89ab132a112440989b9112e25543df8393249224da4efc3b3076a0edc4968fdf1fa619ec1f88fe8912f265c3df899d127a005400c83b3076a0edc0c880930156566449689a50cf6253c4a4806500ae3c2a409c44913b226ac49e8941133e26744ca8019076e1c5c37989550156081c049853f06ee27747f388050806210c70d850f135111264ec89ab127a25044cf899d07660ed41db83b9102626e42248207041a25544a489d30aa626a44d2899708060ef48a183cf12be269a409c93d133a00641d983b70aaa151c2a88955015626a44d289970126100c1de8fd28893145c4a0899f016211244aa809313ba202c3f680d912d201644cb44498a2e0e644a0899f0162) (ReplayFast.packedGroup 6 0xbac7cf8fb7094a03bc2f48ad310c6219441887c91bbe17b4bf744bf8d0e1a347fb82eb1f6d0ace00c859b05ee0bd43b9838725aa4b047d689728263167c145827d050e1f7c09882f705ea0e1c96a8973070e4b5449a85a9076a0edc1dc82532116425c843908f2132401c2ff842d0cda16dc1f88687097e34aa098c0190566204c4be866d2cbe0ffc098896290270974a4842b381c649c415947df850e09f414583b7259a4c2414881310ee611141ff87df21460e9485343ff87fe44523efc5a90cda1f5647c842d23de5eb23b9c019002a0d04034459f8baa0ea41d983b5076e0ee48a3914f22b23f542db828b04fa0a1c8b290ad224a5aac336859f26120a440988829074a1a1c87c82f722cd167e1d990ad2102094c149897d24e2258a2aad12b07e244e2287d2d5139d13be00c80150b36019c2fb85f52472263422f84ef13a20f3c4e6450d87660ed41dc918507e2467c25191ae89df167c1d983b70066104a240c5690ace1202221c7df10de36b2209cff50886453c21a8fd487af4014277914f08663f521e0c0f30782218c437889b0f86104c1eb94ac88ef1a1c358889b10de20c411580f31be20b3ca568e391c3a53948334443885a15521e9c42f1fe5025e1d986a7224900661d984431eda166c00c825f04b609448b190f921024b341a185f6803325bc1d98443076a451c2cd80191ff6025c2fb898d07a6166c1da83b300323fec2fb84431eda096c12890f921020d0c96643d392ea0f3c4b8894108be0ace49c801a812f0ed41d9850d0033006449f809712ae0acc04687730a1e05d41e98461138a006c3d9853506e64d4a1e9c4430766006449f84770ee6270c4e3846307a6272cbf0862322c91dce00c893f0766110c1db914f080626f423bc94108be261c4e382b100350ace04b8957003224fc49983b308863db41da914700620ee48ac83b7229e0ea47ea919b2a66007c21a809109ca45944e082b3080611dc4de87c31282117c3ea8987138e0ab402e42b3876e0ee428789c30a2a0acc38989cb2fc20ddc230938d1389025e00c893f12660ecc2218f6d076a451c01883b922b20edc8a783a9032202a4b2c8fd52a66030400f843300e613944de9161012e270420187df13861f0c2a68471137d00661d984431eda0edc8a78019019e03547ea80ab0ee62504b504773937a119420189d3138513be21584391fc911d63d2935088e703f49ad444389de0ecc1db84750ee624fc00d896b08e60adc15489c7130e4cf49ab80bf132209f4b2c895713760dcc221912e8ee725ac15a82ab0262261a2aac43b1fc913be1d983b5076e0ee47fd84ef07e6008c8ba917b0aaa199c33d81af24fe46142528301208d13be27780291e460bd417d8f4f1ebe1a9e1d2801a89df0edc7bc83b91f020ed41d98ffb0b3617d4333867b035e13bc93f830125723c8a2d0c5ad29dd15561da83b30a1b3fec2cd85f489df0edc1dc8f811ef25c0c7c744b585a20c8c190878b300511d61d983b905fa0bec2678387137d11ce17a82f7070e4b544df44498b5a4902222d109074a44ba221c42f08860e947de4443acea3f2a21fc3b3076e0ee48a784a323150ffe1d2913a87a31e2c3c0870a87171ed4b0a438787660ee4101d2ff22ce418c25291a280c71e2c3b4401b8036005400c97f1070e26ac101895504160ffc03189b9026226141da83b70a6a15e4462889107a226a49e6838b133d0f461c383ff00c626e42cd83b5076e1c7c15981f101fa0e3c22c84630f6e18e484886c30bee1a02101c3b507fe080c4cf83b700c626e41c5c0c101fa1162101c3b700c626e4a8a89a907fe086c1c38131130a111c221898f0e420e2c0c0843f133a118c2ab83d1279a02a484889a5112a22941014443826226141db8063137254544d483871356006c00a80192fe2146cae6443f87160604bdd43d1932e018c4dc8557134a0ef44ce4387932e110c03189b907a626a41ff899d026226141da83b708c211744d8899f0c8a02e420193cd1126224444588f3070e255429483d1089218643b9843f0ce20ef41f889a50aa245da1c3c44300c626e41e989a9133a04c44c285551c4e263cae68393070d110e1ff808d0152018c4dc83d3135226744aa8529132e018c4dc83d313520ffc4ce8131130a11744cf93cd0806224c4458443088218641de84730aa226921c3c5212d9a2692159c3b707725ea2101c49b0a2e0edc1dc86a30e9a1d8c25a8515021252f20e8c6c70edd018e098898512d2018c44b82ab1279018e1c389550406074422282b30a9a26941c686ab13660edc1dc8e510f021e2c0c193990d46018a0e8c1d107fe11d44cf845f0d4d11d64d48131130a23ec4ce43ff87fe24f2101c1d10406111623a89ab070e255428b851d13a90ace0e8861908ea26ac3d2838712aa204c0988985088a26942778937112e24f410a82b3265e26c446388f10e8a0dc42d0899689df04c44c284ef0a191a9e00d80150032256c4d844ef912e11140e8861908ea26ac3d288130e5e04c400c859f076e0ee44ce855927321a9c13c88c7051e23c41b88744888b07441c3895502622614222854d133a26a431189b109de24f422f899f11f7573c35344ef83a20e1c4aa8445133a188c4d8854d135211d44d587a5102604c44c283b7042a4cbc46288c7112223c49e68745133e0dc44c481f103d2))) (q (ReplayFast.packedGroup 6 0x7dc091816a826307cc09848398f4e20e223ac20b08e90e1e29383868b131b4c2c4438987124f1a11dc2550475277e38f96d893b713bcbb649d9868631f24ebc7b32d65275634d97f293a704ec57249d18ada5f624e7c1412fa9273636c974e93971ecc5db4385870a5d124e3c01526151a2e2b3868a938b0e6caa349c3842a477a4e0c59916c104be115812e937f08149b049bd8f564bc24ddc3f518e126e63d395d293670cf4aaf47498a661d22164c229059126c61cd942e85bb1b8c16e49ab8a763bd24d4c33727b5269e3d6959e934b05d4a4c499f8f724f224cec7bf2491265e0c1854d26c926562188f6e9327086409281ce9323126c24b498f827e5cd24c6c525125d262ebde892e90271b5c40949898a2e1bca4c3c71f0ed5261611194449307126c1e497e692fb0e4c96c4975840a49b4a2b4973802a58d2226c3cf112222a4226877b2a6d25c6a73951c92df1eac050496b8cc646224b4c1c72f45258e2c78d7892bb19d433e976e92b734ec5af852b1a69256636d85d292af005439287292f0d25561058209040e29224a7c20b0a6a024c8ef4917922e5ae24a4cc11162e2f4cad08c16928b29aca618a471439250e8f68a6317012506ba689f8927f16bc1e2493d87ea43d249dc7bb263d24e69c281f1145524de7a683f11ea524d61f983f7220d17b636b85ec926719ec7fd4931ad524e1a491c78d0ed523ee36f83268d53159c08795ae8d4b1aa435292ba91e71c841c490908deb1b4c19886f4912f1e2c3b54895a2d23f642199152907331bc977930490533ffc7f69157086a3f720e6c717042e0732409c5ed2f7a5f023efce9b226644a421591408ee704cc19b940727b51abe3d6833d2e791a9e055828e8bdb11bca8f459f81fa37fa2cdc0fd0d0116262f383352d49143e10895388a1b195c34044ef8f72253a23bc21b01523302222c64f2c4910fe19d95a0880f1fa406c43ff8706503a1dfc33d2ad10ee61bb92f8876f1a3427743b58432072c1d9c1ef02d50ea60608458870f100c94042b38dbe520a098c1f50f39025e8418fd4806b16bc34497ef107224146fd401b8dbe0c8a00ac3b3002a006c17b82fd0069006e1dc83b3002a45641db914f22ce1a1c00d9125012e09fc85684ef219a0b8401a4097802a0ecc89283b922b204c48b28e4d20760bd401ac09721f1006e1d9801522ce04c414482ef05f60b8c20390f9070e40ec866801b00330094a5d401582620edc0138015003244bc14482fd05de0bec1719191232644241c392d5209a43642d5928712e5006600a83b706e200648c982f7088a006a00cc3b5076e00548ba8131004e166c21f85af003224ac1e2919107e247a48c740198b5e005421f83b9076e462c343813110da21a43fc88ef1d0e413417a91091bea3284357918f0e761bb48c8867b2fc50056098842f006a005417a82b2802b0ea400a801904fe0a2401a83ff026210bc2cd8477294e0e1c17483bf0be911de2c483a9802a09fc144803507fe04c41d483b5077244f489a912b214e1a1c25182290c06529c43191ef11a623e42df8291261241e200cc03507fe04c421783b90a1a21a4477847700320acc08482fb1c8639d489a90eb0d0e128c6fa42b3870e143a00cc477026210bc039802707fe00d4286886d0fce026c067801905ea0bbc96282b306824b3223bc131085e01cc01383ff006a143443687e70136027c103886911de218c1da83b92fa20b342c482f505c20e1c8319055208e11dc81045898262009c43687e7059a01cc21797d10136027c103886911de218c01a83ff076a0ee4353910f2206445c2518477245114362178027294e14341e142b380e6009c1d483b5077244d4895902f20f2362c0778227269900d617e86a307fe04c40398027011a0ea41da83b905d60c041598e75226a44ac86580ef094a362c115886310da20c43e187f92fde00d408a8305259a4b9a159c30105ee0bf41ff813100e610bc2c487e710da0acca53458982625f443539028877f18e400d89d706f20dd44ac83bf132513be07984bf869a0b3c8f0928c87ff04c4013842f00e612fc27783ff002913be2d4858d0b120ea41da83b92fd2467c8c0830105d6417c86e84a5078112fe2d485af002a0ecc1da83ff2fd2392417b86a72d150ffe2cd91e8802b04c4039842f004e0ea41d983b5077200542c4858d0b5e16b48d8918323420c0417597cd21be0ffc1e04015897e13bc0988073085e009c00c80150b36019c067809b0fce21b447694a7244a199c2fa850d06020bf415944ef826201cc2178027078621b443387e711ce026c91282bb003512fe0988073085e009c1ff83c310da1f9c04d80cf0032005403343ff876a460c00c80150b360fc48d680690bee13bc00d8347071e0ffa203c5af0b564592098c1310032005491c43bf83020d9a159c2f707660ee4bf382b3012e1294353913485671a9c734413182620bdc17e8fbd0d4e3f2a098c1311fe6166c20383bf0565101e1da8fe1003200542cd80690bee17d41a387bb09de1c2c1c7878b21210efe37685f685670ecc7ea8ff70b5e0ee48418fef097e0edc7f286af1a564a2c47e89031f3e001444d886b05f60ba423f83bf1f963edc20384131b4209fc7d8413187660ed41dc85d50b3e04c4bc28fe11fde0acc7de85ed0e1a3fdc378825d130517b62db85a90602) (q (ReplayFast.packedGroup 6 0x3b742b6856f08da483465084cf1d5d1e3e21485af05ee3bba2c6c42907223b746dc94f11dde292c72344f3898613cc17b81ff03f607b40fa87951cba5d6455844f38f0e1e5438587870f2a1c1c04c858b1bba0cac214804b0f3207fc2b68571068613cc1528c5d0cf63ba421d8d211a4633544f58ad68b17379404c458780764dd2279c0990f0e1e541169337211a1c1a261c3911dba07ec2b681ed0f2a15bca5295dd0ab110a61e58e96881b16642fa43b18b7e234a11dc4a3095e3b442798e0481331e3c11d83b101321e3c3c387950e1610a4206881488531e543c7878701321c2c6da83b103f61e5448c825b064a2a3c171907c881b07ec3ca82e91b850f7634483072a1647c46fa43b18f1e07ec0f6816e847707fc0fd81ed03ea397204cc3010f1e0264771881507223b746dc8ed11c0a07b40fd8167047638f41e48ec91d2e129456c423b9b6a1e3c0ff81fb03da07d472e83911dba36e476880991dc60e4476e84c32106131c6cd878f093608ec01782551c0a205407787d884771e3c1c88edd098e130c6cd80991dc6420c6fb849b076215bc2b98e05102a537c0778ad30062044c2c6858b0b0e16b43f88ee90f8a226c3e193fd07ba11fc2068ebc81331e3c2ea8429013237dc3c785d5085202641e48e96813302641c88edd1b7236d40ff81fb03da07d472e8ed1047658ea450c3af044e01dc45049e58b5e0fcc804478f85de07d417b82f503fe07b484381cb01d227941c88edd0f321e3c0ff856d0ade09fc8de89171652157a4f2c2f705de0bd484383911dba15bc0f681f5039615b43c3878f13c9280e5218a0314ad421e3c7878705161da40ff83911dba15b42b785730abe596423250839c7a3b267648eac9bef0e4476e84c31d2d373e437889b1b9d36ae12783a51929366e6d580290046366a6d5cdf7004236aa83ec3a51cf120560ff81fb03da07d440a4ec99b6a0fcc74b4e918b2e4dda71ec5710ae65ee26aec16300d53276358859324552cf62f085e516412bee59e8b629113483c0148e3c902b39746da814f1c0914ae19d8c9c87230e441c7838d0a550e461c8851703da07d440a8afb0a5520563c787872cf10e4644483911029351eb3f8b4c8723145c0f681f507223a4228ecbff0a3a2fda4d5c01100cd20564d5856d0ade351c6ab8d630a4635221c8c5170f1e1e1c2b78573072204a43b694dd27fa0f2474b8ed1102a3af26a3cd470a5e14646ae4d479a9e14746a3450f826a143a295c9ab0ada15bc7448d631aae14ac5b54e899d122dc428e8b689d13147c29b8d5c911326ac2b788891ba7374c29897049ba72da428c8b6493573a246e985730ade26ac750c4211d79374e218842b1ba619ec1e58ea09ba710ac21987990f0e1a041e5828b1ba53a461c881ce935726ac2cb859d1bf526ae4d583cb1d223b242158ea09d2310dc2188e90935715bc2b9926f1dd210f46ee48898ada15bc4448b7716d614845bf48898ada15bca3b89ab1a9113f60bb84030882222444888b508961de427e4407841a101a0ebc6630ae60e8c0eb50598a0a60b2822c7930f0a197c32d90079fd21c2a59ecb3d169529e69518a7906ea29ea36bc6d72a3d40169cf88b5118a57427ffc37524a53fd617e97b49fdb14cc9294fe98d72168a301c2af056a2e7a221c81927c50b36301844305993f9e34485ab0e76180435888fd23de20c4005447d81de129423e49078b5e12a421b87390f9a241a7f2c6dd0e153de62958f7893bb081c29f89dc9fbf572c1c34fdd93f205a2761c0451d853f660c6872b070258227e9d4d7084e18443b64fd1819200727dbc34126a93ec610a96d49f5f09d42d1436f86de080414d932a932715340c189929f5b029c4f74f83890605442a596169c97392ca424f7982ee4c74790d5652ad1392ebad86c124f63514725447f81de11fa785c5c70b8a012400e4ef592ae1c8c0c74ef18e3e1da26c1c53d1ac5269e5c389a7166d327e6c196a7193d269e3d689a706621b4ca9e4ed98f46188ca124ed78f261e143844407816204d402b844d080d3b2e2a2858503ce0542762c39303a53afe2e38701240e5dbc30985a29d37171c2fa4c578b925c6a4c5c46f18ad17b64c585ec802b0054ab746b5802a1ad240dc01510353a1e00a941299a700546694a35802a28d2740c0152f2d1ade00a86b69cd70054bcc4e69802a5f2a391c0150e45399600a97a4830f00540c34e61802a5f4a72ac0152dc1394600a93de9c930054afa4e43802a457271cc0152ed538d600a8e609c630054b754e1d802a4e7270dc0152f0d37ee00a97889bc30054b5648f5802a23d26efc0152e51376600a97129baf0054b8a4dc5802a5b726d6c0152c1d368600a96ae9b170054afb4d79802a38d26a2c015296d344600a94969a1b0054a3c4cf9802a51ea662c015280931f600a948098eb0054a324c71802a4eaa08dc015023531be00a929e98db00549fc4c69802a4e52633c0151d952ede00a9310970300549704b61802a4912572c015256106f600a81bc94d7005493e4171802a05c2531c01524c9291e00a91da93f300548ec49ef802a477200ec0150039168e00a85a293db40b45988c3f1a8927ae09a957c91db1a6c28084988fc747f439c87e30fce23bc47686b10b2646e24f4c435087641f23e0c3cf0f81279e0768689102d278e36e91e693c3) (ReplayFast.packedGroup 6 0x166a945c1eb03fa03a24b2c19d12c94a066e183eca4fb096c1278f2ca4f70f2c7fd48038ae6200a3aec6d32f611d4e3a9875ca4db039406e8200a4cb4714214525185a20262926c3431fd21c22923d52b248b0e8c15091bd007e4782920c03f0495421e0089086a477046c0b452298b324aca1fdcbcd17de0fec5f45221979a54d45f452119fd254aa5c6c6df06862e32906c7b50f39481e1d18429054a47142e7824aa3f347e44f851fd8cb20e8c3dd8e39085147ee58996d7177d47e61978a10a3ef2f7c5508c2f23da1e7492891f1865e2ee28f6cb2317be2a8461a8c2f2c5a2ffa8f0c5730495477e5638ce119ba338ca0c8cd89a033404673851b1a0547762558ddca3b7377425791a489fb14a427e51d998e205a28ebc7250b45474e9e786e50b45473e0ef894ea23b12bc7fb50058a6640127d1c17526a53c067d18f0107ee3e6a880c69720a71a2c959475d8eba10a2815d67320a53e967cd8fa5085a3e72813ce2d0ac540968129027095612b48805027a1f612bc88e5025a04a409c254902aa09312bc2569160a07f315c1f54f1f9e3e40fc79383f320913c7e8e783f707e23c7a8e7cf1d07ea40d28e2c6e70dc6168a8dfc9f904011ade330865d0d6e54aa3adc6110851134634584d08ea31d443ad8428a373192c89251a1ac863fea8cfc25f1d8d465e0f481f71d5e059a8c3ca63220d4616690830289c33d2487183f321c9011602284e0a30748f410051818432072a3c4c7890f361a0285bc02113752bf657e81149e733ce485b83f7215945ee0078200a26744cc7c651799c721c228bbcff32c663f528aed6f121d5455e8cd9516a2ab441c3c58b8c914303b445051538dbe1c228a6c1f103d238d40e5514b860a542a8a2c7b71bae1a02899c14f20c144c611682650d320c7430285a2a20f1b0c87ac7b50ed1425e66a95351a45423e1258e51211b291c100508780263952841c1f1039f07a40e7507d8f161e043845069838a06ec100505ba67211a26cfc3f51b3d052e0a58200a0af08648f550439c7215ba81cc75512493b1e2d48ec6a01305940af8926849b15cc1264f7b9c72479a77bce5104013bd60f881f7020d327e64f8d0a949327e49104a3394660aa45244eef8dba579a774c6b703e93b8e15b8e8b855a314a5cec2af173928b65168a430552285a04ec19f004a3a2c04e4edda6f213d4768c5c30bed3b2600980110bde3bd2761c4f50bee170cae243958c020e5275fc7230a253a5e2fb977f0f2a0e7c13c4dcf873e255c214490981de06840128dcf2a1122ce6bc81fa9153061400e484190fa2042270c4e127e5192e7af83f32255191e0ae8161124e3a5c05581b30b19177ea0e9278869f05040834311845e0cd48fd40f18da21eb49d48e3d27220cc409b864b0c8e22cc454884110be2424188968128a21be434480f1069e177c40b4ebd874204f41004de38422016c6f14eaf8232271a756ce6528c53a8620c87272f56116274bc92718e202aa744c7b9274139e6b83816e9c97137428085031c8f10a46e196209c7b15ac1cd81372a0a4e42718c221027e05aa70cc9c7054d3816021803f040137de25c969088fb1a1c23e405f806209841fa814f0042017a6fac5af2649379625788bd250a24fa6eecddd1bca416c25490389bcb127424f90429bbb415c83446918e2e0ddca0a436f8d920dbc34786910cee19fc214436fad1a1b2204cc09906dd370e04c8ec29b7302649fa4db581323afa62bc09918ad366e04c8e4a92bb02644ae460581321812284c0990a1121fe04c887e988f02646234015813200526c8c0992b09348604c980e99430264bfc4c6d81325bf25c1c0992ef129ae04c969e94af026471849278132591234bc0990d2d249604c976e902b0264b2a4803813246fa3ecc09926851e7604c978c8f330264908479581324f12388c0990e210b1e04c82c68d33026434c478f813247da3c3c099286d1a2e04c944e8d070264636458d81324aaa2c5c099124d15ce04c92bc837b02640de4571813249ea2b7c09914d515b604c920689e7026492644c3813247e2214c0990f39080604c8200872305d438b8924860f08241b993e725f508ee10c8ef702d507fe7bd8f6908723c320fdc0990d2e54b20face390e1507b604c8ec307d506765c18e88813704d4401409988520e4476e83071dde08ec2148099060e3bbc2d7858b1bba009c0ce81ed1d7a01cc21794a710da1f9c04d84c3019e01aa0f6c573013207d40ff81fb03da13cc72e856f08460d1caa5419d833a10a41dd85730ae202649b68ead0d063b8c2c58ddd004e15bc2fc977f0cce19ec2b68ee889e70c1c7778429033a162c6ee8027077615cc2b8809926da3ab43418ee30f0e1e542b7832b0e1617e4c09977f0cce19ec77484f30adb49fc75044f3885215c42b7849b094612447684307aa1e042404c858b1bba07fc0fd81ed03ea1e5417b8e5d02d601a4a2f82eb05fa551470c8e471cf2072c18383a5033e2cca0cec4f30ada07b40fd819d021205ac0fa81ff1cba02640fd879528be16320cec58b1bba07d40ff81fb03da39743ca819d25d216361938baa8adb15b417a8e048adb10a40148099009615b42b78d910f1e0bdc77784af127e218c436886910621fe447787991da253c42c68e470d121a2ca858d2b237634d23ccc429095e00a408483bb0722)))) (q (q (ReplayFast.packedGroup 6 0x1840af8af9051e0bdc80287912aa21c6c38e933701be168c97e918295f30e3c21f44858c720d241c786c30b36390c802443f890a2be405289f9087e237610f88dc890b121421fc0e3087e4cdc97e8af902be0184a6182ef043e19ec06f828f0bee48f48bd5353810a09e2629cca9169a0ddc6794c3d987a2bec6298377194d4bdea9a93531695476eb3e949aa34b087c9c59533017602f491d4cd7833a15d466b83faa2ff46948ed92f71bb9335e61e8cd69a3f15d4a1e94d6890f1a2c634443f95f210fc10f848711670294372c2f51fb9121e21f8485a96e2be221fc0df01c6117c57c816302be087c2ba843f29161e246bc820119f2157c0ce8485079653c2242c16302be0f2424284e72a821a2c2cc8496890b4db4636917f2352469c82e91611fe2467421d83f1094a347a21fc0df01c6117c57c815f0aea18d433e8675079610fc45984851bf61b940a884e70842121c686887b119a04c413f808a9167058c0af936d2a0222cc3cb94a10ba61afc6fd48b3843e35e410088b319f2157c265550182c6057c10f84d3099e22cc3cb94a10ba637ec24491d3871a23d221fcaf9079619d433e863501be038c22f816302be530c21f91d309ce003ca7ec21f1af253ba8e9c21f0aea4db40078d79040222cc210855919f20f5c0ce917f1a7e4f3c101443f95f20f2c33a867d0c6a037c071845f02c6057ca61821f0aea0cac3c5879723a635e410093cf116610842ac8cf904060f5c21f54f185ee134aa61c34715f14d369a684d2a96f087ca1b549b990e31146748cd52a5233928ecc21f01525964a9980bb017a476257ccaf906914fce2b18501099d2be63dd949b10362be49c6845f0656199c0679663296e1c0c33b800f0ae2230c39193f3033a46a48c691ab1f1215e42ff85ab11921ffca7894c30c564d5c475827d0fca0bd47f896651cad53c621683cb22c153be345887ea9bf1eec90854d7a9ae5f1aa6ec373150d526e31a8e390cf61eeca4d54d78a5e14c45b84b2f8a6652f429a8b2f05522c8aa61c57503b622bc6438cd522462b229e4d3c919a952f6299853516b54e36724965895f31eec071954b296e17bc37f86770cf64cdc8eb92fd05de0a3c13c861315e7003c2b84adf871a0a3c17a82792a2e184c0984aab95e62b7c57c8aab2a522af253ed2f5271a084453e52f38f4a4bccae854b78f7652dc908d2110d0152de3dd8635294f38e4a4dc2f70e0d22be3d98217265e232415487ff115d30f69298afb055230f2a4bc3cb2d1552561629456a9231c8c5c08428857f0a4c15f5481810e24b2a3dc0e701be0802a3cd1d3085151de7218570a8cb1eec40d544f8f6e1db2a1bc2f52e6d50ce3498106a85f1964bae4e3f9c7238faa14ce3925621d2c2145425810e108aa10ce0504914a8e0c192a2a83b14042ac541b801e15b29cbc205272d4a8e0f9813103024a8a0acc13502b211343fd4d979b2e488a732c78b1cc9506608c801ca82b1a2c24b52118ca6195490852eb8b5a4bac3155413845a091ca07c2650ae54fe677f93f8a80b315c94053f9903251d41f34443888636fa56ed15d17da338456e833921d54e7e9cf8ac706762b72484d02f226e44d47e5912f094224229fac1ef0116291a9cec51b0a6a2c6a24ac5332739062e24a82028313062c0c4872ca7e711842af4d0f830e5e9a67ecbdf06663242629cce319fa3244687952918a54fae54d8bd9065e2eca9f3cbd3065e2ec29efc4c30255052e2c6814aa7b70b44af04dd39ff64d425bacb751ba530165d98b9f183654a460253d9a7b22c4c2968b16a7b314c4b1f53d7984614a458e53cf924a1b229cec53f163931565f0939d18a92e0e5c197810b45482637285d29927196490441db83b62f3a21fcd4f1292339c5b28d4d087e352256bcd2715ae348c8dd8c92a79331541548be0a78f2c845858331161d4b969728326a78b130c34584cea787291c4fc8348a75b166436453ab8c2e38e29d0c33f06722d629cfc33f067233829cec22f19254e6671c8e1b124a1c2a9cac9f9003a130c0b55077806200bc83b4b0196022b3a8e4c34326813f268e48fc8a6fb206ca4586810e12194c7f45377975a2fc45cc952917e90526374814930420c9a8e4c43523914dbe1d081490dd208041b28428a6cf36fcbc193e2a6cb049c1e4536197722f7c1988c34a6ab0b8c1778324a6a32eac5e68be117de3fb45f4534d91da133a375c5c30dd54d0e10f8d8a950f29e454350058f6e1da266dd5f9259d335e66b8ce319ba3354653900519b54d06a4591e68d6b1ad4a95532b9932354c63095291a85256e0ce895aa64b5b045aa531d867e0cdc5084feba38a0c92400c13310023faa988c1f72a914c3e0fb831905494c2e4ff805716214c26513805717d94be6a1491fe911312bc44444dd89ba10a2978c6170b451226244855ea4bf1e5492f52efa5d251d2970cbc50e2e30ba96ec00f08514b663d486f8a5ab01fc22c52cd924a1a5c2674fe18f7a4d2a788cf112dbe3f82962c42b23214af636e838aa5771e4c3c2870aa5731714bc051d7873e10a427991d69ccb185c73252ab801e07b2070c78b2555036e06d80e119f2028c8df4a9195222fa45888e8517c94ac671c8706a557185c8e250db93de08021eed093234e0f7486d52a38c0a1cb294fc7b70d0149960079264a51b1a5c959459b8f6e) (q (ReplayFast.packedGroup 6 0x512447a4b2b8312117ca9386770cfe0a241e582fb05fa09ec1c68371087e2cac62ac70b07a21b7471c86172436134c81297c71a7e4412595c289087e0f2caf64ad78f761c2a33cc98f15251346c088fba859b17bc33c863504e738e48034189887e033c0c4933d04e602a405280e315ae2cac166845f2aa209f41e592a506da0da4937818518d200ac268891905d2377a268c55f18aa13440ce911b22163d4488c90fb0b4a0fdcb264d23993e22be88a9109079610b487c42cd851609ce21f82cd15ae09cc8cd955103120dac147934108be40b41e59533267a4e3417492ed12323eec0ed8c5526c64e4c28b949b115e348a166c27308be54cc8cd8189073e10fc33a867d051209fc1e592a506da0d9c9fe938d05d60ba416b907d25da24642af82cc98ab157c6948c55033a34ec9924c559ea2097c88c42cd89a621fc8758f4f1f7a44248519111221e007c166427383120e7c21f827318aa554407380df268224640308c6b272931561cf843f051209fc37292a51232117c07380df27fa21ec6b0427383124cf41cf843f18aa117c1e58ad7051e09cc8168fbb2792037c0738d6100d200f4a4b4c55a67a0e7c21f828904fe4a9422f80e701be0f2c9fe887b293e358462a80689ac301849ca4ad787020622372c6351ef506263728189014a2cac21f80e515ae378448c4cfd96b20cd45994ad783122b5ca45845f0dca02940548b2b087e0a1c13e83cb26ae33f48ea8d610e86374a6b0cd291686518ca4b8c3c9a5343bc12f8f4895af0a2c0c446e581c6062215fd5350dc90626595843f057e06241eed739123106260c482bf271a2cac21f83cb2e4257b464f42bf887e2cac15f891900c2062406f80e70f124e541ee949f04de0a8a1eec18901be039c21f8b2b057e24643c48061272a474c5d58c852916117c1e58ad726da3bf49b08495082640b4043828f0f320bf417186fb243645b482483dc95af04fc8f58b8f290123d68ed8d22857f062406f80e700961e2422f8b2b087e0afca4f91d5192600ec9ab827104de5dec1e58fbb272a525c56b42bf9656062415f843f079657b4baf81da857f012c22f843f071a23d414783cb00d240b47dd803d2d162b5a0c4c289031254cc9c682be99fb5c3c3a1935121de3d241fb90e2857f2cac21f923f12325c843a190ea83130a2413f8b2b26ae33f4a4f8635087e199c0678d291232087c4e9845f001e19f406f939503123bf43a190a720f20afc895418987d2544c81f91eb0b320622694cb2b051209fc9ab8cfd293e10fc6b04c3d95f630f429a85371a51269e09f89a727b9314eb3e8c529ac341cc875911304a61d0a67ed49f0c6a10fc47a845f07962464aa58069084a315601e9073221243e47de968b085e31524d3c79717051d0e4d38742995f2eec5d383311791327e64281da965710fc5959340993333f456a4c95867253745624c61a3e22a82595c635087e3dea4d3cc9506f20dcc5e54743964632bc5874489966e2dcc3a18b2b09122df2188d325134e08246bd8c9f1ac632645fc8c611ac21b443d38310934f2cdc58e8b2b045e269a6bdc53b0a7e35ea633cc671cdf316cab482090a7e4fa26e5c2d706cd34ee62d837918ce30ba63bc2d906d110ce1ba8c7683ff10cc0ff4adb9a762b6c6968cdd2c3e2d7a691d32b1a4531de3d393b298cf0aa463b4c5b96560aa458e48b3a25e44ec21691248e872cac05c8b728913193c9d444858f4e1d0c487443f88c210fc3db86391166121410f8489015202940718fdd13f239e40938adf8ede3bc42ad4489887e18e424488b329ae121410f94b7051e4cdc030815f01be0bdc97e85f7165248f43c8820091670e3c21f4489a30610fe244821f087e206e45994b689a32fe46178b1d10362f6221fc4d1091210fc17780e302c6057c2308adf07960bdc1a3977f30262e0433f80df001e316a372c2a918c11346244821f09a2029407186e490370de43ef44d18912087c230843f08be0bbc56f8c670f120a3c1e5902d286e087c030815f02c6037c17b82011af202142af8d0d09a2206a633c489043e50dc33a8489087e0bbc56f846102be0f2c007816301be19f431a82f718b735e42af8061043e0804687927729fa080c5bb8d031af635241bc967695bf087c8ec8c6702c64b4a40dc92d0d16540a3c3cc5b19b91226230843f06921e1c0548dcb0dfe1c0c1e5881b08be39bc13e82f50cee17bc3dd8dcf16864fdc73d8adf0ac6157c26793f30912185c70d4e7ba7ee230c90d842909a639ec6bd8b770a7e3522741cec924d939be14387869b970d243dd921110370a2c3c3c3490f76118421f94a708be206ca8086ff0e060bbc14782f50f0e4a2c9c68677079640b42b88dcf0e462d0c2af93f715bf1f7c2698d488f0f529c177950105ea0a3c1a487030dfe1eec230843f266e0f2c751954b00d24bf463e80390f0e19dc6e794eb0f76199c6e78b4304f24fdc30984291b963a4c741950d1cdd1e1e1a486ff0f76086c3c3965b15bd540e1018d48aa030d24a6f94a78cf618d41a487bb294d336e66d94eaa98727bc2734cbb86e632ea8edd1db2a6a526a268c187003a157c26852f197024bc257ccd1f24a523761088ac8887f10fc57c94c3014a12144fc88dca9e34ba497e54d79c861c0c84854c395f210fca5b8484a30718e42cd4af981c610fc31c8485043e) (ReplayFast.packedGroup 6 0x4ba4bbf8af1a38a0c9a33cc2e115225dfc18b80cf0cce0f2caa584250cf12a46170831701ce2a442cd82d1271a0f2c171828f205a104c5758aab091234a2555caeb03b5092600882489523517c073831705c2522caa58e1c928f30545e9833d152d19e62098aeb02610c5e14580e7062e087c09e8635238a18e41d0952106820b4c1688dfb17024de4121867d08521cb44a38d0d26850c5e31a83170cf63dec18b80e70c6a471431c83a105120b541688dfb170219f4214872d155654cc9c683270ba20ba41e582eb27e63fec33c8add15222d0c570cd1f11d92aae073945f24952aa611f91fe954b0cec19c8aa894fb0cec19c8af092af2c0419c833f1a2923d65ec8c2d067a2a6a476cf8904be469a457cf6104be44fa18bc0e7062a0c5c31a91c525c91f7e9798a7c8f23158c2af8503099d19e6a99919b05d2134c2679517020a2e3c476443fa1763e3c8d791672e5642621f7c7a127610f762098ffb212d0c4690e862882630fbc91b911481cf10fc07383dd1232087c18881310c72039c1ee8c85071e2dd22efcc152ac62f4a117c38f220d039e11785df29e208bc95486790bbe039c05281310c72117c21f977f24c617dc2e285c328c622bc2459377279119e607180e68bbf04c431c80e7045e17bc143918681cf08bc2ef94f1045e039c2ef81310c7210fc1e588f48bbf039c1178677251604c4721856d1651039e117933725fa04c431c87b708be549c1e5843f0cce033c1ee98132efe19dc07380df1da21c4400784290e3e10847dd93c90bbe4f746b081fb26ee005c16f8639071e0a3c04287990606260c3638ce70552317a2efcfbb2a9609e488a90a107dd0f7611781310f6e390c33b92dd026208bc72186fd165108be8c18131826208bc0c4c27d26ad04c60c4843f0262246410f822f062302940718de083130c44098822f0152062421f85df07b9192e216910a8bbf0624954822f087e038c245d07304a23d3a1eec45f2efe498c691419d9a1e0802098c22f015206242f7813107464bf43c897730c623a0c8fe41318bbe08bc07281890cee2a940ce87bb07ba117c1e585ef014a02a421f8de115624fac245864b12ae1bf48eb8743001e04c42b686790e46157c3ef495784fa255a325cb890bde1eec046902d24de230c952874323ee506c3d284010f761c2ca5586dd02624ddc24a932f118e222c325844092af1eec38583d127551ca619c8a791929177e0c4819d154a4aa493e41318bde1eecbdc8e8d03da1b74764813089170a1c117419d87ba117c0c4822f014a02a421f8aa5050e09f40728677255217bc3dd8de104e606742ef874312ae0db495294250c2d06765708aab0c2e1ca43918b430abe06742454aab95c249bc46192a515562ec45cc93c89763016c7a74aab968629e45768bb115552e665a18afb187a14d45d84ae19e92094483745df8bbe22bc0ed45df88022b845cc8bf917fe2fc42ef8b1295c34aa420088c31bc247dc24a8ae117623014772953517292ec636e89ef171e398c2144ae1972e2fa45f185df16212a96071822e8913314c5a143dd831218d421f8272845f0f2c21f822f031212241ee94f1031208bc244867b087e23d62fb85c52bda43e47a7910307e64f22268d1fb17fd122e7a8825120e91226117843f2e72134455881890cf619dc33f928b27321e4495485ef08be54cc8cd938d09120a3c66d83cb04ee184c21486dd2f7259ac00e848b125a23d2244c3cb04f62ac417e82fb0e160f4436e86172f72486c2698f11091223d6a4d867906722a92244c6fb288250f40d0848889a310fc0c4822f0cee19fc945939909a21e46138935689a310fc0c4822f0cf619dc33f928b273217ec2f7919b0cce033c3c8828f19b60f2c26883ee8f230f2c0c4822f0cf64e3421f86770cfe117c13d837105fa0bec38586dd2f7257b462a422f95c208bc18883cb051e1e4422f902d10f7104c6424791831219fc21f8189266e4bf41178311051e0f2c57084d10bee171422f902d0b86039c06f8bb127ba474c3c8887b11e91e4674b87911ac12ec6bbf954b00d23a5c13c803906ca3972571d3e7152d2b860c4822f06220a3c21f933725fa039c571845f2a4e09cc13b8bb1279219e49218ae1279201a455280392e692ec6117831116eb0a3c22f902d0796104a595ce5727a64892571c43f0796134422f902d0cce033c13985fb07dd2b8668689f92b510fbe87c8fbd222a44242d680270c564f4c72b42738bde1eec13943118cf60622117c189087e0fbc1178919043e117ca93828907964cdc97e867f0cee5dfc1c68c8512320dc42ea827b05fa0bec2fb89a702d6170c0fc8dc50852486c2109059288250f41884ab395920cb45594aa595c62b845599529154919e65d68bcf26ee0cbc33c422f887e062499b92fd045e4f243dd845f07de0bf438586dd26ee526c19682a9187108be0c482fb05fa09ec1c682890f76117c1f783cb266e4bf421f870b07a252ac3c986dd0db238e430b80e701be486c269822f1ac2005c20f92b3040651046808b751aea316a117c4d31d462ac49598203045e30346008bb12a522e6a117cab51a0652f46448c49045e424a55ac339065a2ad21f7c18905120f2c99b92fd087e0e341c0845f2a4e2cac2fb85c32bda4f2417d82fd06e2327c69d84d3204a353462f8d4907de325a69dc5630abe))) (q (ReplayFast.packedGroup 6 0x2c42833c5970be941662fc8ea115d65a2a812d02d26b5401e17588f49db3552c7518ed89e230adc6a54e6385ee398a74bd16320be12bc8d74e6399563c44035945f1d2e589c731494b92965c9a7d1cd2f17ca0d9615b8cd884f309e41cf842906ca51ea7a8ce5b2f5e53aa788c069007201ac7518c7d28be32ac1a497ff1af6318a596cb2d16ad3bf624e91a2975f0ac45c8832f15112a5654a8baf065e2f42644cc8917bd3b6672a8c629da30dd45e24ea197c2349666a82b71a493a5e631952b1bfd32261588ba495c753fc2fa4ab595c62ad4644833315993a0e26784d30932152c31d4e7b97822f4c1ba8c169cf32f4c60b8379162d39be1bc8ca69cc737fc6314e5d8d723b5a72bc1012e7d357e6af82b719d938fe07e96b69c171ed4a144b7b8c6e38fa5a0cb4116f60dd45a84de583d6072a6efd1f329612e2ea5f9446967b2cf45c585e7163d374e77e975e9ba353041814dcf963e30cc61584eb178d35ee63782a49a4f2f8469385e31a49182e305935b01fa18ea6bacea3148e517c8be8e549ac70cf46184d61a73e5d2a6a6d42d198935262f285e117b92cb675982a9165934fe75982ad164d34ee8b884ad22d10766168836b0f160762691c537160d343ea50803b293e02fc1514d0b847e168a680d1c51c3933e6523832099ef2db46b3837919dd336e26984cf0a8a126266bcb6f1ce2178c6be418b8936062a655c0e700d50f4e8c783d322c52f8e34c8be28fa323e43e894c891431b8c3738dfb291508e611c914f207643348569081004a228211cc3ab085e009c82690b521164364038829301da08e2650d3af21011f7e3ef91ec993f079c0e54c978f76373a4c5c7ad1315295e10c8a56992b00a46f24c778a4e3b6237ac7ad0de9301629f8c0498cf12bcb9249c18b3a2702392c72518ed196e32d8ea098cb1eac5574c5f8c66168a62dc22d281d1aa610286a88473089c11c48278046209a62ac7a928d1314e1d18ca09887039caa747d58b5a1f5261ec52518c930e608191e2981b0ddc8334c0586ee50222f5c2590bd52f8e6fd8b810ba52e6668f8d7b16ed28be517883a96a70abc5874aed95da52f429a853306722c8a597c33f14992c0690b823f2bc52be609480aa9567445488b90eb21863f9c8514a7f84324b4c5244a31814e0072516d015095e42ea4add16122ce12b481d4957a24a42b48b391651fce4332476c4cf0606530495294588f23080c268452b8a56322419a8d068f0f292405546799d5e4c42268ca3109a1166e26784d30a9a1262268cbd3143a0abc5cd4489972e2f341578a1688c328b415582b51885117e0738659210e019a1fdc4d117f10f7615a8cd4862f1a54a19418997ae2e545dd95cd17a1039e23080e68203490c55940e781ce0c5c0a2814118d2039c18b8189028a040498380692a650c5e0c480e702020afe1a197d683130c5c07383a1031204f45cc4189862e0a2c0738317014a291c08081890cf2166a0c4c31701ce0e840528b01148e49b422f83dd0202062422193f9057e0614634965304fa0da49749550857f04040738189062e0afc1d080a5148e49b405483dd0e862d0c33c948b11ea0cac2448b2f11da0f2c17b82f50f210afe0c4831701ce0e840528b01148e49b40b9845f07ba02a4046810108863d7c89d8b53057e3f64a12855f225e44dc4ad8a7f0862016c55542bf97120fec4ab8787057e2be25a9c32b064a19e4a45418983120c5a580c287062d2b86679853716990fee1fd81da857f319c15f4957aa6a255c56dd6490f4a34724abd535171215fc46488c5115a22444ab8b2f15da4f246728cf12b1a33a24abd5351c164bdc5808b5316b22c9c32791c291eb291c192477592ae23d21fdcae123d90f7607183178202039c5f19533062e0f7431a83411fd50c5e5f1845f2a66466c18b810101ce0e841ee86390c6a19d433e8feb06560bd41e5828904fe47148ab935706ce0ca4214978305ee3fec56d83fb0eea4f2466b8b2f27e623b257ccd0b17b234545678cf700b648c256dcffb15b64b3426993f30e592b6e56d8af923bd15ce2b9942087bb2f8c1e5845f01ce54cc080831729160ca4bc18325065655448cd859b271a0bbc147836b205a104c24483dc97c72f8c602863501ce04048e295e0980b2f8c07383170202522caf04be3862e0404073954b00d2517c523954528ea522c3718dfa96eb1f0c43183c4862f040407383172a6619e697785f6862f039c18b94f10b0e3b0a18bd77f0202039c03491c52a8904065ba83170cf2039c1d086df015203740528a4701ca08040808c6923922ec63dd86771d9210a25bac0e70cf20c5c8e480e70cf21b7c3dd8317074219dc21486991c36184c56ec2e3051d221e6e886288cf30c5c073867916ea522c168821f15ba038c174888695bb087c56e938b017a02ec1708d8a95bb04f41d08add26aa0a3a5ccd26d01c60d049444b758cf2039c5a7d2e91d852b7606f947b1af2021467c972c894312848ee915e8cf3117c0738679014a291c56e80e305a631f478585f69603494c5a78fa319552b8624a8ae124a62eecb478b0e95c32c745ec8bc502ea39ba56ec2e101ce19e40528a4701520c5c1d080e3291649b419381012f0631a411e859b05a20ba414383cb05d63fec3c88add0f0e134c570874295230cf4587467981ce0b8454886792a66) (q (ReplayFast.packedGroup 6 0x2be44764ac5893617ec13e827b04ea18542098ac50e863d7c892913b00463832795c4131cad25363dd80e704e6194c51a800f28ca1b14361856d0e46006c55888e327d62ad4297883b0ab225326c9c24f04b63caa62cc0d728ca1eec333924b045a099433b92251b6a24942b68a4f1c361c8c30886c51b260f242fd8c59245e440c7a79115221243e41f9842d25d60c04bf352258f760f44385879d1c724894123524b81ae51941398a351e9e445440f80e720e6094424487bb0cce0fcc881924b0e161b741f3844f107610b4884524b801e1bf48f9875b21463b943ea910880371b7c00d82eb0e15035ec09977f01ae24649748b81238a49f4a1f89cf06460ba4175867f24ca0f2c92552ef874a46e2976d24305ce0cf402b8b95015e55b2173ca8f055e2a22172c2e505ce492a06bc5d501ce3d3c2fb92e90b8a41cc88180d707e6207e1e590f881af09445f68a1717d22f3406b82af1096207a951c11d0379492e0c5934d128d490e5ee923f855e2e8a91ec07f04ee185a098d02d04fa3ef4af680d50261484632c942d242148de0238e1c862316b418883c4a44b09c4527521198ea005c66251fb8cb23a1a6e8d2e91db926c605789b09b232ac436f95fc9a3b0f9cb7f8eee958b04a46e884ce950f29e45438ad506e62b125a3cb471a3932665929425084600446c84abd8a8a2332471cc99157a238a8fbc4cf19b656c40fd46138c261cb2796d7831e5947ce3078fe8a3b71eec8ed51f183d607e40b751ed8f7605b409f92670dba37a47f281eb0d265244a1a51e381ce11928efc78b0db24bc28eec1e926053ae675c8a26a3b74c1c36f82ed0e1547662e29280a3a709747c551c981924dd284ac6dd2bf941e63ca85a29e5b50fc1f38eff0b9a0c9a130d70f04af095c1308f2c84ab3d7c12a907884af095c12a8f8a84c3098412a9094a3470ef44ad518d885a46328cec9f1144e0cf450a4a4f8b8e293a8c1d1c5064545feb0e92a8a2fb1a1ca8c460f8c1e184c2b65119a20e1e2c1c54e059c0a4dd2272d20b23aa138c27285cf0c6142d63a18b452232178c68ed0b519660ddc68e5179aaf622a41b3515f8d864b0c117512ba076415424e905c99c333842f18cde9993331c679837316e12d066648b411a120ddc656436586ca34ba5decbef179a0dd45de51198e862d142f18b46890b1aac2424cc996820de41b98cc8a21712948ce4e0b9d66172470550efa546072a845d08b1fae068c7cd50b5968e2d62845c1a5033e40f227cc17709f1327e0f78c9e805700ac071806a9ac7134c6b184cea0d7182472c502b865623ec55a44c3801e130a7d5c6c509a53e960e181b9040103863c980e09cbb00a49914aa7ae92397455382a915a13ade13e935a9d471c8c2144ddd8caa174a250d17f1bba12b42504e838f7a5fd272ec2b72e45346668c90ee9c7f3e948158435087640da210c75b0841343e687951c9b53133c269980909fe53d26bacc552a85349e693970917f617845fe4d638a06126205bc55f016d34ee3ad84268b97172c705460d8c1a18442b897e48e131ed43844caba57657fa5c5d06b1d6e34ea5c1cda909a51d6e306875a8fc712b43f1449389fe124a202c4050f851d863b0863a96f709b4a8e4add843650e24e6c79d23c125c64e68c6f1c150d8607c96ee80570f2c0154279a6be2e0a015ccab00d6552c7518b7b00d2517c63e803912e22b740158b8b20ce589c71c83610f7a09e4c14948286c301ac6b1817f005632ac5c5962716f625c4aa58ea328be31f456e8069007223ec231845906c20e3c6ba4361851e53b4845836128f535d648f838d05fa0bec596921b0a6a51025c5c02b16f625c4a2f817f1ac655344ac870d05fa1ae414792cf082508e6336955a805732ac5bd806b12e2552c751945f18fa2b74034802b02fe358c85a827f18ba2e2ca5f870d05d60c04362894b077a374cbc2914722c616dc11c4b8b8d861ed431b917895bb3954b138e5c92e301a401c8ea300d631f4a2f8b7b2a96358c655897117162b7448c95ec95bb05fc0a48add2fda0c84ab8845905d20bac88c8462971725c465585f900d200e4751806b28be2dec0bf954b18ba3a0c71f8c7d0292340419095710c6e0ba41758b8a92e3517c5bd954b00d6358c6ba89712a3a246413f8fba97272eec1588b929d072464b454b7ba8be0b841778b7b2a96358ca25908b082535264f48faa96f705fc751954b00d632ac6a482f705ea01a413f8c7d007238fc305912b0c6e2dec2fa8ead0b323a0c885512b82fe18ec2ce973517153526655806b04fe182c71f806900723a8c63e945f05c20bd417b817f069236fcbff947515ca2e2a68cc5e71a9234625c5cb8b2233336c885d2b3220b080c4a550ef9a922f6a75bd06b1d6e12ac8da50d9a31e10bc8b150b5a0ce425c31d50a1889e538ca8946058c0a18ea56ecd010642185456e4abd86720cb455e4baf975e556a84bc6c321271ed40fa508baec63d42759c9cd15c934fe31b91c521012cb65968d3f056e3aca840c0fd188d41d69598202a0b3462464084289e23153c0e94c619e22339a471cc6119310d861b088e305bd342e1388d0a9db30e3c8aa4e638dbe31d272ece551cba35ea6b1c3cb1cc52c165828a9d1ac62f6a582d55d1609398e7318cab1db2589caa6817f20b13b666558ed8a0df2fbc5de8be90d22) (ReplayFast.packedGroup 6 0x19f4214871305ca1f7c17490ee8fbf2bac3ba8aed0e861f7a68ec07925a932f664c80d51e4612bc7c74c99a23a3e7a5cbcbbd09162ef4b8780e7142e1194a088b97055e2f325dec67b00352e765118a1514523ffc5094b918516006a597c1c70155258e50a95351445253650a8a23304628a249ec3f322050f9606483e491db28544ff8379145120a687e893d1e95192e90e83c28ae707dc9fa44898d322494181441f8b5217aa06bc0d7083e10e421d911a883f3f0c21b8fbe85cf107c17384370c95107e87f911b0856443212bc3c312c63b1a00dc01b04ae08b4132948b2aa215cc94484890ae647740b692890036522c8f3955104ae039c476931f26761edc1378829083e48bc7fd9211175515ce00d948b2aa2095c073857313a223b640c883b9ff611822b9c01b2916479c12b8573263e1edc4149211123120a6b9091131e9e43e41fb922106e24ef45de457390323fec073846089131efc11089d10ae5107e116826509ca4f7482b804723aa2cec08d9389272632e212bc01b01ce522caa8878923ce1224944816d23ba4de48ff841f2c322eac09382571ff63ae49e383cd24860cc441487bf0442514ca02482981ce13447548c650a622314448982b0cae1a0451787b7077a158c8b04331855e0cc45c8448ba2263d3c1fb90f88913006ca4591e70912116c245872792323584279cf2d1ff5122e00d948b2aa212244e880e722263d3c87c83f708c1122600d948b23ce039c20f8257123250fc19381f723fe46743ba8d611ff64bb477f844f011a104c41d441f8036039c33391131e9e445483990f90b4a0fdc2f5829108c10fae50a9253144507462a881d085cf43ec21890f68263249c05540d7a1fe43ec21e8fb880370f2c24585ef11da04c424580d70f7e0fac00d85852f26079c47d902b1562395c95683bd11c614e48b0418985ce27c200dc3eb01ae122c00d928902da4774110816f0cee04ec180948307a238e40918d8b1652158413b923d083e022a00dc48907d6035c098848b01ce006ca4186df1c722ac455a845b146a395cbdc83bd1b262a548a383cf165e287a00dc48907d604c424580d70f7e006c37e85170f7e2ac455a82730d86194c22d8a3509e65ee472b83bd1d26364c21487270ac206241c692ee89130fac06b8131091617bc3df86dd23da50fca418ab1156a09cc35c867708b6160c65e8e571a3a3bbc1de8e931c950fae06b848b0bde1efc774859d08b64254bdc83eb0b0a07940f381e900921b147d584c901f6007424c841f1d7d0fae06b87bf091617bc0738ee9146a4254329845b0b3a160c2a283eb295647dc09380d70f7e122c2f7813101ce3ba451a90950b3a15141f594ab0ca6160c22d91f729061b7c2a897b92492364464c8e5711c606bc8ef8277015620a439d82fb1f910fae362848a82630f2c24585ef01ae1efc098822d04ca19dc9128db5124a293c1f5894d03ee0bacbeb43eb891604c433b85ef244a1bf411682651b6a293c175961c8263122c0988a3504e504c60738a2f173a035c22d848b07d65ee4098446188c212221f5c45b0cee17bc3df80e70dba3bbca4186931c3632f468e83eb0e4616140f5856c997b1b74b9a959d03f23a8a1f5c3eb1a3a004427f854901563eea5cec0d70f7e492422d848b0bde039c517813107ce0fac36e8ecb002253442118fba8263035c22d813089170f2c2454b2f973a2f52245c0d7165e122c1d18659197a4a248ee8221040237048ff4cbda5d2246415289cf138d122e59780d70f7e122ca29928902da47748f8822108b658642c2816f1d7a4764702851702762eac64281271b160bec174881d157a46e41d287430a8e062255ecd93077a14aa245d2e901ae2cbc48c87bf01ce19dc5758abd09153166173833d24852af6bbf85f724ca4714191832705a2079c55e8584891735844a383bd09163db48ce805705cd2af6a228abc965f035c22d85f725d21714098c0e70cce122c7a790f922060fcc244813124e12b2e5b28ce706e632f24a3c94715ee2b3419f8d0693f71a5c248495592aa0ce4597495593e60cec4fd422594fa2b2a06bc0d702da47748f882250b8e25548ed82470cee4cec8f99224958b19646a64955a5d208924a6cd0b267508961e580e7044a519406b91ed02da47748ff9289023209cc09381230b3a4acc245830105d20bec6d891870e861344375d13d224a128c89a422581ae05b409383c90cee089406b816d0246049c37587b7071e2b7a375c0d702da47746e88ac5091647c4073867f129a604c091812702124f1cb9993610dd6255429b92790852231c3899269077231643a18bc914263ec45e04c5982320e0417485f7103a27e47854ac5844a035c0b68127023247748ff91f101ce43e488b84d10946443c33f928d129b04fc95c85f6891749f424542259d4a035e06b9465044a23b611682650cee48948f986fd149e0bac908961c844b0f2c11246158e7244ea112cc5924fa003c06b80e728ca1eec139859d0ca628d44a683d10e161e7411786dd1562238c9f587a511da2ad42978577118e222c30a91df158a0a3c1c682fb044a080c9469053002e004c22980cc958b1004046883b077a110230ac27d0c2a3caa476c0d70f76316493e894d0e161b741e8822f01ce09cc329879d28ca199c56291df11da0a3c1c682fb24363eaa476d23d050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2414591a70b9607645a181d904fe469c2e58d7505ea3fec8ab8b2d123e0f34b2e8f011e56157c23192a50182382c9c58aa69c172d146f187429aeb433c7fd41d9a34e4a2c0ec85cb1ff618dc7054b438446117407494ff23412bee05f933918850766144828b234e07640b4c21f2a6605a408c8e6e83f7433ca6d41d99efa469c2e58b4303b20a1405480a501ca03741a493c30742597457d8fd905a20da4221878b0f021e340fd832921f63fea0eccf7d1686469c2e58349271a466ca99965d15f6076440c8ffa96870a2c8d384770b961864195919b21fe35d45a1965c9aeb4e1c13693b896872d1c5a28a87168617846ba51df811a318c8ef891f08025b942bc4f7d8b963fec7be91a71032484414594b6a42318dc1a491c5051654cc9724f7d84fe433a7bacf751efa0fc47b44dbf9b7e4fe28d3d211122d126626491a709310fa6b7a80c701960fa2908c467241309fc99c51f986ea2f1a84dcf9104a2426a8fbd463093147c625c94c6a3db003c6234cbb99760a928efc0dd288d172e52a85cb2bd63a6c6ff8c5ca3b7134cb28981524bd47663a5875514d5469eb4c84d2a33f3e3c2518f80a33b07c422c5199a9ce53aa28ac1ef0a2946564e3829ea2b730d46168537164145468678818a26f1244101459ba78a166a305cb210126289a2e5c28b14aa182c2e58221286d44d6110923a9f531a5c7d44cbb9d5e4dea2e5c2890516182c2e590ff18b9172e48b85cb1976448651a863a997732ec62e511b8f7a4ac265dc2f7197543fe1118cc09977172c305827f05160bd4170911b069243fc11e917909a6606c65d8fa2a2371ef41a192c3248d43fe2e5822d04ca182c1a4831b0c0b160430250f7a82237fc233497392e60e2252ad0ff21ee295415b8a4292e34ce472d87708b970e3c31b85cb12e238e4b8549718c1625c43dc834922361174b4949718f7218dc1d1941112e20d2488dc4671a7e40c22e5c60b0b960d2462e911b0f7218dc11f8a630ed6499469f866308cd182e13f860aa23b06dcbcd4eb3814e3aca261c4c30255446e3a587550d7a2b92886c22d04ca4a8a87fca17179a0aec5f54eb3843231c47ee45cb845a099431b85cb1d6543ee917920b29b52b86a5e8ae0a1ef0ae415a8cdea1df2d143a18231057228f2867d3392f062d84b36829e9f7f20747df50b583e207a40e550afaa6a3362854c29f122d41ee83d8f61224e42a4b95913e81f30a845b0829f0f261e344e380f92dcd416e4e391bc9cdf31f49c5436186c20ca2305cc5d0c16416a213d2a5103a109a57dca87216a4d743a14ad995f62b64737834b06ee2bea2b9c57306513f460628fd092471e1449150a5a73a4f5a44bc783112d4256a3a8348a063595c233502b87c64822572cc5b15c93ffe59c84e6836f07040db82009ff31d3c34d98329f87170c6234fa9a666140426e8fa89a7f0e8469f4fc18c6e1d3c3da80fd15e64ac2045c08b13dd1dae531876a9f7f291c1944f2b9e263cac84583f720ca067c7fc4fb9968a17845a34f01834606947804fa98d2e4ad2795cf61224e0fdc89f4f0ba8b630ca77ed0cf215e456c1db915092c3258429e853b17fd258659185391625127e24f896099773bf478590b519753bf689b90b5234d32ee8d784a922c52b6665d8ce294072a1c3a1805b00aa280a24fcad90952127a56ccefd22cd294e56c8be500aa294a785d13d0952449269ec7831a793b466178ed117b13c169528cb906d20d9c34d95729dff45a47fc842f23293ba62f18c5497332e64be34d3d8f161e4ca3c4cfd820634f25decc1706ee2f025c8c34700552ce63c587930f2e51e2584c3410055127e24f9158833b1824229819c950b10bc21d919894fb0cec54249c985a24f6c3c583688dcb33b44e48b6a8c971844931462b98e24ada112ca7d19f60cfc112443d8c9618aa20fd2831ee210f4784401b80361b9420f426181ce143200dc41f0f7609842f7801b0ce618d46fd8e390e1647c44924abd855e2c2228ac7230a2922861de84d0883f0984b0c841e8bbf2ce49e3452b8a56177a286c50d08c9122e58780931429107e1308bbd1142122c642841f1722039c55e8eb9278e024c8bb4abd977a0984450848b190a107caf48abc8917107c5de848a883f09845de88a11756107a450c8a126f1107e5de8b9101ce199cb878be116222f3450b80931f823ee47828fa9055e107a59cccfd06760cb459c4ec784421efc2c24ebf8c0217fc8524ea98832156a752c2212d293a8e53187689c6f370c10081ed018a0072706d1c526f12f8e75c894c926f4e3c5ea432393f24ada130cbbd003618d47bd801b177a18d449b82610f7e116c33a8919074247141918f2d17c537461998b329b830f9c1f485971c6d296e74994ee926f2ef42458bbd01ce5c3c50b8b91126b484c7de4829905224d449b481394ce296c51f8a3914ba204c52f495592aa46726d8c0e7145d364e816828e927b3d3c49e90f89b231b1c91942cd87ee467a130c2cd04c21b96372801a98ff55e4890873d22352ab65568339066631fa556cabf065a2ab2309ca29142a0dd4509436386c6184a6c5c6db23bd2e5e818814f1ec1273e8fc8a1487cb051c1f242cd84c20b3400d47df89422ad2172c057151d098600d8b97177a246431a91c506460b545c082d1064e079c31c8619139e50fc1d082610516) (ReplayFast.packedGroup 6 0xf240718efd031605743cc830105d235e4043808518da09dca9090d91d2109de38680e301ce343c4a5976917563214b3b83a51a320f4a0c5c09d1036038c06f80a307923bf410f89d3272a005c073816b1f6e343ca4f818b1b2a3bfcaa686b912b2168c13b8dc50c120a3a77fc0e71296260c5d585df190a0ef4bc29125033e40ea0c5c3030316252a687c26f1a1d3bf610f89d3272a005c05180e705f60bf413d816b1f6e343c6e2894b0406317424991a318c539be3908d0d8f721da262bc3011c72520a40dc09d13a6087c0b7813918d239ba04ec09d01460f221f6cc5707d9027607397651036037c10f80e703b2038c0af820128960214686868b01d60d1c0b180a305de0bdc101817f1f46039c06786652f0a417c89c95670139206e10f881a9a5b0adc5a646a1abbe30c43d78c2c890f55dc90d4315862a08f424386a099b73bf48934c6b9ede45247eb9169194a45aa222d06f123e2cb45de973113961a442224bbd97262f1a44aceff2d122252520c17f1e5500d67ae80351ead27ee8578d2c9383431479f83f3218d1bde2f086f68ccb5c7cb9789fa83f3028c10f8d79282907be87490f30946438a05bcbbd162d028e10f80b7024a028c0308f00833b0fa44b840a3843e02dc09291a501463f7205bc0b701c6067205ed1b7017a45c42d5916e817b169405e419d816e029410f81271fb902f62d39172817710dc96240b7843e067405b81f7017602f47f540b7833a087c0f7819d016e0f2c10f80e7024e05ac09c813f13f207e4363866504fe2902332c0e72716067405b83cb024e087c0b58139027e27e40fc86c50bf20a3c137808910f6039c62e817f2d1507e69a6830318d6270416f41ef827a528a05bd1a501be067405b81ef024e38c20f7c21f016e11740f78ebd033a0f2c073812702d607e409c827b05fa314c66d92770cca160496640b7833a469405b8061043e07dc05d8fea816f067410f80b703f2528a05bd1a501ce087c03081ef033a0f2ca3d879923d64e5409c838f016e09ec6e241ef83de067410f94a2888b302c5d28445184106768d2815f033a003ca3d419da34a058c1e582f7099e040c686808501ce0f2cbb2819d2895141e28394249f933f247e747cd8b5e1f3205bc463083602da84dc0e721353fae08d816a9d234b7c7488feaa4432cb46318535123d426eb2380e899c334646704fd198d254ca3f1c5ab0fc5041e0fb81071fa1094e84d825f04a63cba90ecf99086e3e524cacf71132a3da2827c437085a413a90dcf711ed210d47844361874210a49a6814106c13e267c784a91f114866511852f1451484e99d92410541450e1d583ad228535ae2b285690ad635aa908c00f1249481e0fb9570a39f473cb6751f1855631428efc00f0d2d3bd610680d8892b125477a8b22a3b747c408351a1801e4f3a8cac679267545e69218a2691530d9c40e88a8a25b316c6fd51219ebe097c89c4f1b942228745118a151452289c75c86d3042e4862593cf1b164d3fc67c480d51fe1174e21485d30e453bd629a8c2e9c33045c0de4c8b9d9a2cba55bcab719150a9e1538ef51c312b968888fbd087243e235dc6bb0e961d545724e638686398a815c7b92d8d197e32f902a9ff3181c7fc4add81522b721e0c3ad07810e7e1d0925081330e7c04c46a587561a92732c7931cc92ec60f98bb09fa71b7c9264ca380fe3f4a320cca32e650b3601182cc8c7f18fc32088d289e31b4c278408b83de07dc045469f820a1a7c86c49878f72151c4c350fb8b321b8cb0e50d9938e435663791bc837b08b413281bc96731e0c59c4fff92c22e627d4d2d72d1a2d82552caa518a12a265448ba3067a2e52580c4bb1f512906a5f8dc4946f1ea4338433586760cd451b4a3d82922c049054a0dadc628f4520837314193f0695791bd210602aa7dccb1f1efb0aec5874d7585765c72539c3cb03b1090e39291790486168a118c23114e630ca698c3c903b11556007879483b306740ec9765005506fe2aa9124833b0a240ec802b037e01841a08b9102ca058c6ba819d29fe4b04145827f05c252fc31d951d23ea398462e8d3118c506fe0ec802b06820674a7f92c12242245a0dac1bf036a1632795d12d227e0fc48934f0181523a161c68e609c17003c3454d31af0a59dc7dc90d89a5f09bc8ca4a5b801e392a4fdcd2f0bc634c20cec19d01fa27ea0cec9fb1d0a18dc0ec819d0f72088c9a594451d12037c3af874f1c16058c03092071296318c10183bd14b506764fd81d91c16057c0b2806102fe037c231819d08b127ee4fd84670cc6245a4fdce0b03b205940b186371aea11ac23387b909de3a242c28971134e003c3af89fb29f53a1674280fd14a93a1674287b91aea18dc0ec8f012696037c3a7802b00c2481c62e4f0183b2119c70581651d1225c4b4949fb93f6080a742cd7514aa0764705815f18ba0e8c05f8d7912e2118a705c02b03b10676007819c9aeb05fc0ec42c78f72511424b8ffe83b3469c0ec8d75051a4a2c1c782c69aeb076457181d92eca469c0ec8e9b1c160a14a8e80e5015235d483887050e061864af58b2d154e3a147e085849d0b0814631891f0a6a477a705c1d91aea1bfc38291a71d364a2c8cd95eb1bfe311cbdd903126962cb4060891f27160bd455391db1d0a252a6bac5f903b12d0e86683f321a9172e3dc934a83b3)) (q (ReplayFast.packedGroup 6 0x5f6c1688047263e465450980150f6e098c4ff96d714510a5637680e703da288ca45844109ee0cac50a8eb927120b4450981cd0529110622084f781ce07b424d86ed2aa2258c1b8914524323c6c5ce960b1299110607386ed12a9100e3d5857711922434508931d237625bc85b95c686d7039c0f687bb0a1907b60738137143e1efc34086550ca607b45138fe92f3907b63df86810ca6195431e80e7291655444e88a0f1432116c50d8137143e1e241b58a29080607b451044038f420e742b584030a4e4f3438a88931132236c45b86d326d20e1c27b8a1102e627fc2368e3b043a391a0f6ca19142e3b2c50e83bd0a7211044ff8183043a4dc42a481ed27c210941e489ab18d5110629c8a17077a1aac50d84410ae612c2220c8a3114e224442f939b079a4f744f883bf14290dae07389d1141e286450d8441279a0dac510444181ce285c50c8dad143a0ef432a89d1141e286c449888b116e0dac5108521080657342208a13011a389c4ff84f90ae711b4af3436b8a8e376491941378f12554407384d50b7a04dc3df845b0d02285c40a8a1b14320dac1e78dad143a0ef41e49146826f039c09b829594521edc6d08680826f039c2de8a2714461eac368856929165544397836b0d0228542b989d713e22324462883d1086174c50d8a190a6604dc1958eb927124f6c1628a130c265704a4e8263052a4ce450745d381ce16f4397836b0d0215cc4f8948b2aa2039c5118a1513ae2314464883d0e5e286429985d3141e04dc1958eb927120b4c6a64137929a04dc5ce45d39122288c513872f0f561b442b4864f279a52745108a131fb204dc5f145bd81ce1eec98f8a0f0d02195c50d80b90ca618f4a328a1727523f4c508436b81ce1964507839d0c7a28a4aa885d306d616f44ff45d381ce174c513436b944e1b443d08569107e236c38b8a13026f0604513960b0706284475c836b026e56422dec0e7144e1b4450a87a70cb2283c1ce86571436195431e8569291618142de88db06563ae438b95ad2c39181607385d38cae286c31e88b11132470c50b45bd81ce55a442e889927360f3c50b457381ce2854107814d0cce1e7c3df87bb1446289c4aa89d70a1e212c6fe89eb119200842d388ad1b3e521a284cf4f2206444c6529114891f1714410448d8cfe19dc580443f8e0a19fc2fc44278d1616f2210c54509063b2c2c2878b2b4d0ca639f862e8637003c045c08b0cf629ca045c28b05ee022a18ac01300cd022e1e5808b016f18e40ec408b816e0f2c0ec86750cfa022c035821902c60c6cb5e408b85de02dc210816302ca0f2c0ec86350cea19f41948465065609fc170831b00ce59a42698013062a022c946849f16822e6452089fa884301ac05b40cd806e03321b0c0932f090d3e4d494230fad0ca617b80b70796076433a867d005608840b18585063718d4bc7827f00ce59a43ec92710026269c18d8c390f210c6e9668d62862b109c8ce836685470f8c274421f877a522205bc2f7051602da0cec77108b207c40f481f7262e200a0a4c65f0e4502de05b8341043e0bd4947937b068e29cc31c867d0cea0f2c0a4918104fe4cec0ce4149a3aa18d44d3937b05060e0499d82a30292091c009859925661e4210fc2ef016e29cc17a937b23fe18e49478347230209fc0cec2e107960d9c0ce8b4715b21d0c50685e705560ad402c8b26833b597423040b785de02da045cb3904f2138c04581430a110526966912d09a63fe426740b784fe29cc17a86390cfa19d431a83cb016e454417092b1069220ec562823f267637ec0f8819c816f0b84958832b062a0d240a491c51f7e0ca41b081e703ee327c05b821f129102de2b18ca1016e3fc465e8b98862b0a8422d83490c0a47142e984210ae5094e49b8ba8833b1a5c1a740b78ac602dc5c5895b1f1210fc516972b20fd02de2b18b9920f6094c05b40e181c20bbc1e5819d05c2512c7a8869881c302941e5819d00c20d249e182e104fa039c18a846318ba3fec40c844f01c10c5622e860501ce3fec62e419d80c202fc1a4831505c22bec8cd8c432822198c6858d4d069e1234247819c862b02fc072827d2a3a4d6c18d878d06291a66073841318c5181640c8dbe862b0c54637459b8f066062222c5510edd0f4ebc18ffa81c3038419443638862453a149c623213a0a4c85e427781ce29ca10fd101040507e6a2b8ac08317134c83489ef0b3505a634c83630851036e1d680310f8d0186042812300c207cc04280db0152460206fcc7102d5036e1c68084814717e483395eb15c638e46234061810a028c06d80850246028c0308085043e3a12051c1690152021204ec7850f1a1da2043c1392b510216007881b01be087c04e89d301ce02149ca90670bf2589c83885f51c720e2c04386a306020bf4175856d103a2334ba980a3043e206c0738085081a037c2fc9071131e414c8338e391d3635ec04e83c901c6252c62e818b2f261814631898314ee5f341de8fc91b5635220c5cb2d12965f9c973824f0889021e051821f1036039c042840d01be17e4838898f20a602748338e3907163a6c6bd83c92906021c0ae8d790aba127c4a5408781ce206c0428e9b01be087c20685f9014641c44c790531af60f248824085810a05fc40d40859036037c042813f27ba257c37081f8810b206c06f821f013a274c9ca80170146) (q (ReplayFast.packedGroup 6 0x1b0c0458ce914e63f92045ccd51afa1a5c66486c306e217040458ac9068e4464a55836a811732a434b8cc9169a1b0c1b8898719d61c6402d815315965114222902b07a2003c111808a82a704d410285250ba6043c0a941018d2e332438f8ceb0ace1e345a68ca902ea0e641058d4719aa20ec67488510c0a2b2409a8579118a22d43e99431015a10040808e711afa378c1e683cf08b2339243bc32b239635f2080c69719921c7c6a38cd5107633a45a6820b0af223243ff8ceb10a2181456480e71c8629146be8b8d020213da428cb4d041632a47098aca90771a5c66485750f6a1b0c1b8883b15be18e41e481d91fc920ee34b8cc919aa1e2c3da86c30c0a5d845648e43290a35f4738832b0686016c3d78877166920963da86c30c7236845948e430d01206e34b8cc90dda206c07386390f6e3684340846325d25044517481b9ce21b943d586ed13322d34654899b0d2e33241b88d7d19ae206c351894300c22b2457595431dd2232446286190b56243445a876f25b2145c36786cd244e17fca188ceb0a962b2c993805b19a9206e3768cd70dca206c410c0611285206e3768ac915d6045a34bc697167e2d3234bc3792f9d138e69e84e289cb0e8c30783e90d2e1392401c4af1be915b6303856c8fc317e4974801a8f832c249604329886e0ca237dc03107e6017204fc03b00cd01a61e1809f10cd019e033806100d1189e1e5801a85bb09bc16e8d0a8b1f13fc72d42cd87ee19b42d282cd0b1e10f22abc1c520d2057c6dc454f98f200aa232d00925210e865848244813f01c441187e111ce4a6c04f83772f910dfe8b383f7235d0df6a5a834d104a21441be41eb8052009c7d341c1a31a46a2077c465079601241c9872f03223b640e086270aae153c0f5830301de2bac48c83a1128e0c1490b8df70df644948ac90cd2fde20cc42783a506fd1beebe6843b085a200c252904d0f821bea401cfef23161f0605381bb038a2c9484640ef83820e4c0f583030c4e153c1e581910f820c1490b8df71306443c861902921f203bcbf7802926591f0631381c1072607ac181874d0eae01242328803228a00ac3e091571285200e0e0839303d60c0c31384650e9a1d5c1e58049072645143e08fbb1cfe0a3a3e0c0a904fa245c669924483d7189c2a7855719721f0417581c107961cbc0c881ea89cf139c7d68c9e8f83189c2a785571972070402484651db20f2c4a382eb0405189e2328393009245140e0897d1d8a4d64234827d2672245a0e0c46503820c0492a41c1809211941c9914526b2071c0e086268f23104c4a1462788d610a484d446580564d6431c846b26b2086c054909a83e7027494f4117a5b6550a083c11729d102de00784648093041c02480a9016e0a14b1381f2816f02dc36181070bf1018e3c18062816f01241c9809d0152041c05b81f3922e3a6c15040b784fa012602483930aae5b32024c10707261e440e980b7009210a405187c1013a17e43da8e9b220e1e2c390806b062a5d94ae2918480930e4c3c88c9f2f6e041c8388048816f07cc6f2404987261e4464f8f110796041c3978191016e0bac65c82e100925f9496b8af1123207ae88b90f9221e189c81440498726327c85a81d3020e3a6c0248e6103d6028c88c40b78796041c1c9880325ae171c3619187016e0c0a401c39303a6327c85a8f110796041c0248e511cc2545c0f587c1060602dc40190950be5200e18186ff220e1c6c3c489448f831d5c3a686c314d51e4617a81070bea17e436d838a88cb1d5c3a6892520f1041e0739359020e11923c4d59d226d041e3c4863901ce0e4c3c8855707921f040f881e903ee07f406580c91c0a019c00d87a105ee0b842fb9005020e4ae44ea47c7914211823e0c3930f12195c3c887a10c721edc92e85f72efe171422c8e7f24b20a3a3d0c6390f3317bc8c347918cae18e43db925d07261db47628a631946171484184588f130c0431c83930ede40149988e4305ea048c370470581ce07140dd80a72842006c6dc80cd237d1b8607392e90d3301ac00d46739c86554232fd041209e40f421890368ca7407c216901a8b6f15a42b38d5088ff0f9423340f581ea49b2205c0ef004216dc3e2889b0c7e234c727847f081602cc225464f9e8a3cfc39d8f468c67126c959849e8c4f00a42d793b68c271edc3a586330ce640e483c460fa8225dda302c3470d8a0f422e9c177267d16f62c287bf08cd15de231899d08cd118e8f184628ae71754386451f86361a0227cc68901da2bf227bc135284d13c60588158888304d478a43a187422462135c60104d510a6030802a8807100c676820f15cd100e10b88dc87d7311467287c119d10e76007860e86d717e42fa85c30f6a10a43a5870a852b474488841ed8b5620cc41a883111ce165447e8627026f175c35640b981ce02e41b58a26817307b407386ed07d627c405c86810f6e25545119543119220f44b1894d06e2184c8e082c505a21f5c50840b981ce07b451183eb13e2550c462889129660a5450e8137291618f432b86591436283c9cd839d01724f2c1e687ab143e13a49f19449025a284420184f114410fae22080e7052a287409b8a1f027e522c0a88a21252a11b49ee81ed144628540bf923513fe147c7bc83eb14520dc48a24441a916039c09b8a1f27ba04fc37681ed14460cac75c938926f2) (ReplayFast.packedGroup 6 0x43bc0fd82f505d200d416682870602457453842cda5ae5f948c1424395222c820f7d1f5048612d207cc0a7221a33e201ac2e905ea0274015830103f609f4145828702120b3407c8153122e475499c822521de08c40f78e75006a18547b0914104b6556c3118942806b2a2c08485172662592c01a864f218a43244e084a322f900d654589412be200d44e7955b152a0aec3d1856b0c8602c45d48bbb161e0e6c184830b0e2e4a4c1a98c0c806b096c199803483df430484f851b21e218041158f4921ca4cc44b4964b09c2438cb6290e721d207bc011807707810b3604e81fb221a03e2126c0230599027617a82e9060207ec13e809d0232245c655905a813b0c04386809c844b22a40638100813b166c143830103f609f4145928923ba0d9c48b8a71053e46f48ae8e19013a43ba0fdc2f505d2089414585ed29164e24aa8827d001e191c9b2801b1c3207ec00786472f4653448ee933b049a58f43df845908c517b6112827d024604642f685c7176e4ceca6893748bdb089409382f50792166c00d4225844a0bd40158129221a0f2400d422585ea09f41458301044a5e8c3dd8d8b0e1508960158301050e0bd4174827d0516023408480ab2f46534440e80792c62126c313933b1c664dd4b8691450d0211643cf87bf17122acc3ba895515d62bb499788c724d208943a18a8902b62d4a112c2250162096c4e1459b801e191a28ec07f2141146e63f90f321da1ce48784509834612ac1e3c029022a4a141e344fb8c26476226bd313295112ee1a3821902d627e4259c38d25a512c62588c2f0a4e2fe2258c51b0a390fae3418de0866f16bc35842c7830e125a13cc27906720cfc659427995860cec55f415785aa43ea090c061092e12449638315291903e60a9891705d20bec17a8301021228d407c918304c609b413c815712324aec743811d02420b1a0abc917060203e413e815304fe0bd401582fb02ad0b1e4718941005657c48778255139e3ffcaad82bb161e30345dd4279922e0c0407c827d02a609fc17a82e9146a460c01582fb18ae24640abd11520e624d487591171e9e1cec1288a2882a7245c17482fb05ea0c04077815304f20b1c0ab827f04fa504481683c90f210b1e13c827d05ea0c0448b82fb05d2054c0ab96312f3600ac8d3806318ea4754bb99155123214247de42798602245c17d82e902a6055cb1891a70d4d090699c846682af0ba417d81211d0e416c662827f04e209043b78ea30b4612ec2cd415398de248ca98962882034f9448e40a19a52097412d8f62811718140a9833706e62b2403089430c0a0cdc1b981531592018452280a119ca02c40808341166a055c103808b02ea1a5c66487b71b420b1c1d1931f261e3354bbb977f1c7a09e467442c780c228ba050c0a10c0a0cdc1b9808b16de116c40d40a182a6181419b8373159204041a08b351afa0cac0ab8061148a022c5b7869719920dc47388cd70f520ab462283a30196198c66a858900b233b43dc84ef0442267c56594ef19d614942f680a119d2244c4af885328010406302833706e613ec0a98605066e0dcc5648697199212c40ab8371020208843db809d01160b1c98f808725d23a1a163c605066e0dcc0a98ac90d2e3324258815706e240140808cd500c229146be805901162dbc2f382210e3a1edc77895db08b60fac043813f058d12c60ab8605066e0dcc0a98ac901162dbc34b8cc90d461b1c56586a910360dcc0308a45040e0dc44ed899f19aa33a467586d108de149449788b9117622b445287ed09ae136425984b103c2067c1f980d88d53181419b837301162dbc59a869719921b1c56586bd02ae054c56483711afa32140808221133e335467585e70a4a17b4674813f010e444cbbf82c68203181419b8373020113ee0a988211591055e34b8cc90c0a0cdc1b98153159218e441041538d52053430281530692022c1b98cb50d5205340a983490116055c37287b30c0a0dcc59a8133065621dc9d28e7101ce28fa0abc69719921aa40ab863914e5055e6be86050d5205340a9834901160dcc1b88697199232d402d86c3130e32fc0bb802b065643d495681d10e26145c565810f02ae1fec45a84fb1f1e0f242518f6c82a7181442886a906862dbc0a6802b1afa181434b8cc906e2054c66b8a7319aa17e402d881b03a22b2c08782f51e4d1aa6354880101ce335c7388d7d056e33540a68aeb01ce016c2fc802b1ea52006302880110a30dcc19b483b856a28fa400c15312850cde19b8a3f1afa0ad46544337866e32a2354c69719921aa431b90968d531a5c6648371223118165a68605140e0cde07383368c0b2d3415a8d7c86d71b0c3da8ade866f39c415b8d7c82a732a434b8cc906e218e419b8b3506d62b2c080899f19d61c6467580e7148a2d3422d8cd500ae054c674920b19724d9a1b5c697199218e40458b6f06e20daa19bc697199218e40458b6f169a32a41cc8371066e2b2c1b5c1d110350cde19b813301ce291431c8205021e4e5c40087ff045a23246328ced133e33ac35480af01623114a088ce48203022c40d8b6e81171a5c66483710d86022c3728101220e424431b8e3914e60e2a045ccd50d2e33245a686c306e2261c0458d0d088a018c38d8acb079235f4aee802b1592016c0878f6d1e464b1c8cf408b8d2e3324361863722361a5c66486390f6a)))) (q (q (ReplayFast.packedGroup 6 0x3cfa002c00503b1040e3e6893e803f169c00f400385ea000c0039060803f1cf4254888a800f09dc18d400581ce0c6a001c2f705ea418c2d588930e76000c00280070776007c21d8027120e0334081862d11d223bc35686ed03da17dcc09813683db0bdc17a90630b56001c00f843b004e224c39d81030c5a23ac43583c3000a03341dd80031d2e565c7538f23085226ac850410385ea1864af7866705ee0bd4831800711261cec002801f019a009c483843b0776000c2d58103078621a447786ad0dda5a342f981378b86171424d906325fe417427f878882075d942fa802b0b8a57ca066c5ab0d624c54495400785ea0f2c81d400585ee0bd483182e10009000e17b82f520c60b8400180058d124082001c2f50c3200141e58e3f05ee418c449873b0b56000c358890311fe21ac473862f0bfe3e74495903680070bd417b82ef20c61864449873b000a0f2c71f80030a2e12a40e9876f21162dc2001c2f5209a0bd430c8005079638fc17b906311261cec2d582e1075e17fc31788e511d61f940018f9b203601cc1158007244e3c742d8817f0f8240d41d8900280070bdc17a90630b56224c39d8619000a0f2c71f85ff0c5e23a447786ad0dda2394437840f11ce0ebc170832b019a4084001921e819b0b8417a85f725d216c446a82270456400200fc2f5000a3e7a003c01f242900161e5810305ee0bd483188930e7616ac17782e1000a09f400380cd203e406c8058de711ca23ac8f7886b11f2356414890010742206478c901d07e62402066c3952029001e32980070c023f9c24d834d0d121cec2d5800b109a239447e837b2f221ab433386ed1f5217cc2d882c91ab6412c15b8f051725001e808842d2019001608182f705ea418c44982e1000a12fc329827d0d121cec2d58007206e4034855834d00160b2447288fd026e5e42003c42d2022180400588e50cda5e42002c2010a2e040c17b82f520c6224c39d85ab05c209f413280052f920e5447288eb1bde406c8f7886f10d63a9c78c901f11f2539421480070522111c05580cd0376155a003c42908c900166f6900b20224034001c3ab0d1208ac39d85ab0bfe379c0f6922711ca23a42d985b510de23bc35886ad09461bbc2ed85d70bb2095c0018005000e105476f839b06a2580ca4743958e7616ac30097c911ca002e8f7883100150996811905120320d341ca400b8d12002a100c2ef05ee040c17a906311260b8410083c9093609f48108fe72029080630c876f20c61cec32f827d17fe080415b8cf28403418c39d86190cbe1dbc5ff8d6701ce299c100901b2016407c15587d48403418c39d862d11d223bc2d586890d62126c250410385ee0bd483188a50d1208ac177827d0c1a0f2420088930e7616ac19584a10a2e040c7f386b1201a37ac47e83ab1062226c28d90131c4a5fbc6f894ad09da50c493792591172113c2fd883d201e234c2df946e82070bd417b827d110e28b417b82f520c6221c251807f05de224c306827d114a1284344873b0b5618041a688a3299a13fc2ce926f164a53dc24b8817089e27bc93a8103040209942df8df891470bd482a488785ea0bdc17788930c1a09f445284a107923a4c2d444a18792418c39d86190ede221c2508f05114640f4806834d198e14b429d8521199e2d24be18cca914712a482e48a1a0ca097c79248878e763f9c6a79017086e4032306c49b11260bdc17a906304fa22844528fe7110e37ac80c86670c1a228a452c2f505c24082451d25907962e0a450c2e104fa0bdc17a9063112619b4810888789361cec2d586891fce1ac444388fd11fe17ec44d88e724b218b42768df1202613fc80b843707964032443c5ab110e1ac21d8c3ad0761226646985b10be9224e17a82ef205d222e35893151251205e11583ab0b2a205c47780eb13220cda43bc1dd118e49a49f64853868623ea428d5210b45209e843806682571664a90824a81eb03d409544dd81da1a2458144bfa31e10b41e5916281ef03b434484be810703dc0308e1501063654280808503d2160c23584630cae137422c4085827e249c04240f78b021d5c2b140f581ee03d470a48218cf63dea40dc061122d174e29285d28c8f14bc32341078272041a1d0c03b074120060629752830b06146e5479f885235723cdc3af22851e46125859921aa091212bc5a504ad07fe28b81fe887b16b421e433186760cc2042c08501551b960c6872b2d691aa636097508d4f088c2a296f288c311840738c5c84c318e41304697811a270a345c639071e267a341c2212c19098602487b704c1193e32b84628c8f08449df4125824a2922321cd1b0a6e2d5a30acaeb171a395a309c6130f621e9c6b3461399de1e8c6794605893641d22f6d41900c916a624d82030a37533427f859d164a125c93a868a80130fdc2d4800889c310d45954009a4e6002441343c1887616b46cb41eb80fe5e8c0fd89f920d101a60f5843b00d10c96015806108c200ac030978f062a47ec52a430b889e53e20fec1fd0f361162184c3e32f7d05260a49478846756dc2f88fc329fd07ee03294d3006e00e4834403f845a0994a68803f008641a20a9c1f7064a49020a2c145064103e63008232806b02740fd803502a608c201ac2f505d200d418081fb01f21b7c47a8917255e589c76b40f98e5e0a1c13e82f505d200d40f780f903f6) (q (ReplayFast.packedGroup 6 0x2d603f844f0156118cbe18422813716ac0598689000601bc11582ef075612bc45e8c950fe21fdc1fb88d3120616c4a5486ed0bee44e203ac2ef214e09f47e5406f800602cc044800705de0bdc19583cb07be026c7b38da71b460e547ab807504c601bc13e8f0680df12bc01483ab0d1203b421d80cd125622241e387350e62218c4348205032620c4477950b2a2252a409993b50da6211c4248845107a078c3bf831300de17f40bc407581120f2c177809b1eae0f7c17b8f67000600a40598689120e12bc1d58007072a368c6d380ed04560cac798860100ea483c44483c710c621a4433820523de20c446988ef11ce542ca8886b1295204cc1aa83530e6a03740d697c5244609a405a863f1389037636a8809100a20f446b85bb062501d61ef82ef01360224798860107963d5c17b8f67000600a40598689120e3d8400383951b4a0b8417a843b085a3c1c7ad93e100fe32041b480751eba037423e8f671eae12bc1d586891b4a08ac0c881c5037604dc45e87f11136234ca5685b109aa0f549408f5881bb1bb42b8965d1a5501d603f808901360bbc1e58f5707be0bdc7b38003005202cc34489071ec2369400382f509fe53340c580750b2e33f4055855f24da461c9e1409b81120bdc19582f5000602cc1ef81071f1e0f2c34485ab0e76074c01484af120e0ca46338fe7004a137419b819103363cec6ce8f0311fa240c418889b10d65444aba834b06a23cd403f80ab01ce037407283a11e6e37c4a56809b11bd0e8603f8cfd299a1e3c833955883a71cec34480ed1e663f9c1a680f7093612b47948e9f08ca3da47b784ff1e12064403a855a820f0f7c1e58003016603b4044800705de0b8417b82f507421dbc24385ab0e76125c63381071ede074c20a449784fa3c4a243cf731f2a48742d685088743022417b8f8f07be0f2c059808900061a242d5873b074223f435884af1ed90e861ef83cb016602240038003113609f42438f091c9a0e847b544878e761a242578337019a23fc4738de71e1a396c2c784ed094e3c3a1efc3cb01660224003800305de0bdc7cc8f651ee2125c79e83df18ce22f439e87f10fea3e4c44d8869241e09f42438e5b0b1e13b42538f84892f0bdc00380891f32000c1e58f71095e16bc0598dbd05de3d9417a834d0402544478b883710621fdc47e88bd2952064437680f71efe01fc23ec0ab01ce17e407043df833e09f478b43a18b1e121c0398f68865300a42578102820f02cc04480031ede12b47f3827d1e650096012819f09f102ce04482e11e860b8417b90e1092e041c177800707420f2c059873b087e0ca45a185c50bee17d4751834701ce28a402d89fc86530b8417b90e1092e1cec083805700b20bbc00383a1079610fc19485c516850ca62fb8ea3068e2a82188c0310b7e0944a704107820e0b84467410785c20bbc865800305c20bdc87084af0042125c2d583c510c6226c250847d10ce239c43488ef0f8a0e8439d86b302061bb42c985910a160f7c86981071f6a0c446f383290cce434486b97e52999041e21d81068a17000c17082f721c2125c39d86b30dda4cd41d044a18ad20b8417b90e1000612bc01084970742175419580b30e761acc08186d10b261a1472083110cd619bc46c449785c2001c86f43a185c2001c86f83cb05c24374170808907423d0a0c5c1c500fe13fca66851b164a16740c543a185c243341fb82e105ee438400184af004216ac1e288650f9202cc39d888b0533164475a40b385c20bbc8654075a4de01fc22e80aa805b32545258205106254440ba950b0d1203b411584af00520eac059835d0c02234c01683a10b662712016c02d00ea1f0a059c6d3073604cc076822b00520eac4238849108a20f448681e30efe3624ac180b30b6619a42fe82990ca111966e39510888f20c4a8840738bfe01cc91593d32fa101de1a6807704d507f625781fc882b12b41d7873909f22d8c7d98f410fc6016459143c3a27e46d439d91b287633c2c5f743af804a00840148f08874732ec1a440698b5a01a21d0d805122a560a1cac5ab0b5e44a2164c9571a5644f213bc2b51ae909961558c51186e1624626416584ca059450082a913fd09965aa8b0f140a2d642c48b3282cb0ad455e415f928a47ec268413192b6412425591aa820f1cec2d58c9c81130f2c17782e105ee0bd4098808908525e8c03f815f020e06ec0c184d316621342083c4292f4600ac10c854f02ca041c7358257801e16320b2c02b08525e8c10c807f281613fc2ce81652cd20c548fb41658f2e1f620afc4292f46126c101800f02be146c2a7415f82fa142cae191cc811304c404480072895022617782e10056396c81680891ea253b40af816512d6032c7178e548403067c01280ed0d120d3477d811483fb16bc07686891c3d04c6214800703fa0bdc098820105ea0bbc9fb800305c209f4113d0cd22ce453c07b90ac840304c400382ef05c20bdc100827d12ad0806214800703f904c62148007026207f62098a2f08be250a098c429000e000c17782e105ee0bd413e81310936080c9fb84af210a28b478290e123260d342168ca910762efa098c27d005605940af842905ee07f448b894507464ce493b952f026107f60bf802b02be10a417b8067062a5e3c01b94d123f6134493b857703fa41a20f6d669037d04de7b38f57192a) (ReplayFast.packedGroup 6 0x1bc4831402d81ce1a62012c5c722fd007e5c0865921f650ba006c7950e1d002e06a8251062235cc37d4007aee2016402d89f480070f2c001800b00e5000e005801f009a00b4001806f004202cc044800705de0bdc1dd85af095e01a401280e7001a319c26e81a30336065402b805b00a2287450c8a2901361dbc2a584450f3240145108a23144e1c4c20487ab2ff900360038089003e002c1dd8003016601bc010802d009a01a40128667095e03b4006883710661fdc41688bd02260de402b805b05850036016804d0e6e1ccc0038089003e002c1dd8003016601bc0108069004a199c1f984af0b5e0eac2ea868901da08ac195950b2a220d341bb8375022a0f1c3f987f50fee20b448194a90dda4ba42fb85b10b8a16548598eb11a6e09f4006809b1fc6192404782c080d312bc2d78e20804b17d42e281ae8017007c059804d0d1208ac00185ab00d2199c01288fd120621ac1e5800b0756483c30e88988017000c059802d00160132012c0b3005a01342d5873b0d121ac424d83c9009a000c25780b3005a002e00f80690cce002c012400d8736548a005c73b0b561a241a686012a22002c41988fd10461ab413586ed001a17cc2d889e680d3013401680b300ea1804005806880eb000c059806f009a16ac016873b0d1200841e58075095e0ca419b8c6709ba015c02d88fd120a20c4417951106e60b0a03ac00301660134016802585ee0bd4856827d0b5600947ea406d81ce018454e401f8796000c037804d01661a24016806d0e7601dc03a8021016a007c17082f705ea458405e8e9304fa16a411340bd9fce09f48564077879600b4026806d0e76007c05986890112000c03b84af06523f9c13e8f38816b1cec2d584ad034613e203bc3cb005a0134036801f0166000c03b95111066239c42788230e7616ac13e837b2162180431482b104cd01de1e5801f005a02cc1a6827d216101b600f802d0166001c13e806d069a42e2036c06d0792126c17b801f04fa02cc026802d000601bc01080ed0112001c17a9511106e20c43fb88fd022a06448d685a729521bb485c800f01ee464407097a280db007c026806f01660224003800305ee0bd405e8073095e01dc03680b52a2220dc41887f710d623f445e89292952064477c86ed01c202aa05ac01f01660134344802d00de001c001834d04fa42fc1fb807506ee325203bc04d000612bc016806f004202cc076822b000e01dc04d802f016a20c4a859511060a0d3413e90b323aa41b205ac4af00421fc4431811300a2200a04dc3ab01da08ac3e187cb0fe223f441a81fc80ef0eac01883f316e901ce0039164803f001c0398003011202cc037802d009a0f2c17b80bd22ca007c0cf80ed095e39741e382011ff60fdc54294cf217d007e344802101da3ff47ed84af07ee007c72e83c500ea066c43187372702111a039c00705ee0f2c05e80b3009a1a24016808900060bd439d802522ee0ca47ea40258e76067c012837d00e6319c0988203229e163c856407587ee0ca2039c43500e501a64729790809b0bdc02683cb22cd013600382f723620eec016806f0112001c17782f7009a0dfcb4d85c5087e17dc2fa8ea306860d1c37f80e70cee475c8ea8a030c1e28bc3e3842d0aee113c8c9404d86560bd417b8003016601bc01680690b5a0084076804d1cba0f140cf88631fee47bc418827d21760d343008076809b01d419582f505ee000c059806f005a01a41dd80ed045604c4101810f016a218c436809b0fce42ec13e858f1fee01348c940b5801e16b41dd8901089210ec05a919280eb003c19582f505ee000c059806f005a01a42d683bb004203b45698131040601d48c9858f2176026c3f88111033e02d62d48c98813718041a691ef106201de13382cb05220c1495480f9213101d600180b301da16b456982f505ee01bc01680210892218c43691ef0ff201dc08890bb033e09f464c4069877601d490f8131001e01a48c9842d049901a61dd82030b1e42ec2d480691fed01d62d6802101da39741e2819f10c621948d78ff710621f2413e90bb069a0a64167402d85de0bdc89e807505de0f2c00180b300de00b40038395224a1a2401080ed095e10ec49580cd11120f1c43188690e6a20c4477950b2a2252a404d83ab07ee0144ac197c528b901d600382ef227500b61778007227601bc059800305de01d41e58103021e02d473b802d224902d617b82e105de000c003808901661a2406e83cb00de040c03a810f016a06440bc827d031616ac01080ed0456014408385f90b62039c09b418b8dda46e416441799b9a3f147e383f3005904de13e80ab00da01fc75f879b2539041e06e800300de040c03a810f016a0f2c0c885ab01660bbc2fb85f50dda039ca548fcb02f223f205ac3cb000601bc01082ef05ea17147e591250bea199c073927f016a44ba081c0dd079601d40c885ab0166000c037802101da0bbc17b82f50316064c99a88312a160c141e5802101da08ac09b81070205064e07686ed27ee135c089418b8fe24fdc0894179804203b411588312296040a09bcfc513ca3f1a083c0e70bf1040e05594d100da01fcbb9879b20ee1f0a06ec3cb05de0bdc17a93f70166000c037808905de0374b2e809b9cee00b62d586890042040c4018d2b0e6a1cc4431802d10c901d61e580750c02026c06ec2ef2249))) (q (ReplayFast.packedGroup 6 0x2eb471e811117ea2a4c11085bd0a2e028434098132eee257c2368121291e492445f808b10be5a02050c0e71432084c30c863908662ffa039c17b0e3213b41a580e714322fc4058856b020e2f3c1098be10f7e196400386ed285a01cc98f86390c6a2ffc8e2926506ea1cb434e92f90a3e55c40959403025a2a4c57587fb284d01ce0838bf1000e1bb4bbb8b4f17c2039c50c80b1179e084c5498aeb00ae05649f18bf4800f041c05085d501d2044c4a186590f7617bc0038a19179e2f841cb821300e61b7c3ce942d0376325c3918e8d17e22efc5fb856b016205ec09b8a9300ae4f8c5fa813510824d1209bd76708c501ce0078195000e2f3c3d381131432084c05080e9128617bc3dd81070cb2484c13191f304e209b471c91fd177e1c8c1ba8bf726fe210c42a83a706561c2a003c195014203a408989430bde1eec0838659026e01cc52287a7000e484c51c826304e209b41968e1b23fa28fc34d872306ea297c9bf884310aa0e9c4309569041e313c50389f524925e54409400782260284074894300e629440838659285a06ec52c8e8d03360d1401593e3000e29741e78f768337041c08989430cb250b405080e903763a340398a59148a29449f18a5d08c60f3cbb3802b000e27d419c8f4c80e7003c05080e9056a044c4a18cd50336041c32c86df192e32a41cc85ef0f761e743918ceb0ace05eca1681bb1d1a3394058807315ae47cc99d82a103a70bac0a9407386560d149f18ac919d2083403941bb8bde1eec32c879d0e464ce4a08897109ca342a0cdc00f056a041c08989430cb2028407485ef242609b4654827123fa1c8c675817b0ace1c4c70d869d1c72321c1cd91f304c633540ca87bb0336313c0dd8ac91cae0834139930f09ca13a422d8ce919ca02c403941bb868e2b5a0cdcca902f60854b6b9473169a232446287ff1086448c1ae8ac906e2048c0664195822604dc6798a67056a2ffa089c0a10852041c05f806101ce04dc07485d50c2659640e9819b03fa023405281950a2e06ec111845d0f7a3a840ed8bcf15923394102805b022608dc6549627270d044e0078809100a21f445a934519d21b744f794c309d211b4725811283b7039c0308379041207cc100880524d2210c42b81db074e291c72b420184120de40838237035a330c0bb826d0dca2fda0f9c00f04120de408380bf00c2039c15b8ae9067255a442c885d0ffe203422081ad1aaa05cc86d41bb832a145c07381fd014a04dc0cd8429020e02fcb2c81d30c2603a40dd822703e5065607381fd014a04dc0cd8429020e02fcb2c81d30c2603a4100822503760654113c20906f2018493c9253118a234472b884310be291c0ed42259fc203a2100c0e91fc207ce0738429020e02fcb2c81d300c22b241028cef026e066c3098291037606540f9810704da0e040c2c1850e4a43620fec13701ce066c2148107017e59640e9861300c203a414890ff233654cc20181bb032a4cbc46288d11086217c0ed8cef159207cc9c3878d2ead07ce99788c711e249a44628843011632a438b817509d65b5ca2b823724c24a5c4df82692e2e52a20edc06101ce0de41d3832b1cae5f5c4ec82c528ae330a0cdc19b19e506560dd81d3032a14dc0cd41d383b62c4a0ddcd5f17f1066e6b382b717fd06565708cec83171b740a8417984fe4ab209bc13701fa003c09b80a101d2041c9ad8dff04e2171c821413781d2028408389430cb217bc72191fd241a09c490940e997fa03a40bc40a181422ff409b817994ca0ad4678413781422ff4074c0e702f23592050c137020e062c0738061017e00ac0ca80ed037603a4050819b03a60424bcd8d5f0806347c0ed81f319ce33cc32388c724d20ee4654938704da1e14330865d1fa61e420f9c1db056e0ce46b38cf72c0e352a0e9c0e703a6076e6968b6c83a7158c0e988a11732347c6c1419b80c2039c0f940e9801e04dc0c58195037603b4030802b020e02fc073822308ba03a487f978327be0f24052819b23120a740ed81f395d20adc56441db81ce349407381070522016c78f95591eea1f44276856103a62db45b88b650bca148c7c841d381ce043c63041c5821e3c7a0ddc061005611dc08340a1831601840158195020e1adc9ad80bf270a022c00180a081d3062c030802b020e02fc11180e90d6e066e75b8106832b062c030802b020e065487f819b0d6e3ada0cdc00f17c201840158107044602fcb2c8b131526039c5fd8bf327be0f240878f1f219e09fcaf7419583160184549802b020e02fcb2c8b13040a2ffc5fc8537033606545f99279021e231c93483b9177e076c19596a91cad066e030802b020e02fcb2c935b270a098c1fd41958d6e041a0c5c943020e24ec31a8e390f76196428f870e826f04dc0c581938f6e18e4340418b826e062c4a18193020d028613d80a083274d6c13f915e826f041c32c8137031735945fe8179856e33c209bc1070cba198435a41158f7e1a0a089d6e919d504461068772820f36c463141038c6a1eec33d92b081f3113c6e040f7824629fa076c0031ba503761ee8a5080ef19ec007875f00ed03360018302817b16741399812816b10346bd89168167000c524409b8036245a047c4a920c5022603080e7059a246203bce292fd65adc2b640758c7207ca039c135280e13da037c26d044901a6327846a809b) (q (ReplayFast.packedGroup 6 0x3c2464329801e0fb2193c00f084d0676007819c81c3003c07040a3801e028a0b4c00f02d10c7600794208627003c88e41b7801e06da188c00f20d10c3e0078e36860b003c24442f5801e47ca177c00f1a750b860078fa4859f003c3ad42cd801e4202165c00f20b10b2600789cc8587003ca7742c1801e51da14ec00f0ea10a6600794788297003c0a54293801e501213cc00f272909ae007875284cf003c9404261801e49b212ac00f207d094600791e08473003c82b4237801e423a115c00f06dd089e0078dc2844b003c6da4217801e366a100c00f12b907f6007887e83e7003c69041ef801e31b20edc00f1029071600787d88377003c2c54195801e15ba0a8c151090614420acc123149104ae29b820b24f249ac11b408f8956023a090c12307690226001808d050e0a2c13e80a5015210a4044812b032a05640dd83cb1c5a000c003856308ba07148a890cf1e5a04820e2c0030e1a018407383010d72076c5538b2d1296071423041bb8006001c04680e7081a419c74d81db1a0204820cac003254a0654390822e832b003c073855f0ac21ef4362870d0bea0f443ca412b800e022421480a9014a09f41458287011a018407392ad0376238c0ca8725254a076c596853f03de04ac1d281f32ab60a4c5ca41f384b6093c79741ef800e039c596853f00c22a9c952842923aa4aa4bae82470b2e49641d481ef172e0e940f9825b04ba3e420f9cb95152a3f7c5eb41ef80060ba4180907d06d106560038429011a01840738003032a0c040f781f326b63a6c76b41f391c62cb495481130a7e0f0c4578239228107bea8e8120832b0184471800701ce07bc06686c50d722ad40ed8539032a2a9a0f7c2eb298213341e487de8377001c00186df148e398c4ec8e1d11ea08f417482eb154e0654a419220832b2e5c3a18b4504b604dc3118f9282b30224145828700064462044c27d000602940308919148e55c40ed80e7160a10a41458287154e06540ac808905d20bac89980630cda387496b905f029e55fa044c0611232291c21488f501120c840318e33298a3fec6b0419584fa000c05280611232291cab881db01ce2c1457580a9037606520edcc6f26b506ee596853f026d066e13e828700060b440f74195800602940308919148e55c40738b0515d602a413e8287011a066c47a81ef0f264d6c0ca419b960a246416882d321b206565538b2d026e081431187a3270209e45de415985160a1c00192a127aa401a09bcee3191104ae0738061154e081401582552ab62ebc31187a303622f5a090c0e7165a0184471853f154e0814015811304aa556ca0f8bbc8227238c1bb8aad0e8504466708d19179903d600780f4820f0814ac341018fae1bd416286a3019903c619e968081d31af42d140dd801e086477b4073802e34ba003c0730006250c00386ed0bf2349c0308aeb222502661c0810080e7000c04c807308c6041c03980dd17f2001c0748bcf2b7e2a4ca9093391a165042074c0dd00e6041c32c80e90712098404540e986e22f3c0838bff06ea2efc168893881bb01cc5fc800701ce28645e787ad28e2232448686ed020e32145d6953512de1bd41b885d50d4601d42318bff26720dd41368bbe813b50640b6409981ce01cc0838659000e313c04e8a4506760374a168099005603a450395a114ce1edc31c868102223b7204cc107000e039c04e8a45067601cc6278f4f04be094488990730cf604443c087b714ce568450396ed01320dd41c690ea81bb001c073809d148a0cec0398c4f042e041c32c8a3901e23d3c12f825122262aecb5390732ee6293c4fa813b04da05bc10c808a813b039c0398c4f000e0ad404e8c870b12037204ec2b5000e1bb404e802b15d62b2402a8f4e813b041c32c942d01ce03a408991dd02da4cec9c2809d04f6022cb4b4113820e2b1407383148223041c32c80070dda4ba434040e9827a0052039c45b020e19644138107000e1bb407487bf0cb201cc34083cb25d20e8c3f040738796039c08380070dda03a4642807301ba1efc32c80f10cf603b48ea851f105103c622f810681d301cc00386ed01d218d48e280f10056044497495c48223041c31a802b01da08fc42840f18796039c074807301ba19ec1e980ec81d30f2c08380e701d209bc32c942d01e200ac2f682211f6d03c60838659000e1bb43df86812efe4ba48e287e105c24be2074c1070cb2001c37680a18f7e1a0497482a0813320ec654407381ce041c32c80070dda28645f08bf100e62efc13682a1219e08b404c8c85175a484c36985cf070201bc162834f061e2a4c41f93dd11624e445fa4099820e19649c281f703d207c413682a10f7e08fc04c878b23ad026611f89d1063a0262039cbf117c2041c5e78659000e1bb40398bf7014203a4bbf811117fe0dd407841118f7e1c7c93240f181d2039c50c8107179e084c0038bff0e2e1bb4c09977f0bee4ba48e28aa916c24be40fb8263058a0c9c1ac832b10865b0a074c0e7020e1efc32c931f0c6a47149328723155208fc0fb851f064d02860738a190162041c5e7821312da1efc00386ed190a2eb4050931f0c3218e45ff871706ea12140788bf308422fd2050c34b179e084c2ea96a706ea022c0248bfe80e70d2c0738a1917e202c42b58107179e084c1cb8be10f7e196400386ed09da1c640bd8073190a) (ReplayFast.packedGroup 6 0x376c0cf81a51c110cee1a583b5077615ac2b283a9099635a2100c34b303600141f5875f08c60ed46ed85670aca0fec6ab8559085e12e410094bf1d7508062b285670ad2360400282010c6a37ec1f1833a87f700141f5846306960ed42a683fb082a1d7c235838d193510563af80e70cfa195c33d91a10636278a1f5c007076a0fac6ed440f876a376c2b3856507d6355a205c3bd1aad0e8e1da83a31bb510261da8ddb085e10e47604405876a376c1d1800682a310843c1815088071d5433e863a87f715a42b28d330ad215946a983bd1add0fb67148ee687d710ec77343e1876a376c21d84391de50f762b385651aae361c5bf809314de039cbd98d8482e3182401994bf0e0205c43a5855487b3171c8f441518f0205421eac67f283615542fb437f889e00f41bf425d87b209746dd434b86020012079c68d01e61202019c609069600ca1cdc3f1073617a21e3c607283500161e5800484bb15ac2b493ee800b001474a825d066f3b6c119c437000d00160028e9481c701fc03e8232800b0f1c77680e31b66008c0028e0307aa0cdc23c88031d9e218c27f87c524de0dac2278eaa866f0fcc1fb8eab03f63b82002cdb3004600147738eed07c20fcc1fb8eab1dc2171419b8ecf09460f3c75d8969089e03941ee43378b8a592c19b973b00c25d94235858302dd0f8677684791d9e592c030803487bf008c0148d9887bb141c95541fb889e123c28384630b06089a071c3c701c607ec2cd81eb07ab00147768ee71c063aec01484af079d07ae07181fb2f4607ac06e845308c50f4e0718034879f0d944419574878f376c12e83b5078710ec00343b587963a521d4c56b0aca35ac2418d68874315ac2b483e084bb001477342339c46105c747400587965e841d48007085e3aec14480051cbe39dc11983a51dc23bb41d48233000a097437883a11d56113c386856b19f50ea61448eed000a394c73683a504663a74378825d0e1a2f72119c67b2f420ea4003823305323a521d4c3a90cf60014849863a875319ec83343a3885e3aea1d0c3f11bbe0f6214cc4391db5067614c81490a0a1c8c28085d103390e6e91683d887331ef47f2439587e20f62155c60317b20aac626437f88c629dc2c0825486fb10b4003436f885a103c8f285a086d715ac2b4803107e60f6a1b2c42d081d0d8ebbf98130d92170405b419d9c76067205dc0bb06c645920e0c1c122c108ee2cd8a7e83970184015938c836f2a1c3948dd082b30184073975500c2039c19c832d157104ee25f956a8273271c137836481bb000c06e40df8f7e1a0206ec21913c2037c09d81cb043203740b581390966007209dc011027606dc52440df8006037c008815881bf072c10c80610b7a000c06f80dd02d608ec09c8a3081bb057406e40df843207dc01b80c501bd0d964fc917a8397048cbdb813b251e08641c68eb3039501464a58945052201421aec40d0db22b5a1adc6c32bba0f4459486db0be90d660b984d082f30e3ca908faf1391050e0a18c6882e7039c4a5805182f2014403080bf005659640b9838f08e609fc0c3835906d62bda0c3c47300c200ac0c343598b3e02fc030802b2cb2039c1ac836f0cca17e4001911286b35e0c07383c900063a6c4148364835b145c2e5417380a205e405f8061005659640b980e7035a2bd419c8d76835b05e415b805082e705cc030802b017e088cb2c837116824afc9de835882e7018401580bf2cb2039c0c38173056e2de20c3c27d21fd05ce03080bf0056088c87f80a5011a46f414f878506b64d2c28b8173148e08f40c3917a82e7082403080e7156a314c0b981ad24d2215cb42890f1afd0d6e05f91bd0f0a018401582232cb20d662b0858482f3014403080e71736304c54b80bf0f62083c0159659162e0d640bc8c1108ba43fc5f98c01011a0d6c60b86230a7e4e0c9c08c0f300e2f021adc06100562f9405f965907920d6422e838f0b3e5e0c8dc417997e615d405f8061005659641ac8b17152e083c0738c130f6214d42be88c711a223c442f83a7128e2ad40bc8c170c4631dc2758c0f1fb22f020bcc38f02f234fc1b54359962e39e41b9897317810b2e2a48462857b24b4003422fabda001a029c623035d01461be845d06b2341c0308acd18920df466c80bf06ba2d4467a835b19fe014c1e783e919ce1ef411189a3134201420bcc17908e5014607380512061014e0308acd026a02fc365878b0f2654dc9c391bd115632b4131827f108a4ed41178d0880a302fc1ae8429017e01840678cc11eee0294261805b00a601441659047057a45d4085840510550d6e3de822301ce1b74214835b20610df61ac8d071a06312405f835d16a2118c3319339270e098c656836f2dae34221b7d339071e09fc1b5435d885259621adc0bf188611dc05289ef2986518c8bd85032f06167c2b043598dda039c6828cd90bc233640308acd01ce251c5e985f900b6444c7c58b0906910d5610881350da21ea4ac484db274623244628031121a224409a86d10422136c6e487a928a2212c28793a30d0e1774010840b2aa50d4e0ba835a86a3304c5e982bb1439021648f84b70171003e00780848107003c041434f801e146a006c00f001905260078148869b003c1f541eb801e07aa1a5c00f09f507ee00781fa8467003c11941b5801e06d21a2c00f0e090cee00784e2866f))))) (q (q (q (ReplayFast.packedGroup 6 0x6e60e087bb037a58841e481c3192e48e40d981b903e61c0c06641c38f760704b1080290d0107061e4803d008e000c00d41bb8f7606ec38186fd02fe2e040d941bd8f161b7419441bba4221a4c32b96fa83731b7c1a181b38f76006c38581a1844a45420b8cc5f0ecd053eb2486f88297476c066414987560eb48a3413181f2123c2278013028e118c2838583061d02de1108ebc808319ec0a4816d026201049ea86c70f320d8a020c14902da19ec09886c70792375c3db80e70e2206ec96e80b70e3e26ac18a81fd14fe0bbc020814f04fa052a0a7c14902da571433d8dd70f6e4b740738315261a04c4363871f03fa0a9c53f8799037602dc96483c9064a057c0b2829522561904298910b19b5052e04589088263039c18a8130829319ec6eb8123024e046418080630f6e039c38892dd0e3e0f2400d81611356063c1a641318606018c80295c5261903ce92182b523e103be2aa85f481c711541f3400180026012069c00101a502ee000940281670004408408f8002078a041c0010fa501f67fd846080f701ec00180ee80f70e4c10c812325a602ca032c03900c901e614d823680ef19cc3ce405f92b604c4047905c80931ebcac9946c808302ec0e040338c6a2082014c0e70c6a0c6c41040058622157a000c3b500be00042e280771dce001403d85f6800b01dc77380791db6000402f8005009200cc24d84c70972380c0208029089e0f3c75d40338002017c024807d00660106000805f0b8a3bbcbdc403380fa01e476d800500be1c04020941b0e9a1bf403b8ee7006600042e2844f1d7610b439185b70ac2071c0e484e680fb01e476d800500be1c04020941b0e9a01dc77380010ad6159ca0e81bd0a02160c21682c308ae3502020c0791db6000402f80052c42115402084632f725bec2c186930972296cb7c407780f23b6c02f8077000901e60008079000d01ee02f80050e02199c33b83d52422386c308836f1d7501e6019842b086e3aec1858ee680030004755405f876a017c0258003000a0bf47708e771cbe0d2c12f83a51c0605b40a78a8e80bf3b8401980011d5636cc28e8ebb00be0a2c773405f8cda0dba024c5c50be10076030859a800301f4767801d0092000407983cd1ff6097443c87dd1b663b84701805f0006397a00ec0f300020014349803309824ad403c967b05f206cc03d89ef04c2007203dcecd0065007607d8171003a006c23f4079879a001434984c1256a4f743c58061286a0004019812305f25e8c04192890a250006000803307a6380a000c1a1009201f40198ecf1dc20fc41ca839b10e6126c2558885037a000420b8ee7050a38aa024c00500f21a4c024867b1a8a01ec2cb85c329fe100c3a592dc80f735142f883c70b4501260248ee680f3012403e8ed5051600ca024c07d1d9e00143498149085218641e6803301c6012470a97a31b1e534c9598e6527b90126214800500920c546ca4049885200cc024807900f608e49484049800a0f34a318ead00921b7464140e38292027c214800509720cdc00284b9093600cc07985670aca384474c83a110ea21cc460888501c602ac0c885770a82150c218873f1d1e39b422982e1038606e47058fad13f2291c0a5414981e6080474a85ad0466126c0a4807d000a089c1ef83c510c61f141b58daf097236da113c005098e1304769420181e63a546d98149000216b41b587c510c6240421b807d1d9e06f60198edb069e3aea0d0c0f31d2905c607d81bd015505260798e9507e636ca000c56b0ad216b42168365082221bc1ed8863000103ce002807d079212f4767407d87963a54019800501e6126c252849d1c063b6c0e382ed01ea0bfc72280611cee2cbc4b4807d1d760edc71540f3829211ec07980051c060bb47224149913a21c41b583a11b66027c70b40339bb60ed41a581a11d5600cc70184a508f60e6c44e889f1dc221c443483a11256385c1ec8ee68067001420281490066160c0b88ece834300cc202844f0292067653b85810b06141c113825482e313fc592832682930d2c7018ddb076a0f0c7738edb00660014202860908064d1c0a483b51bb6159c2b4843903422d945b4815116cd05261da814909563b6a0a4c34b1c0500ce1da85670aca052469a840b0ace15940a48d710ace15940a48d35076a376c6ab8439006606740b840338ace15942b581491ada113c2b48d810402376c0028edb09725efc1ee8033081d06760a48201000a159c2b28d572a0e10220b8c40f0293001c14c814904020ed46ed85690aca10ec049830901ce05c40ce8a6c8613118c6ed83b50876052400283a308320fb214cc14904020ed46ed80050efa15ac2b4856516d62df45b9843b053228240738061170a2a045af83bd16ee12e49ff8b372c562e1cbdf8de90612113c28a42998aca08045b580cf08d6376c1da843b040215942b58b730ad22df40a4819d9dce195c33e867b0c6a06720a4c201076a376c2b2814907520cec14c8b6a8753376c07383b50aca0a64530433b9bb6024c00341718ad615945b98d43012629a20a4c201076a00142b4856508d6018419d83a916d62df45af840907c20ef420c845102e22ddc201863b0d7605221d4c46b00c20cec1d48007076a376c002843908120f8473e84190ec10cee100834b076a376c2b5856516e6350c577833b0872043c70443a98696) (q (ReplayFast.packedGroup 6 0x6d613a83688243019c214806b02c2095c33d879f0bde1eec37e82730b3a0e7416792f11d9206d4090422f8db617bc6ee406582ba0192114c6590caa195c1249188804b1b7c1c096a905a212d4b1b9387004a4a62112c42912320cac7168ab125320f242318ffb1c021ef40ed4201846623ea0fdc38b0f6a1b0c1c7878b0b8639a20f5cc2b17b65d0c92941b7871a033202ec0e703b201720a9c033001105063bd8a36826357443118c5481d704fc01e84e881b727b4a6c405d80121d643af863703ea0b3403091c51231011e214893c80631e8c0468153036100be11e82dc804707c44e383170401002e413865900560184a154009804600247a784290015008e0048f4f01ce008c88a867b051609fc1e5978f1f7a49c487c800708c22b94217968b06fe4422011c3cb0062442430c80e700123d3c00395ed2f460a1c11d802a8017008c1e590f908ce001c0059115005e5a2c2279109085e3baa017c4671d36504448b4023800e207c23583bb001644541458fbd15ca10bc88484670b06160430494bf08a241ac2298e891c521d3c9ac85510eca396c161976906da32dc5ae90eb06e63362005c3bb00123d3c30c842d086e57b488481eb222100260179115004600248898e9b00160f2c87c827d008e44249f082a1000e10dc230911107e607ec8814047805e44541e5803186fa43e2017c28b0015008e1e590f90046002c00491130096199c073801b0cf6075c023827d222a4dd48518601087a10dc01f911080170f2c0049113005e445433d8fbd21f209fc8518e9b20e6002c88180070b8a43e47de8ae5085e04c4884402f879618641174009828200bc40f8009049a4452017c009222a0f2c87c95ed085a10dc13e9109222201fc9f0846126b64ce459882cb01550026017907300960f2c87c802307ee09fc14590a31f7a24d412f822900e200242178ae522122cec88180311376036cbfd84d501d611c424d8493221d00be2dc802f04b208b42ea804b028206dc88a96670b4a3ad42f588e11dca1f6c13e8fbd126a01720dbc22d00960f2c13f828b21f23b9449a8f8682830fdc40f404787963d3c87c83f307ee050488191130cee011c3f0414187e60fdc88190712225044e08981b70e85010e02183190b8e4dd4125814105ba089212ec1d726e902064619425084630fc040917a82a315140a8425584c63012128c2110f5615fc46488ad290e1ffc368937307ea39ca123c7b513bd08e68868e35054904162588bf7020a30a211bd831185e14e46084233aca6089e0a08fd0816b0184b138003103602d4413919682af3ae419a8156844b5dcc9ba8d4d158a4364aec95fe84030b6c06641d78cb2209c0e781d387961f820e7c003039e17bc0eb86df15ae0bd499d81d324e1075e0e785ef0cb2484c17a83d104e247f20e7c7bb263e196431a80e70f76147c4104169a7c6482c52d8cb90886075c9b34157944e29341968a3a82a7188c0034049821e14c4024411d877a5752019c32b003e04749a0811d065600ca08ec02b0656189c08e802b1032007c93d8d60823b0cac48c807b071a08f432c82dd158a39448de8141023a0b4c0a5c14b039d007e1e5832b003e1b8203ccc4b15420cf45ef401f844a00ac19583cb0036171c03d8157003e05a411e815304de01e20a9c7bb0dbe171c8de8153226208020b4c6df02d2009200fc157065600ac1e5801b17020b5400f422580560cac1e5801b00f6079c0ab97d702d22e0434a835c82d31b7c3dd85c70f3a44c4391816904030014bef41578f76055c195802b0796006c2e38247285e293c138838d060a168a0abc225065600ac1e5801b123204a44a385c7023a2edc562820102ae1ba418f91c7060218ca112c02b06560f2c00d85c70f7604a408e8bb7044a091ca1797730c62293cbbe8313221a09c471c91fd0e4609fc17782bc844b00ac19583cb00361b7c100c11d158a0ba401241fd956e4faa0f9c1352b45078e3a6875725b907261628352838f07941d941c3800603de1c680f682d70aac5198a22807b018409f9267252a05ac01e89ab1d010706546832f174d03be3c6878501ce03ba0a3c413000d050eb9a9533028e050a0dec011246d04162998c22805b118c03589ab01ba02aa002c003000a00a43dd80e728ca4d041e58677020a347413980bd037a006c016859b0f0d06f60de82cf0c22114c96786df237a504a0dec4590ee24722082c00300524d04231867707962094a3281bd0f76041417a83d50e460704053934701ba0d1401680692425070623186770796039ca688561247216f400d81e9237a4dd2082c0e70f76520c082926f2da25e8a0dec003000a039c36281b9079619dc0de846328fe520cbd18104837b039c68e81bd005a049405541bd81ce347457c86c50f763eac38583d1007e1b7c12841bb87020b6406641b98052537a0d9c4c923be1262082c02904fa362a034c23d1cc5001607380350052519408280e7000a51fc22d96a2800b00a4a3281050f76039c03484630a1a115c1e59669008e1c0c1608af309a6133c391973b0009011e3dd801b0366011c3c582c8820b039c0dc8e1500260f24014838d29be52bc0dd9641020a03320dcc1c10f7606f40dc81c30e0e0bcc8f341c383821eec0de962125ba06e414083c901ce17bc74692391c861c8c0d990cf08b61564381805f09a1) (ReplayFast.packedGroup 6 0x94407880150d820e64bcf8677058109461b88373178618e49e841d183a22c5c2908b1b04222c7428b8250853b0e3c4c342518b9627fc7be868b163d07461088b1d130a0742126c20d002a09349188b1f08b62c520e8c9ff161e0aec58f8639071e0742126c7a90cce083402b8b3d2405084628b8535273a14b49ec871f059229d4108824d0d5200543d58d91163e5624464887d121a0b0c548829d167a0b2c1289583086e2c6458583f909065aea14ec01514ea25444a983551632120c9058274849b18e430c8a7504221c7c58f8b112b12232445682cb03aa093458c81350d820a7436586db09b217d4236870d05e2133214ec29d2bd65d6a165cb1f002a2cf45488c54859315d4030846b0c72145c9ce93d90e3e36442ba806108d50b0e36392331f710af658c815116350aae6148151184102de94491dd016d0a9ea4a80cc83e7174c3bb81f285331b7c3628343290505c636d8170852b02b434b90b4850314fcab4837927d109d648c82618692002212fc0e700da2f6c58f96231865095e3d98ada84ab0e0412b417982f24f6a123c1230975046e31c8d30801b1b6c0064027804e0f0207fc0ff0235087e360824681c7172407140f1841e03c2105d35b1f8107fe37085f883bb0ad462c402f800600ba0c9c08d03fd061e16883208237137c914973a81870e344c94015802a30c45ee82b1174629c40b38c2d0502061c018401581ce289c0798167185a0054590935901ba2a7c5fe80e7043e00ac5f69309133a30541e483bd071a3d5a00ac0e7144e2f740c88193186a0de45fe860b03ba1964105801504be2a7a00ac0c3018e07dc05687a701ce289c0b38c2d002a046c89a92d100960cac3f7420ba70a46f412a8bc883bb039c8bc419397fa06440738a2702ce30b43058193181202c40ee85510a8e305461384fd077a2fb20eecbdd01ce289c31c8167185a1efc0ee931f247d07760b38c2d0f7e4b24bbf8bed01ce289c5ee8193181202c410981910c1618e40b38c2d153e01ac984840701b2307c3f592690cee0f2c079977b071226545e483bd1c0e30542948151184d064e0b3845b1859059e13a8b21032630d40b38bc903ba30c438b837704160a520eec2751642059c5e48175032630d41bb87a501ce0a64513416782ce064c13a80f3144e039c0184167832630d43d28275164209b45ee803106f2039c513933b03d207dc06380c32b420cac1308a9f002a046c0b38bfd0096473a0c9c1dd032630c45ee82b112e62e8a150d63905370e1437386e31f5d07765e48bdd04ea2c840ba819318620dcc0ee8a2700c22ff429a925305620cac48c8ba308e600bc2cf41dd8aea064c350827505322c820c9c2751642039c5138bdd0f660a6c0c986c711e5064e5ee827516421ecc0738a271b42064c0ee829b97920dcc14d41dd871e18e4479872106c6513a0bcc6e702f103563d98aaf021e14c4105932701aa077214dc17505335b3c5fe427584ea0a0214acbfd050b14ccb37428198622f7453882b100c22e8c015847684eb01ec61a80e70006289c5ee8bfd01e6087c7f680f70065087e1b8981d03e301bc9dd82d7018e28c48a641dd9192231c3ff926902aa07740d440a18a6251b443b8578802b305400a8b2103e22fb407380cb181202b400383bd0c1613f461380e7144e1964333898112fe601c5e493c1180a30b413180a083e300545908bed01ce289c0f88c150c3218e40038961186a182cac7888f111a2f7440789210f4e0de44ee874717921c4cbab4015982a2fb40738a27002a037400383c9153e00ac10f401597ba01ec61a87a701ce289c06380ad182a30b42978015011a019c4e18eb326122a7a00ac0e7144e2f7403d8c350f4e51c4468885f002a2a7c01580332612000c7a74015818e07dc0f8801514ae4604195837110c109860678a710cb20e2412fc03101ce289c0798659186a2f74590837904121e9c9848275000e024c130825f0baa2f2406f98070c3206c46134275829a00c40738a2701e6199c61a8bdd16420de44c0897f185a456c92993c112322f24168838100dd09860739309029a00ac32c8a2706f2097c5e4838104da01bc9c28f6324e20b44bba425f8126277438b88051016210c3f693a71de900c661a8bdd16420de410487a718620984b5f8061056200ac5d190ff000e0234018853f0c464e0412f426198622c845ee8c35185a0aec513806104c2188c57595a084e70434a5d426198622c845ee8c35185a0aec513806106f2082455596711fda13ac61389191fb22f2212fcbc9300e309a12eca9d144a015c5f54259871a5b3212bc18105a228aa127c12915b9093636e8f8280731efc07383c900ce01ac01c92d1098a4b220cec44f033a118a125c0a518d2382ca6142498006002204bc093012d08ee12e801a846714f460641c18b2e08fc8c141b5955a07045dd418fa9b601f20aec0bd02433a6c21480b500d502f6214806b068e19ec090842900d626ac18a83cb02ba05fc17e8273017a263c13d81cf07a24aec30286171b5213420aec121085201ac0e3867b062a027c13980bd27f613d416f8303073a0a3a090c42900d626ac18a83cb0f761e7c0b0815d00ce59a433d82572e6a00ec09083d103ea0d74a52812325660bec02082e9036a063c32d828f205a057c04b90892ed208cc3a1808b049e27a2119cfc9000d))) (q (ReplayFast.packedGroup 6 0xac63e965881fb30cc38b87a70142304c036820f00c2154c2a68c2b17f630940bd9801180e0304015965881eb02841278c12814303f45da80a11856011c00a80f526b230cc355822300da050c5e3960b0706060416887810f1a1cac1b38c2513163074724936e828702846158047002a03d49ac8c330d5601b40308b05041e1c5c1ba817107dd03f60508c2b008e005407a935918661aac03687ad00c22c1410786d32e0237cc084837515ba2f1a07ac06d014230ac02380150f5a01845828b1f04be043c3dc8bfb003e0c1c5e380fd0e424b7414d8260814301b403087b301420cacaad81cb163e4c045578bc711922314ad588ad116a03d460e40a180da15d4107842917f6007c0e58b1f03d6043cad080a12b8e30cc09ac08d176a466caca40f580da04d43d98061260207cc9948bc7184a3f64aad404782861ef402380f4828730ac00c8009185600640238143182503d660980f51856006400481438f6601b41a181cb176a586c58f410580f630ca00cc06d00c20cacaad86df0716006461940f59826018407a8223269611745f58bfb180e0ef41e480092ab605a479695d71839011e5ed86c517d601840828c2b0f7a03d414c839908ba0f44aad83cb03b6011a082c06d000600647168c33081a07ea00cc72f0aea05340158143093600241d2955b004a4e345e38dcf163e05d44ba86910b5614dc23a80190209050e0a6802b18260024aad8025271a2f1c9808b1e81eb0184015832b00da083c22e80f517f6301c60e81430316304a0a1cbeb00da04d45fd801f180e072c58f810f02aa1fec3fe844d24d202b40ef81a9011a310a07ac061005611746038bfb0f7a2fac195806d028640c40ce818b18260f240ec8413271a03d4b098b1e83171ef4a3f962f03162c7c7908c3283171ef4a3f962f0d4e2c7c6198189870e30920b8c01f17f504b60968a9d2b7e494c00a832b19a2556a096c7b304120184512932f122e231c4b9926917f626945e34125819e245a08ac6d90b321c240ca838f2bd6461a082d2fb24d64c12078c011047a3872061c6ff192d02ce8bd8e0b058d020e1108e88803f020c03d80830a2e02cc00f8237018614e437982308187007c041823701ba145c05980c328fa251c50e8bd3152e305c02884d100564c8422d83c90cb239ec5f28c0100ae505c04681931cce107a061c01f0186305c2908c28818714e42938c0e803f03c429980b30106145c08a810514460494061801f02e204b40c4816a825b2a6c0968bd90f4e0662096c12d026a062c60d419997b22fa454d8057269106269908ed0803f1b143dd832b02e207f400f915282e31b141e592768187020c094811501e214cc06187750c8208647db40c381e214cc08a8be9010604140598a230a2e05c406180af173e07840568be9002a2f6454d805713664eec768417197b21e9c5118259071a02344c98a9b02d6015cc038ed10fdd04965ec81e51445045607885270166020c092811502e22f5a08ac12903120454612418982520aec08a8a2082e304a408a41259312020a08ac38d2f8503c60598083145203c45ef82bb133a30ca078c0b30106145c0828bdf046a30cc0788c2f04b22a8408a832b067a007c7168014822b28a41578ba50cb254d41b8812904fa082a078cc2f17be28a44cb899306e20abc5d286592a6a0cac95781248167072c041c171092a03c404180e700c202cc293853f16360af453a8b0f16221a9c1078b3d002a1b4419e8b2d29e6601c3a140b382e21254078808300c2039c5918c3315422f7c29487b1040a30a415586a7002a1b4403c83b129e6068c900408381e205c424a80831646149c0598b1a810703c40b8853f0a52020c61440f182e2258458b853f182d020e0b88495010602ce4ff8b0f01e229d408a80b3065e0a6458540b393fe084c05984ed057a27fc22d8b11261613c458a411589da0af44ff8015067a2c44985824c81e32c3c08a80b385762c7a041c1710a7e28a4049849501060454118408397be28a427682ab0a2e2a840c480f1010605d45e5838126c64a94059902c81e328a40588c0b0167116c1184083826a0e5c103808f010602cc42e8805115a03c40d3801502121b1414c84cd177211b436b4189840e0dc43a18199257e5ebc7ec8ba5058a2ee447189b082e3145c10881d10a7605c48528c1117b2062451181ad03cb0aec61541ad8e3e18e46c8418980c22a6c102871f031218dc0d681d51c720a34015919b24ae085a0d6c27f0c32039c6158bd90f62018454d80150eea06b40c69711074e216442d890d11ee2fa42f09466835b2f6481992a7035a5c44a9d4189843e06220d6c46d090651ac60d418980c21dd400a80e718562f643d88a9b040a2fa42f0891f08c64ce4131826d178a5c440ba83a7188253ca0b8c1ad0a2e074429d852902e20d4428b81d10a7614a412886c7053905c6128817117a628545e6848b09de05445478bd5080e116c5e8417184a205c450e8be501264b2c7448a9703ca07a422d8057269e3004200902d01623bd43f4889127964cec1ac417184a213bc0b88e8903ca07a422d934f205a4cec0c4417184a21c7c3dc8e8903ca495c16186c102e2085a161c015067a002418d8d9084a3303c51080931442094422d8c2505762f5a128ca2117ce13bc54c80571806119c05884071dea30643f6885b17ae) (q (ReplayFast.packedGroup 6 0xa3c1378e628127029c731408380da011c58f802100320004512800f153a08345ed87a701062f1c38b817101260cac58286df29061a8c35c87451236210c48b8c6f274e02ec0bd8c2527e208e4be1409380321c5c5ed87a7000228940078a9d041a007c609890f10ae23c43a289b90d4600541a182b28107011c58f8001014101b600c8bdb06ea2f1c0238b1f004200040f88916808f0064023837917b5011e010800f153a007c609810f205e06440008047178e245cb7b806e808f00640078a9d003e304c5ed9623002a1e9c0c896312f3614f408783071cc6556a010c019000228940078a9d041a007c6098371071a0e045ed8b1f178e1e9c087853d2c4605d438b823307720c1c00a8263100a0cacaad891726721b7c60380b101750066619838f17b630cc03d8b1f001e2a7400f8c130002289400c8c2b260203545e3832b0542556a00ccc3300321b0c007801f182600044c38c2500420e6460e846f022a097403584911f010086619807b163e007c609801917b6003c54e810f000228941958343176a04cc48b80cb0042034c5e340198032003c54e8001144a007c6098bdb186601ec58f8b05002a035461589170042046c357899f0a4a309200cc00f160a0022007c00f163e041400c8371008e30940078b1f01ba30ac00f8c130002289438a8fb1048e005200cc01f1826003c58f80dd1856011c61285190002289410a821902462f6c00c8c3300da00542bd81cd0d5623245e3890d26361bd40cd8bb480db003c1238b1e8033003c00c404797b60004512800f163e03746158123043201ec6198183008e1e9400f8c130a5e0abc5d092bf25a62f1c4fc837522f6494c14a80c70656012c3154047801e0e3458f400f800228940c880a900da2f1c0ba800f18561a84ba18046801f01b45e3800f183a02a400a86d1003e304c0c8974301660cacab0813d0106309492d810925a1020e06880a9002a2f6c3d6819100da5d0c5e38001144a081c00f8c13010630cc29e8093072103460548015003e304c3558c33010602a400a801f182602ccab0819100da5d0c1108bc7001e30743688c2524b604247db40b3815200545ed87ad032201b4ba18bc7001e3074368801f182600045128207074e375442e8c331102020c4c68c2480db003c60e801f182602cc61980d11856188403640d1816630cc0078c1d01520054368801f182608845ed8dd506f20cacab08c3d027a4f6c0c38c250f16173c0c6839e8167000406540a9800211ac054832b0442021c00f8c1317d606440008a2517f60f24233811d208a5344662812481530d1c004400f8152088400786dd068e03aa007c0a9044204fc00f8015001e0cacab08e3127c6548437497db241606f475780b2801f03440008a2517b6003c619801f182614f41bc956910ba20340ad809381262fea068c0a917b6003c619801f1826042471883410eba2ed2007c0a9044200045128bfb01260644007838f1f96032cba140a9815230cc00f8c13185614c4000819100064af40689561019607aa068c0a91866000c6158bdb003e304c2989305118e49a4462889110861ecc0c88001144a05e490b8bc72e860b140ba8e07055e0d4c1ab924f122e5b3c068877904c61f4499c844b180d032e4b98916815330ac93c88d110be02a4195956917b502a66158001144a25e4103897b27822f1c00f8c132b562ed4054846d2f2a0054ab09556815349e446288b52dd201b6612800100d9028612a8916803f007c000846a808f5b3c5fd401f82e20004050801f04ba011a00fc5530aa2007a023c0a10056011a050c0dd09de007e00f8b1e808f2f6c0238b1f043a4d646198129071a0ffc8fc8f60808f000448b8bdb003e00841c78f60804306440008a2512e609da00fcbdb18660de40008a2517f6024c0508c250a8a011c00f8fcd0506090448b401f98660284612804717f6007c31280010936245cc038001144a024c48b8bdb18660de47e687a7040e2f1c0ba89dd180a0e4414088051016098c42187ed2672515c17d8c071f4202c4a5d802101b102860008a2517f62f6c6198379032205dc0929499100a210c45a8387180e032c3319339270a098ca26404780022fec5ed8a25050e011c5e3806db00e245a023c09306f21e9c10389dd072220143518843006a0a9a00fc001144a2fec0498bdb06f21e9c10381b1184a15148d4400180022f6a00cc07b163d00060508c13008e26140238c2b17f6007c00080470e3e006405480a118260184363838f2542075413f8b050dca07aa023c0a9163e0284036820f00c2033c6198047185614dc93c95a1118e556c93480f5184a3f645e38dcf0d220ee44ba85ab04e503d693c88c711e249a446288b50a6e0de43d3820f1c1e1c54a2a946126d6043493084e0808f02a458f80a1182601b4023845d002a2fec5f58c07077e4c6442e8c1d110205440c4401981522c7c0508c1300c20064023845d0aa215145828bfb180e30cc61295692aca0e1a00cc5170142304c61580190a962fec000cc2501522c7c3d9806d260a028460986c7071e201c5e38973174205dc464883d0ffe2344107812d074a03d408480cd058a0b445da8001052e0c3207ac061005601b408381352409006603080a9163e30ac28b930511a2217c619956900322c12054c07b01ea2f1c0508c1301fa086c054811f00c2) (ReplayFast.packedGroup 6 0x5b5c09583b90c32098c0468027075e042ca258f4b009e01c2047c06101ce0cac0ac8b050dbe03c411382bf13b20b14a2b8cb080af0244024803101ce01fc4e581cb00c2014c5c4842900ae4cbc92988c51086023a048c04900fe072c0738371168a4e1c136872518dd023e03080e70656056458283390dbe03c45418b07044e0afc4ec82c503f1015e024803103960184073808f009201fc07381cb00a62594c038b452a6a00c2024c07f0062072c15b80490cda1794029846319c62d2c33184eb270e329a024c2b70092015c029846280af00c4073807f1396072c030805317122b8499788c90ffe2b54a08933919c6448c0178c9080930adc02481cb00c2014c03f8b890062015c0038ae10c46546c3bc863d25ea605c9c38a7915b2028c5a34057856e072c030805300fe2e2405f8031000e2b84311951b0ef218f497a9387054a4d6c0178112809300c4073807f1396072c03086ed0bc6012402b82b7067e29ec93c88cb11ee2bac31184eb0ce22afc31e938680af00c42f180d70093178c03f82910062072c029806118960adc56a89b5136e2d6caa1811718aa232446285ab0ffe2434421814f0eee1b343678cf30c3a234c42688fd0d6226f4024939706f602540488197191e015a03fc03100fe02a406a82b71d160ab462885e301af04c400340d580c201fc05482b72e460cfc1568aa4815301fc15b80a90656072c0308053171201fc01883cb0852039c1568137154e2cb406a833324f230dc463926911e2009461d837709d604ac38b817512ea0ee494b861f011a26fc1d792868153072c0308053171200c403f87af0152035c99788c90ffe0adc23082ad1546448c61b40d781ce035609b8537165902a61a18008811f0ce46918a8280ff0f2c214807f01da206403e407f81ce3a6c0738003006202a40e584290bea17141008159011e039c03f8d1b055231ea03fc0e700fe5684596407f81ce323403f95bc8153039c0308b050491023e03080e715062c1cad08ad08063072c029842900c2039c0548031011e2f645aa8d17159e33b466e86230a7e179402d80d50656035c57190271f21035e5678cdd00b63e3206ac42901ce03540018f5481ab000c5718f52814702fc1e584290bca016c7cb8f5501de0d0ca6a81ae811f014c04780d5185d023e0e5805301aa2c7406b956910aa210c42c883d10ba0de41cb80a90562000c02980e7123e02fc40680611536072c58e8031171203845d9813301d60b1404c92e1178a05d44df808f02e64e9c36280a281d7018454d830d28ae08b45bd8bc481c3014c073891f03962c7401884290dbe03c411389d9057e4b840e48bc481af014c03080310852039c19581fd0dbe247c0788227057e55c41698e6304de436206ac2b7015100c6054806100a600c454d82b7159d00c6054803100a62f6468a85e30852039c2fc935d19b900c60e580a901aa0184029877501ce0adc58e8977006255a442c885b121a23dc2fc8be901761bdc96c81412ad2216448692d90d9e1a8c1bc87a3079610a439c86190c46186c0d581090d4a038487e40d580a630bc15b8d168153014c0738d8d1a26072c5c2837900c22bfc00083392ad221544218c7300a601840738aff1a72016c001805301ce34e40e58b85079610a47a48381199a4ed4131935b219e03bc41440a5850a001a051c0ef1dad01fe03080e72e82337a034c25b23a5014e00180610492014c72b8aeb1d06018457583cb0f7a117472b80690446039c06a40538492018406b80e7014a1034214845d000617e41e580a900fe088cb7981fb0146238c0d780530c46056206bc0e7014a17e422e822300d20f2c3de80d581de1e742fc96f3014629dc0a340a58796092403f800308ba10a403080a501d502ee2f085e50029029603f800308ba10a43de8e0101763fea03fc46100d2088c2148cc080d3000c145842900c2035c03f85d50796029406a80f51ff611845588069040103d606a80d700fe17541e5842910521184aa68eb681ab035c03f85d50796380422e842900c2039c796978307d203b42308001044a19b488f40bba532076a03fc0d700fe117421480e701aa03bc1e580a9011202ec2308e9b21ed02a6bdc80a90731014e029800081ab001c25f91ac80ff1ef422e842900c2039c9f0807f0c96109421180d5059e1e7483386a70dba0f2407c8461044a20a2075c4f3123103666b0800881af0f2c07385f908ba10a403087270011035622e93e12049034e336800080e301c43e78268813705fc40c809a81a328541728bcc8197083c09996cb0201031e36487570e9a0ca205dd68b024224f201dc02b0cf64c4474d95eb054a206a005c06100ce00ec005891681675e6c03340b181ae001a054c5c50bee17d433b81a10035017e319849f01f6017a050c79d149d01de03b83cb00064ba40ff838f008101de33d86770f6e001403b81cf05820574049d2a90c4d020e1a3835b2fed01b6a0c931080af04bc1af404794a6011c02d805913ed011e50e8057152d008604f80ec803f532c9448266803320648ea8a3d245d003e53d8a7d14e900060078a9d003e2ed4099806d17b6556c00c800f153a00043d3825d2691007e0368019001e007c6098083185614bc5ed925306562c1400f8c130032020c615852f008e2c7c01080010dbe2f6c48b825501e22f1c41c86190126)))) (q (q (ReplayFast.packedGroup 6 0x140dc8019010a512c0dc8677010a030ca758019000a0f2c0a34085800a19dc04480bd0f760f4404240898032519417a9828810b1e74049404d809a40a2012c025191501fe01280d080f3009404d4047804a011a01fc025007d00d6012803480ef00948774075804a122a038c02512a901be01289aa80db0094538406b804a2502034c0252f45019e012891680cb009470a4061804a02aa02ec02513fd015e0128a14809f00945214049804a2812020c025141500f601289f2807700942334037804a11a2016c01926fa073c00c94650796006c18e823b25521b7c5d840158032037a005c02b0016027c214804b002a000c0e39311005a3b0c0e281c3044200dc2fc804123fe05ac0098257001205940ab80f3066209945ca80af129e001a01bc067085253440ae402d802a000c005842914fe59a4009802d0026019c2149669013e03b400183cb2d160e945879597033e5344bc2402d879606fa00ac01517220bf4386828702b9005600183cb013e0a2417192df00164c4401b802d23fe0052016c00b2622027c214827b2151005601680310cce027c0768013085259a405c8015010a0594b45838f07020cc4ad98caf26c205244b3864c806f0bf404f842902fe17e4bbf981313560c5401d828723fe3ab430284d11b52051a005c2fb060200dc005807700e900de09383010026058c0b08123085200d4032809f07920ba419081192cd2057c03389ab038a00dc01e80b5003200b405e91fb051e5dfcc0993531d5a06342ae805e807b10a4076870d03da5a2cbc28743002a177c9b081a5031a0264355916d0aba00b448b4039804a11aa018c0f702a500b601c800908b6039c00c802d135600c40ae977f084a21ec07381d70b0e3b74035403181ce01ac06e803108b600b400487bf0032522c34091e719264de40738013009e055a018c0e700d6088422d83fd26da173401e402980320a3a007c00f2742090a00cc0310cae0064024845901920314001806d000600c432b801900921164056877108b619ec0738029005600240198aeb0eea25540ee80f300d20344245956c8093000c00480030092039c03580f70032039c02483cb0cf65e8c02b9785000e008424583a5051206fa02bc6090092039c035800310422eac04f8e0c80a73fec00940318062012600983cb003224ca018c01900060f2c33d80132d16004c33a867d013e012400180e70c6a00c433d80ed05160a24231891901ba0f2c31c801901ce07b4476804f990a0d842ef4049803208bc08192111bf500c670692911a0100be33c91bc804f14ac004401982fe18d400180190c4d005e00b8e86802700940018a5508c2073c06c8027002e004c18a809c804f118452a81cf004e2eac0044027958a2952012c003004a00bc01386bd0d861b1c1e5842900c2039c17585f9001209d45828d61128e485c05d8ffb245e4b8c0a280c6805f0c04013c003004e00941e5842900c2039c2fc8009160a24640448d611ff602ec796844f0c2a04ec02e8894804f009408a81fb2fee00960e58025005e072c0138025164601840298b89009e01240188057000e1d0c5868717050900be0738b2c804b039c0128ae3005d00960138025009e072c1e5842900de1d0cb2e8bee80df0094027806f009100be0018027004a072c0278049005e1d0c037c13700af09b40c2402f80c2009c012805717be013c024803108520ac45d2802f11c654d2017c6df01e2089c15f885305a631a4017828e804b001c01880252b420cac1bc9279119623dc0e5806100a6015c5c480490f5e188c3a482850d461de42b98670804b009c02b803124f22324456805300922f3c231862309d62eec038806f06860092038c663270d01be0608057004e2f3c0188061151e072c02483cb08522e5432295810baa063c03e83cd089e094c36e83e500de0394125406f8796014c21483d72a662e3a02bc0310092009c0e5805300c2059c02b8bdf17122c3c5e68aab0c465a0c275863d0c8a2eec9c38b9480af009c0188167009e01240e5806100ae2a8403c95bf2a8604dc3a188c900de1ffc41e890d05a2032c5dc4057804e00c40b3804f0396018407380570e860de453a833d2a862cb4464806f0ffe20f448682d101962c2a02bc0270062059c0e5806101ce56fc53a95a106562a2c5538057126201fa02bc03100c2072c01381672b7e29d493c88c711e249a446288430a6e568402487af079610a438b81cd28ae4bec930929701120ebca5d404f8062012401381cb00a601841b883811712013c02b808d00e21c5c1428aaa80e3015c0278371004e00c4030807115410236030807f951a01c6adf816680af072c030805317120e041b880310092009c02b404f839601840298b8907020dc40188049004e013c02bcbbb17be1c5c1428bce809f013c018805724f2231c47883710a6e56841c080490852018417182872a660afc0da96c9000d015e02781cb00c2014c5c4838106e201240138031161a1c5c052404f804e072c591838106e2009c01883cb0852018417d82e305fa0a1c5508bcb2a664c0415f8c1711c650349294049804e039c00040278062072c1e580530852018407380cf00fe0a445c4804900ae346c5688b57135a26bc32192791192231441e8843011e009c658838104da01bca8e82c505a208b41868c8c804f49e4463926909d6) (q (ReplayFast.packedGroup 5 0xa3a00ec01508a25b6c2a380368033007403d8065001a007400c827d20b63444b58401d87960074143802304fa003400e8019006a1a7c2674023806a033200ec01d00321afc13e806521b2003200ec0190d7e1b14175827d050e00d400690d921aa05f40fb814a803309f4143828b006a006400e807b014e0f241758007001a001417b9339010a4eb464186c924c61a3c01188f50f224b0401f807d12320b9a00ec019050e018400e80290032003466992ae80530bac40e801500ed0076034800707920a1c14588b280330054002800d005a007413e803500063ea400c806b00da00a4087804d20bd00b600a801d04fa0a1c1458035000a003400180cd010a3ea401796b10cc231bc0dd82d500ee4b040444029805200540168b57056a0102016c2b9056e0122014c01500b9007600a8287006a0074be183c900a2080c65c81b6803b005413e802d006d00660288015802a001a00bc01702d9005600a83cb003a00642094015802a000c02240158796004c0058ffb089e005200dc05700b600f200ac003205a00a41e5800b003608a400a82fb0b8e293c46184630f7e3a9405081fe802b00542314029a05a00a400ec033005600cc0018031003a4c446c7933b0019007600e80338006003432c92af0012018403e8032808b075c006404380ce005c718402da672003200fc003002f4d94093800b28a608840b79289016e005cbc98ec7259600242958bab003e3fec13380ff275a127a00fd68d0456017a00bc221001603740938011016e05bc9b280170f7e006c021808d0489005e005812704423784180801f016e4a240b7936528a603742c0803b005a005c74494b900a6038c149844f008a09ac8f68721006a01e4003852b1f7501e6209808b0121005e01d802d0016049c1108de101ba00449b294530ac201e4071922f0442002c6f08017001901e620d80b71ff620043b8807901da5c62016c00b024e08846f083010bf2007ea29822101ba1ef400f92bb005a00ec40080830ac102461e486ea803f007c2e285cd0e1d0046008979b04423782023c6eb008e3d7a047c6c30f6a02443d0808e8123000cbfb408fa0ce000c0fa406d800a01b2046c019263d0206304808080fb048c19140798cc658f2033c01900710036001800b0796003403c807c801b001400581d2800b001403380030019022689c912101a644ea02ec05d000100360069339282202340448271047e3fa2044c089001a504433191d5104e0f2c029400d811a0224aa69299011e1ef4741800d248a09c47f4408f800a00da046c70d0113001474d8005282200ea042c29f16c2008e0fb802280bb3df402e4005839e) (ReplayFast.packedGroup 4 0x401786ed006200b4a218bce801f1bb400a400780060e3c0038301001e018c00c80070052160c01a935905d2002c9c48011251200ca00cc007071e0c040148035000e0f243dc8547001e00649ac80b32c6200947378063008e022c1778412801f001c01485470b0600d49ac80030eca09243af83cb011e007c0128aeb1232251c038800f004e025a00cd333286a1c6c3b440078006006401a80290b06001c1e48547003a009c101838f011e251c00440279972485c0f792070921007601a8029000e0f242a3801d040632e41c780cc803b00d41c7808f004d001e01a83c9000d0066005816c800f00a4003801d0ebe00642094029801a00dc9048028806f00641c7876f0f721db438e80e90006023c01a83c905d602c40e092cb123100562f38014806b1b1c1e580290aa21ee41c789870ed6225c49185850366079c1514033801a19e4043827902721e4403940158176000600a800080630054088402f802a01b2016c0150bf100a600a803a8047005401c401d80f61d8c3af80691b2601ec03487630ebe00742cb8e59051e00a43a68ff52331007603d8757003a48443b1875f0b464b3c01140298eae007490881e30e9a1d8c3af8c5b0d8e03a4967807b0052151c2c1802d00471074011402d81b60c7c0404029802a3aa401b402380c2))) (q (ReplayFast.packedGroup 2 0x1e01680311f1500060008bdf000e008a000c001005e1bb4018802d0046004430c8003002a2f5400c80dd161e00745e995e900de01845e780751fe500763d486ab0a7a524c485891111e223dca1d8740803300bc3768031005a006200ac011005e1bb4018802d002a006603f802b1f15005600180428023) (q (ReplayFast.packedGroup 1 0xb413d8ffb219e0032003c00f005d000601180070096000400180168003001c0008011009e015456340118002016400d4007800a001c01680210001) (ReplayFast.packedGroup 0 0x1300060f2c0058005005a00040039139074a0022005c00b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38151 : (runProg 6 (evenMask 217) (s38151,get4 s38151 0) p38151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z7055,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4753,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5285 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3658,(R (R Z7357 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u86 Z1110 86),Z4917,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2109,(R Z5589 u102 102),Z2109,Z2109⟩,⟨(R Z2907 u88 88),Z6522,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3847,Z7651,(R u65 Z449 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5052,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2327,(R Z5733 u96 96),Z2327,Z2327⟩,⟨Z3108,Z6713,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),(R Z4247 u84 84),(R (R Z7788 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5184,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u104 Z2494 104),Z5853,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3248 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z7102 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),(R Z4779 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),(R Z5302 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2765,Z6310,Z2765,Z2765⟩⟩,⟨⟨(R Z273 u22 22),Z3704,Z7426,(R Z273 u22 22)⟩,⟨(R Z1177 u88 88),(R Z4936 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,Z5640,Z2143,Z2143⟩,⟨Z2961,Z6564,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z495 90),Z3877,Z7687,(R u90 Z495 90)⟩,⟨Z1388,(R Z5071 u84 84),Z1388,Z1388⟩,⟨Z2353,(R (R Z5755 u100 100) u102 102),Z2353,Z2353⟩,⟨(R u127 Z3154 127),Z6742,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R Z4525 u96 96),(R (R Z7835 u44 44) u108 108),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5219 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z5982,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z6897,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,Z7135,(R u65 Z127 65)⟩,⟨Z962,Z4848,Z962,Z962⟩,⟨(R Z1946 u40 40),Z5452,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z6429 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3746,Z7567,(R u79 Z335 79)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z4999,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2172,(R Z5676 u102 102),Z2172,Z2172⟩,⟨Z3003,Z6615,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),Z4024,Z7728,(R u79 Z550 79)⟩,⟨(R u90 Z1423 90),Z5131,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2370,(R Z5791 u102 102),Z2370,Z2370⟩,⟨Z3198,Z6808,Z3198,Z3198⟩⟩,⟨⟨Z710,(R Z4568 u100 100),Z710,Z710⟩,⟨Z1734,(R Z5251 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2621 113),Z6030,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R Z3316 u96 96),Z6979,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z172,Z3620,(R (R Z7165 u44 44) u108 108),Z172⟩,⟨Z990,(R Z4872 u102 102),Z990,Z990⟩,⟨(R u104 Z2076 104),(R Z5477 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2850 127),(R (R Z6476 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z390,Z3799,(R (R Z7626 u44 44) u108 108),Z390⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5021 u102 102),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2235,(R (R Z5715 u96 96) u100 100),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z602,Z4176,(R (R Z7759 u44 44) u108 108),Z602⟩,⟨Z1490,(R Z5154 u100 100),Z1490,Z1490⟩,⟨(R Z2399 u102 102),(R Z5812 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3221,Z6835,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z735 15),Z4656,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R (R (R Z5268 u84 84) u100 100) u102 102),Z1791,Z1791⟩,⟨Z2664,Z6090,Z2664,Z2664⟩,⟨Z3375,(R (R Z7004 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7067,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4764,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1880,(R Z5290 u84 84),Z1880,Z1880⟩,⟨(R u113 Z2732 113),Z6155,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3671,Z7368,(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4922 u84 84),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2115,(R Z5601 u96 96),Z2115,Z2115⟩,⟨(R u49 Z2921 49),Z6532,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z3858,(R (R Z7662 u44 44) u108 108),Z459⟩,⟨Z1344,(R Z5058 u84 84),Z1344,Z1344⟩,⟨Z2338,(R Z5737 u96 96),Z2338,Z2338⟩,⟨Z3119,Z6721,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),Z4344,Z7793,(R u79 Z658 79)⟩,⟨(R u86 Z1535 86),Z5189,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2510 49),Z5867,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R (R Z7113 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R Z5306 u84 84),Z1923,Z1923⟩,⟨(R Z2775 u22 22),(R (R Z6330 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z287 86),Z3716,Z7440,(R u86 Z287 86)⟩,⟨(R u24 Z1187 24),Z4964,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2153,(R (R Z5654 u96 96) u102 102),Z2153,Z2153⟩,⟨Z2976,(R (R Z6582 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u90 Z504 90),Z3881,Z7695,(R u90 Z504 90)⟩,⟨Z1393,(R Z5092 u100 100),Z1393,Z1393⟩,⟨Z2357,(R (R Z5760 u100 100) u102 102),Z2357,Z2357⟩,⟨(R u127 Z3165 127),Z6747,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4536 u96 96),(R (R Z7844 u44 44) u108 108),Z693⟩,⟨Z1659,(R (R Z5236 u84 84) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z5990,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z6920,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7142,Z139⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4855 u96 96),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1999 u40 40),(R Z5457 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2821 63),Z6438,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3760,Z7582,(R u79 Z344 79)⟩,⟨Z1248,(R (R Z5003 u96 96) u102 102),Z1248,Z1248⟩,⟨(R Z2183 u108 108),Z5692,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3012 u114 114),Z6624,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4080 u96 96),Z7737,(R u79 Z557 79)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5137,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2378,(R Z5798 u102 102),Z2378,Z2378⟩,⟨Z3203,Z6818,Z3203,Z3203⟩⟩,⟨⟨Z717,(R Z4584 u100 100),Z717,Z717⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5256 u84 84),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2632 113),Z6056,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z6984,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3637,Z7169,(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z1046 u22 22),Z4879,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5486,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2860,Z6490,Z2860,Z2860⟩⟩,⟨⟨(R Z400 u88 88),Z3814,Z7637,(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5026 u102 102),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2240 u108 108),(R (R Z5719 u96 96) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6684 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4212 u84 84) u96 96),Z7763,(R Z613 u108 108)⟩,⟨Z1495,(R Z5160 u102 102),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5819,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,Z6840,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z744 79),Z4668,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),(R (R Z5273 u84 84) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2668,Z6100,Z2668,Z2668⟩,⟨Z3392,Z7013,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7074,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4771 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1893,(R Z5294 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z6255,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z256,Z3680,Z7387,Z256⟩,⟨Z1129,(R (R Z4927 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2130,(R Z5607 u96 96),Z2130,Z2130⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3862,(R (R Z7678 u44 44) u108 108),(R Z480 u26 26)⟩,⟨Z1364,(R (R Z5063 u84 84) u100 100),Z1364,Z1364⟩,⟨Z2344,(R Z5746 u96 96),Z2344,Z2344⟩,⟨(R Z3123 u108 108),(R (R Z6726 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z671,(R Z4476 u100 100),(R (R Z7810 u44 44) u108 108),Z671⟩,⟨(R u90 Z1545 90),(R Z5209 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2515 49),(R (R Z5934 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z6878,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,Z7124,(R u1 Z92 1)⟩,⟨Z934,Z4806,Z934,Z934⟩,⟨Z1932,(R Z5310 u84 84),Z1932,Z1932⟩,⟨(R Z2779 u22 22),Z6338,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3722,Z7450,(R u15 Z309 15)⟩,⟨(R u24 Z1191 24),(R Z4981 u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2157 u44 44),(R Z5660 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2990 u26 26),Z6595,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3930 u96 96),Z7708,(R u15 Z517 15)⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨Z2361,(R Z5772 u100 100),Z2361,Z2361⟩,⟨Z3182,Z6782,Z3182,Z3182⟩⟩,⟨⟨Z697,(R Z4544 u96 96),(R (R Z7848 u44 44) u108 108),Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5240 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R (R Z6010 u44 44) u108 108),Z2594,Z2594⟩,⟨(R u63 Z3273 63),(R (R Z6941 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z150,Z3602,Z7149,Z150⟩,⟨(R u24 Z976 24),(R (R Z4859 u100 100) u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 Z2006 104),(R Z5462 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2829,Z6454,Z2829,Z2829⟩⟩,⟨⟨(R u24 Z356 24),Z3764,Z7597,(R u24 Z356 24)⟩,⟨(R u90 Z1262 90),(R Z5009 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2187,Z5706,Z2187,Z2187⟩,⟨(R u63 Z3024 63),(R (R Z6656 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,(R Z4121 u84 84),Z7744,Z586⟩,⟨Z1454,(R Z5141 u96 96),Z1454,Z1454⟩,⟨Z2386,(R Z5802 u102 102),Z2386,Z2386⟩,⟨Z3212,Z6825,Z3212,Z3212⟩⟩,⟨⟨Z721,(R Z4600 u102 102),Z721,Z721⟩,⟨Z1771,(R (R Z5260 u84 84) u96 96),Z1771,Z1771⟩,⟨(R u113 Z2636 113),Z6062,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3644,Z7333,(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z4901,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2087,Z5502,Z2087,Z2087⟩,⟨(R Z2880 u40 40),Z6504,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3823,Z7641,(R u1 Z423 1)⟩,⟨(R u90 Z1326 90),Z5034,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2303,(R (R Z5723 u96 96) u102 102),Z2303,Z2303⟩,⟨Z3086,Z6690,Z3086,Z3086⟩⟩,⟨⟨(R Z617 u108 108),(R Z4224 u84 84),Z7767,(R Z617 u108 108)⟩,⟨Z1500,(R Z5164 u102 102),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5843,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3229,Z6846,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z748 79),(R Z4734 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R (R Z5277 u84 84) u102 102),Z1821,Z1821⟩,⟨(R (R Z2694 u100 100) u114 114),Z6122,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3412,(R (R Z7027 u44 44) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,Z7079,(R u65 Z30 65)⟩,⟨(R u79 Z785 79),(R (R Z4775 u84 84) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R Z5298 u84 84),Z1911,Z1911⟩,⟨Z2753,(R (R Z6276 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z269,Z3686,(R (R Z7391 u44 44) u108 108),Z269⟩,⟨Z1148,(R Z4932 u84 84),Z1148,Z1148⟩,⟨Z2135,(R Z5621 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3868,Z7682,(R u90 Z488 90)⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨Z2349,(R Z5750 u96 96),Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6735,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z681,(R (R Z4517 u96 96) u102 102),Z7815,Z681⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5213 u84 84) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z5959,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6883,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3561,Z7131,(R u65 Z116 65)⟩,⟨Z940,(R Z4829 u102 102),Z940,Z940⟩,⟨Z1942,(R Z5434 u102 102),Z1942,Z1942⟩,⟨(R u86 Z2794 86),Z6404,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3737,(R (R Z7481 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u24 Z1201 24),Z4988,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2168,(R Z5669 u100 100),Z2168,Z2168⟩,⟨(R u90 Z2995 90),(R (R Z6610 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3984 u84 84),(R (R Z7724 u44 44) u108 108),(R u79 Z539 79)⟩,⟨Z1411,Z5125,Z1411,Z1411⟩,⟨Z2365,(R Z5783 u100 100),Z2365,Z2365⟩,⟨Z3194,(R (R Z6788 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z705,(R Z4552 u96 96),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6018,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),Z6972,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z160,Z3616,Z7161,Z160⟩,⟨Z980,(R Z4868 u102 102),Z980,Z980⟩,⟨Z2029,(R Z5468 u100 100),Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6464,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3773,(R (R Z7607 u44 44) u108 108),(R Z375 u40 40)⟩,⟨(R u90 Z1268 90),(R Z5014 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2212 u44 44),(R (R Z5710 u96 96) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z6674 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4156 u102 102),(R (R Z7754 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1469,(R Z5146 u96 96),Z1469,Z1469⟩,⟨(R Z2395 u102 102),(R Z5808 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3217,Z6830,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z727 15),Z4624,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1786,(R (R Z5264 u84 84) u96 96),Z1786,Z1786⟩,⟨Z2655,(R (R Z6082 u44 44) u108 108),Z2655,Z2655⟩,⟨Z3355,Z6998,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,(R (R Z7348 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),Z4909,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2104,Z5506,Z2104,Z2104⟩,⟨Z2896,(R (R Z6516 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R (R Z7647 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u90 Z1330 90),Z5046,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2317,(R Z5729 u96 96),Z2317,Z2317⟩,⟨(R Z3096 u44 44),Z6702,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4241 u84 84),Z7774,(R u15 Z631 15)⟩,⟨Z1516,Z5175,Z1516,Z1516⟩,⟨(R (R Z2476 u40 40) u44 44),Z5848,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4748,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5281 u84 84) u102 102),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6134,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3420,Z7031,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,Z7058,(R u1 Z4 1)⟩,⟨Z758,Z4756,Z758,Z758⟩,⟨Z1873,(R Z5287 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7359,(R u65 Z233 65)⟩,⟨(R u86 Z1111 86),Z4918,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2110,Z5597,Z2110,Z2110⟩,⟨Z2912,Z6526,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3848,(R (R Z7655 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R u90 Z1337 90),Z5053,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2328,(R Z5734 u96 96),Z2328,Z2328⟩,⟨Z3112,Z6716,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),(R Z4248 u84 84),(R (R Z7789 u44 44) u108 108),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),Z5186,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2495 104),Z5858,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3249 127),Z6870,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7104,(R u1 Z39 1)⟩,⟨(R u79 Z793 79),(R Z4780 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R Z5303 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,Z6311,Z2767,Z2767⟩⟩,⟨⟨Z275,Z3707,(R (R Z7429 u44 44) u108 108),Z275⟩,⟨(R Z1179 u88 88),(R Z4955 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,Z5648,Z2144,Z2144⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z497 90),Z3878,Z7689,(R u90 Z497 90)⟩,⟨Z1389,(R Z5072 u84 84),Z1389,Z1389⟩,⟨Z2354,(R (R Z5757 u100 100) u102 102),Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R Z4527 u96 96),(R (R Z7836 u44 44) u108 108),Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5220 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z5985,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u63 Z3266 63),Z6898,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z7136,(R u65 Z128 65)⟩,⟨Z963,(R (R Z4849 u96 96) u100 100),Z963,Z963⟩,⟨(R Z1948 u40 40),(R (R Z5454 u96 96) u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z6430 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3756,(R (R Z7573 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5000,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2179,(R Z5677 u102 102),Z2179,Z2179⟩,⟨(R u90 Z3004 90),Z6616,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4040,Z7733,(R u79 Z551 79)⟩,⟨(R u90 Z1424 90),Z5134,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2371,(R Z5792 u102 102),Z2371,Z2371⟩,⟨Z3199,(R (R Z6813 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z711,(R Z4572 u100 100),Z711,Z711⟩,⟨Z1735,(R Z5253 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2622 113),Z6032,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3632,(R (R Z7166 u44 44) u108 108),(R (R Z188 u66 66) u84 84)⟩,⟨Z1023,(R Z4873 u102 102),Z1023,Z1023⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5478 u102 102),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2852 127),Z6478,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3800,Z7633,(R u104 Z392 104)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5023 u102 102),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2236 u108 108),(R (R Z5716 u96 96) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z605,(R Z4196 u84 84),(R (R Z7760 u44 44) u108 108),Z605⟩,⟨Z1491,(R Z5156 u100 100),Z1491,Z1491⟩,⟨(R Z2400 u102 102),(R Z5813 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3222,Z6836,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z741 15),Z4660,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R (R Z5269 u84 84) u100 100),Z1808,Z1808⟩,⟨Z2665,Z6094,Z2665,Z2665⟩,⟨Z3376,Z7007,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7069,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4765,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R Z5291 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6156,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3672,(R (R Z7372 u44 44) u108 108),Z244⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4924 u84 84),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2116,(R Z5604 u96 96),Z2116,Z2116⟩,⟨(R u49 Z2930 49),Z6534,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z3859,Z7663,Z460⟩,⟨Z1345,(R Z5060 u84 84),Z1345,Z1345⟩,⟨Z2339,(R Z5739 u96 96),Z2339,Z2339⟩,⟨(R Z3120 u108 108),Z6722,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4360,(R (R Z7803 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1536,Z5190,Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z5868,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R (R Z6875 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7114,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1929,(R Z5307 u84 84),Z1929,Z1929⟩,⟨(R Z2776 u22 22),(R (R Z6331 u44 44) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3718,Z7445,(R (R Z295 u66 66) u102 102)⟩,⟨(R u24 Z1188 24),Z4965,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2154,(R Z5655 u96 96),Z2154,Z2154⟩,⟨Z2977,(R (R Z6583 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R Z507 u66 66),Z3882,(R (R Z7700 u44 44) u108 108),(R Z507 u66 66)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨Z2358,(R Z5765 u100 100),Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6769,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R Z4540 u96 96),(R (R Z7845 u44 44) u108 108),Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5237 u84 84) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z5992,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z6922,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z7146,Z141⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4856 u96 96),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2001 u40 40),(R Z5458 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2823 63),Z6444,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3761,(R (R Z7583 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R Z1256 u26 26),(R Z5004 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2184 u108 108),Z5701,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨Z562,(R Z4084 u100 100),Z7739,Z562⟩,⟨Z1447,(R (R Z5138 u96 96) u100 100),Z1447,Z1447⟩,⟨Z2380,(R Z5799 u102 102),Z2380,Z2380⟩,⟨Z3208,Z6819,Z3208,Z3208⟩⟩,⟨⟨Z718,(R Z4588 u100 100),Z718,Z718⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R Z5257 u84 84),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2633 113),Z6058,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3323,(R (R Z6987 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3639,Z7171,(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R Z1048 u22 22),Z4886,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5491,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u24 Z2863 24),Z6494,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z406,Z3816,(R (R Z7638 u44 44) u108 108),Z406⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5027 u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2241,(R (R Z5720 u96 96) u102 102),Z2241,Z2241⟩,⟨Z3068,(R (R Z6686 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4216 u84 84) u100 100),Z7764,(R Z614 u108 108)⟩,⟨Z1496,(R Z5161 u102 102),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5824,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,Z6842,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z745 79),Z4672,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),(R (R Z5274 u84 84) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2670,Z6110,Z2670,Z2670⟩,⟨Z3393,Z7014,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7076,(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R Z4772 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R Z5295 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2744 113),Z6264,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3682,(R (R Z7388 u44 44) u108 108),Z262⟩,⟨(R u24 Z1130 24),(R (R Z4928 u84 84) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2131,(R (R Z5608 u100 100) u102 102),Z2131,Z2131⟩,⟨(R u113 Z2946 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3863,(R (R Z7679 u44 44) u108 108),(R Z483 u26 26)⟩,⟨Z1366,(R (R Z5064 u84 84) u102 102),Z1366,Z1366⟩,⟨Z2345,(R Z5747 u96 96),Z2345,Z2345⟩,⟨Z3124,Z6727,Z3124,Z3124⟩⟩,⟨⟨Z676,(R Z4480 u102 102),(R (R Z7811 u44 44) u108 108),Z676⟩,⟨(R u86 Z1546 86),(R Z5210 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),(R (R Z5935 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z6879,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3557,Z7127,(R u1 Z100 1)⟩,⟨Z935,Z4809,Z935,Z935⟩,⟨Z1933,(R Z5311 u84 84),Z1933,Z1933⟩,⟨Z2781,Z6342,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z315 15),Z3724,Z7459,(R u15 Z315 15)⟩,⟨(R u24 Z1192 24),(R Z4982 u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2159 u44 44),(R Z5661 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2991 u26 26),Z6596,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3934 u100 100),Z7710,(R u15 Z518 15)⟩,⟨Z1402,(R Z5116 u96 96),Z1402,Z1402⟩,⟨Z2362,(R Z5775 u100 100),Z2362,Z2362⟩,⟨Z3184,Z6783,Z3184,Z3184⟩⟩,⟨⟨Z702,(R Z4548 u96 96),Z7849,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5243 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6011 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3274 63),Z6961,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z156,Z3613,Z7150,Z156⟩,⟨(R u24 Z977 24),(R Z4861 u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 Z2007 104),(R Z5463 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z6455,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3765,Z7599,(R u24 Z359 24)⟩,⟨(R u90 Z1264 90),(R Z5010 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2188 u108 108),Z5707,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3025 63),Z6659,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4123 u84 84),Z7745,(R Z587 u44 44)⟩,⟨Z1464,(R Z5142 u96 96),Z1464,Z1464⟩,⟨Z2387,(R Z5803 u102 102),Z2387,Z2387⟩,⟨Z3213,Z6826,Z3213,Z3213⟩⟩,⟨⟨Z722,(R Z4604 u102 102),Z722,Z722⟩,⟨Z1772,(R (R Z5261 u84 84) u96 96),Z1772,Z1772⟩,⟨Z2645,Z6064,Z2645,Z2645⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3645,(R (R Z7338 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z4902,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2089,Z5503,Z2089,Z2089⟩,⟨Z2886,Z6510,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z426 1),Z3826,Z7642,(R u1 Z426 1)⟩,⟨(R u90 Z1327 90),Z5035,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2304,(R (R Z5724 u96 96) u102 102),Z2304,Z2304⟩,⟨(R Z3092 u44 44),Z6695,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z618,(R Z4228 u84 84),Z7768,Z618⟩,⟨Z1503,Z5168,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5845,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6847,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4740 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R (R Z5278 u84 84) u102 102),Z1822,Z1822⟩,⟨(R (R Z2695 u84 84) u114 114),Z6126,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3415,(R (R Z7028 u44 44) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3500,Z7097,(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z4776 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R Z5299 u84 84),Z1912,Z1912⟩,⟨Z2755,Z6288,Z2755,Z2755⟩⟩,⟨⟨(R Z270 u22 22),Z3697,Z7392,(R Z270 u22 22)⟩,⟨Z1167,(R Z4933 u84 84),Z1167,Z1167⟩,⟨Z2136,(R Z5623 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2955 113),Z6558,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z489,Z3873,Z7683,Z489⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨Z2350,(R Z5751 u96 96),Z2350,Z2350⟩,⟨(R u127 Z3151 127),Z6737,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z683,(R (R Z4519 u96 96) u102 102),Z7817,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5215 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z5960,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6891,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R (R Z7132 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z941,Z4836,Z941,Z941⟩,⟨Z1943,(R Z5443 u96 96),Z1943,Z1943⟩,⟨(R (R Z2800 u102 102) u114 114),Z6410,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z328 79),Z3738,(R (R Z7482 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R u24 Z1202 24),Z4989,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2169,(R Z5671 u100 100),Z2169,Z2169⟩,⟨Z2997,(R (R Z6611 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z543 79),Z3992,(R (R Z7725 u44 44) u108 108),(R u79 Z543 79)⟩,⟨Z1412,Z5126,Z1412,Z1412⟩,⟨Z2366,(R Z5785 u100 100),Z2366,Z2366⟩,⟨Z3195,Z6789,Z3195,Z3195⟩⟩,⟨⟨Z706,(R (R Z4556 u100 100) u102 102),Z706,Z706⟩,⟨Z1712,(R (R Z5247 u84 84) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2607 49),Z6019,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3295 127),Z6974,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z161,Z3617,Z7162,Z161⟩,⟨(R u24 Z987 24),(R Z4869 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 Z2064 104),(R Z5469 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2846 127),Z6470,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z3774,(R (R Z7623 u44 44) u108 108),Z380⟩,⟨(R u90 Z1271 90),(R Z5017 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2214 u44 44),(R (R Z5712 u96 96) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z6675 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4160,Z7755,(R Z591 u44 44)⟩,⟨Z1470,(R Z5147 u96 96),Z1470,Z1470⟩,⟨(R Z2396 u102 102),(R Z5809 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3218,Z6831,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z728 15),Z4628,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R (R Z5265 u84 84) u96 96),Z1787,Z1787⟩,⟨Z2656,(R (R Z6083 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3357,Z6999,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3652,Z7349,(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4910 u96 96),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2105,Z5507,Z2105,Z2105⟩,⟨(R u104 Z2897 104),Z6518,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3831,Z7648,(R u65 Z441 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5047,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2318,(R Z5730 u96 96),Z2318,Z2318⟩,⟨(R Z3097 u44 44),Z6706,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4243 u84 84),(R (R Z7782 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5177,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2477 u44 44),Z5849,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3241 63),Z6859,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4749,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5282 u84 84) u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2700,Z6138,Z2700,Z2700⟩,⟨Z3432,Z7032,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7062,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4757 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1875,(R Z5288 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2727 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,Z7361,(R u65 Z237 65)⟩,⟨(R u86 Z1112 86),Z4919,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2112,(R (R Z5598 u96 96) u100 100),Z2112,Z2112⟩,⟨(R u49 Z2917 49),Z6528,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3849,Z7656,(R u65 Z452 65)⟩,⟨Z1341,Z5054,Z1341,Z1341⟩,⟨Z2329,(R Z5735 u96 96),Z2329,Z2329⟩,⟨Z3115,Z6719,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),(R Z4328 u96 96),(R (R Z7790 u44 44) u108 108),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),Z5187,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2503 u108 108),Z5863,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3250 127),Z6872,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z7107,(R u1 Z40 1)⟩,⟨(R Z810 u96 96),(R Z4781 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1920 u102 102),(R Z5304 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2770,Z6320,Z2770,Z2770⟩⟩,⟨⟨(R u86 Z276 86),Z3710,Z7436,(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),(R Z4957 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,Z5652,Z2145,Z2145⟩,⟨Z2966,Z6568,Z2966,Z2966⟩⟩,⟨⟨Z498,Z3879,(R (R Z7692 u44 44) u108 108),Z498⟩,⟨Z1390,Z5090,Z1390,Z1390⟩,⟨Z2355,(R (R Z5758 u100 100) u102 102),Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6744,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R Z4528 u96 96),Z7839,Z691⟩,⟨(R u24 Z1617 24),(R Z5221 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2542 49),Z5986,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6899,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,Z7139,(R u65 Z129 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4850 u96 96) u102 102),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5455 u96 96) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z6431 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3758,Z7578,(R u79 Z341 79)⟩,⟨Z1235,Z5001,Z1235,Z1235⟩,⟨Z2180,(R Z5678 u102 102),Z2180,Z2180⟩,⟨(R u90 Z3007 90),Z6618,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4052,Z7735,(R u79 Z555 79)⟩,⟨Z1430,Z5135,Z1430,Z1430⟩,⟨Z2375,(R Z5796 u102 102),Z2375,Z2375⟩,⟨Z3200,Z6816,Z3200,Z3200⟩⟩,⟨⟨Z712,(R Z4576 u100 100),Z712,Z712⟩,⟨Z1736,(R Z5254 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2623 113),Z6042,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,Z6982,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3633,Z7167,(R (R Z189 u66 66) u100 100)⟩,⟨Z1037,(R Z4874 u102 102),Z1037,Z1037⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5479 u102 102),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2855,Z6482,Z2855,Z2855⟩⟩,⟨⟨(R u104 Z394 104),Z3810,Z7634,(R u104 Z394 104)⟩,⟨(R u90 Z1320 90),(R Z5024 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2237 u108 108),(R (R Z5717 u96 96) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6682 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z608,(R Z4204 u84 84),(R (R Z7761 u44 44) u108 108),Z608⟩,⟨Z1493,(R Z5158 u102 102),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5814 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3223,Z6837,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z742 79),Z4661,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R (R Z5270 u84 84) u100 100),Z1809,Z1809⟩,⟨Z2666,Z6096,Z2666,Z2666⟩,⟨Z3378,(R (R Z7011 u44 44) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,Z7072,(R u1 Z14 1)⟩,⟨(R u15 Z763 15),Z4767,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,(R Z5292 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6158,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3675,Z7374,Z247⟩,⟨(R u86 Z1122 86),(R Z4925 u84 84),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2125,(R Z5605 u96 96),Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6538,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z470,Z3860,Z7665,Z470⟩,⟨Z1362,(R Z5061 u84 84),Z1362,Z1362⟩,⟨Z2342,(R Z5740 u96 96),Z2342,Z2342⟩,⟨(R Z3121 u108 108),Z6723,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4444,(R (R Z7808 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5191,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2513 49),Z5870,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3254 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7117,(R u1 Z89 1)⟩,⟨Z917,(R Z4803 u100 100),Z917,Z917⟩,⟨Z1930,(R Z5308 u84 84),Z1930,Z1930⟩,⟨(R Z2777 u22 22),(R (R Z6332 u44 44) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z300,Z3719,(R (R Z7448 u44 44) u108 108),Z300⟩,⟨(R u24 Z1189 24),Z4979,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2155,(R Z5656 u96 96),Z2155,Z2155⟩,⟨(R Z2987 u26 26),(R (R Z6584 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z512,Z3883,Z7701,Z512⟩,⟨Z1399,Z5099,Z1399,Z1399⟩,⟨Z2359,(R Z5770 u100 100),Z2359,Z2359⟩,⟨Z3175,(R (R Z6774 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z695,(R Z4541 u96 96),(R (R Z7846 u44 44) u108 108),Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5238 u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z5994,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z146,Z3598,(R (R Z7147 u44 44) u108 108),Z146⟩,⟨(R Z969 u81 81),(R Z4857 u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2002 u40 40),(R Z5460 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2824 63),Z6446,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3762,(R (R Z7592 u44 44) u108 108),Z349⟩,⟨(R Z1259 u26 26),(R Z5005 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2185 u108 108),Z5702,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3019 63),(R (R Z6654 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z565,Z4096,Z7742,Z565⟩,⟨Z1452,(R (R Z5139 u96 96) u102 102),Z1452,Z1452⟩,⟨Z2381,(R Z5800 u102 102),Z2381,Z2381⟩,⟨Z3209,Z6820,Z3209,Z3209⟩⟩,⟨⟨Z719,(R Z4592 u102 102),Z719,Z719⟩,⟨Z1765,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6059,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z6988,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z194,Z3641,Z7305,Z194⟩,⟨(R u86 Z1051 86),Z4890,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,Z5499,Z2083,Z2083⟩,⟨(R u24 Z2872 24),Z6495,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z7639,(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R Z5028 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R (R Z5721 u96 96) u102 102),Z2295,Z2295⟩,⟨Z3071,(R (R Z6687 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4219 u84 84) u102 102),Z7765,(R Z615 u108 108)⟩,⟨Z1497,(R Z5162 u102 102),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5828,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3227,(R (R Z6843 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),(R (R Z5275 u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2671,Z6111,Z2671,Z2671⟩,⟨Z3395,Z7015,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R (R Z7077 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R (R Z4773 u84 84) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R Z5296 u84 84),Z1896,Z1896⟩,⟨(R u113 Z2745 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z265,Z3683,(R (R Z7389 u44 44) u108 108),Z265⟩,⟨(R u24 Z1133 24),(R Z4929 u84 84),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2133,(R Z5615 u100 100),Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3864,(R (R Z7680 u44 44) u108 108),(R Z484 u26 26)⟩,⟨Z1369,(R Z5065 u84 84),Z1369,Z1369⟩,⟨Z2347,(R Z5748 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6728,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z677,Z4488,Z7812,Z677⟩,⟨Z1553,(R (R Z5211 u84 84) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z5954,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),Z6880,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,Z7128,(R u1 Z104 1)⟩,⟨Z936,Z4810,Z936,Z936⟩,⟨Z1934,(R Z5312 u84 84),Z1934,Z1934⟩,⟨(R u86 Z2783 86),Z6344,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z317 15),Z3733,(R (R Z7463 u44 44) u108 108),(R u15 Z317 15)⟩,⟨(R u24 Z1199 24),Z4984,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2162 u44 44),(R (R Z5663 u100 100) u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2992,Z6598,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z3946,(R (R Z7718 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1403,(R Z5118 u102 102),Z1403,Z1403⟩,⟨Z2363,(R Z5779 u100 100),Z2363,Z2363⟩,⟨Z3188,Z6785,Z3188,Z3188⟩⟩,⟨⟨Z703,(R Z4549 u96 96),Z7850,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5244 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z6012 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),Z6962,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z158,Z3614,(R (R Z7158 u44 44) u108 108),Z158⟩,⟨Z978,(R Z4865 u100 100),Z978,Z978⟩,⟨(R u104 Z2009 104),(R (R Z5464 u100 100) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z6458,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3769,(R (R Z7600 u44 44) u108 108),(R u24 Z365 24)⟩,⟨(R u90 Z1265 90),(R Z5011 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2189,Z2189⟩,⟨(R u63 Z3036 63),Z6667,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4148 u96 96),Z7746,(R Z588 u44 44)⟩,⟨Z1465,(R Z5144 u96 96),Z1465,Z1465⟩,⟨Z2390,(R Z5804 u102 102),Z2390,Z2390⟩,⟨Z3214,Z6827,Z3214,Z3214⟩⟩,⟨⟨Z723,(R Z4608 u102 102),Z723,Z723⟩,⟨Z1773,(R (R Z5262 u84 84) u96 96),Z1773,Z1773⟩,⟨Z2647,Z6078,Z2647,Z2647⟩,⟨Z3351,(R (R Z6996 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3647,Z7339,(R u1 Z206 1)⟩,⟨(R u86 Z1058 86),(R Z4904 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2090,Z5504,Z2090,Z2090⟩,⟨(R u104 Z2888 104),(R (R Z6514 u44 44) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3828,Z7643,(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5039,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2312,(R Z5725 u96 96),Z2312,Z2312⟩,⟨(R Z3094 u44 44),Z6696,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4232 u84 84),(R (R Z7771 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1504,Z5173,Z1504,Z1504⟩,⟨Z2454,Z5846,Z2454,Z2454⟩,⟨(R u63 Z3233 63),Z6848,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4742 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1828,(R (R Z5279 u84 84) u102 102),Z1828,Z1828⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6130,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3417,(R (R Z7029 u44 44) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3501,Z7098,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z788 79),(R Z4777 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R Z5300 u84 84),Z1913,Z1913⟩,⟨Z2756,Z6302,Z2756,Z2756⟩⟩,⟨⟨(R Z271 u22 22),Z3699,Z7393,(R Z271 u22 22)⟩,⟨Z1168,(R Z4934 u84 84),Z1168,Z1168⟩,⟨Z2141,Z5636,Z2141,Z2141⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3874,Z7684,(R u90 Z491 90)⟩,⟨Z1382,(R Z5069 u84 84),Z1382,Z1382⟩,⟨Z2351,(R Z5752 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3152 127),Z6738,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z686,(R (R Z4520 u96 96) u102 102),(R (R Z7833 u44 44) u108 108),Z686⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5216 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z5970,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6893,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7133,(R u65 Z118 65)⟩,⟨Z960,(R Z4838 u96 96),Z960,Z960⟩,⟨Z1944,(R Z5444 u100 100),Z1944,Z1944⟩,⟨Z2806,Z6414,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3739,Z7484,(R u79 Z331 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z4990,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2170,(R Z5673 u102 102),Z2170,Z2170⟩,⟨(R u90 Z2998 90),(R (R Z6612 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4008 u96 96),(R (R Z7726 u44 44) u108 108),(R u79 Z544 79)⟩,⟨Z1413,(R Z5128 u100 100),Z1413,Z1413⟩,⟨Z2367,(R Z5786 u100 100),Z2367,Z2367⟩,⟨Z3196,Z6791,Z3196,Z3196⟩⟩,⟨⟨Z708,(R Z4560 u100 100),Z708,Z708⟩,⟨Z1723,(R (R Z5248 u84 84) u100 100),Z1723,Z1723⟩,⟨(R u49 Z2609 49),Z6022,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3296 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z164,Z3618,(R (R Z7163 u44 44) u108 108),Z164⟩,⟨(R u24 Z988 24),(R Z4870 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 Z2065 104),(R Z5470 u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),(R (R Z6474 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3793,(R (R Z7624 u44 44) u108 108),(R u104 Z383 104)⟩,⟨Z1277,(R Z5019 u100 100),Z1277,Z1277⟩,⟨Z2229,(R (R Z5713 u96 96) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z593,Z4164,Z7756,Z593⟩,⟨Z1471,(R Z5150 u100 100),Z1471,Z1471⟩,⟨Z2397,(R Z5810 u102 102),Z2397,Z2397⟩,⟨Z3219,Z6833,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),Z4632,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R (R Z5266 u84 84) u96 96),Z1788,Z1788⟩,⟨Z2658,(R (R Z6084 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3359,Z7000,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3654,Z7354,(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4912 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2107,Z5508,Z2107,Z2107⟩,⟨(R u104 Z2899 104),Z6519,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,Z7649,(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5050,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2319,(R Z5731 u96 96),Z2319,Z2319⟩,⟨Z3099,Z6710,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R Z4244 u84 84),Z7783,(R u79 Z645 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5179,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2478 u40 40),Z5850,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3244 63),Z6860,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4750,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5283 u84 84) u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2701 49),Z6140,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3433,Z7034,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R (R Z7063 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4759 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,(R Z5289 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2731 113),Z6154,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3668,(R (R Z7365 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4920,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2113,(R (R Z5599 u96 96) u102 102),Z2113,Z2113⟩,⟨(R u49 Z2920 49),Z6530,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z3854,Z7657,Z455⟩,⟨Z1343,Z5055,Z1343,Z1343⟩,⟨Z2330,(R Z5736 u96 96),Z2330,Z2330⟩,⟨(R Z3118 u108 108),Z6720,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4332 u100 100),Z7792,(R u79 Z657 79)⟩,⟨(R u86 Z1534 86),Z5188,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2509 49),Z5864,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z6873,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7108,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5305 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2774,Z6326,Z2774,Z2774⟩⟩,⟨⟨(R u86 Z281 86),Z3715,(R (R Z7439 u44 44) u108 108),(R u86 Z281 86)⟩,⟨Z1181,Z4963,Z1181,Z1181⟩,⟨Z2146,(R (R Z5653 u96 96) u100 100),Z2146,Z2146⟩,⟨Z2971,Z6572,Z2971,Z2971⟩⟩,⟨⟨(R u90 Z501 90),Z3880,Z7693,(R u90 Z501 90)⟩,⟨Z1392,(R Z5091 u96 96),Z1392,Z1392⟩,⟨Z2356,(R (R Z5759 u100 100) u102 102),Z2356,Z2356⟩,⟨(R u127 Z3164 127),Z6745,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R Z4532 u96 96),(R (R Z7843 u44 44) u108 108),Z692⟩,⟨Z1629,(R Z5235 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2543 49),Z5987,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z6900,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R (R Z7140 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4852 u96 96),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1977,(R Z5456 u96 96),Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R (R Z6432 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3759,Z7579,(R u79 Z343 79)⟩,⟨Z1247,(R (R Z5002 u96 96) u100 100),Z1247,Z1247⟩,⟨Z2181,(R Z5679 u102 102),Z2181,Z2181⟩,⟨(R u90 Z3010 90),Z6622,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4056 u84 84),(R (R Z7736 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1436 90),Z5136,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2377,(R Z5797 u102 102),Z2377,Z2377⟩,⟨Z3201,Z6817,Z3201,Z3201⟩⟩,⟨⟨Z715,(R Z4580 u100 100),Z715,Z715⟩,⟨Z1737,(R Z5255 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2624 113),Z6054,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3635,Z7168,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R Z1045 u22 22),(R Z4875 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5484,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2859,Z6486,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z397 104),Z3813,Z7635,(R u104 Z397 104)⟩,⟨(R u90 Z1321 90),(R Z5025 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2238 u108 108),(R (R Z5718 u96 96) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z612,(R (R Z4209 u84 84) u96 96),(R (R Z7762 u44 44) u108 108),Z612⟩,⟨Z1494,(R Z5159 u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5815 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,Z6838,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z743 79),Z4664,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),(R (R Z5272 u84 84) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2667,Z6098,Z2667,Z2667⟩,⟨Z3380,Z7012,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7073,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z4769 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1892,(R Z5293 u84 84),Z1892,Z1892⟩,⟨(R u113 Z2739 113),Z6164,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z251,Z3679,(R (R Z7383 u44 44) u108 108),Z251⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4926 u84 84) u96 96),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2128,(R Z5606 u96 96),Z2128,Z2128⟩,⟨(R u113 Z2940 113),Z6539,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z472,Z3861,(R (R Z7673 u44 44) u108 108),Z472⟩,⟨Z1363,(R (R Z5062 u84 84) u96 96),Z1363,Z1363⟩,⟨Z2343,(R Z5742 u96 96),Z2343,Z2343⟩,⟨(R Z3122 u108 108),Z6725,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z669,(R Z4472 u96 96),(R (R Z7809 u44 44) u108 108),Z669⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5192,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2514 49),Z5871,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3551,(R (R Z7123 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z922,(R Z4804 u102 102),Z922,Z922⟩,⟨Z1931,(R Z5309 u84 84),Z1931,Z1931⟩,⟨(R Z2778 u22 22),Z6336,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3721,Z7449,(R u15 Z308 15)⟩,⟨(R u24 Z1190 24),(R Z4980 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2156,(R Z5659 u96 96),Z2156,Z2156⟩,⟨(R Z2989 u26 26),Z6590,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z513 15),Z3885,(R (R Z7707 u44 44) u108 108),(R u15 Z513 15)⟩,⟨Z1400,Z5101,Z1400,Z1400⟩,⟨Z2360,(R Z5771 u100 100),Z2360,Z2360⟩,⟨Z3177,Z6775,Z3177,Z3177⟩⟩,⟨⟨Z696,(R Z4543 u96 96),(R (R Z7847 u44 44) u108 108),Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5239 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6007,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3272 63),Z6929,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z149,Z3601,Z7148,Z149⟩,⟨(R u24 Z975 24),(R Z4858 u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 Z2004 104),(R Z5461 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z6450,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3763,Z7593,Z353⟩,⟨(R Z1260 u26 26),(R Z5008 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2186 u108 108),Z5704,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3023 63),(R (R Z6655 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z579,Z4116,(R (R Z7743 u44 44) u108 108),Z579⟩,⟨Z1453,(R Z5140 u96 96),Z1453,Z1453⟩,⟨Z2384,(R Z5801 u102 102),Z2384,Z2384⟩,⟨Z3211,(R (R Z6824 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z720,(R Z4596 u102 102),Z720,Z720⟩,⟨Z1770,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6060,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,Z6990,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3642,Z7332,(R u1 Z195 1)⟩,⟨(R u86 Z1052 86),Z4894,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2084,Z5501,Z2084,Z2084⟩,⟨(R u24 Z2874 24),Z6502,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3820,Z7640,(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5032,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2300,(R (R Z5722 u96 96) u102 102),Z2300,Z2300⟩,⟨Z3082,(R (R Z6688 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4220 u84 84) u102 102),Z7766,(R Z616 u108 108)⟩,⟨Z1499,(R Z5163 u102 102),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5839,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3228,Z6844,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z747 79),Z4696,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R (R Z5276 u84 84) u100 100),Z1817,Z1817⟩,⟨Z2678,Z6118,Z2678,Z2678⟩,⟨Z3397,(R (R Z7022 u44 44) u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,Z7078,(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R Z4774 u84 84) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5297 u84 84),Z1897,Z1897⟩,⟨Z2750,(R (R Z6275 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R Z268 u22 22),Z3684,(R (R Z7390 u44 44) u108 108),(R Z268 u22 22)⟩,⟨(R u24 Z1135 24),(R Z4930 u84 84),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2134,(R Z5618 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2952 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z3866,(R (R Z7681 u44 44) u108 108),Z486⟩,⟨Z1370,(R Z5066 u84 84),Z1370,Z1370⟩,⟨Z2348,(R Z5749 u96 96),Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6729,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z679,(R (R Z4516 u96 96) u100 100),Z7813,Z679⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5212 u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z5958,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6881,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,Z7129,(R u65 Z115 65)⟩,⟨Z937,(R Z4827 u96 96),Z937,Z937⟩,⟨Z1941,(R Z5432 u96 96),Z1941,Z1941⟩,⟨(R u86 Z2788 86),Z6346,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3735,(R (R Z7480 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R u24 Z1200 24),Z4987,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2167,(R Z5665 u100 100),Z2167,Z2167⟩,⟨Z2994,Z6608,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z531 15),Z3980,(R (R Z7723 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1404,Z5123,Z1404,Z1404⟩,⟨Z2364,(R Z5780 u100 100),Z2364,Z2364⟩,⟨Z3190,Z6787,Z3190,Z3190⟩⟩,⟨⟨Z704,(R Z4551 u96 96),Z7852,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5245 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6015,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R (R Z6966 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z159,Z3615,Z7159,Z159⟩,⟨Z979,(R Z4867 u100 100),Z979,Z979⟩,⟨(R u104 Z2010 104),(R Z5465 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),Z6462,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z370 24),Z3771,Z7601,(R u24 Z370 24)⟩,⟨(R u90 Z1267 90),(R (R Z5012 u100 100) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2210 u44 44),(R (R Z5709 u96 96) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),Z6668,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4152 u100 100),Z7747,(R Z589 u44 44)⟩,⟨Z1468,(R Z5145 u96 96),Z1468,Z1468⟩,⟨Z2393,(R Z5807 u102 102),Z2393,Z2393⟩,⟨Z3215,Z6829,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),(R Z4620 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,(R (R Z5263 u84 84) u96 96),Z1783,Z1783⟩,⟨Z2652,Z6080,Z2652,Z2652⟩,⟨Z3352,Z6997,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3649,Z7344,(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),Z4908,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2096,Z5505,Z2096,Z2096⟩,⟨(R u104 Z2891 104),(R (R Z6515 u44 44) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,Z7644,(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5040,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2316,(R Z5728 u96 96),Z2316,Z2316⟩,⟨(R Z3095 u44 44),Z6700,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4237 u84 84),Z7772,(R u15 Z622 15)⟩,⟨Z1510,Z5174,Z1510,Z1510⟩,⟨(R (R Z2475 u40 40) u44 44),Z5847,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4744,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,(R (R Z5280 u84 84) u102 102),Z1834,Z1834⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6132,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3418,(R (R Z7030 u44 44) u108 108),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,Z7099,(R u1 Z36 1)⟩,⟨(R u79 Z789 79),(R Z4778 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1917,(R Z5301 u84 84),Z1917,Z1917⟩,⟨Z2764,Z6306,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u22 22),Z3703,Z7423,(R Z272 u22 22)⟩,⟨(R Z1176 u88 88),(R Z4935 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,Z5639,Z2142,Z2142⟩,⟨(R u113 Z2958 113),Z6562,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z3875,Z7685,Z492⟩,⟨Z1387,(R Z5070 u84 84),Z1387,Z1387⟩,⟨Z2352,(R (R Z5754 u100 100) u102 102),Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z6739,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R Z4524 u96 96),(R (R Z7834 u44 44) u108 108),Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5218 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z5978,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R (R Z6896 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,Z7134,(R u65 Z126 65)⟩,⟨Z961,(R Z4840 u102 102),Z961,Z961⟩,⟨(R Z1945 u40 40),Z5451,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2808 63),Z6428,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,Z7486,(R u79 Z334 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4991 u96 96),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2171,(R Z5675 u102 102),Z2171,Z2171⟩,⟨(R u90 Z3001 90),Z6614,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4012 u100 100),Z7727,(R u79 Z545 79)⟩,⟨Z1414,(R Z5129 u102 102),Z1414,Z1414⟩,⟨Z2368,(R Z5789 u102 102),Z2368,Z2368⟩,⟨Z3197,Z6807,Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4564 u100 100),Z709,Z709⟩,⟨Z1733,(R (R Z5249 u84 84) u102 102),Z1733,Z1733⟩,⟨(R u49 Z2610 49),Z6026,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3298 127),Z6978,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z165,Z3619,(R (R Z7164 u44 44) u108 108),Z165⟩,⟨(R u24 Z989 24),(R Z4871 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u104 Z2066 104),(R Z5474 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2849 127),(R (R Z6475 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3794,(R (R Z7625 u44 44) u108 108),(R u104 Z386 104)⟩,⟨(R Z1287 u81 81),(R Z5020 u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2230,(R (R Z5714 u96 96) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R (R Z6678 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z599,Z4168,Z7758,Z599⟩,⟨Z1473,(R Z5153 u100 100),Z1473,Z1473⟩,⟨(R Z2398 u102 102),(R Z5811 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3220,(R (R Z6834 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),Z4652,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,(R (R Z5267 u84 84) u96 96),Z1789,Z1789⟩,⟨Z2661,Z6088,Z2661,Z2661⟩,⟨Z3372,Z7001,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3656,Z7356,(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4916,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2108,(R Z5587 u96 96),Z2108,Z2108⟩,⟨(R u104 Z2902 104),Z6520,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3845,Z7650,(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),Z5051,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2326,(R Z5732 u96 96),Z2326,Z2326⟩,⟨Z3106,Z6712,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R Z4245 u84 84),(R (R Z7787 u44 44) u108 108),(R u79 Z646 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5183,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5851,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z6861,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4751 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5284 u84 84) u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),Z6146,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,Z7036,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38151 ok38151)
