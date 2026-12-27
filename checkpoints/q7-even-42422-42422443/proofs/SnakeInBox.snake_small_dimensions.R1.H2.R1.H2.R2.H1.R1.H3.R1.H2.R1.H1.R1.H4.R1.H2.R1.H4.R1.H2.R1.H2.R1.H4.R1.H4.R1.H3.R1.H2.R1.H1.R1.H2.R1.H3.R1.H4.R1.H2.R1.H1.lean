import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s30643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 12470512453668838203410) (lf 1004418176765280294) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8255348851) (lf 6936741465019331723284) (lf 8255348851) (lf 8255348851))) (node (node (lf 1206980094371930116) (lf 9150449830861283524624) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1466419) (lf 9298276011418640646208) (lf 1466419) (lf 1466419)) (node (lf 1549304248956272724) (lf 1004423675128807474) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1121531563521933496) (lf 828755793683021866) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46731190542357) (lf 9298023787849274884120) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780440) (lf 9150593980134220103758) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106390194929471084095471648) (lf 1062960569982378058) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 8560226096787239862322) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 117658213859356) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 1004406080392364044) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 936823494652854280) (lf 16846250187) (lf 16846250187)) (lf 3359023))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 7046897703) (lf 7822284280641524072506) (lf 7046897703) (lf 7046897703)) (node (lf 6241820755) (lf 1004413778987139114) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056519836713138) (lf 1098959680723877908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 8855391997673941401616) (lf 13892722831) (lf 13892722831)) (node (lf 12685041813) (lf 123159530176596) (lf 12685041813) (lf 12685041813)) (node (lf 120410684874907) (lf 945857083193573432) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 1044932977064558640) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 136349643374616) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 122606687084582) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 1044957723861254236) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8707854095871248138296) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 8265096193911231774748) (lf 121508719730837) (lf 121508719730837)) (node (lf 128657491869899) (lf 860278798225293332) (lf 128657491869899) (lf 128657491869899)) (node (lf 138554573168874) (lf 8117414143935113560072) (lf 138554573168874) (lf 138554573168874)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422538) (lf 9298167921729048674362) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241820693) (lf 122608163455024) (lf 6241820693) (lf 6241820693)) (node (lf 16712114389) (lf 8560136008302017871892) (lf 16712114389) (lf 16712114389))) (node (node (lf 79724190736521) (lf 6715398552731947221016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 936852081955299388) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 990895278289027120) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1677893641) (lf 8855446045267516456984) (lf 1677893641) (lf 1677893641)) (node (lf 16980091037) (lf 828737104602660872) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 6567671468958578475016) (lf 16040927463) (lf 16040927463)) (lf 3326211)) (node (node (lf 1564833) (lf 7896071250339426730030) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 1004406080929234964) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 7748299120674179547148) (lf 16040714415) (lf 16040714415)) (lf 3195211))) (node (node (node (lf 5033517067) (lf 95667175669776) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 136352327729216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 127556167467056) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 936839987327270950) (lf 8121131113) (lf 8121131113))) (node (node (lf 3422724115) (lf 9297978751853001097240) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 123159932829786) (lf 66524816023607) (lf 66524816023607)) (node (lf 1008927827197329564) (lf 990900776048754758) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056863) (lf 1044956066809086000) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 102265050841116) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 1062954524547579912) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355549880550) (lf 8117233999950018412552) (lf 136355549880550) (lf 136355549880550)) (lf 3424537)) (node (node (lf 4362346521) (lf 9150512897748741242926) (lf 4362346521) (lf 4362346521)) (node (lf 123709085573265) (lf 1044957719029415956) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279994892218925104) (lf 8560090967907697573900) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342681)))) (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 9298023804341949300790) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211795902611) (lf 1062954526560845862) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332435) (lf 7748398204264028389396) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 117657408552976) (lf 10537279629) (lf 10537279629)) (node (lf 1378164162030886930) (lf 1785946) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1549304248956256280) (lf 1062972119552196658) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389615707) (lf 990885382684278826) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 117657945423896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 9150566961834990714964) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564942032) (lf 1004418179583852624) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1958079) (lf 8707854092572713254962) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 138548935098396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 126458200121478) (lf 945832893937762316) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 1098953083654111240) (lf 1941613) (lf 1941613)) (lf 3309875))) (node (node (node (lf 2617368583) (lf 3228021) (lf 2617368583) (lf 2617368583)) (node (lf 7046832137) (lf 9298023806540972556346) (lf 7046832137) (lf 7046832137)) (node (lf 6241820755) (lf 1044957720505810986) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250681444) (lf 7748434233061047418900) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 9150666003643397701648) (lf 13892706439) (lf 13892706439)) (node (lf 16443138197) (lf 119861129461846) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029609626) (lf 1004423675531460664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 891813885987192880) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893319) (lf 9150512885654113337368) (lf 10268893319) (lf 10268893319)) (node (lf 1548475) (lf 630578720997998600) (lf 1548475) (lf 1548475)) (node (lf 7315726437) (lf 1099000919389798492) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 7674737350748855124028) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939732) (lf 9298167905236374257692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173398212746) (lf 105013292957716) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584211023) (lf 9002920909869565952008) (lf 7584211023) (lf 7584211023)) (lf 3178821))) (node (node (node (lf 1677860873) (lf 3539327) (lf 1677860873) (lf 1677860873)) (node (lf 15906349227) (lf 113262583201856) (lf 15906349227) (lf 15906349227)) (node (lf 121510330785941) (lf 111057050353712) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 8117504222524730900500) (lf 7986798647) (lf 7986798647))) (node (node (lf 114908697043081) (lf 8264925054926368129048) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 138552290541646) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441811996) (lf 990896933999181884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653533) (lf 936857579513495600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84122774184073) (lf 9298275989428408090648) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 1004406080123928584) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047)) (lf 3244301)) (node (node (lf 1564827) (lf 1425454) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125297806) (lf 909808494965243924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 9002677717688710758412) (lf 62129856946257) (lf 62129856946257)) (lf 3457359))) (node (node (node (lf 13624254603) (lf 9150368766067990708240) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 8855392024062220468288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 129757338239024) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 1062940778772693030) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570453523) (lf 7822257240352062128152) (lf 5570453523) (lf 5570453523)) (node (lf 4362543129) (lf 131956428636256) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 1044957722384859206) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974943) (lf 1099005860212703280) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 9150422815860589019164) (lf 12550643867) (lf 12550643867)) (node (lf 21743960068) (lf 666609717040283660) (lf 21743960068) (lf 21743960068)) (node (lf 16644964585) (lf 747672308155727880) (lf 16644964585) (lf 16644964585)) (lf 3473693)) (node (node (lf 6510092321) (lf 8855401021365870575662) (lf 6510092321) (lf 6510092321)) (node (lf 123159329751184) (lf 1099000914557960212) (lf 123159329751184) (lf 123159329751184)) (node (lf 141303419347177) (lf 8560117989505461846028) (lf 141303419347177) (lf 141303419347177)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 126456052433063) (lf 119858981978166) (lf 126456052433063) (lf 126456052433063)) (node (lf 133605361377491) (lf 1099000915765919782) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 801722100888240148) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 138548129792016) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 2064508) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1004406083345154104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 8560090984400371990570) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001260109995) (lf 8265123247394833252438) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564843680) (lf 1062963868517261392) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067553) (lf 8117414170323392626744) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186381) (lf 119857237147676) (lf 103914386186381) (lf 103914386186381)) (node (lf 1486246157188972619) (lf 1044940126306500620) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1639371844329750628) (lf 8707664918298619166728) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966160039946) (lf 113262180548666) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 64327135158293) (lf 1099000916034355242) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250566740) (lf 6936804515414115024916) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9346855575561) (lf 7084252369413516525592) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515669) (lf 138552827412566) (lf 1515669) (lf 1515669)) (node (lf 68725987057755) (lf 1062954527768805432) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 990893079265738800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 9150539907251877609496) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 860278797419986952) (lf 12953559197) (lf 12953559197)) (node (lf 893029) (lf 1099005865245966440) (lf 893029) (lf 893029)) (node (lf 17248952513) (lf 9003056057440805912656) (lf 17248952513) (lf 17248952513))) (node (node (lf 778273) (lf 102266258800686) (lf 778273) (lf 778273)) (node (lf 61028331806791) (lf 801722103908155412) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 9003056017858387312648) (lf 16175194347) (lf 16175194347)) (lf 3293509))) (node (node (node (lf 83572548509830) (lf 83572547584016) (lf 83572548509830) (lf 83572548509830)) (node (lf 1941645) (lf 131954281152576) (lf 1941645) (lf 1941645)) (node (lf 120960574963860) (lf 122609505796144) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130775) (lf 9002956945263654748180) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674566190327676371080) (lf 6863008534118911098904) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135801968320663) (lf 131955623329876) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766869) (lf 1062954528037240892) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104127525053) (lf 1098989367538040880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101715631349897) (lf 7822203199355556839452) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564847) (lf 936823495659749384) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 8707493781512778776584) (lf 15503777959) (lf 15503777959)) (lf 3457297)) (node (node (lf 1826967) (lf 123156980039726) (lf 1826967) (lf 1826967)) (node (lf 62128917192783) (lf 945860935041040404) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 828739301008605196) (lf 62129722695729) (lf 62129722695729)) (lf 3162451))) (node (node (node (lf 13624369291) (lf 102264245534736) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622097) (lf 8855401031261475225664) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167513) (lf 860288695843356722) (lf 5839167513) (lf 5839167513)) (node (lf 136905775456441) (lf 6936804525309719674918) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 138554572243056) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 936859779543466058) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 7674692309255023198258) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 7822284264148849655836) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1004393985764278284) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 6567806576947399835656) (lf 7315742763) (lf 7315742763)) (lf 3408159)) (node (node (lf 15100813469) (lf 9150593962542034059310) (lf 15100813469) (lf 15100813469)) (node (lf 131956429430928) (lf 860285396503117862) (lf 131956429430928) (lf 131956429430928)) (node (lf 9445818464107210014928) (lf 747678905225494548) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3277149)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 3825606695) (lf 9150512902146787754038) (lf 3825606695) (lf 3825606695)) (node (lf 1089988771796639890) (lf 860288695306485802) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880243) (lf 936830091722620948) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 131951059927056) (lf 5301985295) (lf 5301985295)) (node (lf 1515699) (lf 123159127523406) (lf 1515699) (lf 1515699)) (node (lf 121510733439131) (lf 909832140437930040) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 846774590507466800) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150619963546) (lf 9298167939321234718810) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 1062964968028889170) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 8560226100085774745656) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682645) (lf 138548935098396) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 1062972117002059788) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 8117396129536604045320) (lf 139104396091627) (lf 139104396091627)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 138550948364346) (lf 15772016811) (lf 15772016811)) (node (lf 958549) (lf 122607894986800) (lf 958549) (lf 958549)) (node (lf 16980549875) (lf 7453331363877431509012) (lf 16980549875) (lf 16980549875))) (node (node (lf 44533509398541) (lf 8043483061248158040088) (lf 44533509398541) (lf 44533509398541)) (node (lf 2007229) (lf 136354475212896) (lf 2007229) (lf 2007229)) (node (lf 68725718605853) (lf 1099000916973879352) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 891816085010481200) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 74773166424072) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 1099008066416705644) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 86441664369572614215221262) (lf 9297996778346138517550) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405666967755) (lf 1004403881905946644) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 6567707499954620760076) (lf 16040943823) (lf 16040943823)) (lf 3227975))) (node (node (node (lf 1006739467) (lf 6862891436130552741904) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 117660629778496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839151175) (lf 120959097602096) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 9003074038853966594068) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155217544) (lf 8043600154838469885976) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890928797) (lf 909835982755938374) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 1062963868517138480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828746454143238280) (lf 100066027552796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96718788228421268288176160) (lf 1004423672310235144) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584161893) (lf 6567707497755597504520) (lf 7584161893) (lf 7584161893)) (lf 3227925)) (node (node (lf 2214830105) (lf 117659421818926) (lf 2214830105) (lf 2214830105)) (node (lf 1513271053890756686) (lf 990873288258060308) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991999184944) (lf 1044912086343614476) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3293523))) (node (node (node (lf 9887580933094851559428) (lf 105562780467216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583834161) (lf 9150593972437638709312) (lf 7583834161) (lf 7583834161)) (node (lf 8120967253) (lf 1004411580500721714) (lf 8120967253) (lf 8120967253)) (node (lf 141303956185273) (lf 8707691956389057855526) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 8043645190834743672856) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 8265105228598277226574) (lf 12953526425) (lf 12953526425)) (node (lf 1827031) (lf 1004423676739420234) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 9002857882564526833714) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 1468229558850871302) (lf 1004400582834143244) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15906726091) (lf 9002776794681489833992) (lf 15906726091) (lf 15906726091)) (lf 3162411)) (node (node (lf 12953329809) (lf 102266795671606) (lf 12953329809) (lf 12953329809)) (node (lf 50033618214931) (lf 860290894061338662) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731804368) (lf 8707610881700160389140) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3473761))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 90117) (lf 90117)) (node (lf 3691372583) (lf 7822284278442500816950) (lf 3691372583) (lf 3691372583)) (node (lf 12470512453668972421138) (lf 990883183862710310) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7852679251) (lf 7305676346494193844244) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 9298023783451228373008) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225610002451) (lf 1687630) (lf 63225610002451) (lf 63225610002451)) (node (lf 1549291054145634328) (lf 1044940128856637490) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153058410315186360) (lf 846770192460939306) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 83418980732527781374738436) (lf 1245208) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 8265105231896812109908) (lf 1531963) (lf 1531963)) (node (lf 141302345474257) (lf 1062972121162809418) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023647) (lf 8707800049377184710706) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569877) (lf 123155772080156) (lf 51131384569877) (lf 51131384569877)) (node (lf 126458200178887) (lf 891789698409218060) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846250155) (lf 990866690986606600) (lf 16846250155) (lf 16846250155)) (lf 3326257))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 7046750217) (lf 8265006138411358617658) (lf 7046750217) (lf 7046750217)) (node (lf 696403) (lf 1004418177033715754) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 6936777493816350752788) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 9298113855443775946768) (lf 11745222795) (lf 11745222795)) (node (lf 16443220147) (lf 131955623329876) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675210) (lf 1004418177973239864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1062947375842476080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 138548666662936) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 122608834625599) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 1062970465587028060) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 9003002001051137835064) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730829) (lf 9298113862040845713436) (lf 121508719730829) (lf 121508719730829)) (node (lf 119860593516682) (lf 1004393986301149204) (lf 119860593516682) (lf 119860593516682)) (node (lf 1957999) (lf 8560136001704948105224) (lf 1957999) (lf 1957999)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548459) (lf 9298239979323086733370) (lf 1548459) (lf 1548459)) (node (lf 64327672045589) (lf 108864469516336) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549845) (lf 8707709960891962720276) (lf 16980549845) (lf 16980549845))) (node (node (lf 114908697059469) (lf 7084333434206809341976) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 116562057658446) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861204) (lf 936852082962071612) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 1044938474622779440) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3825410069) (lf 9150593950447406153752) (lf 3825410069) (lf 3825410069)) (node (lf 532543) (lf 1004403881100640264) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 6789032397843495747592) (lf 16577798375) (lf 16577798375)) (lf 3211529)) (node (node (lf 1826977) (lf 8265006131814288850990) (lf 1826977) (lf 1826977)) (node (lf 131405532684431) (lf 891794096455729172) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 8117234002149041668108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244363))) (node (node (node (lf 9597722763) (lf 7822203192758487072784) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 138551351017536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 127550328922160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 945847186716229670) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 7084387477402337886232) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 131956025983066) (lf 3825655833) (lf 3825655833)) (node (lf 9298167940976811344028) (lf 1004423676470984774) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007727) (lf 1062970465587003440) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 7822257242551085383708) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 1062924286098661384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136355549880550) (lf 8559955857719852957704) (lf 136355549880550) (lf 136355549880550)) (lf 3375389)) (node (node (lf 6509830169) (lf 8855392014166615818286) (lf 6509830169) (lf 6509830169)) (node (lf 132505178595473) (lf 1062954525352886292) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 8707664920497642422284) (lf 132507192107241) (lf 132507192107241)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 1490998) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361361107) (lf 1062940778773078054) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 8560054943508725055508) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771571798154) (lf 119856431841296) (lf 85771571798154) (lf 85771571798154)) (node (lf 12550856883) (lf 1835104) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1098983324385181746) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1044928579018031146) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187332) (lf 119856968712216) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 9298140914424935563348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714698912) (lf 1004423677142073424) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445859000902036996286) (lf 8707908135768241799218) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 113260167282716) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442438) (lf 1004418175020449804) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727060930661) (lf 6936777487219280986120) (lf 68727060930661) (lf 68727060930661)) (lf 3326259))) (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (node (lf 7046897673) (lf 1523770) (lf 7046897673) (lf 7046897673)) (node (lf 64327672045651) (lf 1062954526829281322) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 8560090972305744085012) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892968591) (lf 9298239956233342550032) (lf 13892968591) (lf 13892968591)) (node (lf 1548473) (lf 123159664394326) (lf 1548473) (lf 1548473)) (node (lf 9224371956382669815962) (lf 1044940129259290680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 909828284765110320) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282175639) (lf 7896161310237346398232) (lf 12282175639) (lf 12282175639)) (node (lf 16980091067) (lf 860268901815189512) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 1062977068226936936) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 8117504244514963456060) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615939724) (lf 9298239962830412316700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695823) (lf 81370236190740) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 9002947931467330224136) (lf 7584210991) (lf 7584210991)) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 5756068777307456864272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906201741) (lf 116561118134336) (lf 15906201741) (lf 15906201741)) (node (lf 134704470319253) (lf 122609103093808) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 8560226080294565445652) (lf 7986667575) (lf 7986667575))) (node (node (lf 114909770817677) (lf 8855220865286147522584) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957911) (lf 117661971955796) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890978005) (lf 1004423675799896124) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527069) (lf 1044943972181000240) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101715094462601) (lf 6862972507520915324956) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 891787499385962504) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 7748263089678137262088) (lf 16040911015) (lf 16040911015)) (lf 3293453)) (node (node (lf 1826971) (lf 116559910174766) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125265038) (lf 1004413777510744084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 747674507178983436) (lf 62129856913489) (lf 62129856913489)) (lf 3490127))) (node (node (node (lf 11476787339) (lf 9297942718657935556624) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 9150539929242110165056) (lf 4362477615) (lf 4362477615)) (node (lf 9076798001593970114710) (lf 134153237332016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 1098969576328527910) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 8043618169236979400728) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 136354475212896) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1062958370959122502) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 1099008059235991600) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 9297996768450533867548) (lf 14698127515) (lf 14698127515)) (node (lf 21744091140) (lf 1004384090159480844) (lf 21744091140) (lf 21744091140)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227)) (lf 3490077)) (node (node (lf 10805813401) (lf 9150548926545760272430) (lf 10805813401) (lf 10805813401)) (node (lf 131955422773392) (lf 860280998456541222) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507057856721) (lf 7674692288364302270476) (lf 132507057856721) (lf 132507057856721)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 123157516910646) (lf 126455515504774) (lf 126455515504774)) (node (lf 133605092909203) (lf 105014769352746) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 828743699055116308) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 113259361976336) (lf 5301723147) (lf 5301723147)) (node (lf 16308986035) (lf 116562057658446) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 891817741928415288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 8707664936990316838954) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 138548666662936) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 8855446079352376918102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 1099000918584492112) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 8560136028093227171896) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 123155772080156) (lf 121506572230797) (lf 121506572230797)) (node (lf 1486237360290619402) (lf 1044912086343999500) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441600868458) (lf 9002812823478508863496) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440955))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965346314) (lf 123157785346106) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 761941) (lf 105015306240048) (lf 761941) (lf 761941)) (node (lf 139104933028083) (lf 7748461254658811691028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143082815497) (lf 85772107743256) (lf 18143082815497) (lf 18143082815497)) (node (lf 2007225) (lf 123159932829786) (lf 2007225) (lf 2007225)) (node (lf 53332555816989) (lf 1062950674377728056) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 1044936275599491120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 9298113859841822457880) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 747672311309844488) (lf 16980123837) (lf 16980123837)) (node (lf 958565) (lf 1099005867393450088) (lf 958565) (lf 958565)) (node (lf 17248821441) (lf 9003074071839315427408) (lf 17248821441) (lf 17248821441))) (node (node (lf 221199) (lf 102266258800686) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465358) (lf 1004400583371014164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 9003074032256896827400) (lf 16175194343) (lf 16175194343)) (lf 3342661))) (node (node (node (lf 9664798854) (lf 83572547584016) (lf 9664798854) (lf 9664798854)) (node (lf 129754989936780) (lf 136352327729216) (lf 129754989936780) (lf 129754989936780)) (node (lf 134154714497172) (lf 115461539381296) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712130743) (lf 9003001981259928535060) (lf 16712130743) (lf 16712130743))) (node (node (lf 936828446616682632) (lf 7084369463003828371480) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 136353669906516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733455517) (lf 1062972120223285308) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131228) (lf 945870276460675120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6789122479188201341064) (lf 8855220867485170778140) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 945830694914506760) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 9002641686692668473352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065)) (node (node (lf 1564815) (lf 131953073193006) (lf 1564815) (lf 1564815)) (node (lf 53331750412305) (lf 945837291984273428) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186193) (lf 846753699786522636) (lf 70926084186193) (lf 70926084186193)) (lf 3195219))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 9150548936441364922432) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967255) (lf 1004403883919212594) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283625) (lf 7674674288259443916838) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 138555109113976) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 945866978798223434) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 8117414167024857743410) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 8265006121918684200988) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 105012756086796) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 6936741458422261956616) (lf 7181262891) (lf 7181262891)) (lf 3490079)) (node (node (lf 10805780625) (lf 9150666020136072118318) (lf 10805780625) (lf 10805780625)) (node (lf 1728595) (lf 1004400584578973734) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 6567788569145960087572) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 3375473) (lf 73733) (lf 73733)) (node (lf 3288653833) (lf 9150539923744552026166) (lf 3288653833) (lf 3288653833)) (node (lf 1089990970819895442) (lf 1004403883382341674) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16846315731) (lf 990873288056373268) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 136349106503696) (lf 9731956875) (lf 9731956875)) (node (lf 12416606357) (lf 136353267253326) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139083) (lf 1004413779926663224) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 909824986230177840) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295441557) (lf 119856968712216) (lf 14295441557) (lf 14295441557)) (node (lf 9224227823600260169882) (lf 9298239996915272777818) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 1062972121699680338) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 9002947957855609290808) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638221) (lf 7896134290838605381660) (lf 103914654638221) (lf 103914654638221)) (node (lf 120410416439435) (lf 1098983321835044876) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177963) (lf 8560117987306438590472) (lf 16175177963) (lf 16175177963)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 9298113878533520130106) (lf 12550758539) (lf 12550758539)) (node (lf 696341) (lf 103358321360944) (lf 696341) (lf 696341)) (node (lf 16443662549) (lf 7674692292762348781588) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509398537) (lf 8264843990133075312664) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443220117) (lf 138553498501216) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057749) (lf 891816086688284732) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 909830483788398640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910037) (lf 8265123213309972791320) (lf 1677910037) (lf 1677910037)) (node (lf 1548445) (lf 860285394489851912) (lf 1548445) (lf 1548445)) (node (lf 7047274535) (lf 5460866824533992112136) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 1319067) (lf 105564793733166) (lf 1319067) (lf 1319067)) (node (lf 114912858300559) (lf 846758098034458644) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 6936642381429482881036) (lf 16040943791) (lf 16040943791)) (lf 3260743))) (node (node (node (lf 2885787659) (lf 7084252365015470014480) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 119859653066816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7986667591) (lf 120952655151152) (lf 7986667591) (lf 7986667591)) (node (lf 16577781943) (lf 801731996492890150) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 8264961083723387158552) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 131955757547606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 1004413780866187334) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 1098992666072973360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828750302635278472) (lf 7822239228152575868956) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268019740704) (lf 1044940126038065160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121098345) (lf 6789068426640514777096) (lf 8121098345) (lf 8121098345)) (lf 3277077)) (node (node (lf 2214830097) (lf 123156980039726) (lf 2214830097) (lf 2214830097)) (node (lf 1513262256791076880) (lf 1004423673115541524) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 111225344864161882050265136) (lf 1062926485121531916) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178841))) (node (node (node (lf 1206973497100812292) (lf 7822284257551779889168) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583703057) (lf 9298167925027583557696) (lf 7583703057) (lf 7583703057)) (node (lf 6510256153) (lf 1004413779524010034) (lf 6510256153) (lf 6510256153)) (node (lf 1153058410315284712) (lf 8560136018197622521894) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 8265006119719660945432) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 8855401038958056620110) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1044946177043005514) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 9002902918560800620594) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 1277980) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229559387742214) (lf 860288693293219852) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906726059) (lf 801715503818473480) (lf 15906726059) (lf 15906726059)) (lf 3244331)) (node (node (lf 15100813457) (lf 9150422830154240180278) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668972429395) (lf 1004413778718703654) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153054011597586640) (lf 9002758786880050085908) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 155653) (lf 155653)) (node (lf 3691307015) (lf 8855301946572114755638) (lf 3691307015) (lf 3691307015)) (node (lf 120410953392339) (lf 1004423674323501094) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 7453250299084138692628) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940491) (lf 1179664) (lf 9731940491) (lf 9731940491)) (node (lf 63225878437907) (lf 1736788) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549304248285167640) (lf 1044957721042681906) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1153058410180968632) (lf 909820588183650346) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182981046451145187346) (lf 113259898847256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 33539064487979) (lf 9150548947436481200212) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890896033) (lf 1099000918181838922) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023615) (lf 9002947954557074407474) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 131951865233436) (lf 51131384569869) (lf 51131384569869)) (node (lf 117661570228358) (lf 1004411577950584844) (lf 117661570228358) (lf 117661570228358)) (node (lf 15772246187) (lf 1044909887320358920) (lf 15772246187) (lf 15772246187)) (lf 3162419))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (node (lf 3825606665) (lf 8855301948771138011194) (lf 3825606665) (lf 3825606665)) (node (lf 7852433491) (lf 1004423674591936554) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867123) (lf 7453286327881157722132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 8855401004873196158992) (lf 13892706443) (lf 13892706443)) (node (lf 1466517) (lf 136353669906516) (lf 1466517) (lf 1466517)) (node (lf 8191345281055680184474) (lf 990896933730746424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 1098976173398310960) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 7896134288639582126104) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 122609640030271) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 1062972122370768988) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8707908139066776682552) (lf 17249050849) (lf 17249050849))) (node (node (lf 6936696433977169445004) (lf 8265123215508996046876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128656686538890) (lf 860280997248581652) (lf 128656686538890) (lf 128656686538890)) (node (lf 7584211051) (lf 8707709954294892953608) (lf 7584211051) (lf 7584211051)) (lf 3522881))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 1400973) (lf 9298276008120105762874) (lf 1400973) (lf 1400973)) (node (lf 7852433429) (lf 122608834625584) (lf 7852433429) (lf 7852433429)) (node (lf 1135043461982863572) (lf 9002857866071852417044) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114908697059465) (lf 95667712540696) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 117661569302606) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839366271999406669852) (lf 1004417078730031164) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719085) (lf 1062952873400696880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825410057) (lf 9298167903037351002136) (lf 3825410057) (lf 3825410057)) (node (lf 516155) (lf 846751500964691976) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 6936606350433440595976) (lf 15638257863) (lf 15638257863)) (lf 3326217)) (node (node (lf 1269911) (lf 9150449847353957941294) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125297862) (lf 1004411578487455764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 8559955859918876213260) (lf 1974385) (lf 1974385)) (lf 3293515))) (node (node (node (lf 10403029131) (lf 7895990169053459496976) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 7896134310629814681664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 129755190755376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 990883183661023270) (lf 8121131065) (lf 8121131065))) (node (node (lf 3422740499) (lf 102264782405656) (lf 3422740499) (lf 3422740499)) (node (lf 8120639543) (lf 136354072559706) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520860) (lf 1044943978019749958) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 1098999263142838320) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 8264979100320919928860) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 1098983321566609416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16108036326) (lf 8707529810309797806088) (lf 16108036326) (lf 16108036326)) (lf 3391773)) (node (node (lf 4362346513) (lf 9150539919346505515054) (lf 4362346513) (lf 4362346513)) (node (lf 132506252353681) (lf 1062930883168428052) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 9002812825677532119052) (lf 132507192107217) (lf 132507192107217)) (lf 3391835)))) (node (node (node (node (lf 1161938600137375748) (lf 3178861) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005875298439) (lf 116560447045686) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410819158163) (lf 1062972118746890278) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 8707628896098669903892) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973575) (lf 123154966773776) (lf 1140973575) (lf 1140973575)) (node (lf 12282388627) (lf 1966192) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 1099000916571226162) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 1098971775351783466) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 9150593983432754987092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 1044949469739343952) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 9003056040948131495986) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 116558702215196) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 990868890211549196) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 7674647250169005228040) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424567))) (node (node (node (lf 4764917767) (lf 3309941) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786848202760) (lf 136351925076026) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 7852433491) (lf 1062972119015325738) (lf 7852433491) (lf 7852433491)) (node (lf 13724918087124272316500) (lf 8707664924895688933396) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7600842263877932630150) (lf 6715317487938654404632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090965) (lf 131955757547606) (lf 12685090965) (lf 12685090965)) (node (lf 1810525) (lf 1044936275599810616) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 936849882931986480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429659287) (lf 8043735262827291246616) (lf 14429659287) (lf 14429659287)) (node (lf 16980091067) (lf 666607518017028104) (lf 16980091067) (lf 16980091067)) (node (lf 860261) (lf 1062977062656868447) (lf 860261) (lf 860261)) (node (lf 17249018049) (lf 9002947960054632546364) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414155484147122316) (lf 9298275991627431346204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535523139655) (lf 122605479002132) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 9002956938666584981512) (lf 7449927727) (lf 7449927727)) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 6420151563962208682000) (lf 84122371432583) (lf 84122371432583)) (node (lf 1548429) (lf 117660629778496) (lf 1548429) (lf 1548429)) (node (lf 134705007206549) (lf 114362027737136) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 9002947938064399990804) (lf 16712130803) (lf 16712130803))) (node (node (lf 114909770817673) (lf 9150368770466037219352) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 1044940129527726140) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 936859778536783920) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88520954912905) (lf 7084333436405832597532) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 1004411577682149384) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 8117197971152999383048) (lf 16577781959) (lf 16577781959)) (lf 3326221)) (node (node (lf 1237135) (lf 117659421818926) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 936830092729516052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 6789149493632830849036) (lf 70926084186217) (lf 70926084186217)) (lf 3211601))) (node (node (node (lf 13624270987) (lf 9150404794865009737744) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 9298113881832055013440) (lf 3288719377) (lf 3288719377)) (node (lf 6510272597) (lf 134148203995184) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554793) (lf 6936777503711955402790) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403094675) (lf 9150422813661565763608) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 138553498501216) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1062972120894373958) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 9002839868166017318962) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 105563585773596) (lf 12550627475) (lf 12550627475)) (node (lf 178127595274244) (lf 860278797688422412) (lf 178127595274244) (lf 178127595274244)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939)) (lf 3522845)) (node (node (lf 10805813393) (lf 9298140893534214635566) (lf 10805813393) (lf 10805813393)) (node (lf 1080987069898670224) (lf 1004396186532397094) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419347153) (lf 8117504218126684389388) (lf 141303419347153) (lf 141303419347153)) (lf 3178845)))) (node (node (node (node (lf 9799024774) (lf 3309933) (lf 9799024774) (lf 9799024774)) (node (lf 126456052375686) (lf 136351656640566) (lf 126456052375686) (lf 126456052375686)) (node (lf 1089990970954121427) (lf 122606955397162) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662515) (lf 846758097833033748) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 117657408552976) (lf 3154239495) (lf 3154239495)) (node (lf 133602945163411) (lf 117661569302606) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 891813887665029176) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 9002812842170206535722) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295408787) (lf 113259898847256) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029098) (lf 9150593984532266614870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 1004423677276291154) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8707709980683172020280) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 1486246156383641610) (lf 1044957718492545036) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1639378441399517284) (lf 6936804508817045258248) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 12550791339) (lf 131953878499386) (lf 12550791339) (lf 12550791339)) (node (lf 7852499029) (lf 122607492284464) (lf 7852499029) (lf 7852499029)) (node (lf 136905641320661) (lf 9002839851673342902292) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175837705) (lf 85772107743256) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187349) (lf 136354072559706) (lf 16443187349) (lf 16443187349)) (node (lf 68725718605909) (lf 1062972119954849848) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 1062950674377408560) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 8265105198911463276568) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 1004393985495842824) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 1099008064269221996) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 9003002015344788996178) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 778267) (lf 7822257252446690033710) (lf 778267) (lf 778267)) (node (lf 100949364644900102929432590) (lf 860288693830090772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 6272559594774731063308) (lf 16175194319) (lf 16175194319)) (lf 3162439))) (node (node (node (lf 10201669766) (lf 8855121781696298680336) (lf 10201669766) (lf 10201669766)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 115455096930352) (lf 134155184283796) (lf 134155184283796)) (node (lf 16577880279) (lf 8707908119275567382548) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155233932) (lf 100065759117336) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 138552693194836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 1098983325056270396) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 990906273405468720) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 720660063086346376) (lf 9297942725255005323292) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222010417) (lf 1004418174752014344) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 6272559592575707807752) (lf 1908841) (lf 1908841)) (lf 3522833)) (node (node (lf 1826959) (lf 136351119769646) (lf 1826959) (lf 1826959)) (node (lf 62127843434513) (lf 1004418175557320724) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 936825693676109836) (lf 62129722499121) (lf 62129722499121)) (lf 3227987))) (node (node (node (lf 7453250302387237781643) (lf 7822257235954015617040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 9298140903429819285568) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510272537) (lf 860290894866645042) (lf 6510272537) (lf 6510272537)) (node (lf 141303956283577) (lf 8117396146029278461990) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 7822284261949826400280) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 7896161339924160348238) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 1004418179181199434) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 8560136024794692288562) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 8855301932278463594524) (lf 14698373275) (lf 14698373275)) (node (lf 1468229559387799623) (lf 76972189679628) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040960235) (lf 7674611221371986198536) (lf 16040960235) (lf 16040960235)) (lf 3522847)) (node (node (lf 12953329817) (lf 9298239972726016966702) (lf 12953329817) (lf 12953329817)) (node (lf 50033618231379) (lf 860288695038050342) (lf 50033618231379) (lf 50033618231379)) (node (lf 1085498367919587536) (lf 6936723450620822208532) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375457)))) (node (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 7046832167) (lf 9298276005921082507318) (lf 7046832167) (lf 7046832167)) (node (lf 1089990970954113170) (lf 1004406082405629994) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315699) (lf 1044916484390125588) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 117661971955796) (lf 16443187379) (lf 16443187379)) (node (lf 121510733373595) (lf 936849883938816056) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 936846584397054000) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295474325) (lf 123155503644696) (lf 14295474325) (lf 14295474325)) (node (lf 1548349) (lf 9150666047623862812768) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 1099000918718709842) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 9002956965054864048184) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682637) (lf 9150512887853136592924) (lf 121506840682637) (lf 121506840682637)) (node (lf 129206509461643) (lf 1098955282677751820) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484331) (lf 8707691939896383438856) (lf 16980484331) (lf 16980484331)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 9150566947541339553850) (lf 15772115115) (lf 15772115115)) (node (lf 7852433429) (lf 105015977410608) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028053) (lf 7748479269057321205780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072140) (lf 9150287705672744402968) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2007189) (lf 136355548954736) (lf 2007189) (lf 2007189)) (node (lf 53332555767837) (lf 1004411581171810364) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 936852081955274800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214797333) (lf 9150566928849641881624) (lf 2214797333) (lf 2214797333)) (node (lf 2072765) (lf 1004400582565707784) (lf 2072765) (lf 2072765)) (node (lf 7449927719) (lf 6124949611188743929864) (lf 7449927719) (lf 7449927719)) (lf 3285391)) (node (node (lf 1319063) (lf 105564793733166) (lf 1319063) (lf 1319063)) (node (lf 131405666967751) (lf 860290892853379092) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 7453151215494289850380) (lf 16040911055) (lf 16040911055)) (lf 3342663))) (node (node (node (lf 5033271307) (lf 85771570872336) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 123158187999296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164807) (lf 122610311200816) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 828753594659766310) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 8855256894083166552088) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 1004417079401119814) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 1044950569250865200) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 828750302635262088) (lf 9150404801462079504412) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 869299194305118368) (lf 1044909887320743944) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860044900) (lf 6936642379230459625480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293461)) (node (node (lf 4362346525) (lf 136351119769646) (lf 4362346525) (lf 4362346525)) (node (lf 1513271052884099088) (lf 1044940126843371540) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111225898279995991998988336) (lf 1098955282677366796) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211609))) (node (node (node (lf 1206980094371930122) (lf 7896071233846752313360) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 62126769446929) (lf 9150666030031676768320) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120868889) (lf 1004417078058942514) (lf 8120868889) (lf 8120868889)) (node (lf 9445854497302812360888) (lf 8560226090190170095654) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 8855301930079440338968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 9150548944137946316878) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1044957722653294666) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 8707773027779420438578) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 113260167282716) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511622) (lf 1004403881369075724) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040943819) (lf 828737101985349640) (lf 16040943819) (lf 16040943819)) (lf 3309867)) (node (node (lf 15101075617) (lf 9297996782744185028662) (lf 15101075617) (lf 15101075617)) (node (lf 12470404365078758055954) (lf 936839988334166054) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1990771) (lf 765693303735009300) (lf 1990771) (lf 1990771)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 56628540137479) (lf 9150449851752004452406) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092925651) (lf 1044957720237375526) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896979) (lf 7674611227969055965204) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246859) (lf 116557896908816) (lf 10537246859) (lf 10537246859)) (node (lf 1378164161762451474) (lf 1753174) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1549304248956272664) (lf 1062954527366152242) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056315) (lf 936842186350526506) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 116558433779736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 8265123246295321624660) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474209) (lf 945870277333106768) (lf 141302345474209) (lf 141302345474209)) (node (lf 1958111) (lf 8560280139982768406578) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 136349911810076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 126457663250566) (lf 909804096918732812) (lf 126457663250566) (lf 126457663250566)) (node (lf 9224444023324234301610) (lf 1062924286098276360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227955))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 7046897713) (lf 9150449853951027707962) (lf 7046897713) (lf 7046897713)) (node (lf 5704933397) (lf 1044940128319766570) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 7674647256766074994708) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 8855446040869469945872) (lf 11745222791) (lf 11745222791)) (node (lf 2007219) (lf 138552693194836) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675162) (lf 990893079467360312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 846777889042399280) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893331) (lf 8265069170114444247064) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 127558314950719) (lf 12953559227) (lf 12953559227)) (node (lf 16242262246) (lf 1098999268176199772) (lf 16242262246) (lf 16242262246)) (node (lf 17249050817) (lf 9003074058645175894072) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 9298140883638609985564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128657491845258) (lf 1004396185324437524) (lf 128657491845258) (lf 128657491845258)) (node (lf 7584211047) (lf 9002857859474782650376) (lf 7584211047) (lf 7584211047)) (lf 3547567))) (node (node (node (lf 1140924421) (lf 3506559) (lf 1140924421) (lf 1140924421)) (node (lf 1941675) (lf 1572928) (lf 1941675) (lf 1941675)) (node (lf 134705007206611) (lf 111063492804656) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 7748569341049868779540) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 7895990173451506008088) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 119860592590926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105181121531399715726983196) (lf 1004418178241675324) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224719069) (lf 1098981670956531760) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84626873552489231146975240) (lf 9150666008041444212760) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516151) (lf 846751503112175624) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 7453115184498247565320) (lf 15638257831) (lf 15638257831)) (lf 3178765)) (node (node (lf 1269903) (lf 9298023799943902789678) (lf 1269903) (lf 1269903)) (node (lf 8191291231262545068174) (lf 909832138022010900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 8707529812508821061644) (lf 62129856946281) (lf 62129856946281)) (lf 3359055))) (node (node (node (lf 11476770955) (lf 8264925050528321617936) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 9150512907644345892928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 129749620613168) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034793) (lf 1044926379994775590) (lf 8658034793) (lf 8658034793))) (node (node (lf 3422773267) (lf 102264782405656) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763703452) (lf 1044943972181205062) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974959) (lf 1062977062656868400) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 8855274910680699322396) (lf 10537361547) (lf 10537361547)) (node (lf 21744091220) (lf 1099000913752653832) (lf 21744091220) (lf 21744091220)) (node (lf 16644907238) (lf 9002677715489687502856) (lf 16644907238) (lf 16644907238)) (lf 3440925)) (node (node (lf 6509830161) (lf 8265105211006091182126) (lf 6509830161) (lf 6509830161)) (node (lf 131956429430990) (lf 1062972117538930708) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192074449) (lf 7674674273965792755724) (lf 132507192074449) (lf 132507192074449)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 100067236438150) (lf 117659958689846) (lf 100067236438150) (lf 100067236438150)) (node (lf 133604958691475) (lf 1098983323579875366) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 9002776801278559600660) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 136349106503696) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 2031736) (lf 16308953267) (lf 16308953267)) (node (lf 50033349713947) (lf 860290895269298232) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 6936777505910978658346) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (node (lf 102816351084699) (lf 9298167936022699835476) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005126304) (lf 1044957723055947856) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067569) (lf 9003074055346641010738) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 117658213859356) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 1004423672578670604) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 7748434226463977652232) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (node (lf 5704933397) (lf 1098971775352168490) (lf 5704933397) (lf 5704933397)) (node (lf 13724936101522781798484) (lf 9002812830075578630164) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 6862891440528599253016) (lf 1187857) (lf 1187857)) (node (lf 16443220153) (lf 136353804124246) (lf 16443220153) (lf 16443220153)) (node (lf 53332555817045) (lf 1044957721445335096) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 945857082320945200) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 8265096191712208519192) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 1004384089891045384) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 1062977070374420584) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 9003056046445689634876) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615890572) (lf 7084387489496965791790) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 61028331806795) (lf 860285395295158292) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449731119) (lf 9003001974662858768392) (lf 7449731119) (lf 7449731119)) (lf 3260741))) (node (node (node (lf 83572548509830) (lf 6715299469142098378768) (lf 83572548509830) (lf 83572548509830)) (node (lf 1941693) (lf 123158187999296) (lf 1941693) (lf 1941693)) (node (lf 134155184283858) (lf 114355585286192) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130791) (lf 8117513229723985657876) (lf 16712130791) (lf 16712130791))) (node (node (lf 720655664502898824) (lf 9297942723055982067736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 123159530176596) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 1044957721713770556) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664395965) (lf 1044946171204288560) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101715094446217) (lf 95667980976156) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564855) (lf 909801897895477256) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 8559919828922833928200) (lf 16577781927) (lf 16577781927)) (lf 3375377)) (node (node (lf 1564823) (lf 119858445107246) (lf 1564823) (lf 1564823)) (node (lf 1712209) (lf 1004417076045676564) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 8560036924712169029644) (lf 62129722695761) (lf 62129722695761)) (lf 3342673))) (node (node (node (lf 11476885643) (lf 7084387473004291375120) (lf 11476885643) (lf 11476885643)) (node (lf 7583703087) (lf 8265105220901695832128) (lf 7583703087) (lf 7583703087)) (node (lf 8120885333) (lf 134155384815664) (lf 8120885333) (lf 8120885333)) (node (lf 136905775554745) (lf 9002812839971183280166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 9297996766251510611992) (lf 12013707411) (lf 12013707411)) (node (lf 8120639513) (lf 136355548954736) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 7305757427780161077298) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 105563585773596) (lf 14698111123) (lf 14698111123)) (node (lf 178127595274244) (lf 747674510333100044) (lf 178127595274244) (lf 178127595274244)) (node (lf 7315742795) (lf 765686706665242632) (lf 7315742795) (lf 7315742795)) (lf 3359007)) (node (node (lf 12953329821) (lf 8855446057362144362542) (lf 12953329821) (lf 12953329821)) (node (lf 1080987069898670224) (lf 105014500917286) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314385) (lf 9002956940865608237068) (lf 141303419314385) (lf 141303419314385)) (lf 3244381)))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 7896134305132256542774) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981902380739747986) (lf 1004400584847409194) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577880275) (lf 891794094777827348) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 123154966773776) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376620322962) (lf 119860592590926) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139091) (lf 1004411580903374904) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 828760191729549360) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537345173) (lf 116558433779736) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 9150666042126304673878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 1044957723190165586) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 9002857885863061717048) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638229) (lf 136349911810076) (lf 103914654638229) (lf 103914654638229)) (node (lf 1486246157188947978) (lf 1062926485121916940) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1639378441600868452) (lf 7674674271766769500168) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 136351925076026) (lf 11745452171) (lf 11745452171)) (node (lf 6241820693) (lf 105015708942384) (lf 6241820693) (lf 6241820693)) (node (lf 16712114419) (lf 7305757411287486660628) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361882121) (lf 7822122132363240767512) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548437) (lf 131956428636256) (lf 1548437) (lf 1548437)) (node (lf 51133398294557) (lf 1098983324787834936) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 1098979471933243440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 8855401009271242670104) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 105012487651336) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 1099008059235991647) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 9003074085033454960744) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 8855274920576303972398) (lf 778255) (lf 778255)) (node (lf 114912858300615) (lf 828743701672427540) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 666609713886167052) (lf 16175194287) (lf 16175194287)) (lf 3211591))) (node (node (node (lf 10201727113) (lf 9150269686876188377104) (lf 10201727113) (lf 10201727113)) (node (lf 26941189349415) (lf 113262583201856) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 122609640030256) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 9003056024455457079316) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233928) (lf 7822239225953552613400) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 119861129461846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218709) (lf 1099000917242314812) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 1044949469739221040) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828750302635278484) (lf 7084369465202851627036) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96718788228421268288241696) (lf 990866691188293640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 666607514862911496) (lf 66528037642343) (lf 66528037642343)) (lf 3178773)) (node (node (lf 8191210140627507527822) (lf 116559910174766) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192721) (lf 990896931314827284) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 990868890009862156) (lf 62129454063665) (lf 62129454063665)) (lf 3277139))) (node (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 4362477585) (lf 8855446067257749012544) (lf 4362477585) (lf 4362477585)) (node (lf 8120885273) (lf 1004406082942500914) (lf 8120885273) (lf 8120885273)) (node (lf 136905641238713) (lf 8560118003799113007142) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 7896071238244798824472) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 9150539936938691559502) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 990902975072010314) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 8707709977384637136946) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 9150449837458353291292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468220762757849094) (lf 122604942131212) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16846266603) (lf 8707628889501600137224) (lf 16846266603) (lf 16846266603)) (lf 3424553)) (node (node (lf 15100813465) (lf 7084387493895012302902) (lf 15100813465) (lf 15100813465)) (node (lf 63228026216531) (lf 1004403883113906214) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837136) (lf 7748380189865518874644) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408225)))) (node (node (node (node (lf 106501) (lf 3457393) (lf 106501) (lf 106501)) (node (lf 3825524745) (lf 105565599039546) (lf 3825524745) (lf 3825524745)) (node (lf 1744981) (lf 1004411579963850794) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 1062930883168043028) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 8855364976076177129488) (lf 11745239183) (lf 11745239183)) (node (lf 1548467) (lf 119860995244116) (lf 1548467) (lf 1548467)) (node (lf 138003407855819) (lf 945860937456959544) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 990889780730806320) (lf 16846250171) (lf 16846250171))) (node (node (lf 954848893111279762) (lf 131951596797976) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35738222026781) (lf 122604673818632) (lf 35738222026781) (lf 35738222026781)) (node (lf 1594336947366314084) (lf 1044956066809110620) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8657838145) (lf 8560280143281303289912) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572181645) (lf 8043735265026314502172) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768011) (lf 1099000914021089292) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980517101) (lf 7674692286165279014920) (lf 16980517101) (lf 16980517101)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 15771984011) (lf 9298140900131284402234) (lf 15771984011) (lf 15771984011)) (node (lf 7852499029) (lf 103360468844592) (lf 7852499029) (lf 7852499029)) (node (lf 16980582645) (lf 8117414150532183326740) (lf 16980582645) (lf 16980582645))) (node (node (lf 82209907429036952849072136) (lf 9297861658262689251352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520901268) (lf 138554572243056) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725987057693) (lf 1004413780195098684) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 945859281344233520) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31337759285257) (lf 9298140881439586730008) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 860288693024784392) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 630578717843881992) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 1319055) (lf 7822284274044454305838) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 846758100181942292) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 7674512144379207122956) (lf 16040911023) (lf 16040911023)) (lf 3162443))) (node (node (node (lf 2885804043) (lf 7084333429808762830864) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 131954281152576) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 127550328660016) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 846767993437683750) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 9150404799263056248856) (lf 1812111379) (lf 1812111379)) (node (lf 4362543159) (lf 138552827412566) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520916) (lf 1004418178912763974) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056879) (lf 1098993765584617520) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 7084387479601361141788) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151800) (lf 1044957718224109576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136905372803303) (lf 7674512142180183867400) (lf 136905372803303) (lf 136905372803303)) (lf 3326229)) (node (node (lf 6509830173) (lf 138550143057966) (lf 6509830173) (lf 6509830173)) (node (lf 132506252353743) (lf 1044916484390510612) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991730552880) (lf 6936777489418304241676) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3277145))) (node (node (node (lf 1206980094170578948) (lf 8265006115321614434320) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11216124835161333678096) (lf 9298239982621621616704) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120967193) (lf 1004418177570586674) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315284664) (lf 9002956955159259398182) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 9150449835259330035736) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 9298122896727891165262) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321745) (lf 1062960575552520266) (lf 6510321745) (lf 6510321745)) (node (lf 2056383) (lf 8117504239017405317170) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 116558702215196) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 846753702135431180) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 846751500763267080) (lf 16040943787) (lf 16040943787)) (lf 3326251)) (node (node (lf 8265006124671490523280) (lf 105565330604086) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12470512451469814947858) (lf 1004417077253636134) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986913395) (lf 6567806583544469602324) (lf 7986913395) (lf 7986913395)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p30643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4109476190621d82132c20f042a152c13250ad84c2029c04f804e8ee31dc40dc50ab80420db2854d06502111dde41887768f1b20c43c650a78072075a7b6cf6d050d429675a86ad1d6d428e2db85f2a14301246be509f83e6035a84ec0491afd426e316909986da425e3d8882c9cff03848364df79bee39fa84ac1f506c5424e3ae882ca12300e48438212a11f1664293508d82e617ea845c0410aa20e2a844c6970d220a5a843c0a701460052842c34f0ca604ac16b4dd789ae1432500ce1b1d8205fc6eb48d594020ba446a50838d2a135436b4a01940223c26fbc42d088a37da840c351013e3dda83fc15f030d41f60b9809b03ad41ee0ef87ff030e1db63d3876ca0f307cc0a950778d2e0c5283ac5470acd24d623e847908de24d26d0c5b30b62149a6b0c34f02560b4a469c2ef05ca0bac4694d4d9b4235340c181851a7535366b0817f1a9941ce2a385629b4335746a281811b4141c606c87a8a0df1bc437c86d2a0db00840839065a0160db2503c61f20c9237e50388dea0d7059c04381a4a0d31c8c2cf86d49cff37ec2178e7ea0cf38842178edea0cb03ec20c50639222012444750618b0a149a18bc34d062d417e0dd81c502a5417601a804ea0b707dc286477f8f321dfa503c2e905c6281a82cc8bd05c6257246fc8df05be23fa82bc0f1083541568279053806a0852828c4f709f21052827c54f0a961c2a826c1eb02a5412e13a89c4a09303c420c50478d2e0c5a822ca61132e0c7c51b50438ae23e7a7dbc7231f6d4106393836091ab235416f88f0a07f1674293503d85b204ac0998054a077151c108481b869607d419983608f03206c3c05039811e097218cc34d063140de1a68697063140d60f6808901a9099e1a88266a0670d2c0f7835ca063098c817c5bf0b76149a816c459090940ae02d8232a05311dc23a8ab886cb1ccc1b250278a5a0db2812d0251afa02dc6e85025817202ec6a150239c2605046be50218df21bbc3414ae395c62bc42588ae8a03f1c3c35b501d825a119a7adc5731eb6405a80dc01f202940660dd81c502a9405e0308232a02b14c41b747798a6215c402d801f04661de41b747b18fe61ec2809c1bb038a056a3aec7f30eb94046177862ca01f0604806cf891f66402e3d9875f8f321d7a804c5210a461a8a7a5c5511e95401e1a5873303fa0d82802c73303fa0d8a40ec83b107a2072801c09f01a9400619c8fff8e4e0d8a7fec4ed0e360f5c2804ffb83f20d8a36ec089010e1b7401c80149ff314c41b54ff78a5e1ab42ca4ff58c0a10f40708107050e3fce06c87569fe33f54390870a9fdf13ec27c838a8a231ccc2884fed8ce219e43854feb828210f4083478580c208c206cc8350f09034e06c81bf01a5217e137827910bd144627a81fd0a213fa605080d09e6714c42998f3282bb149c31985a082b305640de815c9fcf046c22a4fe581f610723a1c7430f553ee61a18fb89fc7006c1b54fe1807602ac1c54fdf802a3d4414a82d69fbb01a41d14fdb82d6059c1d14fd990861e023b2c83d0ec93f5e096815a9fab1a4c34885269fa701a41d24fd18b020e8434c85269f9f0d2c1b24fcd8cee158a7e5c69509aa1b627e4c16109253f1e2d5826f0bbd3f162d5820304b90f2627d80ab07913f0e03483a69f8313547dfc3410db53ef627681e91f7214047ddc7a30ff71ff43fd4fb983d20d6a7dbc5b10e153ed627a84d90a1906be04f81f9019d06b60d681bb035d3e7e28f8f9f0b293ece22280e1021128061718a009f6314fc017837a9f5f07cc0ad4fad80de14841208fab82da00523a1c8370e853ea606480529f4f16dc2fb4fa587e6113a342c6970e151a0634286f10d013e8e35585949f431ce43d44f9f901a20d44004f9d8ade16427cdc5710b211d6e0f581568e7b1ebc39e875b02113e661b58f978b2a3e563d68811905e20427c7c6ad0c5d1de67c787789f271cf4415862e9f23197409b82d68f7f1efc7c7c8350f513e360c0807e9f1705340a481d69f1314cc010844506dd3e1e2f485e30e153e162188f8381c604227c0c65d026e119a7bfc8190eb51f960dc87e5107a1dc27bec7bf106a1d1a7bdc66d0ce61c2a7bcc5b50bed3dde2db82668bf71a54253459789ea1442166c547059a164e01e82148a2b165c28a85928beb17d437985fa9eeb15bc2ca4f738b0a01cc1d24f718d3e0c527b7c0051ecd03ae07680eb03ad3db63c28835104d0f262e083c89ed70d441324f3f89f617041e646dd8316065404381d701d63cfa36dc6db0dde1b7279fc08b002a062c0ca8f3e9ed300fc00a4f678c0a0a1a7b2c12b05e6054a7b1c4fb07913d667ac87789037210c40d47b5906a1efa39cc7390f693d760028f5c9ec320d43bc47c18f6e1f027afc12d03ad1f5e39e87d6901714e41bc473b8e76202a7aec3050c0a0a223dbc73b0f6d3d6e1ca873f0ef93d6641a880c8f8b374c1278dda84c30d44130473f8e7e1f127abc7870ef720bc3bd4f558ff21d4641087509ea704c409a80149ea304cc09780149e9f04a4093801486c70d2c1b14f4d811e09c405f4f4b8082085241cc78f108620e21acc34306b13d2623d847908da24e27a3c92115d611d456e4f4582ce05ac1d34f43837e071c0d54f41951a2a2c1eb88849e7f00f40eb4f3d84e609f44344e4f884610cc7274f3b88760da279cc1e906ad) (ReplayFast.packedGroup 6 0x45fe4478abd07aa2a6a8bec949096224f28bdc5c101560f2a8bcd0970c4d0c36186879d8f221e72874c68f21d1457e44d8aeb07ae2bba7aad15f031102f67aa80bca2ef029c10482668223044400a5175880a119a8b3c5c122cd45ce399850ca2e309d42ee516fa2be061a8b6caeb097e265a3e4c7c90ff145ae09b8468a0631c448185169a10e099a8b3c0ab04cd45963fa8500a2c704943258fc8a2c305bc0eb4a3d8d161a2451e4769817e1da40c3515f8ed61e52875c15f0d1643ac0c450eda1da061a41fc83f0d6d1e6611b8f6a89270c3424987990f29457620284a6a21f10147c04327864e443a859c0ab2165456e03d91598e9a1eca8abc5b71ed6092c7d351558d3e08f418c51539fd600528a8cfeb009d453e0e380d6a29b15341c4514b8b3e17da8a4c7650311451e0b584cf0355432e0f490caa28b026c06a514383f61c942cb5141889617ea89fc35903121dac3d151118e5e165a887d111046a0d8c0dd81bf221d44f60f6801502ca04340d2513b8e623fea26dc72509b544260af9108a27305940b38014a26f04b42345109864644227ffc1f91ffd44d60b581aaa2671bc437c86d8a26301fc2ca912f8e9a205a896c7250d2e1b62895c6550e15186630c870aa25307bc893c73106c5096e2d7825aa24b181440051239e8a0f32890c01f00fd447e2c18240a23b1a7c18c511b83d6056a88cc695099a1b627e2c08f0b563f1281bc23521e2071c81b511782be0c7c0c45115864a1c4c1ac45ad83b6444c19185aca22712fc3888500a22308d437786f30632071c878510fa1e2443637d8318a217057c884c68b06193d7e27c8f5ea20b1c4c88251078e6217e2882c3590d72440e415879ca203043400a50ff899a143287ecf5105b10ed604c83b4a1f70f3c28447558eaa02f279dc08500291e3e25584a9080a13a22d6c68b02be0d1425f871103be13b43fa87f70f1e1d94415830d0616061c0c486b90d6e3cec02d85710c0a03842c8880d1ec203644008231050e19242d68804a1f307cc06750f787ae09f486550f582560b5a863c5a9218d43be2d5827321dd43ce04f90f1846a3daa877d0d3104a1772876c7650ee143ae35c883f8eda20fa874c1630925439e04f9034a1cb06fc0e68154a1c704ac16c50e1806a084a818d0310a01437e2a38212a1bb07c42cb50db8b6a02842fc907d07950ece2d483b2a1b315441c450d78d12124a86ac101030d178638084688bb7178436f85daa1a70774868c71d06b11d4e3a987a2a19f027c7b544db89b642f2866c09f2169432e38f83591f773eec28050c98256055a863c0910765431640f85de904b1e9441250c38e6e1ea2860c1fb0a1942fe0fd8596a17b07c428650bb9fd6014a85cc501216f1fec41150b58b6e3daa859c5c11ed542c62d7825ca15f151c829507d8a8a159a833c43920cd1da63a88768a07b1f5c3d75039839a056a818c6b910561fda1b2c34b06c91dce3d887728eff1dfc3ba500f83de3f3a7f5c0310066075a7efc1f51f9d3f260dc88069f8b02f42ee87558eaa20927dec5b507953ede007804e9f6714cc84d4fa38042426a7adc5b704c53d363cb87fe9e771adc29786b89e730d3c7ef4dd7869e40f246fc3512061234e00c8fea90bf14bc7d1484984de3f121a1c3431f79211e27a8dd6908b13dc83e48438036409a420c6931f6d20f60308f5a90770d2481c483791a6237a41ac27b10bd20be010900e8f0b15cc3c2482189de3f223fec0211f650d6e1a1835a84b70d2412d47f383ca3d32280c4ed0a010b1e1a382c684bb0d2412e4259869209623f4c3431e710d5e1a183568f4f008479d449389de124a1d9c4f307651dbe3d3876e8f4b1e9c3d247978f4e1e5a3aac7a70ea906e63fe81b88ed71ff43b547cb8ffa1f2a3ccc7fd0fd11d4e3fe8752801b1e6400647838f321e0a3a6c7990e991d163cc87448f171e643c5474b8fe61d2a3ecc7f30fb1207e410881e8f9320843e4482b907a20ea3c8c83d0f21201642188048e83210c3a047e390861f8a3e3c8430f8d1e3e421878e9033206441547f190321fc23efc8190fbd1fbe41787ee8f8720bc3e14749905e1d223eec8370fb91f3641b87cc900320d44004737906a1cda3e8c8350fa11bb642486ec901321143764807908e1bb2402c8410dd9147e402851e9007200c28f48019002147a3bac8090a3d1dce403851e83731dcc0dc476f8eea06e23a0c76f037100363a0800c8e6f1cdc006430b868a0c2a186c345061912462778490876b13cc1da4e4f8876393a846c4f7211941de1a690768bf713dc2fd5041869641021b2c1fd06c9416e27a905aa03b13e480e5047869a411a40dc2f910353ff60f38ffc9f731c7c7dc50178ae6405a7f2c61f1fc93ed60f88fb49eef0d447bb4f71869a3dc2131c35104c509a61a88268879b13ec1e644a389ee128a1e3c4fb078d0f1627d83c4879713ec1e542d5869e0b5216cc34f05b10b6e1a782da86370d3418d4315869a0c52189c34d062511ae27c846a88d313e4234446789f2119a169c34f05a50b5e1a782d688c713e4231446589f211921afc34b06bd0d861a5836086bb0d2c1ae450d89ea1432255c4f70955129e27b84a6894b13dc25244a989ee12a2285c4f50a15142627a85088a1f13d4287508585ee4212800c1ef20013e0627c8f809f230d3c7c8483181ae)) (q (ReplayFast.packedGroup 6 0x2cee2b885950646405a595c43112af180c7c7485f8ae2217a468c48d072d227e03f84b91ee920d62fc80d50bae02e444f47c18f820e52405c61308310a0e4ab834f06a240ec14147438e860db23dec19f01150a0e4ab8835050623448df91e1069e0d44107821123e2008c00780110a42148c29a87bd167e2cec15882b316562d9401080e1088a202c09c906c8f7b0d341a8834f04221484107800f048214d42918011004647c441a828311a2478400d8b5b18c21ef44058bc718322ed465b82b9191e0c140a088e4978f0d3c37b8705069647aa405c7bd069a0d44120834f0696181440582ab0602197c84d841f088a10fc2168bbd17ae2f4420d8495178e2e94182877e9017188c1a683510482324c60c8bb5057e1114127836d19fe1ea23dec34d06a2090415882bd056e324c60c8cb7191e1814182877f19320e941d383ab10161ef439c878b0f520a241b680e9087e327c24a8ca498c331841148c3698c346fc5eec1cf03822e4615881548eff15cc3bf901696b746fc8f88835039e070463882b105662ebc0aa91e2906b0a0c8df822b044e2cda141c8d1106a309c8df81d303820a0c695824f04a231840678b91237e2d6c05a8ccd069a07040e4822523e232ac64182b1060a2f740d2817f10b10a0e4688835184e478467291bf16b6009c00d834f06a2083c10891f1001e148429a8c83050633ec1d283ab06f21ce43d4836a906b46fc5ad801b03a607041a8834b240633ec1238d2b0ade0dac3d68811048a164463080cf1069234629685330a6234c469582b311a2091c61348d18a5a14cc69891bf19562d6c0e7834d03820d3c1a582a705720af46418ccd17ba054c182813f11c60b7c468520f8a421682906c5250b41482e16f8a1aa413125420a5207888a39fa8f8c34d069e0d441078211002247c2902c5210a6a3f4c1d58378850b016c03d42838ae20d341a7806106d61ea44008737050a0a0c4fc5203869a0d44900c58500e6090267fc5390e72200440585730ae20eac1d28cfea3ff15c440051fda3ea2b648cb8918a3f715cc1ca51f984fa09d44de51f790f221841398898a3eb115c7a3847308ee24728f9c521074947c62918296962311fc58851e58a5647928f7c0e1020d47b63eb87baa3cf1bdc1a787050696479a8f5c2b30cf60c028f4c4f3013206e28f3c3010c8219ea8f2c6051741478e37b87050cf6320c64581410cc224428f0c34f06a2477e2a88041042d47761d083a30a42003c10b51db8af23f0a808c051181f003c0454c098a720dd25fcc4951f852fd601b838897e301842b9839697df1d745f5c143020d2e86330843d0c592db61a6834f166303ec30f8296945315e42d049f79032199431649c79022163a4afc3e301ad255e37f834d0dee0d441a58957048a09441268bef17d630245fc895f17ea0acc14c8c0f0daa2fc43568305137209ac514495f92ae09345fc824517d62fbc128834d0e121bdc1a8834b06aa271c1538bf1060a26bc136826f044a21bc4af8a24938f2fe45f7835518121bfc38486f706a20d2c60786d50d5a271c136826f044a220c53f895f966203242fb495793ee2e844af8bf512ae2fe414f82b9049e2fc46078c090a5e2db400e843d12f318140708979050e1e2406c875d104e4044083497985c60b9408390930c59255e5fa8bef17422db40e781c103920d3c1a5831d02fe0d540d2895705c6055c458495f97de27dc5d08b6d0dfe0d340e081c906a20d2c15582b305322fe40d28c0f17e205fc8ed895f129a0c141378beb12ea091c83489791811476e5fc834d06a2476c1238beb060a09ac4a551db981e2fe437f86f706a2302436a86ad04d625524bcc6ad12f127de5f782b717f20a945f882b117ea0af41a686f7069e1c141a5835523b6091c5f5830513ee0b9433f8a26a3b72fe45fa8c0f0dfe1bdc1a787050696302436a86ad14120b9433f8a80a3b317442c851d780b601fa8eac305205715c481551d3830204228e8c02706f5473e37b87050d0547362a28388a397183407483fea3931bdc382867ea38f181431650578c26415a8e2c6f70e0a19ea8e1c2fd2383046c0ab51bf869e0d448dec035041d45c62d59170a2230f7c8884fbd87c63ef230ec523070e104c23546198c3a18628ddc68b0d711e6600a90870f3146e63798596a36f07ec1f29110a36b04b40aa51b38de21c042f951b183ea0d727b4c1d701ea3da28d7c72b0cfd46b604d809d002946ae26c872b2179059e0b381652353013400a47538ea60d6a185c15f0d160c2a8c3c65b05b5192e38884b10a010cd619a8362824b192c09282c6835f07e404f81af230e3daa0d7c245035d46760fc919ca34f0bec3968fce9eab057c1918f54a1d70c8c8754f559eaa442a89dc32f227546967a88015051a0b5a8c3c6f3230d468e7a98468961f12e425b8b0ea34311fc23984631211467e17381210c8e0b1a8cec32f06b92c0e23b847d1605466e8148aaaa317462c48848bf896222fa8ccc689206146262398475122106be0d79189013e1bcc133803503f20cbc1ae82f900a9465e23f8f4681eb03e407a81d6a32b10342725193924612fc45a5191879a0f9a8c7c11d0349463623d8aa4a31711e448342a1a1ea04ac1508156a31307e48c3c32f06c5461600780549fff0ccc7ff518383e21364285450f899e143a8c0c1690631) (ReplayFast.packedGroup 6 0x492e91a8be1003a1b2c496841f088e345c0719249820e48f67bf87af06d148d636584f509ee113426f478b9a5e34cc3c58d21246a48f49188d170c060ab427a84f7003e14cc216836f0f5e206431786a5248f045c271524389ea13dc58386f50e0619ec2398b08a47b48d491bc11b055948d669984f909ee2f8400e8445246a3f9464280e119ca3e2291ac45300ee487e27a81c3039613dc270921f03491e2e697878b1852007c1fa8cfd1a660174299843f06de1ecc3a6807f030a09246674f8d823648c23c5c3f519fa34cc3c583f519fa3e343ac9235056e2f823c5c22f095a34cc03b86fd0dea13d40e181cb09ee333c18c81ab0dae0614357878b134e0c142468c851276345a91ac01d0302110c0854f8d8ae6017427c84f70ef61d243e1901711a2345c7f28c85060a333c15b8be1003a3e321fac3f52333345c8bec4f909ee13ec1d183a1002644c6292841c99cb33943d949ed84e627b2805c2b70db1251627a84f709c924fe7ca8ff6927b1a946978179226124b627a84f709bd249e27b84fb123701cc2c283a891730074071842f2016406a1fac33508b224b467442ad87ea1a94156833509ea13dc26f84e5083e05e445c844d088e2f8468b80210f4e038c80548d989ea13ec49343f587ea236419a86fd0dea13d4491891b0daa18f48fa491b855a248c19a86cf11710fd646c82ad066a1bf437a84f509ee138426f891b122e0fd468b90510c260cfc36a409787a2247a049c093012e1cda494c8190c4d236649182ad0d962362493c92708e624a246cc33511731bd427a87030cf647d245bc27d24790ab61568d2109ea13dc45b88b911b2070c0e5893d056a06a249ec2ad055e236235ad1030d690ab649e8be11a66348427a84f7116e22e446c811d055a48c46678d170d5e10ac499493d9a4213d427b88b7117223640e181cb01fe0aac0d4493b89f213dc7f2492d89f213dc27d8383070a148400783a8916f236469086fd0dea070c0e582ab0dae0ad40d488b691f3424c31748eb823a06a246ccd210dea236447586fd0dae0cfc47c84f7123612cc45a48f989ea2472475cd2109ea23ac48e84b1124523ae27b891a91b3348427a84f711b222dc45cc8b911d624ec25f893e91d712cc25c8944916f13d427b86430c72414468b8421125a24bc25988b691b332bc69086fd03a21bd40e181cb0e0613dc46c8ccf06c206ac0d4811d055248c416b83171a2e23ac36c91db19fa1084246892c91d713dc8be88f911d60c8449f48d983a213d438184f7067e0a8c19882d722fa24ec46c88f9127e0b8425d893d0c8224b28bec4f509ee45f44a288fb11b612d4170892f0c82250a8bec4b1095e2404470893305c219048be425b8132096a85bd0b70a01402e80581029a1f120c44ac7dd0f550cd691b92350e0e1bd444a85f909ee13e456b84f515b21bd40e181cb079e343c2c4859f15be12c469084df09ca046404481a5066a0c7452c81e92331343e38386f50be5225627a84fb112a0fa4687489589f2225427c84fb24820f4c562524189ea13e456c523789ea13e456c924309f213ec91b84f509f64902922c445085e34cc9178d16a48713e456d524187ce343a91fc3410db148f638e85a903ca0f5491dd0c506b548e638d83d71ffa42de85b85dea46f0f4454a50c5a18a1e8291ac4f91231466e32f84f509f211fc8cd4befa46a0af45f75225883e108c9188b8a97df48d45ca852d173e10e43309237213648945f78b80a46f13e427b85fd0c062e2c913c0f108392fbe2968bef244e2df291acb950a5a2dac010843b06da1ebc40c9235173e489c5be91e505322de291acb95244e0acc5be52338d96137a918c4f909ee48b2917c61320a148b6078841697df0ac4159829916d62e7c5bc8021088a1814070836d0f521ecc3d780d90ebe2fba915cb8b1fca2de2914c1a109c5489e1138b76a44b008415b8b6aa44713dc27d92218af20e8290fc4f509ee1b4426f521d806e0e124cfc9a30962267a90dc6a102ea0c6290cc3250646238a90bc51306d93dbe2998827105a03643d88f6f06d948562b78bc78a622f1a305c60b0d160a2286cc1f505fe3f3a823c04121b122fe1959046917322e445f88baa4271ca434146858e461a12908c0e10c0a041c7f98288974314ac5d04cfb8a8e33ea468c05d11a147c62a28386a3d71f443ab47d98fb21e222f8c7290cf61c042f844a387e612b4251848d1599478e2bc83a4a3c319842ae513f8b0a0e9a7c7c059037134c602e807a9a5715bc2e7859099ff01742b7839496572cac0bf882d0eba3e1267dc2c9042933963af81069957003c1d24c9f847605c41894c938e3e14025f7c81905121ff45f5c3230c5d28fe0ee913e92d703a430684009067002c14447a58f4a20ca3c5ca3f148212cc4b547759032204a02fc2890f161dd2014c3b700d212541d1400d80be00a40064bb58a4a19125cdcbeb054a2e6c5b6829f0532324c5f78bb5193e323c595882d19331ec47c44bef99260a7c5f582a517362db45f78c6117512fbe64c828317de086461e4bef81c611140108b2b17de20b264ccc6118a5324e14c82a7196e31846354beb97d60a646588c6518c308641414beb84a22fac14c8b7a97d70a0c10c8b72973714cc29882a71736094469a4bd7884e2faa5e8c01301152f1e1b78b659f2a16425adc4ab09c9))) (q (q (ReplayFast.packedGroup 6 0x2fa404686f509ea1c0c33d86610faa1f964c384b315711f5627b8ae48e7b13e427d853b0a722fec8458cda871f0a941588c7283471c0c09e86f50cf6068c046873d0cc20fe41c7473d811a1cf429d853907ed1cf604687030dea19ec1c786690d9b0ac465c4689806a01521fcc01f0a5a13d427b851b0a7614e41fb83f9087e113c1b78b09161a1ebc258892887f3007c918841f21350fde27c84fb1822422c677438f803e14b427b83f71a0a10cc1b787a90f6a0fe4344923110022b9427a84f909f60e3c5808afd096611d44ce811911b11a2627b844f1a3a1234584460b89f213dc91343f989f213dc28e85fd11a2489c68e43f7803e14b427a84f7087e0dbc3d7881907ee113c5848b0d096218c21fbc43f0a5a13e427b80f1083a17f431641a3827a023427c84f71a5214ac0d1841f003e0fdc68a8fe519021814330909a87ef04f47d281a286e702bc2e283ec8347007c69492311a2a180c046852b19f2017421684f909ee13ec5658acd1586068c1b7433589f213ec29d8539180a422c671413d811a0cd4344813d003e0234296922f1a2a017427c84f709f6128c5658acd15860dbc1fb81a387f20e3c3d487371002008c1b981a2894748bc2118d148853033c1f6413d8d121bf42968429086604f21d7c4f509ee12dc1d7413da45e01dc09e860b1a3510a621484a28d1348bc03b8cf519f210a43448d030c1713d40e181cb09ee2b3456784b109662b54305898c8d1348bc67a8cf908521bf437a84f509ee16245668acf096212cc56a923f1319182e36681aa875f12f4570433580ee02340e181cb057a2f6c0d3864103a2070c38182b9054e0acc5e08bb905ae06140ab866920b10aee39d855c827b007c1b787a90f661eb43da874d102204f20d1c5351fde338a09ec05d0ade0e5c02e889e811b0cd40d1813d011a2f840a182b3195d023604683af172a007c305841f066a068c225844d1a2e34841b487a90f661ebc3e8874d0fe201fc262800b08ea0ff209ec3350d120ebc5ca833502fe0ae4667408d875e2e54305833503460234690844d17c2050c657813d02fe0abc667413d8c160cd40468d21089a2f842238d1701c60ebc5ca801f083e04ee39e8368811b0ebc5ca801f0c16107c04683690f661d7c19a84f909ee123468b8fe5089632145f080e123a5023667e9199075e2e5467e89271852016c00f860b083e0cd40d18b2709d60aec690844d17c204f409d80e3244634bc80a87a90f661cdc3a6805b003e1de403f807b02c61a3c410808d0fc90aee1d78b95003e182c20f83690f661d7c3a687d517c20ebc5ca89271852016c00f833500fe061415d8cce8fab0ebc5ca801f0c16107c0c08f8287eb13dc27d8fdc875f182c3f58d2107ea1ffc92084fb09ee3f7467e84dd066a11345f08021088e345c20f81a3164e13e427587d515ae2b7c56287a9091e0eba3ffc60b0fd634840d18335089a2f840a08b5f088e41421fac60b066a068c09c84f50ffe18f48fa83f48fff1fac4a28d208fd71fac0d187d50f661d7c256860b083e13e427b8be108a200840a18fe5195e321407087ff199e060c08447ff855e0cd23f5c2bd06691f5619a87a70d111e5e3cb84f509f22c1423a8b0c8f2f13d427c876f88fe2c0a305c335245e345c211860a8d130af45f0464b805e14fc1bc43af8d121c4423a81e30fa2038c09d83ff0126181c3b787ff0dda0ebc325460b834613d427c8491953a11d4550442b81920fa21fac13909ea13e4215433587ea0cd2215d19715b10fd68cd81a2866b068c09c86f509ea13e4381867b1e8d0036302875f0a661ff4070862f0c5a07640b0860b05120a1c25c8491064604843f387eb0f1a1e5c3b7919f001a442a156c4f509f213dc23b8b1083470fd467e842b0ade068c69082ad1a2e123421487d5066a34cc3018401001600141cb8ce58f7e405219ac2ad1a2e068c69083f519fa1234214842b0faa25ac642833505522f823eac56f0faa1f5c3e187af072e000c80a4335834634841568d17085210ac01080e306690ab60d18d21085613e427b8fe5190a0ab45f080210882038419acce520290ab67c682ac83470ab40e881c3246e2f840d18d17066a05520d1c021247a1ecc3af81a3083e13e427b8fe523de321219acce9066948de91b81a2a47b068c20f842b127b14c41b341a38856162419a86fd0dea13d427b84df09c205e449e8b95033e068c5f086d5004249149179015159a345c3d983f90ebe040a49ec4f709ea138426f842b0a620fd467e856f0b12017400f893c99d311646748f9389f213ec90e442b8856107c156833503a213e40e184f71f262f840aa802120a23f9464280e12491414627c84fb249a345a7c9d23708551e2e7c987ae885713e427b842b1a2e3f94918841720a248bc6428be101b617f4699878b1a42110c919c53320d91e2e27a84f7088a137c27086a502f214cc31790930ff910ae3c58b9509ea13dc9198d330c0610ac69084df09c21a940bc819f0a6610b45f0802111f2042a215d2331a660fd467e8335091a10ac92152339a5e0fd467e84f72466493c690523389ea13dc919478b9a5e0fd467e84f70f16492c690923d245e345c927c48d08522b3291ec01f2496348427c84f7083e493c68b8fe5089632145f080e1030248f4081524f855a492c08d83f308a1493622c921d19d1) (ReplayFast.packedGroup 6 0x1bf437a833507f2402c1fc8335071e0af42108d391a521ac4468442188421aac3578aca8843349435682b719950e3e1fc833500f2023438386fd0dea070c0e585f3091a123c2108b8f1a4a093412285d106c6332c612831914fe290c1aa8305071d123e38381d50dea070c27b8b1b0ba22e64126824506c63dac4f68a748843123427c84f7091e17445cc8769049a09141fa8cd3185a340c2108fe50c1632242fe83050a5a1dfa247c4f509ee2b8a246c4f709f62ddc6348c5d049a09142948c41182a12347ee8c4a891b15c47ba8061101a3d843da9017072e0c142468c351276315a210cd03091a346a1fccbdb066a2f9c03c8b6b011a1c1c37e86f509ea13dc12686d9175a17cc2e88ae2866b01e419a825116d50cd615e82b7011a1bf437a81c303961c0c15282b1062e0d8433e8251170206ac5cf8b7d0cc641120c3c30500bd01e603c9223030e1cf403c808d0dfa1bd4381833517d219ec33083f917b61b4c3558af287f32fa44938ba70ae21fac29483f9083e13e427b845320363f943d4858d17650fe64938ba70a52007c1fc843906d90cd603c8187011a1cf419a8927174e15c402d8529003e123a1b9c447245d0cd60c3873d00f2249c5d38571011a1fac29484f909ee0dcc5ea8fe5245e2ecc20f901b0ef21ea4182833486e7061c5ed84210e7a061c03c8927174e15c404687eb0a52007c80d8f990f521ac419ac3731781061e04680790e7a0cd43b987ff124e061c29b8423184514de49382bd186214a400f836b0f5e206449384f509ee198431386ad0d4a30740d084e4830f023439e8529003e01e419a836b0f5a20443d9874d0f523d843b984ad0dea13ac38184f700b615c415e8557205601ec7cc91d70b22200433d8345060628f40af832303b6171c2e68537030e1db437647738ffe14743b986030c1a0af41528c8c8ee714a400f89271846016c247cf990d4a26721fcc57100b6007c2474335811a249c5728335003e3094294843306d61ebc40c83f90ee60af461847738d56189a1fcc5fd0c16308c15e860310410cd60468927066a17f4305877315ad0cd6572808d0a521bd438182bd0cf6200c1fc8334900715c440188011a521ea421c901a9007007c2b8880310023e7c3a487a923ae130480d47738ae214a442f83351a2a10b4301877320352b96046866115c9217e21f885f1f2a406a572c08d124e2b5e15e88208aaf15c4294836b0f521eb440088110aae1642410c5291862007c1b585710f5a20448ec8c6e8e7b0234296808d00f22f9c8be8d1b0ed213dc27d83a10ad6007c39e87a906da10b428c476989f213ec29d853910411cf6400860d0c0632241548d3888531ecc09ec74d050901e600f813d00f21ffc04684290ed21cf468d8603084a1984295909a95970adc669473d827a01e43b48acb0ffe0234295873d15ad26be07482888e7b023429587070dfa075437a81c303960adc12383631ed60c64572843906de26bc3d98cbf0e9a1cf403d80b919892c061d6864a935f023429587ff06de1ecc3d7874d103201ec4d780b90c0633d439e8d0895cb017402d8c20935f01ec03f8beb0c5e0c945128275135d2b5e6258c5700ba10b41b787a90f661ebc06c874d103201fc15b8c410c060a9461a862f01d20c8c1444acb827a01e403b84f50386072c27b82b70b3e137c8c784e48ed301e409e808d0e0e1bd43b485f3246a341402e852d0b3e267627a84f709be139420f8179128b0dbc8ac807e8ed310a403c813d0a321da491a8c6e8ed304f403c84290a321da491a8d0491a30adc66b476980ba023429692350e7a344c1b580b922b51cf6046852d00ba13d427d873d07da107c057915b06dd1cf6046852d06d61ecc3a688d08a330af469c442980f204f404684290a32107c2268d0518de174490a45198e7a146415e8c6e8a3315bc02e852909ea13dc8ec88150e96146239ec2bd1a0910a60468529027a01e43ff84290ed233d439e8c4b0c061744216836f0f521eb440088110ae2145461086ad048632fa3b4c08d0a5213d427b856f0ed21d3440b85951fee4764352922918811da602e84f509ee146603f817909c1123e27a84f70f661eb43a689448853023420f84290a5214642b78c4b0ba2406c33082bb85761eaa214c41f011a14a42148c4b0ba22d9480d44298dea04f403c841f0e0e16242f9808d0ffe12b403b81d509ea070c27d9215091e173c2e8804508523142247c05d0a520dac90a87a90f661eb42e785d10f6a1d344088c5719fe0e5c698807f1fee123c04881db0ed12516408807f0b2a24a60bc86a509c5236630186ad2085234627a84f709f613841f68179015e020244fc2b70da920d6296836a904333b48458c0c8fff112491841a3a2b20daa03cc13d1796068c03c8bcf075a2f3c03b808d0e0e075437a81c309f620d45d6458d900218343028bd5088e2fa21b9c29f05722ecc8928be880f3007c046852d06d61eb440887b30e9a017403b84f509ee13ec3ff84e109be487c0bc86a517ce01e42b783730b191ffe046805d09f21ffc3308be9088e2f5422c8a868fff007c046852d06d61eac39d87b30e9a1fac27a84fb0aba17141f680af00f5068e0468bc509f613e484581a317451f560d284e4834708745d6413d80ee070c0e5813d03462f6c0d387d48fd713e427d853b0a722e8c8458bc48fab)) (q (ReplayFast.packedGroup 6 0x44056510b826e0b6a87bc331225143be17c8fdea0f741ec28050d9806e0f1a855c1bb094d429e26e86d6a137135c22a4fbb8262106a3f4c71f1f761fa2845ca53149e11fc478507187c242fa82cc0f703ad3c8e35886ad1e45415e353880486fb14fc1be505588724052828c13705b1410e0fd91b8a05b0f3c2cb4fe1a1163f841304e77a01601042e08aca9b3700041b54b1788ea2c5a6b5ce771b3608746b54e778452086c73b4fc99f92243a805c04104253fbe4878abd1f9311fc55b4f478df61bcc7a34be197c2462a7e2c405089d3ef62e083e69f4b1bcc38086829f47191c0908fc89f3f01547ccc03500660b6a7c6c14b08d13e0e0fb859686f71ea439c837a9eeb181407082871edb41c41b64f49839a033a7a3c4d70da534ce0fc8fce9a5f03d420e40818de61c0433d407d8102000c03e4d2b806e47c2690c2fb0ad1345e1de83e699fb13641f74ce9813e0982671c1bb038e033a669c1ed0349333e1dc8fd2998b00842228cbf8c0a3eca65ec037070d32be30280e10511321600f856f18513116084800b00fd30d60708f669863059407e4c2d84ea3f12614c5311f31307e00f836a965714bc59542a185e60a8260ec71d21dd30568df9054981b10e45904c078a822b5a468c93511a102f60f380bc97ff14b48554685869a1a125fbc01f06dd2fae2988f748a5314a46954349869247a2587c4b3161d2f8623f918c97af079c87b484986922122185c3230615143e0f8850e9733077488a4b9583e2451a5c0c1df22252dde0fb8fd696cb1c9442347e98e3e1fa2210c0ff08412d7e225905696ab02847de481b8e4e206a016c02d180d2d360dd81c701a92d262968fe29687016c59ac57104612c9e21d836c964314cc1b64b1f892a0e9a58dc65d22d52c562a085430e15019e03380631ed52c4600980cb033a022a581c1f10a152b9601f838495c707140de81a68c3b0044098861c95af15d42934acb8a920e1a53ac7090e0213e409a8469147b00ec0eb49ed954e11ec48949a185ea08424cfd04f042a04a4853499d89f602840eb49398aa23f52468cf4912863d242388b14913f161403984d5074d217e2dc852690431bec7b140bd84ea023c1eb80bd1ff90d0e38f8342900707f48b947eb80e212741d3477f8e4219ea3b9c1f3108a46a43b6c4f722c11d0639690d886571a5c145832b062e0714169468d83ba445a333cd05124e30c2313c4592395040e2aa8335054e040c21d852d20da036c31380e301c231fa313c4f909ee1826309841c8c0f04e482e458d856632d2081c02d02060ec601a813900a9040e21d852d00420db43d9875f01fe13d427c8103076212b42c684510921163627b861309f2107406d814302822d0c0848183055e2d221d8c10307620dcc0a08b588763040c07f81c303a205541fb843b0a5a00841b687ab0e761ea43e8873909ea13e40a08b5508b2038c55581e306e214ec27587032342050423a855d16aa2c7c1ba83ff0b520f4438d86070c1220148b2410381fe070c0e88155087613d427c8909120e243432091888127267c4d0402d8aaa0cd42aa876d0a5a0fdc590853b09ea13e427584fb08760db43d487b30f5e1eac39c87d10ebe20643ef873b0b1a30143bf8627180211641ff83fd152a2aac1bd86070d1a024c0168773020640b4333816103be06e43a088070fea0ec4280462789f213dc7f283730c4d1dfe27c84f701c603846008fe517e51dce1fb853b09ea13e427d8555233615742e28773152a2aac1e883e717fd1dce37a84f50e0611648148c0106e619ea2c6c4f9150e12b42aa876d07ee14b421d836d0f5e206407f84f509f213dc22c8c011fca16345f9845501c241b432090288edb008419a466380020db22c6c4f909ee15547f2922f17e6163419a462797e616368f28c108aaf03843028f6d23c9109e16b8361106d0fde2968427083e0fdc2ab8555066a1634305c14120d9109e2aa860b084e0cd2305c555066a03fc1fb855703a2070c0aa8141120d163607180e10cc6163430f8626884f107c21e84270c1512361428c1e87ef3e4c1fb82b30eda1232331c4f909ee036c071841d0b190fde7c983f70eda12342aa83350532189c07086050cc64794413882901b220441448773060a307a3b9c927048e336c676856f1fed1db61138c448ed3038c5eb462789f213ec3134663855632f2305c3f7245e163229dc5390a761554331860b07ee0cd433085130a363e8a305c2b30c151cf64e387ac8ddb067c27046638a7214ec20f866307ee48bc211858c8cc7155421e83348c17155419a853b0a7213e427b84fb0c16038c070858d1fca189e63c908b17e5182e0e881c301fe055c29c853b091a050c38185550dea1a0c33484f5128613e449c846d0a2641b22c6c4f909f630048458cde8aaf13e427d8b4d21162cd2246c4f909f6325c8458bf6871f095c3c243358842023419a838f091a09445f3852d06e62f543f584f709f63f745e5856f05720a9c5e08bb30c1a03a402f8305048a2e9a246c421071e1234247c25117cd12362c4842117d2123c04686f50e0619ec33082ab091914de5ea8fe51765123e04684210dea1c0c33e8be91772198c547448d97ce2fa437e86f517821b543568af288430e3c1288335071e067c37e86f509ea13dc27084e5089a227a1fcc6d509c90e3e03c8bee866b) (q (ReplayFast.packedGroup 6 0x42e62a58210940b1c0415382d693df281417188fc9387270c135827913dd06ae0f691990355177638d90b90bb9496645287092586487c93e921f114a1c24380918d048e034c67192591a2e0f9c0df83b900ea4a6c928519999a6288c8cc52c383e649660698ce314fe496293ec92f114a034c53f8d1724f947ee8fd92829a9f35f475982231cb934f66a782211a79466e37d86f3054e466a8c6c6fb0de60aac8c652c194fe3eba93dc33f0df61bcc93d45c38a920ef42e152bf83e64af653f8154a1a347ec8685281a5022a3293fc661197d47ee412927ea3c701848fd508da11a478a95dc1f90666410295ccf4f20f14ade071842f20d92c5e37d87010a96085495a8b17205d4ad62a58212a567006c7d94d8f8c0618146c752b1801241b2957c44911f54ab60a08e1aa51f180c3174f478c7e159a53ac90d068623c2452c6fb114a09447a3833d14ea4a3c1f34a758e0209447a380cb14ea1bec379833d0daa190c36c84cd0c723eec042863f056621f492e52ab96364972821c55b15713d1e37d86f304a20cf436a863f0c86475c82182b3057a41e45f04a758df61bcc2a483bd07ce3d1c19e92750db247bc53a4a7784de230a4e1ca7704de270a954c46f15554a9e555847112194a961758a46a5471bec37986d50c72368285bc71b216d4a865288343156d4a7e52382e912054a762dc8fc324cd4a6e31f877e94eb0e0c5659289252a126453a4df794162a146fb89c8a5331bcc380919ea52f108c21c8daca52b2b2c94480110835187e01084451f650df630f837ca52714c48365291950a240c23e8a8e94e7173c54648bb917629ca947c6fb0de61b54946c63910bd431638e90c521a5498e2598acc94e7498c539528b8e121c1c92fc0f5082d497692e925f154a11c455752898e0215248b98f48a50f07a40f0890ca50b07840ee88b2a44f1bec3809226a5071c741ad528187a22a0a93fc71d0bb9429e19f86fb0de6429a5f0cbe1151549f62f091fca4f71b5c15a81ac926b1c742ec492f8de61c0431f867c92572c1423a89308edf1dbc49a892b125d03460de81cd01a122ee93181e103ba22ea4b2d27b06420c944b2527b94820c7c4d4527981f6114a83bc33d046a0a4c83b527781e2188293ac33d0df61bcc36a8639205d3d365c08f4d221126b68ba84e4881b05bc2064969935a0c841928968935b26b418f8a44a4e7139422a52718d961432937c40b09d13f2e1a08fcaa4db4494293526b838a073403a8f4ea4d315f41dc83a092c31c24383857f0482258403581d6a4b711cc13a4de7899e42f26cbcde7016a365a86ac11d035921be26090d490b7412c42d832310dd20e641c9108a46b06f428651f989ae1b5a875c58921d5412e190832510b13c6e26b86d894f71bec37984d711ed29c678c86611e3527ae2ba85a093d30ca418c49c193d60052453c6fb114b48d46d0487d9e9e056a1bec0fb083500be017837c87030e040214865a3f229ea13ac27510fa2192433c8a710cd09d6452827504e229c2453d04b04fa49a2452c9c104fa27a2433c867114d21f643e82731149412e53b827113dd3cf692d8f3d14fa09c44f94f3d9e7a412a92dd25b115149a613a89c290cf219c139887ea4b73cf4440505981e2113a58bc28f0c4129ee4e9827114a126be30289ae94470cec08981a493630c7c4d849f186520a2c64f49eb8e121c1c079905893cf08ec03a497383f602841f080d492c301bc92d43578e320d5a49bc97314460c8c53d48fb81e2047a47bc6430dad23261908960918f231c47b89e7119211cc49b48f7918e27c458b88fa918f27ac4f388c908e623dc13988c693cf11fc23b89e693d727c447d847513d5103620684aaa4cf02841e347178e2e1c6453b440d895210342745265813a010a931c1e903be078c458526188d247f292fc47d08ee2a7292ec907121211bc488525b8afe090292cc99d07cd495e58d91fca4ab07b404480cea4a743041f34f498a920e0a53fc1bd1e91289604e8133008523ee47d8946928329fc4ba8323144923ee47f8273119923264a088fb04e62322928d1a323f948d619e863920d1475e0de91d694e723ec0ec897294df185491a49eb93d609cc53949e794de279a927ca4d14a611bc52549cd88e62732926c473150d492e1298317048149162398a4ca487294452783d114ad490625c8ae0a47b1c2437d87070de648f2589c57d074929e605083e693e32c7453c827313e129be589827314dd0196032806303ad00ee01d83869f1b32f47c6523f88de2a8a91ed04f042d48de89b8abd08e62ab28facf4f23ea0052495c4731255453e0dd914ea46b459422952318026047a8e9c1bd23a520e641c91baa4530ccc80252278c72188290fc5410ac947d60878152a2530bcc89451ef8a4614942e151e9837a119a853c643214d476616b82d50266084a8ebc1cd01ad474e0e680d4a373101c23351a1838a17ea8cfc63f0cfd3d1e3218f46a3370a7c36a51998e121c1c0c791ad03ad45be185832302be45ba8cbc5410ac1463e320867e90bf16f442f518d85661b528c5c11b02b1462614782d4a2fb101c8b9c46708c604d41c3516b826e0b6c7c091658c3e149a8b0c2f321e9451e17e867ea2530a3c87a5125880e407288bc16b034d37de1018df69f7711a47dd8462906343844185115912e11fc42951138026) (ReplayFast.packedGroup 6 0x4b663948fa6a163026485852d78c9e193429340bf83ca02fa96ac2fd0ad10bde17b90e2a5a7135c2844f7d9a623df467f475383ca012413b80bf8ea602fa968c3df0b6a1cbc2fc52cf8e5a34ca31ec63d0efd21261cd83cc8f03156c38a808f1f8e1e0442452cd8c661dfa965c45f259300fc1c452c78ca211a247cc5330ffa181447c52c588663b92961c54d0e1547de58a856090cb21948fb4f49a08e099c2e08f48a5770054843803504cd182622a860908a14abe0f28358a55304ac0a952a18a46158294cc52300753fa67f48ee5088a386a45bca93154a221c5518a4b0ab622da94ac053006200dc1e5528b806e014a93acedd085e3872925c1bf038e022451191aca44f16041d0519b8df61bbc2f950a78dde1be433d4fbd867a1b6a642c6fb0dde17da557c55f1fa9040e081808c94f707dc4e0c72b0b2d042e39485f8820b042c0028104935715142b24965837e3dda49bc181030a3852497c32f200922fe19089aa914b259449b42a19576293c1928982830f229437986fb067a270436a86390c861b6453d81f3030e094c15e919b0afe055c7de81c5024e04b466988bf0832429c25582a107ca1382150c8a513820cf4129919b030e29ec0f986f30df61b5415e8157038a22fc85382a1182a24bc95d86a5155e321273dc219044e39ea642d27b13a632127dec0d5169a027c04d924a914b1bcc37d833d13821b5432186d914f6229438480c10112021406490bf09c22c5e7a78772955f49d44e0c187067a30544978a7b114a01340f992bb0de61c042cf8aaf019203148c691371f7a14342d786cb099a4a2c58b89c124b24266871927a962f0cf460a86a51382274c84c49c1a05e489c58b89c1046e09827dec33d114a2abc0648a7b009a46342cf8187182a24bc95d870107ce3ef42e090e324f64a522eec1f3022e177294ad1370d4a274c84c864315592abe53d818704a22aba73ec219044e39f2593c019164d49162968c1ea37314c460f4b2b803a2caa894c23b248944960cf92ae908f19548dc47178e2a1c5a2d7c1f7108d0ed62d783b48c3b195430e4c0d80363032828c6572251402e32a91249e8f19748284d178aa2402a667c57d199d29ee0c3833d182a24bc45286fb0de61c048c28a7b0daa190c02a8037252929ee19e8c15114a46140c3892f0de61c047a38d1720e229ec7659295a346497268bc59f230a0cf460a892f0e02345c9284f47914a0cf460a9185030e24bc3798701217e015401b9250982b1bec379854122d63d1c36a4aaf83e6474c06a8157021e46b2556caad182a2ae42368aae85431bec379870121ea04ac150815705521b52943c021242949ee93d82e505d627fa73bc54b1ced49ee50a82df14a53ef62f2854b1f7a4382932d1d3238146361de8acaa2d7178c90f4c859d6a37446428eaa924345ac4908a60a2d70bac17788f2a27b3e541b3480f8f9a203a853d2752401426675b8eb31ba214ac3308439003e4262214c42906d541de33286691dd124861748920830f061c8c65043819217d2770c01100a9061e2cf8186925724ac5864187830e463260acaad08f24aa2556caa1154a11cc54e4a75893205da4cec439087638823bbc7770f3d16f652f8a35063e26520d5c57d0741061e0c3808924f6135425681ed0356229419e8fff0e02487c94d85750b1216f40a785dd809a41ac89e45bd8b82274c92c86f320e216f416e85a30e0246141808a75074e45ac1e79264830f06ac3808575243e4a6c7ff85bd0de641c445285c124b22ab40a5814f067a162416e86fb13a626741e78d17077244dc946885f0dae17f42568299048e4a842ee9043030d26760f98709133a09445a64aad860245ac8fe41ab914a0cf4380921f25362ab485384db01122f840b3814b03552ab64528ecb067a3ffc380921f2536162416e86fb0e0e1bcc2d1907703f629ec85f90c1079e031436584cd1dc2053c1799137182a4a2c728824719d225fc4e98aaca0ef1c0490f929b114a3b2c7ff907724fb44dc92652678cc248fa926ca8f249a2a2a83bd25706013b863808ee106013e7e07b81769dc30a647cf4ecfa0ee40ba765c0371595394621c843b084639422abcee11dca3a7c2ab8e1a830f3ba470e8ec31d16399c7658ecf1d4214fc2b9853301c2061a4e9d26713a609ac528526784de09e44dd52658b7a2fd49335259806a4ad2927c1c5094d256e3f787ac92a3256c1018950936b26d44df831f12a149160b889e8a47f14cc0108445213342643184fe9888210fc71049e384d609e44f148a5914e229256bc5e701a528162f280d2933f0cf483448a5914a1bcc19e925903f629ec8cc8fe923de267c50290c1099a4a549328701114a49640fd91991fd247bc19e8a7b0de6430426692951f76267c94c925c940b152c56b8a04933f229492c81fb23323fa48f7833d14f61bcc92282f3133e4304266929524c92ab655691fb249d2ab655e923f155947ee0ee91faa4cb29fc067815524ca026c93e5245a31a49644528fe90de607ec8cc91ef243e1c0494d8fff06021c2437d870715ae413c53f923785320b6a7f4c1fb07c23fa22eec5a30e020d0c91b85dd248a077c4bb527d821e00528ccc09f019d267e0f987090df61c1c3798ce3133d281637d86f3067a1b5493a92b5217200f45024a7594ea4a848cc8a4f250e47ea8ccc1e30bb9))))) (q (q (q (ReplayFast.packedGroup 6 0x10ae27a84fb085517ee07180e10bf518d630286030bf7320449d8d148863038c21886030801141e39885f288fb345c05592f287b3194423143578c6a149a176c3510b7e1c2a170cda10bf109d69259034836b15141c1417384ea13cc2778a97079e20843dc827507b21b9427981b503621b8427882e10a4605cc2fd81f712fa0f3c410898b0a2209d41ec86230dca13cc0da81b10dc20bb4202891885db0f3c410898b0a2209d41ec86230dca13cc0da81b10dc213c45328aff124a0c9441f8af509961424991872f05da0d5c57d42e1879e20843dc898b0a2209d41ec86e509e606d40d886e109e21ad43088613149a29944cd82e10996141a170caff15ea188c260883f064a249453d8afd20a211f41708a16949b09d49a046b5879e13c437081b1036a13cc37283d904ea20842fd898b0d6a1014562498b8e4a133428446b5879e1b840d881b509e61b941ec8275104205cc0fb85110c461ad448cca571592245441f8ac28d6b20840f8827509e6262a2fdc17303e207dc0dd85110c4617ec35a84cb0c8a47a457a8a6515fe249441f899a8d6b129c37785088bf713342fd41738b2e142c4e086c70d6905be0b9816e904313b4279827515311e96096873383d60552374c95b09891ade153831687871ce41ba427584ea4cfa1dfc7290e46191213ad331077e1ccc392872f0e5609d41ec84f10d6e1ba456d8a5915be0f0c35ac4cb0c890f0e1ec86230dca06c437084f1079e4bdc5818919131e0bb4192835787861ad41ab46e98d6e0efc39584f115b91ade99883bf0e4a1cac13a86f107b20f3c7e286448c1f07e41ae43c387b2188c37481b10dc2173c2ea87a484eb09d41e1933288fb1adc881835687870efc307872b04ea0f6430986f1203a0f0c23e460f89da4d3c13ac60f077e1bbc1ec861304ea129c0e286f109e213b42338ad88c1f0efc1e786ef07b2184c13a8507894e06ec28543c38c760f6213ac3d90c760f0c99583c3077e0f6436384ad0de613c41e7872f0e66133c283917b0796028413a8adf15b60f6431186e503621b84278898f14b20c941ac9103203d141e1df83d90a0e0f0c30985230dee1bcc37784eb079e4cdc7b1849d2592075a1e1c3bf07b2184c378901d267e1cac94843bf87b20f3c1e18a4d205a184c30783bf19e6208423343bf87b240b43098a4d09d60f3c9a583bf266940b61e78a4d205a13ac42f9349267a1a6429383991ec6074c9a8870aa69f13bc55950fb8d32149c1cc84a8949b4cac1e1d0fb09de0f0c287c4cb15110f0e1e18a8482eb05d4350831685ff0bfc0fa836087870f0c99583c3205a0f3c28783d90c461b940da81b10dc213c42cb85110a1207dc2668a4d13022424558883f864a20fa99cc54517e940b699983c3878613bc2768ab3267206fc81643c3a672074c27583d907864b741e7934f26a24cf23d2c35b0cd71e9433553518df2117499b534f83a6073427583cf0e164d3c1bf8698a69f11ac24f83c4a69b20347cd43c3a672073438083c308d120fe260883f10dd4ce699c9330a6974b74309934ea6734d2c1e783cb06fe3d8c1cc83d909d64d342939339269f183c0e78466a69b184c293534b87b20f3c9a5861310bd4d2e380933508ce0efc41053398d321c2c7b1865526713f162659175037a142a1ecd347267e4cc41ec84cb1f894d26291837f26790f661ec843915094d1e2788a86a68b10f45ef416f82de00529a1c2fd02b1451e3909146a683104432a9172a67f13b4545533d90be0f141e58399039a4cee9778526904307140e6882109554ce61cc8526a66f071c1e084aaa66b119423181cd0e020f2a8f4c9c10ca247a2999c4ef09e22aa2969c72525a511f62778a9f156a11f4485533189de2a22679c4ef09da2aca34ed12519e51a6634c869d0a4d4cbe2da8f62a65b02841e553198a664c62995c4f109da2aaa994c071074d4c9e2a186550a4d4c96034808a872713cc2778392a64713cc27884ed15fa2be43958508a64315e4293531f8e4a142298ec03700a94c6e008811e8f8734648928be48f73133c58143938f721ce43e187a90726000c1b54c2f89e613bc61744c389de13b42615319885a0db481e931789de13c430183faa62b01a400a531389de13c4216860326264052261c6ab09854c4e81e83faa623018c0348f62872313cc277856f07214c3e0a08482981313cc2788c08a61b1f7c2414d378a6a1592617c05d07252e7627784f101c60ff2407c72f0a111f3e328901c87b7009c1bb43d987b62e7463684f309da09141288c2f1a6e15c42ea85310b22203c1ec43db98da02e400f84f309da0f6c3e787cd0e9a1eac7fc8d37048e0a14617530b8c1a0a1a984c72706bd105e24c841b082e195489b5307809a3eba1cbc56f072d2f5e25f832517ad4c16395905aa6071c6c28053018d5a14bc2c747e983d21fa297fc03500a50f4e4428a8b07a62a0a97ec34f0ca61c2a97dc59b0a4d44fe039913ea5f30f8c04f8f7725e7010497952f783ee142a97ac55f0a4d4bce2a88386a5e322440248912a5df196423452ed8a42159a975d1870acd4ba602488b2a5cf012447246178c36185c38552e58caa1c2c30d846aa3e3028c7b5403ba3e2151401d80411eed4b8e2a38214a5c307640ed8852a5bf240c0248884a5bb1844307870a8fb318140748f670fb20ffa96dc113210d) (ReplayFast.packedGroup 6 0x4dd67d0836ca6e71be4377867ea33f1c848cf5371865e30929b7c6f90da94db632186da8343068422951bb8e02098a19cc1ef06724102640c72d1901445e3778362a1df0c8c8dd507b8ca6484a81ec12d08c93cfe0558f3e9d9707ac08b81a8984f148c2af899a9597186c20a42f1865e0bc46124a4f9e96459a200c1eb222d0f9681e840087170e2c7c980372516015404f8f49025a21e41f292f290f3459c565826687cb42cc2e08f4b10f20f94233449f8e16127c4f349bd8d921b0438549ad935a13a243cc35103e6075c07a806f2575218643089bd04da21e21c5c0370716014a524c73121dd279e30b841a8f9f41f42fc438b806e0e2c02a47c785160b6a361c3e30be90f962a6865d17e905c60b889e68717278c1c589d2876b077c259907a87170e2c7c980370f9e4db406283e3243a0e1c2a683b50a460d2c39890950e163b2c361899a876b00dc9b683e3070e1534291921d07ca03141e787cf26d207cc1c58f9306e2293c52489bb076a1f1c3fa936f184e266a9b7c6f70e463d7c52a9139170225b2613c2470b3e3b2c141821d184e095c4de4ecb825a07cc3858f5f0ee640247658faaa6db1f3c1c5910726d7291c9b4c26b13914d9e05083e301a90e2e83e803707160152818c4bf03be40c21c5c38b0e82274a87dc54d0ca22fd2250c4970d450e2e01b84a107c634ac1c5931d05fa484a765cf5f0e1605c480444a1894230144e944a1806e1ca43e785f90bee15146958bf5014212823e7c5b51d9512868ad857900aa07cc3e780d523b62fe420884a121f527060fd89c099030cbc64045758aea15dc385536584f221ea9b1d02f0a4e15ec7b553618c260efa9afc6bb0d821152521c6c50d9211524b3c7210d0525062ba857b219d22fe4a088bf12ce0c9452148bf863e22fa44cc27904ee226252fca5f10f14d760df86f31ed54d6e39590dca6b304c48ac53578c26106a9aac06b00da161a319c6330a4d4d4e087815694fb07ec06a488194fa09ec13c888094fb22a413b8a7c94d306fc0ab48a194d222829a8c43b087239129a7d1671ee529a613b8a68a6930aac1295341887610e472c438b8a9a19441c5533da27a1452985c17f00f9278e17c930a937f278c4df826f14d1218e431826d04d621ea431c9bf04ee218a99bc4e909ca4cd624a8452a32b46542745323881a1392986c01f01720a12903c533240d44ae292912a94bf09ec52f486184ee09ac430530b865e46c2819c02106d50cc619890329ce7087473952c98c264c82498c087246123d649888f4a4731bc438085f890670c144198232a45f1b2c2d052278e56194434151e988723b6a8d3c09f04cd456e05085b507c63d8a8acc65108cd451e13d9238903b077c25985008d6744441ef81bf1ec615e47bc45d98d6620742ec510b8256164a832d06502090c6e32e910a847b08f434f831aa25708e446f510385660a9c7c84f59888e3d62869c4570839126e2c0849b074d40d61db92f2a05b44fc85983a2a03b4c343dd4ff580da0eec1d14fcf8936489a7e2c215207600e47b54f598c26125420d42f78ca60bda79bc5951eb2405a17fc72d05fd220e13c827b110534a612b8b428e6f10fc5fb420781b2181407088010e6e081c7b34d2589f244aa68ac5230acd342e30c829699f31cbc86e4cf388aa2c7c22949159d023a5c1828ea6812f247404b89149997071418b44b98e26058425c8a3e9953195c14782da861b0c7c869815f06193176197835e92630cbc62e89310e5a320617d835e98bb0cbc32f900517c13096398835e866f0cdc9844c0583f2469a5edc7311a652e3e04f8ce91ed6075c2df859296b318fc3404b038ca61a0a57fc49708292bf6074930a95f715e41d3483f84d620fa57ac5310a5a14cc79b4adf94ca168256ec1a300f92b2619d825294cb14842b0446f950e2a3c2378a8494af2c6c68b8f46949b0d4439785b70e15285e32982d693ef0a3416949b5a27206924cdcda10be5262e1db8d2a92fb00740bf807e927f3fd409c8056926f0bcc8714925a07e1b5248cc63f228d20fe16f87b98406397231ac5710b2918b649b8db70306374a251c98d15aa12fc56742e78c5a349417384a304a231745c780b9003e1ee48ac83688c5b0b9c298862d171e31742ea86350f5a20441228f9b184918d629884a306cd18b603b858905ce0f3c38381d50dea070c62e80d50bee02e42ea889885cf0b9c68545fb80b61cda173c83f094617ec67c892707ea30945c7805b24463494298901b0ae20b9c3d68bdb10220af415b85951a521ab466545fb894620fc48c8b8f00ba0b9c5ed82bd056234a465485330c6a2fdc4fb87ae85cf128c2fd89251a5214cc31a8f890f521ecc3d780d90ebe206408381090c5a05fc665829f0556320465482e71ecd24962fd82b9199605fc08487590e9201fa48cc92517b6246449f841f085e48bc68a493f92320acc6548c5d107e24fc1128b58927f13d427d80c904a20fbc69285c52429246641f824d1231249641f82bd056e24666948ccb0a6610e41288d250ade24fc1b7483f8e0e1bf40ea86f50386072c00d801f00422d645c78bdb01920af415b82b1054a31747e7824525fe015c6948ccb062e30947b58c050236045c21c82571369208627a84fb01920fb23dcc07b050a0174612892719f1128e20f8439094634a235ad15b1fc5)) (q (ReplayFast.packedGroup 6 0x137a449c0b911254a9e27a84f905ea0bcc8fe504b8a461592507ca13040627424e6c473139a080c50748918dea13d427c87031122412a923c53f1001412e33f8aac98ef0cfc17384f509ee18fc92349338566055a474c8f512660c844744c5d86e6337a628c33f05ce4adc68483731276344c9038c7c876b0034156416182c20ed23ecc4590fb114de27c84f70a6d2d9e19f82e70ffe0a6c63f4b3d998e24ec63b4b2f867e0b9c21d843917d2108c3ff8d1c925b4a9c236847b1211224627a84f9155a2a8454e82fd0c1711d4483442783a21bd40e18703054a0adc213436386c61c0c49688910dea19fc305492d86c607440e1815a9123224419f82e706c6074427a84f9038613dc0ad8c5d0edd22461b181c303a20cfc173844d02ae13d427c864123f91b3619f892d05cd0d8e1b186f50e060acc33d81d103860ac40aa860b89ea13e48fe43638556070c158860b05321bd41b181d103861c0c0aa830120ea0b6a305c2ab0dfa072c14c831705660ac416e81d503860bf417d86cd034a033c4488b2f188226743054b2f867e0b9c38386fd03aa13d427b82471ed621944cf84e491230acc15582fb05621b3419f82e709ee070c0e581a509ea1bd437e83f890ef21dc82588908d9b1bf437a82510daa1c1c0ea82451ed6094419f82e70dea13d427b84fb09ca49541f48c508c172cbc32f93d50a2e0db43d78819167a32343668b6701c2182a59ec5170c0a18c45d98b3d028222ba9eacb2f0cbe3ecc64686cd173e4f4e070817f027522e60bf88b8982f24ec60b4cfb806a33ea9e8c93b19191b363668be898a317dc6284b2f8042006c59753cf828649260109248a79b050c83651ed88b24f148f691ca98a313d462853cb9fca337a8f0c53b23c14f2629090e0a78f0084832413b804204ea9e2c4591f614f0e00d80b70d694e7627c84f718f63f9467a4c8989f213dc6448fe51a354de631792878a3a3fda4c4c25726f122c6458898899af335c8e38c7698a321947a08c50956311d4558520b9a724a1c6824ae785d6482a47bcc7b18fa0eb463c48eb80f22e2a1d7cc7f08b231e219fc33f067a0cec9e1433f867e12b40e181cb075e23ac9e143af8dfa1bd447b433f895a072c1d78ae7273a0cfa576c00f00a52b9e27a84f715ce2b8457684b5159d0cfe25686fd0dea13d427c833f0dae18fc8fe4ae7a78a12ec2578ae6a78b2b542588acca78713d427b9241a482498e931899909622642931c4b3097e2b9a1d7c4f7075e486690c84bd24c548664c884af13190ebe27a899309ea0ebc567514b8836184c34886d692db1c8c8a548c9a78219fa458c8c912d922be90c88af064222c235bc2b90d6d4f0631b852694cf0b745ed88369433345c58d49e193c2299c41f8a18a77f181429786ad0ae218bc4138f6101b220ca1ffc0e3085e0ffa9dec533087e1aac3c59014a777206421c862ea773194433f492b880a1192468cf4f02a91dbe3b788d1125528f601f8a3ca3b7476c1d385810db1417e0f5905f03494ede0548014a1930bcc86453b583d6045c0aa51a1880a45d426891a0a767345c1e492f2800300040048106a763151c2a2804300294ebe6c7869902ed4eb62f993ab8e021bcc33e53a9899614340de9174a74f0d040d646738a8e19cc7bd92dd0b06149a961c5470ac915262a492c2a723103c30a80fca3e33dcc81681ab23e14df630d84970839430e3558514983f307c00f90c2a6970384302805ea60f073408b8156a59b1bec2fc529d83924df28bec2eb272133fe2988cfea06f0cb481b44b9864a12e27f0c4f926951d46326875095ff186c57f47378a661cda7d1c129260d293627a8a4c93ef04bc4fb4f398c9a4b325e6c1731799313e0b98c4e96a305cc5a84d0d82e634325fec17317f932760b98c9c9a2305cc6884cf182e633c2683c1731a0d0036277800c94df0d1c7d14a238a4629ba437d29d265920ee0ec886e8ea3148c8be474f8cae3ce20b2c16514451b7e8598fe083cb07943a787511fb21e8441d86df04e20d6a88cc72522314e963978f82998705cc66153a3883e106a89ac1ef22694e8631f8836a73f04b4963539d867e3b2a05fc091017d48ee0f082e924754e6e175855b24751d4e1748752a7331a5436b5117862606ec88b83149c67108c21d8e328e331c6405f53978e564c14223867aa28b07cc84f804d23523cec8a2509f81a6427c04e8f3aa72309e42ad9390a2df076425f814322dd4e562e08b12a72700842998978a72307a41e885a92475257e050895ea6cb067c9925241957649044c14dad8c9e154a6c7c69b0d3e4bd258ccd8f1b2618346d64a5f8ae2006c6144a01896e130425e8b188c5b18b450044ab9bd63cac0c08e3a894b12ac252869509d12286450827b26c9226644c8a5ea4771c7491d4c5d8c7e137a396c72d18b94e3e37d86d6a71b194c16c538b8df21b5a9c4c1870bed39362168e4ca70f061c2f945af8e4a16ba9c2c1ed011246629c1c731201d41fe191907ea70309e41a14f1d8872108c78e4f578c1a3d5a9bfc1eb034a20760e28156900f0f9c1f880a107991e7638d83d10b52201c3fd881c86171e74185537d83961c2a80bc65305a93d5e074830505123d5c80b4cff875a307c3df8cfea6f705a418953798f0a4d367b0934c880713c4277840299970a2c16a82d30df2332a9bbc5311fc5) (ReplayFast.packedGroup 6 0x42419f82e706e6337c68d83ad055a1ea439c87b5000e0b141028c7e800f147428d8006855b0cfc17386cb00420da420f86cc840b038427d8363005a34ac66f81090e72036458082871802072e16090ae82070cfc173846d06e633d2006c3dd001a14cc010844506da1ea43da87390c4613ec1b1802d1a5603fc08484f7058a08146448c7924424e741568b0102062fcc2bd85470a4e17f430f865f03950b163da873909f60d8c0168d2b021213e427b82811fca322466f9221273a0ab45808103180215ec8578547011b0a3c293400d8a660084222836d0f521ed427d8363005a34ac27c84f7011a0f740068205055a0fd491542ad82120f3c27c84f7273a478c47b83ad279508162998021088a0db43d788190f5203643d98605240e03847b3861f068e0ed2006c08d0a660084222836d0f5e20643d9875f0f52036419f800d0c0a481c07087fd051218bc0ec8f54801b0f742998021088a0db43d788190f521ed439c84fb06c600b469581090206249c9ce856f058a18bc28d800d075a001e1ca800706f1023604682ad040a0fcc162c3dd05890fce2998021088a0db43d788190c5e147461442c5867e0b9c27a84f70d4a1ab459e833b09c908162998021088a0db43d788190f661d7c3d480d909d6181490380e11ece1ff416282890c5e07641a3820502f6442460f8f8f0f290f762998021088a0db43d487d10c064adc22d83fe855b023415643458a3a18ba156c533004211141b687af10321ecc3af87a901b2188c27d8363005a34ac08483f3001a33fc15690af058230d49ce89270207305c611408d8a660084222836d0f5a20443d9874d0f52036439c8f610c4613ec1b1802d1a56155407f8109067e0b9c27a84f909d613dc2b8805b0ef23e6c5a18c29068a1a2c2e485d300fe01ec12a808f0d4a05e40be817b228e0f549ed84e315f2458c0068453186a192c49d8bf2805b0084046852d106a1ecc3d787ad0ebe2064408802d071a249c911810304420fdc31183f307b90fde296810907ee10ac2c68d3887ef199c1598c1a820700b4911838d0212008404688350f5a2044296810307ee34e4333842b8b9e3e6a1fbc08d020610ac1eec661005a488c0848021011a20d43d5873b0a5a14ec2ae861f0b9e1814644402d8212008404688350f561cec296853b0c0200b468185cf0aba0f7408186611a090f76046848d005b180401681090042023441a87ad102214a4634402d8212008404688350f561f343d9875f0f521ce429d83630bae08741fb802d08760eb41bc83dd000202bc30346018212008404688350f661d34300825117de093c02e897d00f602e462046018042023441a87b30e9a0424128824718962fbc9868c20891b0874625446d89ee13ec69c92211a09072e37e8563133e0cfc17384f50386072c27b8251049e1f52226c109079e1c1c37a85f720e50ab65fd892717d9003659184450a66188c3d788190f661d7c3d480d900420fcc66f893b18f21814903800d055a187a215c42d0a5a2ffc3d987af0ebe20641f9c445004203fc19f82e709ea13dc1f98f85251e114c49443a9803e3eca084c363067e0b9c27c84f709f612349eb8459021218042268373165e10ac236865f0c164614770841d0a4617f429285650c3e0ea42e285eb2415182e084848d27ae1164300844d08564f54236c33f05ce0dcc59784f509f213dc81485691a2a17ac20e80db20da14c42998d3888570cfc173844d06e62cbc3ff842b06c61c1c0ea84f516d62fa429b801f0c0a3ecc239866517724a9c8578a131746080c13389d0889b10ac27a84f91716007c3cb8bd5089a107c597846d08e22ab463b890c889b0cfc17386f50e06182c2268d1d0f3a197c33f8fb30c0a2d9a3cec4f509f2046c8fe479783a213d427c81c301fe10ec3cb860b0c8224cc8fe460b89ea13e45568aa127aa182a3cbc43b01fe114c4484601891a4f5c22c8d0927ae0cfc17383730ffe24ec6898c7d179e1814903845b88ee187a084c08d091a4f5c22d8459067e0b9c19a843b17fe1ecc3d787ab0ebe206439d882111d604241b98103056608846514109866a10ec0108421011a14b437a87030cf6180468e893b191a038408393cd021211dc6288cb88c0310ec010852d09ea13ac27b84fb0cc2187c8f291e10c0217f462e8453164a1e5c57b8b0d16121e748324c5d8876008427c84f71276107406d93cd021231cc628c17f0556335a475c33f05ce2e2c1b9893b173e47945bc48218842074437a84f509f2070c381882102ae1a0c8fe4821866a10ec0468bff0f561cec29693d70dfa1bd427a8703056619ec12882ab0daa20848148c50904310ec010852d0a760d8c19f82e709ea13dc41084e50b8a05e42ae847720c912361b1848d011a14b41fb88eb1f26337462e8b8510420cd42e2802106da1eac39d822123c2325c1598cee9f273e4c1b148eb891a0d8c7c9808d07ee14b400f807711d60db41108c970f5e206403c82b319de479414c8c78891b0d8c27d8d2b19ba317427d83631a5610ac5c2801f09ea0fa41f380af0b8a17ac676901b242a1ecc66d874d124e1232215c42b06c5317619f82e7165e108c62e53dd82362ab2582c4f902362c129edc03521bd4f6619287e891d70cfc1738b2f084610ec1b988eaa7af13e454353d5867e0b9c0e884f503861c0c27b91c31232))) (q (q (ReplayFast.packedGroup 6 0x1c242f947aba5ae19f23cecf170cc23c4a3cbcce319a51dde3bb8dea8ef31d6c37c89668eef02e405a8d9e8ebb1c8c95185f2859f08041418287059e0fdc293475b8c7e1d2e39086d48e77085489c8f5100f11c3600892ba8353071c0df81a88e171be4377867c8e0f06740c980788e071cc484a46fd83d63d7a37ad2d702111bb636283468dbb05440a580648d9b05440a580788d734f049d542178396085a358d2d724251a1689c80788ce71aac3588ec68ccf00c486c46279e9e1d6a30cc1c103a6035230bd2cf17b615a2305c6f10e0217da00ec01d0eba1d2c62246079ea61192300c7df0901175e1ab80228ba715a43a088648b93438c17b85430acd16e6008800f0abe4eba2c6c2f70ace150c49b457b8ae23cda116c2df040608b22bac699095115761a68d8f00f515263b9802c8a7703545a680fd23591186230914c893f05240a68065093e022c0c581d48a6f0f8c7bc4529825e03f228cc2df0406079227dc34f025601e227cc10f210d13de0f9809f00f108b611687771f7113d6996929489d74c9c8d1449f80ca4404045448f8e4a43fa246c45d092e126403d8007231911b60fb812d02ad116e01e803900f111360e38fdb1e8a16e41e5402b8a66007c30280e1088a3e24903900d0f521ebc0ec8fb302f6036440c8c35051218bc090868b0e1a1ae441c882b0bf600ac3b8442b831601e2213c351069e283c1414007800e28f2210c00722a10ffe003867287f3001c2a443f7800e15d21fac007093d0fce00389e687bb001c4de43b5800e342a1d7c007171d0bb600382ec86f3001c92f4373800e4b921b1c00723ed0196003806486c3001c30b4347800e4b7219fc00721750cd600392fc85cf001c7c542c5800e2c52156c0070d090a1e0038618840b001c7b440f5800e03d20ebc00722a507560038fea83a3001c42041cb800e413a0e1c0070db904ee0038fec8213001c7f84103800e3dea075c0071f0d038e00380ea80f7001c3854079800e075a027c1eb15c6055a016c0070c2e34ba011d2d70cfd0036005800500f5001e27d8363000e003403c8d2b003e0cfc1738023178a1ffc15882bd054a337c64b8b2f19de31e430681028047008c0848b2f0846038a011c04f001a007c0118ff90f521ce41b1800700f213ec695833f05ce00b49e28fb10a6e1ffc15283ae8213013c006801f004604247fc87a90fa23d8467f833f05ce189c071813b0ffe0adc67a8cc7124e4754611413b801a007c01181091ff21ea467f8531000e2f2c5d18be9124e14fc30291ff174d013e1b18007001a01e4011858900ee04241e781d5038600d422693d501aa013a016c00717460a945f9402389f60d8c003800d00f234ac19f82e70dea1c0c01687ff0046346c676842308b20ac415e8cb50cfe34e421386651609008e27d84f7067e0b9c910802d0ffe0d8c003800d00f234ac00f8109079e0ac415e82a5004623dc09d83ad19be33bc64b860d165e040a09dc00d003e341464d8605020f10e4081c6651f65008e1b18007001a01e4383802d048e07547b593db03a20ac438182a505ae0af437a867f0386008c1b08109079e01dc06a84fb13c2224c61c866518dd00b627d8363000e003403c8d2b021201dc1e781d5038613dc5e28be7244203545e58bad075a224a011c007056e093c5f3400d800e0034011922516d5008e011810707ea001c5e5810904a209140168be7174e2eb408185310baa2622083c33f05ce13dc27a841f0dd9008e0038334801b003400380230a6214cc24782510a31008e0038335004600b61b193db0e0e07541228f6a804713ec1b18d2b000e040c01680231789040e0038ba300470af4011402d800e14fc1288245049a00b4071802317d22f9c5d38bc1277e14da071c007067e0b9c1b982bd17a900b6126824507ea001c01682a7057a2ecc5e58ba71eae2f02016c24d048a0944003802317ce2e9c5f488d91781008e19f82e7033e1bf437a84f509ee094412683f8801b001c1b1833f05ce074438184fb16d61ffc5c58421056234ac5be82bd054a2e145cf82d716f242bc5b882c30fb1001e0068103085e008400383690f521f44071813b07ea13ec1b1802d1a560a9c011817f16f2189c5c24023801a0ae4159810301c610bc9e78c90801b008408180e3085e001c1b487b30ebe041c09c874d0f520fd41c6800d06c6199c5cf85fb00b601ec01180af009d001e00684fb06c600b469581cb1a0a001c67741cb820610bc27d8363005a34ac01083690f521ecc39c87d10ebe072c66d8769278a189c64d8bfb19f631ea0e5c021020610bc1b487b30ebe13ec1b1802d1a561da400382b3192d001e081842f00420da43d487d10f6a1ce40848459075a001c1ff410389f60d8c0168d2b0042042419f82e7020614c47fc87a90e721ed414381cb06e6337c67a83ad160215bc00383951802081400590af18fe0b24651843b2799072e143802102063fe43d4800d1a0a34740e593d0850f008408481031ff21ecc3a6800d071a0fd41438667173e4c34637428787ea249c010810902063fe43d9874d067e0b9c1b98c2317164c3462b4103801a0cfc173828708da040c1b992231a350a1e00682ad1a3a24ec64681cb0f521e9a0e5c0e10212003427d8363005a34ac67783ad0e7203643da8b01000e30440e58286855b13ec1b1802d1a56) (ReplayFast.packedGroup 6 0x155c0a58ab108ce3e3407a852308350fce20680c501920f8c068814b09fa166c2f685e507e6152480592fb0cb245d423383a1081246a40b89009253a091c03a4549829e052c90e861d0a921c148df85530c764bea2a4c1f30ee601e42a4816709ca114230ec14f029607cc22a84530a921c148df855325f62ecc19d85dc87e7103406885e50bda03141f1814f029627b409c861d156244dc2338f8d0716148c32283f316da31ac619920717510fce0f9877307e5187620685e50bda166c4f686f90e0a249c558440d8bea09442fa859b01a24514009895f074a2c240a7814b13da13f45a688350c3a09d4991840d0aaf0acc22a440d961213f42069263264646f491c8ab1226e119c1c5837d1cca4d849918fe90aae080c4eb461d85c21874558840f2722114a558c4fd155927b617e80d0935b308422a47c183e634ba068c0d122760c023a8c4e9092e114a068c7290ea2309c3e089bd01a21ffc33885e716c226b4256919324c6341434c89ed15624a748ae4b6181a219c45ea8474935b03443a887ff0bce1ca43388c270cee1f044de83e320760ac415582991e6e032c0618245135a1bfc34c8cb908aa0fcc68449ad8ce219dc27e813b039e2d8461589ad266e4c8c0da80431e7530ae22a8cc91a4e1ab44f64b6196c2334469a8c8718562f8c9a08019060a31ea79bc6710e52309c58682530276160c97a83611a1345cc23a43f381ea0fca3ffc7290ffd26664cc84a28ea3166c96b80d10bd61ca43a84999897612f44cc4d05897e25ea4ded24b24a91f0606883e3230a1f043388d2b234611d23e0c7290f821ffe4de85f28f831ca42cd92d70ea30acc33d40d1a276291c68287ff01a234244de867701a616dc2d985b10e0202248eb84fd25ea11d48b98751135a23ec9b487c09a13034439485f90bee157c338847525f60d848b94d0581a246146828d2b1a1216c427584749a1319c42af80d10e5217dc97d847522e64b1c0e7836088eb11d448149b186a61fa41a188b104d626c2682c7291a090346394915b16aa16d429b8d090af217e40e0855f0ce203ac06891850d320e9a58bc65d226d257e2fa81f30142456c2da895f26ce15e42fc93111f861bdc58b4f2f8d32368403d4ebb851e3682729c0cd018a01e26f7c92700f5360e557813a9a731ca4613463da5ae18f2699d10b03e6116c27b82129a5f0ac495e4d258b6e42e268ed2d70efd346e96b8b6b0d7601ea59ec0a122b62d541f193672672436c37886f7167901c603883a29a27116c1094d0b810600525eac5e725f22f542344d0996aa4c744af4d05937a17e2681c6fb0db12b7600f8adc99f703d420d40d18d32160429383a71f86186c00780d122b20e224dec5b10b6626f267ac6151b4133be298913d0b211ae62d885b30d7133b6100821103970a0c0e54cdd95ca337266fc3f91609337668b91870705286650c831a99b73a0c75e8e5f1d720eb475d4cd78f8e0c02663c1c500ea3d42503ca071ca132e68db84e4996b05bc9944a0985c6282225bd21915c22b3c25b8992994712cc5454c9b948e2a44942910498f331e44e44c9786e64cea648c52d05760d9a0d0c4e50342137a646c5b724b1155e4ce932308aa128c2ab4c89a5ae157263fc9c9107e282a5f9cf2f1dea331472049a79b4e35746628d8a895f12bc4d34b01a46e0b62071c0e301ea114a48bd18524a11f0622a899d09462fcc48b457385de0ba44bb43ad8ae601841d687c1160131f60ea80790296015263dc141242131e61018a0a88eb11d45434c77a5ae4bd41a3867e98e73d3c00a80e302ad31be523929f05be0bdc5054c69a3fa2e142b34c5da54a2a3a62bc2f51821314661391b30be619f42d893c0826f197409b82d905320c6a625c31b25e62c6a622d1fd24ae4bcc18d4c4195162a444bd84bf1516432c5234c39a5e6495a611c29f05560b5a610d37d08a5307e0f991f49837495c41b4c178e461b52608d1b3242518ce319808098031c8c9c44bfb92062a2c23f8a8e97e74ab46c14bef828605146ab4bed850e4bd25f4c65b05ad2f9e32d90f494d307345344bd5839a0b341334bcf8cb60b6a5e5c44524652f1622e807a9783161c2934bb9a3ae05525d9d26f09c92eb61628fcc974f41d48c3446b88d61dba5d1c43b1ca52e7e03483cc971f0d1c1b0845297171c04379867e970b15149774b7d8e0a073c2344b79a4e62f825b3c6f916cd2dc606080c702ce020c2dd4b6ba5ae19ea5b3c5870cb52cf603493151ea603d42334b2f9e8e47f2592c7230be52c8e39493ac962b1c8c9c34b0d8382074c0674b098dde4b32582c00707112be622a8aac95ef116c1074ae38196030c03c4a3d8cb601ea509c081141f0d441318f6b007224ca4f3c03904291c36007870c93c3029c4e8c11102a926f69e0808093134c8c00a497d86a201ec133865b0a9e085249dc5b706a21ca496b807a9267072c10a49298aee1a6c29349279a4a196429348f788aa114c272840523f923ae86786f31a65236621784451bdd224e07a8418912337242168dc0870f0fe41c3465b8cb6195c29345bb9e9e01e21abc5bf0b760d5c04048418b0201ea41cc66f0cea01ea41ac3511e9e13da0a9c1bf039a13e40a948219faa1d6a230c3b5057d00fe01f84608fff07040e980d68fb33eb403c479d8f3a19a43328f2e8fab07ac0d247cd8dee)) (q (ReplayFast.packedGroup 6 0x3241528f64813b07cc0b390f9013a026c14c91f482cf04ac1a781671846094a56bcae301920bcc80946c38596034483a858c82cf0314729877300de059c7cf428d81a20b2c146914485972b5c5aa80d1106a1b0c1f1860b05962cbc68b90b3046e01048d24b2f8a8a0b647a3813307110b2e16482cb16012c56007821295af034461c80d105322cba4e8cd2b24ad211639485e317d920d612880d1106a07cc095859b0cb6167c1a7905105e60a3414592fb1b42438c8a2820d0bda01ec35188452352307a41ac0d10b3620d456b86b113a12b5e2cd865b069e178c2f485eb050e474c97d854705b1274641a80d10b36196c14792fb13a229fc16c855124ad274606889238d12375a464c2eb05d2233241ac0d105920b2c2cd865b16011f6627484e50932114a150c36108cd0346464808501a220d415081f310f90a863ec82a1119202142b385450a864942150c2a10b3e23243ec855f049a2082464c7d9106a248c41a87d915ae2c341508aaf0206267a41ac8c90fb31f641504537848a4332150c835054216cc29b8566906b0a8429b89d1010a034441a80cb0192159c2a28543162920d641a85f70dee274404280d1166e07cc7d18f4f1f5e03046394b378542274441a860b0a6e02142b3854524a127b665a8078939b03dc03c483584a2274229bc9d101120a84394855f0a6e0d4486685b72102281412585f725c6164c4e6893a8a6f274441a80cb0a6e2cf4068808517b627b2533c283043e086459b49ed90fa235241acb3d0a6e03445ed91d71f5e235229bc72913da14dc15089d1011203445ed8b3d049a091441a8a6694130a0c61b821b167d20d62f383cf2076157c18b8b61106a161c34f8699114a13949318a08906b2d847ee921b106922be457891296c33a9c6ca821b1ce1299e150872913da03445334b3d8e5227b415089d101a20324533c5f70b620c5a4f6c2a10b36034418b49d1854227444f6892381a229fc9608c68923b247447389231e9a22d2504cd991d62086c73a49ed81a20a844e880d315ae17bc5868c7713da281611c90cc93db03441508bdb207626624f4cd31225e3e7218bc55f0e520c5a46bc2e905be235a4e8c2a1119342bc4e847cda26e2ab22eec7290cfd0c662af85e90b360c5a116c26b04590c5e96b88c8854303445ed85dd062e022404287cd140a27b418c919b048a486c18a82a1106e0a9495c431984a20c5e0688319140a27a4671919b0bba0c5c1298c11047646cc53f82a520f2299c4aa8f4b24a10c664f48a7f19c61774068824f048e486c18c8313137a0a9c152870b20f22de2150c4e515f2282493182a09413366475882291e3d27a62ee834d01a227a42fa91b3140a094c11d8c11018a033459e891693d30d34068859b049e091c90d89e907c6033406285e50bda48840b887e9167a28224f4cb09169a27a259ec04d18e5281619485dc8fd3166c35845dd8fd2177404289ed01a22f6c50285f501962cf443e8836967b177450285f5019646cc3f4808513da03444aa8f4b162b21f49284af99e263a9c1148d94940b09442ee47e98bba1f3612890428bbb27b40688bdb0bba1f3496088368f9b1fa42ee8a7f236627b40688faf12aa3d2c93045dd8fd217d406280cd0f9a03442ee825313a246f401a8689046e31ca4e8c0d117b642044cccc7f148d17764f687e90bba17d406691b301a20ae412182b7122e055c096926b266e2be22eed1b30676177448b47e98b36093c12390cd13a228140698b0d14fe0f3c2f689bd0fd125566b58d4e8fd327b40688bdb1f5e299c3f48f4b13311fa66a78ab112aa22943f48a159a0a29524ffce7b1cbe088476149d181a22f6c4f6927b049e091c4f690cd142a03445ed89d1079e46f45588835914a22c441a84bf1521275e09689ff226d274691c91d3122e07cc4e88156922f015401b891692ab275c4aa4ab19ce23a9c10e8f12945f3c647398eac942b166c13a85dd0bca17b48c28a0980aa00dc01991fd24a227fe3828c9693db03444f68c109203282448049ed8b36034435849d784d60c9418f89b892ab09ac4a5832112a9275614883128f830a4c18a461d8c3a1f024e8c10f228927362dc8ae293771a6431040d1a36e03445454999992e47f23f4c4fd21161fa44afc8b1064a1a4e18f8a2e87e736845e040d181a21a4c4cc808507e63d3c4af49b1a0ea42024ccc69301a21f041f947d98b3e2c52349c0d10b3e1a4c0648c008d2703442cf83f303e601340a5899904a60acc60b86ff233632143488693215e031429390810fb1266619e80d08c6726ec10189fe881b1c8c61385f30b6218ca1f9c59f1ffe0c0419e863f162a2abc60b40d1881a03440428f4f07e6257e0f98b90881b10341f9c9ed07e64bb406881f309fa013459e8d2b1332032404480851fa63cec159825109d63214991895e93330fcc857908101a2052c02689ed055607cc4cc85eb018a094c2b38b851f5a01e414189cd124d26661f989ed01a20aac2ee81f3009a2cf4695814f02964bb48a2801305660a64275853b09fa46544afcfe71561249e4ea8203142920d64d888b114aa0c8c50f465983e643e453f809b013a27422a4c4fd13310fce06883f303e6152430ec0850aaf0ac4468454987e610363e080d087e7103406283e301a2053c0a589ed03e613f41f991b30f9a1dcc03c816709ca) (q (ReplayFast.packedGroup 6 0x42fc48b4097812e020409ed19d00ad025e4e891851dc22f6c02b80af010200744e8813d0ad2270402a8037012d04f602b8b4d1dc24614040801d027a1a0481082b90d6e015434492bb04a600dc9008c6f0c2104f602b80af1dc2020400e8055235a00dc53e8c1b12c5025e996813d012e3b646ea801f23721ecc3a68d31050a3b347b98e86827b3ad46e88611003e14c41b58f730f6604f47404097812e0ba492149639ba23acc4b18a05057a0ae4709817f1d4d258e4558eb51d5a3acc4f98ae90b9e146c64840818566020243fc27b10fd02064e8897505f6258c02b86890102487c5984b3d954609e452549719bb238747748ea102fe1ab447c4963803a0aac15882b3053225d432f899d12c62e444b8852f0d5a2fb4416863092e3376c70f89711d451cb63969200940f44fc0ba920092eb0aac02a80331dc21a2415882b312ea24bc180813719522cf24bac057140e0c047fd86f1122d254e4a98974980327744ed847f11892fb63d883669723377471093d31d4925c60bf8a6692373b1c2228e148e5b05d448d41f9a5022a2a00ec9d103f2015c00e8b910e5a25c25edd2bb13a52e9e5238279151902064e98081234d2e460fc82fb003a015c4e889709407483c2b248d791ae280c17188f4803b007434481f900aa00cc9c68247215a1cb44cc48a99d6e111470944d19baa38640bf8ebc803b0acc3448ee103f227441238055215a00cc158801d0aca14842918b85133a2a142298455083a13442d0401d85320ac412782f50cbe258c5c8899d139622a4506820300392e4620f82990562093c17a865f1152258c63c801c943f0c9450f4b31a34e274a217cb31085e088493a442f9be210bc7314b319c2610bc7574ae99ba23adc4f983a894bb10e496249f388723ada4d1cae904f229724b8c247172121fe13c887e92c73b1c70a8cc51d3114ee3908d1a847703ec598823b002909d64b189a3064225c200ecdcb1be209d40bf801d105910a60e081a484eb37c473591e51cb507e62148057233a10a412780571ff61bcc4e88fff125e07e40628055006e28a48c841f98852093c02b8ffb0de23ffc14c892f056207e48e9827501aa14ec4f9838b24c127ce4f991ac93eb2e9c75e48a991523b0a4f9d1950c5a22d64cb88b508fe264a455d0771d66198475b486b915609bc13d886a9153376470e817f115122ae455826d13e922a67508ee914ce3872434c8a904de09ec43448a993e609b44544bd590be0f2a5e0d02f04cd2e9e6ea8e1902fe2b4a5d1ca8f0ab62a325c8c9d31283250486781870b412cbe8bb879892a709ac4a9494d84de2532569ce9d1db6299c70c45bd95a6156c56843ad9d5a39747548e81075a3aaa214c9d10ad2015c0578b2f13a2091c2de883716f233a44e98dd11d663a04296801f08512de68df8035237a027c13245bd9242093c1238057165e27443448f4719d2332c8fe925d13a63acc7538dd70b7a1bc47da4b558416149a59fcf5105a52cbe597830100ae0ac45aa82b3167d2d560fd834f0e4a2d940c390c124ba19741ee4b3f93a20a642d08525128228647708b3da4ba2cde22a8453099610722ded0450ab616f2597ca0706011b7e68b85510dbd281e8fe931d16351c4e20f8a06817f1c4c05f4ae7850e26c215dc52d05760db256ec32f060115760de81a48a331ca42ae427184e21462533c0212019288e222939283cb09c40f246b38b621aca47cc44511f128262928a228f83299c504469b8d361f0227bc35109ed2b5e1ea90c6839708040e54a6b8a9e01ea2ecc70f0bb11ad600d86b4875f0d441d74a058a5a2b72359c72f0d65105e07c841693a3027402b49b1a5f636842a9483f860a4d2a41acf91041645923bac11d0115104e21984128d8707ac83586268c2337447568ea91d6a33fc755458d95ce280c1728a6a8a6f189c04544d38e623f7a209c4391745103e27c8a6886e7114c22a84d3083904ce4e58a4b107e283207bc277148d034602a8ee102ee075204ed1b701a20dcc099812f1e7603441b980f702660274842805514fd0dce07b80d1013a0bd450b40f781ee03441a7837302562b5c0688373013a104c2cd840e88270dcc068809d0c1645821b9c0d1013a0dcc1f1ca1923f90dce29b80f6851b3d4416b40f7813a03441b98a7f051a03dc2cd82f317d103de07b828d851a0dce1b983e30b36034404e840f8cb645821f1c37301ef034407b809d236645821b9c0f7013a03448c280550d123d447cc91872366195c97d40f7813a034407b8a7f05972e9c2b3428d81a60f8c068809d188903de06880f713624f6c2c640f781ee03441f189d081ef0274068834f169a474c07b804d09ee437c97540f7851a03dc2cd91d3013a034487382ca851b03dc2cd91d3013a034414682cba7b62f3a146c0f70bd2178c3e7859b0b3e474c068834f22ee420404f820b12fa149c308861b0d320dcc272844f0edd03de8e98b4d013a03441a78c850c160b6c7cc82d70a8e34cc64690e1140a0acc29387990c42104c207876e813b0a341658835013a03441a786530112030c0428f51019601e407b8f3b18ae163e39485e70b7201ea165c0d1013a20d462b828d01a202743298729106a0d3c2f3807b050e4bd42c1829f04a50a3604e8729106a034475d85f682cf1dd42c7409d906a0344165828d0d8646cc14581f3013a) (ReplayFast.packedGroup 6 0x4cc154912b062d0aa611e8365013a1f342e48998826704cc11e83650552404c61c81f709f649ea154c23d06ca2484099c23d0552345497685e706ca1cbc2b3907505da1a8c92e8159187217248248f77057a3c7409946a38a8a150c5c28fbb08c628140de84970a190bb68c5823d0552179c9768d150ace41d42a182ed013a25a2176c72f1eb60bb41338235037e14345b284cb0d4525a61b287cd90c23322154c23d0e5e165c0e08c85058a159a150cb850a4e4c9c150423d92d2056461c8c7b047a151c3e682a919ea08442f390b5192e3422597c5b7165d2d862a090b4847b08f43e68d3912d231dc0ac82a918723ddc269810f062e046c2928419057a04cc21c8423252e089476f423d8f9a34e44b48c7709a60564809810f062e046c08b852508320af415282b71e3a08f4410827516c11f364b481590236159c2a185450f9925a66348d3912d234161008cf50506179c6848c970cda29dc1538d0523b125a64b48c690e52320467788d499eb34e439492d90c1617dc81d91d919ea19fa4b4c96918d234e469585e71a66342639493730cfe0cd496b8d09042134ce100828307fe190453b9103092134ae69c872925b217dc4af84910b62175a4b4cc690e5225a4677c653202e0a9c33f496992d231a418b856b0e521714695867f0ca2124420f8cee9a57027418b912b1902190415e813308764b7c6ad4c69a0ea31a48fe9371039a3ddc7a389989a4f044c0e14d1b80d208fc2c34d058b6e45dc6824d09847229da682d1a500261e6267fc5b722d125d6203845292d3367473c821b1d6924b646a8653231d12464968490914b2294457847f018f25a4063490192ea2402664d2df1af900b62298b37222600b22c1c5830d4533160e58d12997302742b442d9a5e60b6265ac03f0799325e2bf93c0992302741e942a98e520aa263dc1c1039e056a63bc72902b204b47eb865122b24ee40e086131e5e2d7a62bc09d07d1311637c864d07e530e60df90388553421432982a90cfd058638d816098570f2c60fc0a921bd2fbe8128d971d592d9e328918e95cb0b1429342d99e8e0e0c572854d05b128865108d3d0456087c6e74b1d97de408a53bc5471f8929d6007801114ea001a536c65b05a929668ec903a8097006c0254a4f8a5a14c47924a3b921e156c488457f8afe160c0814a219bd2350c1118dcc93e31d6c37c919e8c63193c2b246018f5e1984300462b8c62145c31549c188b6437a4bbcf811e96118c232854f0b25257e52b820f1a2e084409a92ee9257257c31947c7917e1f1c2ad80c68e2f4a0c1ad8717163912be50084bb095d031e0638a2706462a02491c9f11f560c4a479ca8f1147240c23b8a8690df2a4441fca47064a25ea2aeca530ab6294213ac55d04ea29b41918a2087a32a845518a4b07a22a4a3e3c8bf0ab625a22aec275064a0c7c51d43d187a20d0a068ca5911e611dc53040c792d225da02ac1c50ab9007602b809d003a031c1a5835113a50076063834f0696007446a8c36803b031c00e825118ca091460985710506015401b8c430a7e0ac415982ab175231ac61e82990a5e20fc61940c7818e007402b80c913820342344c455183e114a068c0c700aa00dc01992c708e9031e063801d00ae032428880c700ae467402b8055006e00cc92b92610de2293a063c057003a031c02a8033006e03243448ee1230a21bc2cb86f10de64aec06889231331034600e8055006e461402b80c9018e1a24019886f0b2e1bc48d1850b01120c043e380d109964972437c09d0ad224845f091fd24ae24ac1808a2f10de07e243ac8a3064221d20cdc64108a906460cd819100f127363808b6691fb008485448cb94ee232c13588fc81e703cc4e64c2785c62872611ce151d8e299c74c415d8d76072c0ae4b038e562c0a53bc27914ed0e8642083a096f32de46744c2188a6115467984952261307e24c841c8c131394304491f923e2b6c23b8aee8a97115426b920d166d14ee2a5853a8afb15f42c0813b14c919f6390867c98372e2c8cb4bed8876384a5edd33508a921062be8840892312444834295852a0b6a5c8c021003e36da5aac33512652cc679c902f0a7511d623a8a8a95d303bc93c45e18bc2325a56ec4d921a929f639087aa949f0c0456e8ffa947b0edc8f98cbc940b2df46f749f3869e28f24c4cf2b1bda05fc724497585d20b7c4704967a5ae259a4b1cf39207d254e0b784a900ea26224a6ca4f22f5245e2ce865b0e591de64a9827912991cb60c383dc8c97106472844d589aa06b2066c0cd1dd238745118ea08c232ea45118c328a8308e45aa413d867a1de2040c65323490076040813d0039033611080979cb637c45118e6a803b020400e89d1012e487c0668fa50a810a162908564812f025c066c9d1174d025e308801d0102025c06689d10ad20154344803304834e3446a40cd80ae03340578ee1230a274475a8c371ba2007c48b8ea923721ea43d980550e721d3434492bb03aa159469882851cba14847558e810c96090412183ab061e1cb248bcdd11d6a34ac4c583ab1efa3aaa308c057015e020400e85410d024a7c75a8dd1003e14c41b582bd05721ecc7098ea70e9a4c2a2a0c9211d6a374400f853106d61ea402a86890e7200dc72e8ea91f622a3c23b8902812f025c308854113a21592308c0970de61c040408fa500ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267414c8c2311d21cd4024887510f51cd66ab8d7b14ce36221f1c29910ca0c545c8899d04ea3b1c65f8e98852b07fc051802b05320f8c18041ff856607fc0bc80a30562219414c83f11e822b4a0ffc2b3005607fc051824f05360ac4514829923ce219414a90a7062a114c22a920f09ca1f644d0840507e22c143498cda852b0a6c158802b06020d3c39a845503fe168427287d90aee443c66f925681470a6c05189eb219d028e127802b05360ac414a80a306ae27ac7b540a38566093c158829917c2429c18a80a2852b0a6c12782b105660a54907920d26c60d5e0e381bf03490a5614d82b108aa114c14a919506ad0a5614d802b056211542298301052a08243a84295a3760a523c0c9c308f6232a3a8c4e5232a4cdc3a8908712a500ae14d82b12032439487c824f0faa00ac80c82b305320c4c051c69326a225fc4438aa715422a8c5eb8a4a80570ac480c824f0faa439487c829b0b120acc14c8fe7062612b4514869307e200ac9d980a310ca3b0c6bf82231cbd00ae6618f411bd63bc47948cc11c7600ac79640ef84c6237c13087010df6421c077927686af0d5c2dfd0871ed513468d690f8814709840df81cd0146278214dc59d0566347414d84d105660ac416e83010b7e4afc3b7c8650c7b267454245bf928242cc45b899d110211e443f8ab689a30ac414d824f0b3a290c9af863d060240643ea85bf257e21941f88f4109a21e022dfca0f0e0216fc936924c852b237c13081cd052a421a14dc2f505e60a6c5f043e394321dba14dc2f305320acc158859d0cb6290c9af83e3069e01ec179902f053647f2458d21b193e0e9a349c8b10d26287c181832311611e3e68b820f217200e41e6478192b2253c4c3885d0f022612310c313038a1e3a2e1c949097e22f2176c53314a90b6e17682da880f02949db43f787ee170c03d429b8536101c3104c458de64e3a08ac4d70e4a2d9484d844f23f22d9c0de81150d2a1a4420e92ef06fe287214dc29b14113106330862a97df1bc49c54bc7a30e0c0250ed25307d527ee84692208c37072c81f4199964214cc8bc418f8332063c03c44a18d82186c250495d92ba287419189fa935326a44e54917869e245a03ac0751ea52e7e47f8949064a22f25b3cfd50dad2b2e34a8aca94ab016c9e149a99546292c4bf85ab23f522be21989a88d271a4c52a4877915e012443b4b61920e01244434ae7825a119c526c6f1149926a621c84231e69176e2ad85da934b156c7e344b5935212d44d24a4d8df21c046f74825904a176a4f6c2fd0039266637c87010e0a37ba4b4c57926512366179801c8b232e8c52389c9151608b450544d38af20eec4f6439f90de310218cc39f0b2108f618c905e805b08f426987e9005908f62698729047a157c01685e30b364bec96b867f18f60d1a448c8d91121182e3f5932e89a7182c11e84d312aa25a42cd884b24f525a626991b32131182e30585eb00590e661cc84e092bf07dc95447778042006c6ae40bb8eee02e405d8d44925b1c8c95185f68e7b374c75e80b71afd182e11e84d30e7a49ec87186570a864bec305484b8cb6438a3c7cc9f0626071c9d84319810e0b567a7904c847b0c64016859b0d6200b418c859b0f1e08f4397884b07be17941b28837069e196c16a82d915cd212e18c878f047a1cbc1b2923905c2462441b47cd87060e142908caa8f1f255418cc02d063208f41b289210f1d06d60da8389001e02a457d8f628f1f00b42f5873d813a1acc37ecbef11091ace128802c8d4736842fb45839e463c9c3578f2086230c442c145d78c9e31122d8cec71d8a1aac7604381826a0e022bad34d1a5111f60318b9e870302a41c044098ae22f1a1cfcf9506d50bb60e68cc680db01b403c42a9850e0d1c15f41df83ce077c42542418a621cf47fc423d805a2fec046c3190fd100b604684d302b20aa401691b324260a9487a927a811b0aa401691b32426466c11e82410e5e0d9452685f3039620dc2d8808d23b10aa6016919b236608f410082830552404c176872f03ee293466242ed8552134c61c8159202600b48d99213233617d411e82ed214642d4391823727ba08041418977226e1bf40208f4b206a044487a878f06f90bb604e85c512be345c4308aad1afa3acc754841f003614e415e88ab05750aa601691b3233602741208365149a1f32120c02d2366484c11e91fd17c2257c4bb85b7080e10241208469007a1e62120c47d16c23d2a11ec02d2366484c11e84d321c649ec120423d805a46cc909823d0e5e0d94120883705aa0a3c4cd423d805a46cc9098241047a47f2120c02d12a908f67a39371106d04ce032808a805b04cc2af8d05055204cc11e872f06ca00b42869305037a0902016c02d047a04cc176901302b230e40fb8a7b02b6179c09482bd235e4dcc96b811723ea267c273823f1a360e7c03a42ed855204cc11e872f19de0d9446a402d847a04cc2af872f0bae14943598b67036a00b428681bb037a06fc02186410336113c0788015083a0e7c2ba402d847a1cbc099855f013a175c8958b670b6217dc35985250a0a132c17691c9005a046c11e872f02660aa41b2892c85db190409942a98266157c11e872f0552080467a82830bce34241ff834714ee0bb45b081cd054e285a176c133055233d42f3855f1a1219b4100828307fe29dc15391d88553) (ReplayFast.packedGroup 6 0x26de03d85530d3126a62728bb31375269e08681c29283250476347ab8b3a1b243d5408185ea02024ccc72523f112862bb84a08b1f07242c749898e5232222d3c43b279d12d603491da895f27fc5584093812612bc25a45a58b4a169c400497d86be4d741ae4075838a073403a44ab895626220f1c1f11369077e0f181de92d31c94266939880db25a40368afa8caf148c32b91d892c7421c4b0d02f1ed525667578ea71d023aac7ab8e968387080414181c292a71bc44cc4923924629c246fd0732542237a464c8c91389248e33286691e6121ee3789234906b28a4935478f826e20d47c043c99e963cfc3c7420d8d36248c1068526878f0f2468b83c6895721ec255494f9d72397c75f91ed1d3125067528edf1d1a3d5c76849179d86198476348f38506310c9e28c52805700ac0c392d50039220e3928f82830f00ac00e89e30566093c0c34197846e4aea0c3c02b003a065c02682f302a2053c0c3920f20a6094412382990b4233a47b889b513a61a4c4ce8294832f00ac00e82f3030e483c8298883005600741798187241e414c4f688650e6906360cb818d03a923a64b083cc90b70224412c33b13691dbe4f1801c8e13098c133824b06ad16be20383ca8b2300dc8c644d39c3a3ba49038ea0830f061c17e88e8830f134c0c3859109a6216c38492290de600ac412814f02a216bc938876e8e131c24379859d0b82061c1f58f830b2e4b4c0de85e124b9216e26987010056164493e801c89a7134c91487250b221674015858905ba136c42d81fb228643045b283cf018a1b2c3608a0511e649740a7804d133a25f44d448f3a4ba01344be89d290b71c94015885b11973e0c00e485ba4521c9401583eb11d2053c0a885af091e14341f1885a89a7164401588cb1ffe23cc474814b02a20134269932d15162a345478a4722fa2a0a269c3e7018a0f342698351069e46fc39a48f39ffe00ac474814b13a60d4404f90cf09ee1dcc12583e307ce2d32474c01d0055232e1f88f4111962e8c76b48cb904a206c44c482580ae00aa31ec5e123f9164601589ed0056232c2c8872511d207ec00e814f0b5e1434365863c8b2300ac4748fff11960b744128251003a052c0228b4d09ee23642c848258b120f3c5458a8d148e2e8c4128fb891d34a2c01548cb871600aa268c1f314fe055408784d0917f07fc8ef48b7a1e608d4886431b863633722a5c44f0a9610721c2cf49014e02ac1c2487f816a357a0ccd1a3083900ae0cc8a03005506660cc8725005615948b5854310fe43041ee8251161921fe01581990ad248a444c867710fe0ac484d8a8490ff0ac44ce4855837e14320ccc02b0332280a426c85504de213239ec0bb0e7913e627c826690f7060c0c28dbe833300ac690802b033221ec1a0808924aa2c347a186c10d9221fa43dc25110f521fe162856490f7066406983cf161a00ac2c482dd0ad245ac96186770ce2469c1ee89d314ba0ac44d4845514864d7c5d646798d761b141b1454ba0b211520ccc54b06821a9401583f11e8215a44d5904b2586226432f86770cf23b247308d811db647a4841801b181a06643d486030c0a1ce47698e9d1f6203ec869486790ce496c79e4751838e0f322a5c02b0ad245ac2b283f11e82226433c8671189a0b141ee86951daa12dc158935e85f74d3c900402b805624bc17d4415a10e09820f7c1ef13690bee01582f900560bec5fd437383fe345a0b2c4151ca10456071837280570acc1288165005604540fb8d2e82cb059408a802b10ca0ac42a5473598f22e8c733454b83ee05548da899d024e152c54244f989f243920b2c73502ca045239ac11505e61cd4907920d042a00e49b147358056045444c82fd05ba16bc12382b12166267445b4165848e0ac48728260822b093c1598251022a00ac2c48165015e21fc67189d3048e0ac42d08797223a1a4c3a8416590f6219408a920d0056091c15882990b423dc445f869302f207c45ca8add02ca1cd420d906716c122fe96f8d7e910744ac2d0487b856621ea43fc1fb233121ee0158247053221ec39582f5214e284a43dd0b30602312c47948759262022a284cecf206d0f8e859913f1e7d045619e802b0e4a167408a850906020f8c32d8597037a2c02284d2d725350f8e01585090e4a0c041f1907105620acc84d876e8a131c942ce835122ce2cc4180865b07c614242cb83dd037a32a481743e387d6245c50e411580560f8c08a8301059221d450c925c90eb04541f187250b3a082c7ea89f31cee4aaa42dc6cb0edd0456969861b02291cb639686c9133100ae123802a8fb3063c98d47c5a41a483c99089eb079900ae128802a8f03021c00a453b810e14ea30dc6bb0d8a18e430d477984020a0c693453b83d6440446843e384020a0c2ce853b12c509ae3bc831f04f209ac4db43c7878e0f1405492b4853722fc441827b10b507fe85992f311be4a6413040a39d8e38547618e990a563dd2015c29b0056093c05181ff19c60f8c158879705660a6418987c50f0226723e2c275137e0a521f1c2b307c51d463e28ec31afe3a0c02d852d0d690f8e01581ff049e0ac43cb841f19c6028c14d845508a61684272911d080a0a641f1865f0d260a544d3822917e50f8e45288c7052b2e447638ec324fe3a620ffc2b303fe028c127802b05360ac414a865f214e0f8c0bc918110ca)) (q (ReplayFast.packedGroup 6 0x231213ac0d113b109ce7668edb1c323b6411fc56f09ed0346026809d123e09cc068422d83f602841f080d683e723dc5f0411588aa1c1c7a98114838b1abc3398eea82e33b8c3568ee482df0a1c188807a81e726743d540c597c201360378117009a072403780c501121f52071c43f1c9103568808156818b0cec037409b8ad20a148b58a0325ae0f72026c06f01362dc403781170136013403781f31049026e268808900dd020e37986fb0da901be0f9809d0136073c03785690106038c8e44083813a4b54037c06f03e6026c37b859701060274062804501aa473c07940d58136035415991c481e70a0c1a783510696109c493847902e10356062814f01360d441a5806f010604e404e861900ee2e6c0e2409b80de07cc04d9145024e4d4a060caa1139628341168a4a8137026c04e92d48137026c060810f00de4512060c06f03e6055c0939144813703140a5814f009a01bc04181f30272027406a80c118fa0bf417982f91e7605bc07980f5038a253404d903d155a450c27392f6838b274c15984d28137487465e85210a46026c57341719496272c2de8aa1045a283206ac0c503e601bc801809d05f2274c17991bd05fa1cd2062c06f018a043c84f40c580de07cc5dc406f80de073c0f9809d018a15a406a867701c70af40ab40d5813a15a437b870525aa19fa062c06f039e0d3c1a8834b010607cc04e80c502ae473c34d82bd08720d3c1a5927b196d0316062814f00de1bfc37b834f06a20d2c09c809d0566061c14c82ab1255031603781f3039e2f740ad406f8c3a027403786170ad2020c96180d5057a03145428c6f17d90316418809d00de412c06292c31782187430b89d281ab020c0f98831013a01bc82580c50ad226ac9cf88930c3a0a1496b919f1f4631cc30b83cf235e4dcc89480d501fe05243b984e3115e09d407140d5813a20c403792c30c3a0a1406281f3209615a496b91af010626ac9cf8893233e2f0430b83cf1ca226fc1cf406f9062035430e81f3025a055c0628f5f01da3e8c11f85910f32295c041919d0716032404e82b7057a31cc3b9868100de1a6c1298a5d09ce167439640d5847e20c490e83b7018a07cc30e8fa317ea31cc06481710106148c44983e1208e0e2c09c885b0ede0b9c15e8157038a49ac2528247096e138406a8e6504423ac2173c68111564114257423f9062031411f812d226e40f432a809a847f20c406281f30c3a3e8c63980130106467411f814905ce0af4152877300de0de4389905112c629c2389c681013a22e434d927b1e3908fe30e883101920314041885b233a07cc7d18c73002602740ab90c9117246f4389880b11a23e9431b8dad0a4e08fc935857904a5234604e869b24f638ca389c681057e1c4c34d48b9846e2de242dd19d03e6020c04e82b70572090c864868116f21a6c4e9899c906b1c9436a48318c3a3e8c0f9815b024e3cec96044d389a626742de438987f20e223d5ca4b06862a8230ec09d25aa187406281f3013a00ac064814b00f24d2403791a901ea0be417e814f010604e415582b31ca216f459e80d48c3b07cc30e478b84f225ba3a5ca2f1cfa3b5c1108e608c2330dc3088c6a8d3715a42de858d137e3aca32cc6cb0f550e6e34b874a82c3261c2ad898481f315c427b40e395422a8c4bf8161153d026e04181f30ee633ea041c1f301360464041804d10b5020e0f9809b0232196404188d0813707cc04d80f9069e04ac032869b009a0304064801501e609141cd82b301c50e6e16b89ff073503e604d869b009a07cc07c808514fd03e604d824501361a6c0a780c1009a03e40f98139013a2de479d802b0566038c574834b12e11d0e5218d868d37026c04281f3023623422a7cf710d3513de29785951f2a3e221d7c04b00361d0a07cc24d013703e40f983af01f2026c0f9809d0236055c093812d1e9e13dc321854f048e20d22a7c0f9013646c408d81f302ae049c0968f4f09ee190432182a7193e094c11b927b013a274c3498ea689ef26b415f912914120a5a1d7c12b2381035670e8dd91dce3b7445c8ec28137196404d80c50f15026e07c809b01aa046c23640d583e6035404d897309ee13ec07c809d0236055c0e7812704860ae41d78b371fce47bc2818b8e87370b4c16b854f1061026e07c8659073601340f981cd013629e21cdc0f903e60e6c0e791c08737196404e81f301aa013427b80f91ca60b9c7af8c73024e0cf41cd824324d51e2e07c81f324c913de0e280f903e6470207cc09d0cb2053c0a582b3055603e427b82fd05f20a6496a8187013a274c3c549718dee1bfc495c6d505060d344958a5481f319640a782b308a603e48d4806f013a4b540c393488f172e8c4b8449d893a01c2304c5330f150e6e1f3839b0c11033e04e80cf01a529fe7a78a798222055a4e6c9cd22c129c66b093c917d1033e53c80ce8d371a6c29349819e7629fa3f2c7e508e626023f2c7e5156926064c084b31551171e2e3905694d7073407e840693273b047728ee31d3e4efc74449719dce25c476141dfa5c2077c4c94a5599aa31d49038bbc948735bc6bf8d89277e35ea50fc01f1a7528762968366943342d44f382629427053c00e4a0f802216fa502c43b1c3127fe3808f6a93e745b457949e18376055a4e2c313193e3eaa4e1c1cb25f526ee10890b9201229aa452c8a515f1) (ReplayFast.packedGroup 6 0x90c1978ea5003a219446f9085215e11aa26ac5c501de3c3c10e8de5016e3bb49b884d5003a14c400f83190ad60c5c5f3927a89ab3c341b1c0b71dda089c7524267881e099a10ec0b71dda3a9410e804d003a0d8a10ec0b71dda3a9410e846b843239ba10ec24d016e3bb475282bf19160d8c24f905c81df0874077438b844a3a92077c247016e093c75282bf07161dbc00e804d10ca4bfc077438b9d4a02dc1b18eec843b091c05b8eed013a4dc4752821d06c708946c9421d850e4bfc1b140b7843a0b4c10e82511bca22141c58d93015e02dc0518f04843b0ac471782ab1df211ac6f2817f1e1e08746c9853109a1134e24a913e89a3050421d93c688d70ac4717821d1b263c3c75282451d2a15c4298846b1df60dcc10d8e6e88d73a547528461804e050421d8b27075e41b43d4800b1ec209b4118445b8baa10a6298831888433b2c00e43e98dba3eda1e8c8d9041d0876752801d02a2013464592ff067e39bc0e383d1043a3c321e8c01d009a4bfc96a82f91eee21821c5c2d325fe091c1438ea50ede0d8e20a886085a70274015427380b61dec3a48811205601fc191863483df116c97141ed8d160c8c818419386d63f8c50f413d8a62173c99e40cf819e13740c940cf8682033c9b680530279064e02980cf027b04f426d8be0819f007426d859f019e0fc47a08053030e0ce42ce874b02ba248444c8eac82bb1c840ae8a7c819f136c0f68089019d04360418b2481530434618405380a6136c0548089032607941258339243e0fc47a092c304c62194626838a8327064c31f80530ad10726378936e832702a41a080830112014c0c981c9200221949618262839302a41a086db033e3f04044805309b61a9414283f11e823f0c139419381520d0436d819f1f82022402984db227e400435283f11e82226413940a981520d0426e90d48153014c1a08193035a03f405483a101360d8c04185690e424b0c3ad86f90d2e015c14392d5126e1182054c341032601543998053135602a207ec1c9085102a61a0819300aa135402984db01520df414c80fd0ac6150c23540fd868201541ab81ad00a64b0c02189b50382026c4f840a980a60d0405490730a8e18fc41081e5057d02a61a081ad095a01541ab84d500a6136c02181ef227226d466981c105a60d8c15f81e501522f1c2b140a981060afc338875b258e1a4456583f1015203f42d788a107a10d8e36386bd0c7e0d8a169c2dd057e0b4c9d041938562014c2b285690c9e467a0b2c6c70d7a0d1c5724053813a136c02983e90b3e0d0449640a99f760592029c1930b3e02741a0842109ba13440e381bf039a074c05580a91382014c01684b705660a642b38c1714d62e1457f44d18682064c2da8421096e167c3918fcb0ace4bb42a283cd113e3f0c12944b78b3e12d62af8820884316d42cf87231f960d0436c93a71faa12d42a281a90799064e15e859f0682305c55782b1022e1292056c09d033a064c0438d13005a108405685ba894b027483a84a380ae00b2250caaf233511e64ad836e87030e041f543e59b22362c3568d928223073465a40a78e461aec2cc85e30dda2b92035c3a12515000e301800b000610b41f2836e807722648b3803b1eee029c7ad806b039a11e42b38543170a4984556811121c911e604e872f0a22165c4b2886088ef459c01d44699d62384c6e88e97105e3ada213c50b0a1a1cbc1f543e798ae0f9a03ac0750be5105e13c82e906b50fd600e80d281af013400e80d687ab15c411941a3803e068c890430b86162e621d0c04d00390e2e2b485650a861c8403d86bb0cfd0de63798d028637003c173c01d009a014a16dc6f50ac10a5607a8f588417132c20293a90a1a1be48554131951a22141ea8a828147028c03ac25103ca01d415882b30556091c0e081c9034a0d441a5813082670d441a5886080eb01d4051c5eb005501d6051820b00ea0fc41f485ed0bca166c14a81510296014c945833f026600c4891429593da014401980370c7901d61598074850f0044029426585f2015a0f2c59f005501d60518265029e054417c802b13da166c2f285ed041623641e782dd048e0794945845500ea2ab2132c057014502b601880ac84170acc051802b125e17942f688d9079e0b7400e81f7029e14340f2c59b008a4bfc123805325160cfc7ad801113ae082c20b8e511396221c5068a4b040607943f9420b971e1a220f9c8b10ea20c4a079c37f08d1028e159825101460bcc10582b12032439417c83cf05ba00ac2cf85ed0bca03cc3ea8247216a04c2079cf4b0b36275c2cf901921ca092419d8329216a09940f9821115ee004429181f70832394443184a301e5082e15580a305f200ac15890e51eee167c80c87d5048e04c614c83130d264d44430829481470aac051407592a61784231807502620fd20f9cb8f138604de22a84a108a5028e01585ed0b362dac2f2859f0562091c09b83730146495c0f940a3848e00ac158859f0bda17942cd813705322dac49783df06020b04625820d0416028c7da925c81471a4c43080a284172cbc10590b525f6071c173413785322dac14381f3026e47f20f9c30121ee07ca143c263125e0f7c18082870cb626dc1d082da8623022c3de90bc85cf0d8429440a39236028c0108e14850f345c18d427591660c9447840d1809a034413a89dd08ee))) (q (q (ReplayFast.packedGroup 6 0xaf410b824504a2093403b80ed066240146408337222e25f41ae835f03761bbc1e2842508820b8c17782e5115a237442788db08ce2302171c2e3119a215c4a388bd1286119e25f80bc85c70b8c436895d213911062208c271291110617782e511c110967538eb71d6a245435688ef148211fc52243c590d610941e29365224a2d6a212c86905de2134172827b11b903b610b889901d9102e77b86ab1de503b620582a50562098415e824504a209340768fbd26ca44944a08441084a3a9a220c251057a0934122826105620a9420580ed13e220da212ce811d6a3a5c757842d277d03b600e842512023a9c6be8eb71d023ad474b93bf083e047c07689d510ed109600e8425138a153c18a80110c421c2c41b90a5063d10962129365224a23544ac4425884a107c43a4425803a1d0c4c9867310ee3b12208c8770e85102e15282b104c20af410b824504a209340cf937b1f7e226420588d50789102e480891514710c4e1af897d054a1bc48ec426185620a9410b82610ad2093410b81cf04c2045c08d91b1048a0af4087840b10ca421481d825113e2404c18991b1057a412c142856525ae151489b90490d263b1c75f8425129d102e60d85be84c30af43408260863f35fc753831184563b0a130c1cf049a46c415e8217048a09448098c3906260c44432888104c23dac3ce89a701060a6a188c245049a0af403b88ab20260c4c8d8811702362a945168abd130e294c52e815f063e1c742568a3e842f0ac4152831104a2102c8d990f5233617d412280d1093e00b44d388bf01a2127c9928c0f187242d410b923d0e5e0f341f3440b8622091408b810f0816151c84890b5181e437a205c3110562073c016431186220ac400e877900590c46158824504a20af418893250e52175c33f4311803a093415882a5048a09440458c0f193e018c01690b5184a437c95a875d0be61cbc490801d1149073e24f80d180ee0af41888b9b056e102c0689365048a0d441a5825110ca30f46358c33182631946238533060a1ab42bd40d1856e104415e86ff04a220d4205804d224a11040e7834d0e0a0d441a5849108ce1a4c0688c3c8883070420886f7033e1432208c2b708160c4415e81cf0e0a0d441a584110882119c24888c7009a219a248c2b123911106188835106964494026886488230af4635843900ee2e6c1228411186630f460993bf04a23192208c2bd18d5102e205824500ee2e6c15e82830dfe0d3437b835105620adc36b8411186e32dc6478c1918e21abc12b8305137110461228283069a0d3c6308c6b1866304c61e82c3060a1abc4fe440b98b20ac46308ca486230ac437b809d057a0a0c100802d239201ac00e831b16fa0c449ee43c58b063c5c78886ab1e29058e0b18492870b007c4a242a18306110447e40a7814e19e20f7c33b20d5075e0eb887c83a714cc31741c7838e0ba41778a26838f23b417588e2836b2be411382251b4506864bd8a47063e28aa09bc7210c7e167c453899f155e17ca075d0211f4a2d52036ca4d08c500ee0e985eb0bd2178c2cd80eb007615143e792fb12521a641c28361068e06d468b8f8126e60ac409b8df6807700ec19785eb0a22166c0e985e90bc6449c84a81bd054232048fe403b83a6166c075803b0342093c2cf85eb0bd2178c04e806d07a63af44428a91148e2a0c54587110642024451587531312240c4eb924c80db074c2f585e90bc60f2c1e281bf039a01b415086990abe49320d0c03b03a6166c07586870df2167c2f585e90bc6162440793a521ba165c25681bd037e0f2c7e781a1063a326a0d0c01d0b36167c2f585e90bc6027405d824b22ae303c86f802d19b61a4c4c48cd681772214437873c8077167c2f585e90bc60274205841110c200ec86e8597037e42d48ab90f104921a4c05d8884807717ac208859b0bc6102c0e980eb0b3e17a401d855f25ea1a641b08347038e0684457844f1509071e2f5859f0816104404e886122f60f4c01d81d30b3603ac2f185e925ea0d1c9b9849109ba071c12390b4838f071c0df82f503dd13762f18f7725b61c2201dc09d10c241d401d44118822074c2cd80eb0df217ac288832f224e06f464092608823292420885eb274a102c04e886122f60f4c08b809d10c217ac9d281d30b3603ac2cf85e309ba157c4228491210a092450c44dd90c241d427c44918df217ac2f485e30abe363c97a88450d321a4c1a389a924823caa208c09d081605648728a4910c23ddc17e90748817027402b8a490bc60274576828725762182075c5e901d60b1496b856683a702742f585e90382165c0e983510696178c20583cb07a62184626440b88220a0c10085eb0bd207042cb85e30a8a1f3c99c91cd25f600b400782b10cee155c20584908823167c04e85eb0bd207042cb81cf0e0a178c5c2846725f63f84423841109be04cc6268c5914ba13fc55044d587960f4a1c2c35108ee0e141b08976881715142298975081606d2235c547134241ca1c5c0e10b4d0d8e2bb810284e710dc0c18104843b15a483a802c832f00d417340ef846e1d3c2a040b7816e03bc6c9838b1dd903be1d080ef1e1a02dc77686690d021354752876f110103be10e8de501de3c3c1b182b71df2135405b83a10a62007c60d91b90f5a09cc74a801d1d4a1dbc087819710c90d8e26a80b71dda0afc1b18f0d0742) (ReplayFast.packedGroup 6 0x15c45d78069093602c41608e2881630a641588baf056601f400186ad0a5e180c94780b1104e17142e888011c5614d42be813b2542149a041c43900f9009e1228dff00fa14bc31a8813103210e403e8589004e2b543158e2b0106197c4b68568804f04f4713400d883e000c15982b100fa091401380db277e00345d280b31c15036e1588299056601f4001841f048a009c3568dff1c5615c406d930110262064315865f00d20acc15892ed19e5036e5d780b38b8a15f45ed8fc2804f0a64122841f00060acc158807d004e01be0378e10804f0a64122841f05660ac403e80030d5a17440068dff0ae24c0440988191881003620f86ad0a5e1814317882910221452001c2b10556003400180271c8102c629781670c5d009e6ae82291c29000e00182ab056202c471c8069001a3574159807d0532388c3028bbd048a385470085710eee4ef471f849b08b638ec6678027027641f471b4027977a01a424d8ccf0276009c03e8c0d0f521ce4902856681630aac158800d0eee000c6ae80b1048a38040308e150ade4ddc21487a90b8a3d84118825504ae11ac6fa40b19c2a005e1148e40801b000c15982b100fa0aac14c8e230c0a0b9c01b80351c6e37d429f9351001a15c41228e00801b14bc40087a91279000e15982b100fa0aac14c8e230c0a14bc6dd8003003e4ef471f82e7006200dc01a8e371bea2ef41d080570d9a46e43d492470ad615bc3f58e388007000c2c4934880070aac1588dbb1aba003470a801705660ac403e82ab0532388c302852f016a08a472080031c7215bc69889e90e8e171469b8800800702d43028017277a38fc117852f071a16140398163163e38f400186b4801b0aac1588dbb1aba005c159807d0532388c3028bbb177e4ef40069351203500363d487b301b21d34144800b01ca00340739121016202cc876405f8a3e017c40c80db2746074a0bec5ab04b904b66be8ea91d662d24013853906f501be9df8dfc804b016c29893c30ae205f40bd8017185210a47f186b50e1e1ea40588f61168616ac2ef88230372037401285fa80cb0d7c0268bd126ae202c24b8065037e14141f883e70b6a2f141e64065825a0194037435f8a061b1c274435980761ac219cc04d0ba5058e3478162800714cc001432b83c2105a054c127015104463808110863f00d41e84319814a21220b6c16d13a9085610a852312c2083a186c19501a210aa172cfb90e2d09ae1a9826a80df01bc04542e39ee222c216dc3df0b6a0f2c0df911084fb10ec29892b1075d092e2fc8249807617da03ac0750bf1046608c8626832716d4648415d8b3e079c52381e502ba064c02992c30342092c1958c7e832716742cf81e7148e07944b38a8d04f22a3c5d1856905d63aca0aec1e7148e167c546827903ce291c13e897b03ba167c546871d0b120d643d0881f05c6057449a85a903262a0a0aec33d0aaa079c2cf859d1d4e2e8c0ae8c6e83270f3c2cf8a8d0b3a168c2d585cb13920d440c990b305b6092476142e383ba434460e86e30b4616a44e49037150628ac859822f061909f60f38a470b3e2a3426d80cf0682013444283f11e8209f475e424b83ce14240d041fd8076441a0f3c32f03ce449c0fe870319022fea0f3c2e3110a0cbc2c48a8d0056401c5458f4107e2079c38d831905ca01dc1258c2d12fa2722172c4ad200e2a2c172831f12f60ce489a8a9106bb12c4544431f895a401c54584bd097e328c5428a9115121c9c82086950376450436b4319a00e2a2c38d81e726061fdc3fc882b103e45c44e4832706624c24515897b21de2a42172c1ad095625ea171c32f013a00ac30742c9809a0fd213fc41f0c95085e432802b06b9064e8b3855122f501f613f8e21032601f410b8d671c42086c9618dfa85832fe424a85251fea106c58880f484ff0b046b3407d8582359c710807d032708a472b407d9c420b046b3821b044a37ec71a8547055639141718dc905ca396429882c11ace388405a80170b8a064c18c86b50f521ecc3d6851d001603643a68783102201f428a8323064a0a2413f80b704aa0b2410842e385ca39641608d670b8a0b8a172ce210582359c114803b1cad0b8e298801b063215c41228e0e85af1c3417342c1803a278c7108271803a0134138886085370074026829b0ede218214dc76f04e3007402692ff050e33fc44c4217842e3882130c4591539085e10b85690742015c3a08898842f0e8497f83a11c420a1c3b78cff10c1083644289c9148e282c13887f2838b0144808803100661c1a01cc2010506303c01c803d0e0d05c6127824712f9047e0e682d713cd03b62d881c502e1019e033824d04a2091410b82bd04c20ac415280ed05c6226408f820d05ca068208fc2e505360074498811f263627dc0409073063d0a6e7638ec50a5e3a643028e83083e18bc41488110c69019e126824505620a94076820d05ca098417182c1057a085c12886a506be197c329828d2462107c14d83c510ca019c90f93aa878b107c74c8ec51d8e14bc7b791c68537007414d841086bf1a94126824505620a94076820d05ca0984171801d042e0c4c1af829b0f8e21dc6c2435f842e0ac415280ed06260934122826105c6007415e831f0f3a2202189d07314ca29b2106cf71041a332a172c0870ef22cfa171c31306ba14840de8be881db0a941588261003a)) (q (ReplayFast.packedGroup 6 0x3e243d787df10321ecc3a2875f088a00847858d911e0619840a08ba10912000428d804b07ae0aea06dcfdd00d208b404540bb8b9e0242055c6ad247e111481987af0fe2060c9e3847f099102a6182806107a902461a2824080e73bdc0bf8de280bf1ab429793788087003400182ab05320acc021805f07424c944f6801d02f204e421d80731e8a4bb457a93c680e70e849928179003a04e421d81050eae1ce40f5842100e602a498a803703aa04cc4794073803a0e8499281eb00d22c7c24a852500e64a2c143819880e71c1419f405f8086017c006934880bf0aac14c801d227e3dcc0398a072406052c0a8939501561db495d4055804e147427b404385360acc158899d003a04e43b78043001a000c155829900aa2e4402f8091060606840bc81051efe1ebc80a8f891dd502465c880911bba3b44775817f00ba14c41c24091a4223a8c74d86ad047d017e76392071d3101563b7824507420f3c46c804505ce004401a84150419010e16e89ed003a01343b7804505ce4bfc0188667009a010c523888515062a3c0488719009a04c49d283d2808721847bb8898801b003416980a2801b0944123800d00060aac14c82b30562010c02a817900be36346d58d9f1aea0c143fe8ff3195d01561588299055600341288247008600ac00180550df616dc18a805f059236346c08d9f1a9235d4182817f10b209b44a5405585620a64155800d04a2091c02181e50056015401d8b09062a017c3498d9e80bf0ac4159829905560034128824700860a6c4fa405583fa00aa021c1e500560b2402180bb00aa1cc412540558056036c2cd81e501c6039439788cb0bf2159c83a805f04c60152072c3d3252a45ec0f9805481c74a2c0ff824b0dde0c5402a40bb8de61bec0c985b7062a401446580558d264dac6bf40438056166c1ab90f7216a038c02a83570592036c02182cb179e01d468b872f09a9010e0d6835705920c043ea87eb265e33e41e9400d85560a6415982b1008a00341288247005607942cd8357035a01543cb90f70146010c1b98bcf0176038c06d824b06021cbc3ea860b07a5038e37990dd032502ee1ab90b50175036e01d810a808701143cb80a326f643dc1ab90b5008602ee9b589f4808701143cb80a306ae010c22681a503e20f4c0c983ca808701143cb80a300aa03f41ab932f07a62e540f1872f008626ec17992de80bf05b4310400d8056027405182ab048e0944022829903ca02ec02f873d001902ee88b80ba80bf1a4c17c80b300be0c8c97840d78c122c82059d2e910b902c63028ea080bf4b9c43840038562000c037805f1caa02c46b282291c3d017e1698251016201bc15982b100fa028c015824700be37147058e4b05da358a02fc52b0166017c6aa82291bf902ce69d82291b6d017e02d805f1aae4f0c70c40b180de000c15982b100fa0aac14c80b11c5a390c72a8af50c0a19849a091c71f66209c00f80d91b8e3d741228e0c816301bc15982b100fa09440c38247013a1dbc05192ff251648e44d88f5b26d617f470e8db70cc2020a037c06f007600aa041c439075101be00182b3056201f414c8e2d0c0a01bc32f82fd010600746b2406f8562000c2b49075013a387c0378d6504ca09c2041d341256501be6fc821b1c3d017e00680b910fd003604e888480070acc158807d00061ab4041800d0872009e297862f212e406a006c2b1053200346dc82b300fa000c013805f1b69009e1588299001a36e4041806f056601f400186ad055644fc6db8027112210fc24a8dc2804f122c03e852f0b1218bc41388290fa220444b58dc1092a370c36d80272185020e00682b3056201f400186ad0a5e0a6428e86051b72165440a87b10106406a037c00d05660ac403e80030d5a14bc14c806f0a3a18142ca8db9102a007c3d8905480df0ac400682b300fa000c356852f010618bc41688290f6220442ca856f203636f2006c00d05660ac403e80030d5a14bc14c824500de38946ff8e1117d6203440a8f610f621e141c782551be60c7c7f18d5880df1ab4297860500be38145f593bb1025017e356852f0ae218d44068f6101b21814419402784de09e413d89df14c606bc44e400d85660ac403e80030d5a16241558069001a091405980270db602c47f480e30baa2bc404e808b035242d404e90f710c1009e00680b300de125406b80270556091415982b100fa000c356852f0b1201a424a902d17f2149420d801124123d4c7ee85210ad6126c03e86050426022406d83c101ca37f46f88e17060a14fc02f40e581ca137c16d886a81cb305c800886481b71c1c0998ba881af3f74034808b09c202840fd80d680df0a64155824500d2126c18a80b3004e003415982b100fa000c356806f0ae24efc18290670b12036c72385d51472305c51a40db80fa14bc72689af0baa271c3c3406f80fa1ab42c48e071c1210b456a813d182e1d6c36a806f1c16237c39389be81670acc158807d004e18141558245001a0e3400186ad0a5e0b7405984ad01064efc3178ba5104e03643e882c11c1226bc57e896b2396122c8748fdd1f861f9c1db856b0f1a380c400853f0249020e15882b3010502ce03e85890db6104c058c6ad15a9009e00682b3056201f400186ad0b120aac04180270db62b52013c2b105660a6400682ab00fa000c35680270106384466782451bfe) (q (ReplayFast.packedGroup 6 0x22ac3408a8e81c703dc44240db8536036202ac6ad00a9036606d80e3044e0362071c0e301b635b410c80d881c7036c11280d881b7036c06c822b043e399a06dcd691b0a088406cc00112a901fe021803b245e1b2c03f40d780020afa068c525062e345205bd04b17822192057c5b522f630aa037c0010c4d005e00b8d5d0ede09c470a40179c2a005c70a822500de38c2055c28514da2352054c04d253d026e1d083f0812b49a41dc84cd07cd024602185eb013501fe56f89eb06c501ce2cf810c80bb1b4498440598b1a286c3dc89e4808701640008c3700860884141405986a20d2c9b5404380860174055824500b204ca02ec04300e6304c1a8834d2402311c61e8283012203445b9801f00ba02540bc807f0e8e1d3406c87b5102e0a940008247186630dc63282c30ade0e5c7fb8afd091631ac5af8c52812b30f41a6834b0341024661e834d0696068412280fc808701cc1a68095012202a461e804318c902a60548091012a00040578c61196102be1a6804384a2010a054c09500e607041a88ccd19a2094402c803b042d024603980a9012200046308c8e81230a0c03980a904ae0a94068822f069a0d44129809119060c144d9409181a20d441a58059012102a61528283069a0d3c61e8c3300020c140548c36812b08bc0398589012a03441294095800201cc04a8ba9187a30dc0578c3316da2e6c1538c53165631aa057cc3d05060d341a7830501530b0c4fc409582660e843e0407385060adc0398001049a01641278243012a171414f80ab015e0ae405485310ae902be0008c6116f502ae0008c61183102a65f18cb11a6a288c643409586a20d2c432409180762192039c2b7053e0ae4000861080b30e84586404b813a128a021c34b063a03f40d040278a8e296200ccda10b6e195c692400d827e48ca001ca8b150a11ec48140018006006400080e1001a0acc15880272682050492440278a620064001800101c2050421d906c8033000c000804305560acc16e804b0032369c5a38b450a6601cc1178027048a3512013c44500421814070802720362f2c47e86a90d4e1ea43d781d902f6036440c8c35195e471c09091090c8e1e4c3ca87910f1a06e440482c700b215b4103407380860aac00c804b0566369c0018021000218149de84450a662d145a380e105ba35cc2b88f89179623f43d487af0f5a07647b080d9100220644088c35195e18bc8e3812106120c1c3548073031217ec7cd8b43012a169453740738c921d9c3b1878d100a14f4163401980860acc15580030002012c039800d01c20a6400c85310121006600c8d79060a008407080ab02f202bc6d480a9016e1df435287b10e7e40545f8841f0916139a057c17f1aa635e4182817900d20b8c057808b0202013447340b78a6215ea057c0e10156362403482e301160274057849517f2036c816828509ca09ac6d881c90efe3ffc2ae40af9af20c14298802101c22c647b6828880331814356801880e7012c001800101c2010c15582b3056201cc05586ad11f209146a640ab9b5e14c415040738096000c00080e100860acc0398531048a354c0bf8091887623f2039c04b0002000c302852f0d5a01cc413843d0c5d01ce02580010086000c3e882450d5a181422281d3004e20a44088beb1a8e44fc269848b0862352a025c0010086003400182ab056636cc6d280731aee012c5334073856600340218db3000600041558da5060a32bc64c8788809705fc1228d508033008422280d68003010c14c80010566003415583e51b16012c05b80030156091407c8d708003000c00c8299056602dc025852f00020aac222836d0f5e1f7c0488073015e15140a080b5090902be22280190a5e0db43d487391dde3ec48e88e6d0a36187c32f907480e7000c14c82b3016e111400c807281230a6415980b70006012c00080910a8a02bc356923f016b197c2b340af8122115c14c800300960aac0a0827d016a02bc6ef40b585560a6412286df1d32086c736409185320acc05b80030032012c29782ab01223bbc05a8ddf048a3a3c74c857108c102d614c82ab00060064025814104fa0244057c0b51d31024614c82b3016e000c2228073809614bc1b687ad10221ebc40c805e80970a6415980b70a66000c021800d053236440a082b3016e10f41558c0d20da13443d4800902f201cc7b083af048a02bc7498ea3011609b403487851df9000614c82b3016e010c0068003055600041e7804b1e163644295844510861ea43d987af1ec21d7c40c87df0cc2050426888d3174248fc244807303da002c28e824504663a4a025c299056602dc02586ad0006024422280e300aa3782071c0b70d5a091407c8e9081770674034849517f20b047fa8525022902ae22286ad00aa3502048c299056602dc00180910097010c14c82ab1b163bd41148e9880030a6415980b70086003400182ab0002012c29780bb1e0e02ac77a40bb888a0084297836d0f5e20640718ef1081602ea071c445004214bc1b687af10321ab405580bb1dfd012e7858ef71b223c2435784430cc20504315909304e5000614c82b3016e010c0068003055600040258ef11e0202463569266809702dc7c487af1032111457a80210096197c04886ad0c4a2e8477a4091950a024454885c509ae3d040268bfa809702dc91f8a8f0d5a17c45398ef48003) (ReplayFast.packedGroup 6 0x2960078129031e189a027c001009e003c082404f834a07ac02684270002029405c8157009e049c3c040b9829202e2052c1eb039a00c405280d4834b045c3998129203207ac19d853b0349084e08b833b0d8508362748eb0840f412c32685dc83a318fc48c9373133e18c204fc5a92475019604f92f303fe469c43c823503a24a22021c04300c9081602182c08177010c05d41d78086075a053c043014d071602181c4831b010c0c640ad808602b20b2c04302c901b6021806c81d7010c07541fd80860e220f9c043052905be021816e83c7010c68941df80861f620ecc0430e59063e021818e83ab010c1fb41d380860aa20e8c04314e907060218c968373010c2bf41b5808615f20d6c0431125064602181908353010c420419d8086360a0ccc0431bdd064e0218b048313010c571418780860e1a0bcc043126505d6021883882e3010c376416d808612320b4c0430e75001e021800682cf010c1ff416380860fe20a8c04307b9052e02183b4827b010c1b0413b80860d1a099c043067d04c602182c4824b010c10240f5808603d2090c04303a9045602181d08213010c08441038086040a03dc04300f501e60218078821b45d4202924e821705a435b4105822e189a049c093161e280458584bf160d03f608b937e81f303e40428001013a03f432990fd051a0a9c961868081fb0134000919d11a903e6000919d009a2482073cc9103f1038e02183e90115036631c8526818f19045c540b9808607ac34240a181c6028402689e31131028600e81050172197c06380d901420c9c07340d98002038c063938506622262050c0d9045e02841e781050002038c05c865f018e03e419b891d1fde11fc13d81af112d03e608280b90cbe039e84580b90cbe038c08282791fdd036605083cf003a041400080e3018e42cc1f6809f24aa23ac085833d0172197c49080e3020a268c07c80e68143000406380fd01420cbc4be40a1803a000405080e30172197c2b480d881fb038c44c82c901fa0914085c0b90cbe038c44c80a1003a00040638ce920e606d207ec0e31132093416440a1803a000407180c7063a028407e88990216453c45b40fd818e0c74000897d02e2091407e40a1803a028207ec31d003a041400080c704a608d407e810b863a031c04f860f24aa0682050c31d020a000407180c707ce0fc405090b30c1e495411a81a0820b00040718365174d03e607c80db211503f607180b91f9209ec88a40e381c600049b840e3813a038a07bc56f0851036e25f93d88173036c44280f7190202e207cca6304f22bc2066c65122e902e605c80cd013a226c13b8a6100020cda05cc0c701f22bcc063889b04f609dc5778a61125e1cc4524832721ee2bac4f98a37132e077c38880fd079e02e48758fa681fb265c51b85ad15e503e604e8aef04f206bc53040e78f16265206dc09d018e2a3413c80da81cb091486740db835e291a06cc24303690336577827904f629847ff889a818f0334063809d26d624bc44b826d13b503369b58c81019a11fc9b580c714920274462826d10a50336063809d113609b44ee40c7a6d6031c64089e3125e3fba063c26f26d632044f1892f180101ce2cd872900762daa02cc00100b2459c06c801d009a01cc1438cff01f901ce02c80d900e60074026828719fd01ce06c801d00b2459c02683eb00b2036400e8f830de6099a02cc059056e000402c80e5053e033202cc00100b21d2c06c801d095e039403980db01ce46c434088ab020a03e40634105809a220c8af40e7800201643a580d9003a46c4072807301b61a0445580e7003a0134149928b05ce45fc0188bd480b3036400e80012362039406d86811156016415280e79ac2249c93d8e5c80b3010c06d80e5000222ac34080e701b2007402691b100e603344ce828b05220a4c02c8453020a0c3c11d81d503ee0fc2082c04d24360fc4236841c81cf010c06c801d009a4a2c07280730002039c576828707d60fc47a7840703ee01e407c817712d21f1207cc1170d85039e06c801d009a4a2c00091b1095e01cc576828707d60fc47a7840703ee0684073825300ce1b0a073d20111d1039606c801d00020af415c89e301ce0394257869301b21b0c00e40e581ca036400e8001054e35844f182bd00e6190c31f80d9003a0134945828705ce1a6c01880f9101611b407e83f117a903f606c801d009a0fbc7a0874a81f3036c21740e781ce0364072801d009a1be437d869f0a4e4a2c2a940e781b2007415382b9193e3d3c15e800113c21ada072c0d9003a00041538d6113c60af403980db0c2618dc31d842f0d3501ce00080e504a201cc59180d9003a46cc8718a4924f6036c72e88ab124d01ce06c801d009a039412880012366438c03380db02720a9c608807301ce384c74b8a4f1cfd039e06c801d149249ea072c0d9003a292400080db01ca358403980e7019a0ae425780f900d649ec60886b91b5a18dc97d40f99d6637447098e970a5a05fc07088fc819b036c06c801d0272033475b8e13240e3a5a073c01d1ac2292415e88ab0d02046c02c40738002036c20f80e7057a297415e80d9003a1a0406d88ab14920adc08b84af00e6031c0ba84e681cf036c07c80e70c2610ba07cc0db019a22a2073c41f01b2036c00e804d251626741df899b0b3e4bec4d8864f0c890396153800101b6))))) (q (q (q (ReplayFast.packedGroup 6 0x60613181b509e62b0c119845082d74cfc1318229044a0fac1db816b04162a120b5c181267e200c52380a1036a13c49998adb02d608d44c7420b89de0434544418184c608a499f8225005213cc132825d0af2061c0c08d1f034a33841db87cd2442082c5494181a67e00a411282290af2061c85e8263012213bc2788181131a2644086898e84bb098c048801f09de13b46918d2d04ba1ba4813426584c608a4112802909de13b40b88d2304ba09920c2c52d0122007c0c2836a84c706d41344229836a08a41318269887610cc5ec42638122098c61787b50f52007c1b44263845206d404884ef09da33dc5e482630302099626287f10f5e1e9a114d33f2662133426584ad036a02441328c2f01421ed43d49245045210ec5d542298122028499f8225003e00a431186eb0dca13cc1148ac315aa17641ef8ad084cb4cfc99884cb04c62a1212ac2551599098e0da843b17910986223849708ba0d7c03d4235812205cc375818102fe338411a90c484bb06d40488be50302348a086c20b0de2043212bc46310f611920c3c6c50bda1682003c007030d08d6048801f046905c62f58170821b1bbc08641f18bde040c0d3c1310acd05ae267816b03e2069a12ac4ef0a1d01b603683d91769090621b805482e315e4514922f0d761b1409892c9264227ec1dc817083df30240c78b5c839b144c1e187da836b0af401440e98c1a03a420141a5830a2ffa094c577020502460508b7480ab13c42768141203a063a014c1cd0052015400d81ef034a019c0148055003604a412b809102522f640da8be480ab04a421c8054838b00cc018830c80ab01540d28029038a2d5c120806717b1090604880291a4608940948021045233dc0348a3d19c2065c601802f0e721ea47c441c5812204a412a8021036a2d8c12081c484ab069402a809104aa019c5f24255825214cc26187f10f5e0d9a10cc06717bd015609481a50052089402a8091172e2e34594843f09861fb439c87b507222e1c97f8b6f005e2e0c10c898b172506960d2825d04aa089212ec05507422ca20d2c029034a09720dac533036906960948439003604a427884ed181a06943d787df0fe2120432f84c31972347a12ec091025209740a2800119650956064826083df04a4299805501222e5c5c681b588f2130a05dcb2d17920e4c0c74029817607bc09484f109da10e4014804d036a449412a8b53262e1f4c3ee84810cca0ac45a042558036097498c8145056232820dac04d04ca04a411d81b5169e095c5e4423b8036008459641b5813a04a421c84f109da069498c8b210f5e1f7c240866504aa095c11d8bd3176e06d45fc4029817607bc131826500522d3c9b28255965a04a421c8021034a2d7411284f109da3e2498c87a90f5e2d4c39c87df092a12047ee865f076e2d2c0179075166500a611281290036303412b87a926321ce40c7825504d22f240148bd284d34d9434e4265825210e404882610036095c11493190f85098e09480bb02720974130c0a11671097621c84f109da343c606425599b24d945e1421789e613c427684830fb61f7c39c87af042d08c60358bc2838b01ac67540bb844a07bc06480bb033e073c80840bb838a04a421c809117ca02ec5e483910f7e24f205dc129087208940f780c900d24c9451e80bb1786114c5e9860704c107160948439044a07bc06484f109da3e243d787df038a120a0f7c22500aa02440948b9703de2da4010844504522e1c0d28b930462125426992691fea095c12a8b2884af111427884ed181a0504687425580aa13bc1d0800125fe00742e48b6f04d2284410189ce846301540948b6900424c645c4422999ca0e420f7c05503de2e2402a8229056e2dfa114c129085a4c5c3e8882700aa02445cb852f12ad07be22482b7025201540488b9716fe1ab427784ed039a2b3456a9119159d071609c81c480ab07bc09480911a2214bc27884ed003e10e41b787af0fbe08a42408cc30cca015464e82b1179908a621c84f109da120433282ab193907be0948229003e4c4c11881cd025208a429781ef04aa097412b8bc908922a1212ec01f0a5e0dbc3d787f109861f7c5ec84f109da0ac46538665090109560948229039a007c297836f0f5e1fc426187df0f521ce412a81290452073429781ef04ae0284624425789de1254544425589e213b412a930f16ad095603583a125fe33840178c02849713bc27884ed15b21014570423181423152017c4f309e200ba114c091025214cc00f8439045207bc6968d01048233ac11893191a3109060488129087213c42768b210f521ebc39c87df031e120c5b1823f82720072118c4f309de15141db8231070508ee27884ed17be4d149874235830a3fe2119c4f309de13c45628231958e1014561422988720692112c0a1189d086627884ed0cc2120444a8a1c842f198c1bb41a589e213b40d241ef985e1efc5fb4091814202420e6c43902510246128812901222dd20c2cfa1181102461278c3f09de13b40488c5b0d5e061421a84c70fe21ebc39b4091989e13c4276801f0872024463181a58c022c820c7c4f309e20f6a094c0a118d9049e9768d150c8a30540b24105809a00744de40d584a23b6205cc04d013a27bc026809d05d20b7c46e404f8002013a052c72f0be5013e0f59307009e02940d281eb0172055c09381ef0029) (ReplayFast.packedGroup 6 0x1c8c08a8165000e416c2a289d7155901b604e828700d901be01d92a3022e043c03981c900dd01ce0878117007612d4951806f2266046c093406f8e460274156807b0d2a00b40a68aed02ee075a036c2bf0392305c49b908880ab1c9478d402582621592002c0050049014e00285c6809300143b84043808600040674043868207ac08b906b00dd00be12f81688057128419a40298a922aec4c184c11541005601d87e9002a01cc39486770c6e0b8200ac09d0b36028c1ac40078276149a002c06d002a03fc01781590876008401482b9000a2d0459c8b4702860d5447a800716a62e748f58768800f00bc00a843b005213bc276844716ae09cc0c187590fde1312002c0150876008400384f109da050424187df0f5e0db4298800504a2319a002c02b000900be0358005800a005421d8021005213c427682b9056632ec64a814309061f843ef875f0f5e09cc813836d19c2339c298807e8057001c01482b900564dac12281fe805700540a0804501fe13c42769005155624340fa91b4802b005401580070052112c309904900ce03c402688fb0316065468591ad026a01e2015c015000a001c0148bcd178600ac06580c301ea00bc021841f04d2202c9ab849908be0622021c4ef09e213b45558ab3080a2a82017c0070186032c06484f309de13c41168a95152e0214202812515261264134402b805e00145e18bcd002a001c01484f309de13b4024934700562a6455983b7080a2a845f082690f4a010a015c02f165a014c02a9347000a2f0c5e6801509e613bc0158a97080a2a4c13485050a0605b2015c00517862f341db83df179200ac5f293770f7e0e42024c02f00a6015401480150c2619bc048804921ca4e5c0fb91b5035902460028bc3179a00a427984ef09e213b45558a9915660ef40538174809300bc0298055005219d40028bc3179a00542788091150e00bc0298055005219d40028bc3179a005427984ef00922a5c2028a9304d214140b64049805e2cb40298055000a2f0c5e6802909de0ef40ba80a70092222a053c015080a125c1348a84812300a427984ef09e2242c4848905080a379c1de890704c209a202acbdf165a13c42768159176e05143348909121a489c4884053805e2cb40028bc3179a00a400a84f309de13b42a292cb00aa02445db8145121624344828699077a0f7c0818052812300145e18545005219dc2b34055800a2f0c014815902aa19dc0fa805320ea2eac23b936a805f00149458bc2802b06d400a8005046100560da8bd3084600145e184f109da08ec0178bdf002a151405a8480805f06d4596823b17a6108c0178055028a2eda02ac02910861ea43e880e9053a2ec2029c5450ac101460e28050805f13c427684230906005627784f10fb61f7c3e887af07f6145c1b640058052001400a8053057a2f4a00ac02f012200a400a8d0d16a2014c1158bcd056a327200ac015012200bc053852d17be01545ae40a7802a029c0868091047600bc0f787390f520db421d80ba814f024411d802f03de1ce43d480a70a5a09a41b640a7812200bc053410d812208ec01781ef0e721ea4014841f088e0db429680a797be2d741208d1e802b02440148613000e112c82480a711f60ad40c5810d1ea6062400a410d9262001a00ac0f102d600540168380814f0dc401486130896412489b86f9009a2d7c0488007022e0ad49928043202612a2048c02f000e02440298d0d01920862048c053005213c42768c090f761f7c0488bcd056a32743348221090e0ec45fe4091800e0324029806d01222edc1138baa80db0acc0144053805e00a427984f109da10ec0d282b3195a050c24181cd042d00be014805300da184c0178d110076043460380a6821b483c08640a7814e1aec081402f805201b4309802f0076301c08685210a86483c0c386bb00f5043660385610252149a017c053005e001c04e80c918ce2d8c10d92c3181500be02984f109da04345b18197181600bc3dd87df01222f9421d823f09050436029809117ca015621d80548123019c003406d80a600140488d1880a715540028053021a341a029c1730742001c014861302e201b4678932500a6460c1254053800e0e84992805300d20dc401486450cda4d6c8d1932a82e705c45a88531031e1ce43d48fe282e3155408640bb800e00a410280bb224a067c021416b81e2070c045410d800e01dc0b986eb09e606c40db86e109da2a2c54180a107be0f8454688850eaa177a048c251000d01b627984f10a620e441c987b506ee1ea46cd400589e613bc278842300da0ff41fd800502e101b627984f10fa61f5c3db87af06ea0ddc2898662800f01b4003816b0122007c27984ef09e2108c08683fd07f605c6004851726ea0dda086c00702d601b42118091003e13cc27887d30fae1edc3d7921706e901b60038029044a08a4086933f0a0a05c40da806d17a5001e1128229021a4cfc2828503076e12747e7800682e312547fa81f282d706d45e1806d88764cfc08684ef04aa4cfc0868229005213c426584cd092a01b454e407f80fe33aa086d331036a05ac1318229044a0244014810d17be05c45f2853120361ea439c81811786085c0c78139003a2cb20c0c229044a0edc0c0410d836a05ac1318229267e089427984f1030a2a145e1810d076e2a520b5d33f044a06041ef83e102d5)) (q (ReplayFast.packedGroup 6 0x9601a83a1014e00d482583a100ae2bb414382fd004a046c063864108a619fc9dc808d21f62cdc40340258742015c17e803520960a1c04b80250c7e487c96189ab05ee4e7c20c80b514061d040608b3d0742015c0488aed057201bc12980810266447c0fb86a109c6024c31689511cc903061d080570122009457682b900de393c12980810266447c0fb86a109c502d615e80978742015c17e8035050a008a01ac3a100ae0bf401d80350742015c5768287012202d40358197053e0ae419d831701a207449cf8a49048604cc03a9373171609fc0fb85871842023427489cb10c611a42538b91012e024c1018ee51d3e24fc70d40b5806a0e8402b809100760a1c0cb831701a2455417b8297057e06e412940358742015c1438a13029a0524173928b258e00d405a82072386106415b82ff150a31bc78e40b585ce0e8402b814d024200ec509855f0e5219b418b8525037206a41f985b9031a03f2053c72b07e101ce2db85b30b6a2c545894045808a4e3202ed19f0e4218fc19e86f90a86249201bc03700e5012e0cb8058805f017476d802f054e3a72017c04b005e0e2c70c405d805e38640008ead0286199421e8533240e4f1c91f8e9d053e3af4356817f01aa3752017c0a71db20af476d852f005e36048f48c0d0f5e20641588ead0cca471c02e402f857a0ac41d08edb1d5a019c15286651baa00bc74e40a78182029c06082b11d5a360401d92c30169030612882bd1db60a9474e86051dae19846ea91e9075101968f891dc80bb0a9474e404b80023ab201fc03f009a019432c859d0096135c0ec925c809700fc02680650cb216740ec91fc807f00fc032865901821b2c02e804b1e82248c4408eac80970174032865901821b2c26b8899019100fe03286d10cb2030436086cb07e20fac0258969200e00fc06180c99d6e22ac21c8aa481870f8c9b540c18da21b2c360906880cb1b2436081310076159201fc59d0b3e1b24360803f07e20f9c02683bd033247f201fc6c10da21b2c3648163124a135c28280650caa2fd401f40658a0a136c2cf86c90d8205440ea83bd00ca0faa01fc03f0caa056c92e40b7809a240a01ec03d059a4b0c03cc0ad21bd01c67e88071074606ac9aa8078808b28940978980806300c43948045007618dc351404580621ca40008b8b049100c606180c90e8202dc53d80010b92013490f8555008a0b5c7a0803102360af48f480c08063032453d804d243e3d0416b80450e8202dc00085c90aaa00c43208a05018100c60648741050a00040538030818703243a08a7b016e00040268f41018502de026921f00020ce405b82d702a5032605085650a8a487c142800101920b2499680f9048a3f4c1d640c9803a0004640929f1991030e7568d81016b087c730406f84ce103c03790ae815b16dc16b821d00eb000403a855f015a194c2ee81c1216a3d6c153811e815b01d42af85b7143207049b98239127501d639490a30b6e166c04e872900ea0d62046cc210831020e0508e12805f1814041402785ba00640138c11004e0b74046402785ba4e0c490401985ba1294064801d05ba00b42a38043015a00640138209016a08dc01740b58e520cd432985471ed6047c16780b51909009e32980c3004d006605682dd003a00b46d0828f0031032600e82dd005a010c0de80ad142e030c6d08615040d030e32987290a8e0cd41678699190a05bc05ac011159102b639480ad05ba007401685470422349453b82390676074c29340ad803a0b740169075003a0b7401685470e52403c08e8113212202b41088d2525c6164c53b88d703be070411c8527027a22ba056c01d05ba00b43298113165e0a94013405f8d7a1b1c03d4049a2920122018c3a1003a172417380310cbe2e2c96b831704ce46bc05b83a107e2007409c8f4123d23b6c7308ed91e6618cc1b387af0f5a20643ef88110c56122402f86ab2195029e00e800100761594290856903a21682048c1bb10390206000821280df00049ed803501de3daa025c99907e100e610a80588067303c019806e802b0f9c02b8aed009e022a008c00100220054394809d1a7230442f3803908fa0c5c0688081005a012c0e78536810302040d48581077641843298f6b19d902061e68f3f183d00e6000801518220f9c2f381371a7200e43948091038207c434c80a7010e42f402780ad0096020450c40a787ce179c04e8c0f09ce3ea4213802d037e3dac86f4091813a1ca48d780911fba379c99240398002004404e8641014e179c01c83e7235646bc99280908073027423e8039009604640454039813a11f43ba86410e52066c33f93730072194c0bc40a7802a1ffa051c44f027a152a048c015048a175a040c209010101063298cec80230274033809d00822f44008801506761ffc8e680a726b203ec06b404180821ca405a80a3012219ec15792128123010439480b5231a3ea400080908147010439480b5231a030c28c8fa90122028c0a5867701ad030e3948041231a00542f94041806e010405dc0010059029e39480a70cee19b40358da1012102d637c865103f9029e09d86130b6a4a22051c65305ea0246394802d0cfe059c1b9407fa11e1b4a039c031079901460e78051202101be018819080db07dc27d4007807601bc0ac806d000e44cc32184b5024d001e0378159007601b432184b52546) (ReplayFast.packedGroup 6 0x102008c2f1148e000400c80c700222a2c1ef807e802300441a9865f18ba028406580571991004602a801906a6031c0658011111e223405f802b07be0b6458d8889017e21448d58471110d004600880b501ca240c050805a8023015400c80a1018e032c008805700f6016c488407b80aa0d4c06380cb0055016e17490a080571ca402b80a100561a0c2ee855f0bce02b428c82bd23b22c74140805a802301ec00887290d06009407b40bf802a01b203dc12b00f62ae202ac019018e01541ef8a8a816b04ac07a405580aa01fe095801f00f707dc00a815a80ab0d4c3298c5d0cba031c8fe83df00aa228c05080cb111e2b0483180bf15350156329865d23fa1c0437c802724ba135c02a906f020646ca00cc0c709fa006403f802b00f647f432e80b480f701fc09580f500f502d6063801900fe00ac06780b480ff006406380ef003201fc02182f3016b07a438f80a101860d6c3d187fb003213f48fe8be1116a468407d8a8880ff02840618343095a00640139133055e41ba03dc0a101860d0c00c84fd018e00ac03d865d249901ee01584ad0e46009c87190f520a201fc03d8695016a24e458b40c380320d4c06382dd18ba00ae015907a8033030c00c812b01b60b7407ac0e52235036e00c84fd01b64934061801902564ed40358b1a803313f45fd80c30ca603d416e8019242503d654880a1068612c454480a115220d0c25d84fd150a443c23a40c389fa0d4c06140db818e004454884fd06a602841a184ad01ea036c06140f78bba0af40ac40f581420d741a140ef804e00ac20640939e82024a075c04507e103a61d08045049a034a02dc10d1165001602d8531000a068a073c0a11d85039610989d0803f039c1f380c6802b005404e93a500ad005600f83df06ca027400a80e5004a3172072c01f06ca009c8d9921318b9007e1ef8027013a1714072801515da009497683a501423ad46e88eab003e03da072c72f004e17cc64680588077094c013c03b0212009a06dc1170801009e12780db01ca009c0008c250b3e028401785eb10de0c446bf40e584a2091c127859f018e000461285eb01423acc7538e811ba214b402d8a91148e0c940d140db818e065c2f5805881970114063c0a1005d031602282c8817302846be8eb514be3a02053c32d0735026600d836c80bb240c080897a808b011402e863f0c860264062405d80020174026809917f5017602280f500ba2d64022c045013206bc08283cf01850116072810501320f3c026809d008a1c6c05c80c7023a22ec06d8279014e4e043d0881f01d611fc07485db01961aac46740eb813227ca06dc71b01320f3c02688bb142a14043fc881f079e0134077847f14c1031e05c804501ca04141e7804d05ba46740758a15009a0f3c08280e5008a02e416e919d01d6026445d871b0a021fe440f80ef0ae60bbc4648a8104de031c0e3832901b503be46180cb11fd03ae13c82eb05d22e7c2e190ca81b716ac181871b079e140485b87f504423f643f1817d216209640d9822f107a486c86b8a5a818f2e043fb882b0eca12fc19181ed0d16057c8b7907f203e162c41d802112f102e60828c05079e02640614045818e30141d0804d013a03ac0228681057a4dac58e890e808b0274961809d01d603940638c05020a0e841e785650a8a011405c80da81d7031c16e8c0501ca04141e780db813a2afc07580db12f503ae04e8a5081cb026454540c7813203ba04fd0170625026600080e5013e24bc1f083a1079e013404e936b120627245418a47151a02640f080eb253e031c2aa855917461e7c3d1879b244e1d843e58fd9150e0ecc858825b024608041118061069228840a3817b0345047e090892081d74dac026809d120627245238a8d0b5648ea072c09f03f60e848cc409f800203ac497811f013e15549b58fa501c903ae02683a1125e047c04f8555024235f439582231cba40847d28b0301d609145078cec813f028449783e1079e013404e89031506291c04f8a8c82432c0c46a411f925e028404e8569009a24845d18eb2823b00048ce411995ae1f247fe41158342005a086c10d1225044e19a8a7682071c8c08186bf034d040e5578102805717ac2f38723002200ac03a819d004a40ec016410f85fa07445ac403380660b9a086c8f106162392084c3cf01370004025810f149217d42cd802d022617e404d8c3907960424086936a822700b46d090511a49043e91c80012426000400e85f5013a09441278c2512421bf2086c2471ed5042639780e7005d03265fa90130325026e68b8f4b0f1e411a037c3a100de015a028c3a100ae026c08480c9074201440fb80910265032600e804f019104261d08057013601be037856881371dbc04d8109005e0e841738865243e1c32084c3a11e8103fe199900681f707742598c9281eb1934291867d02120cf48b5882081e3294c1928986815f345c05740ef809a02747f7407f8b661bec3918379054601fa074c2eb0ab64e6c1ad86e70cd501b68098c3900d9009e16e802701c7045c11e40d5a5da41d493d884b12410346012856881971c544d240c98742038a019c3a10065031e38e832a818702841cf40c1894a15a205ac4fd0fc9014e2e68052814f0d4c1724097a522000419e89f10c7e1c842ce81e50045024e1f8802e811b0fbc7a0802e80f301e4016406f94f6))) (q (q (ReplayFast.packedGroup 6 0x2c26680151ca20df419e80d6802b00c4542400b806e004c017800b0a0a00c426d8015251a017c0888157006500de009802f001618fc07f850500620054946805f0222055c92e80830cba20da009c001067a004c36d82bd0e4a416c19e9007002644b401884db00660452009c33d004600c401787250b3a00dc01c8079074e004c8a5905b04ae497201cc03b005e005401c903f06fe00c4392833d0046416c92e403b805e005401c885f0e4a21541e64039867a1674392852301b22d9a01bc725067a008c4b48695034e186c02c40318c8600bc00a84d70e4a0cf44b48b6717de311428680a3037a03ca017c883263e135c04b402d827e0202015cd5704563872007c00f0061009e0078a8c8043003c04f401f801e28ea00ec00f2585006e00781608033003c5d14017801e0a1200ac00f0089003600780ea8017003c022804300ba1b3c365800b0a421fac129800d0d7a1adc17d400b80861b1c04a813b0d9e1b2c29390610015003636380950276017c35e86cf0d96072c32180d920c2010c00684cd0a0a0054005c39d0015005603282d100e1003600783990081002e02682528013003c2b440038142007400482510022005420f824500ce000c03e86ad1bfa15c4005801b000e355a001c01d001209440088015083e0914126800d00063a342b880210812002c0078021083e40543d688110f521ed47b085311d1a15c400b8ed100c22cec1ca897b0756136402a81f9005d005e2568077071a01a424d805d2302136400c832100020cc4523400b8a62002a001c245002a094400e8009001a004435684f7001e15ac2b8856f1d0a01a41d384cb00050036033845480173e5c80a400984a2004400a8245049a019c00b8ec71d0615c400f80e7001203b427b4009801e00047538e8300ce005c20f8051095a30ec03b802b027e14bc04c800d01021ea4005800901ba037c7b08b35075e023c0ed8048803f1554126891704a2004461d8ec700ce005c00a841f247e187c01086a90a3617fc15d805300021e6c014868100964abc3b78a60803b009c00a82a7056609141288067009a015c02e80630142003c00e89cd2316014401c401d803a007a013c2b300ce021c0508007010a007e58e8902802b02840078015000500665198037023202f451890b3136500565428019049a401403380150002047c5f64015801e0054033800125862fb415380aa8033005400380670566056200aca8500ce02844ce40118022001c6c34011802a3b9c008822b1d6900461588010802b003c0008eb52586087c73440118002001c0ac8e1f1b0e3ad409f8902801f0004003802d002a003c00f83c900220062007c00706ca009c00781588033005400c83c7003e0d9400393a5004f4a7c03780348033001c01640158032000400a80ad004e02bc008903a804f001c05d4019800200540038027005a00ec027801901424b445458a8f08e604b2008c3cf002100ee00a83b7013500560008f730076001c0168073002a0adc2a38a771fa2007c397895f0226030200ac015003d00ee7b9803d0075013e016801918b900f601e831b009a00f400080e4807b00043594035814235f2012c001001f046c0038b77001e4c14237400f83ee001c027811b001e01b40ad80250e5e00b401e8089041d0096003811b16ee022c003811b03ee21f415e802500da2ddc01a881b091e48b493d8f1d150900d60228035000e046c0fb887d009e003c5bb84e700fe411c02c407f80da0c6403f8058806b001c08d81f710fa0af42b4802596ee07dc027872b14f600d45c58025008a0c6408784e6811729ec2374035819215142a68682801f003c98d81f710f9008e011800116b1008e31f8721096e0a140008022805300a457c4027804e00d2044c027214500fe000803e80f3009c03c40718af201c2006c4450019021608b82d4810311149e34031a58600c203fc5c1247901ee01380a1000501e61db80448007000c0494075800602ca033c00300cd01be00192de80d7000c831405d80064c9202bc003181d01560018cfc809b000c045404b8006223a022c00307d5010600183ec806f000c43940358b6a141a001c001000500a6073822b0055000e8ce80350196013404e8a8d0142031403b808912f6291c45d871d005202a41ad87a30ed6057454584ff0d1a000c5158643014e2fea014c035018a0224523804d12f602dc042807701420ba40148a9117f611d425c8f53019a2a22014c0c50112028401a8029041900d61d0804501a60944044824501f20284074900707423a9c41f80b8806701745424025804e314403a80271a7200b40f180792076194c2c74015804e0292003c01d002a065c019800114d246c40258081004a15a40038f7726d600d2012c2e7032e0e840188c0f004900d600a800101220e84025813303ee0a1c57682e700d600cc8d881390ad24bb468a80271b4213ac01a82a70c8a107c06a80831d6a3a5c0709292806b2ab46108037003d00ce019819713da0ae43408031049a0092019c0010142065c14f8d61057200544ce80590ad200cc3b78243049e17145c8927b1d02102475a4015802a0e8494580a100ce012c020921f01a213d40464015829e0e84576928b0236019c00a804b006a4bb42758aac8083284c00a83a100ce065c0378058805702846bf40198e52009c90990212146) (ReplayFast.packedGroup 3 0x1ebc3d6881910221ab494386288033008c75b4017800a02840068009000e000c00080171c3a039c7748eb31bb23614299817f0059005e0008007014200340ac8b1d003d001615b80a1049e0034004831d00220064002400d801a0af400680170002001c0ac801d0142320432082a7150a008446a8bec802f001c9a18007001a18fc54880a119020ae40008a470052408458e832104ea042c472400f8056020a006c0010d02005c00792d7235e0032011c22b1b110016001800718be039c1218dd91c3a36140028e8a802b46e47f18d3e80270b7410989208017002c00986d1007e079c01180251241002e00080310026)) (q (ReplayFast.packedGroup 2 0x8ac00880131a7d00560008007000a00340048028802705fc00d4011801a0cc4009400b81420034004801700020164455800b032e012c7748eb31b0a0a9402380b1020d002e00280270142003400480591156065c02580290ab2000c00c801100f6079c0058a471522016c07880fd003d00460508011002a) (q (ReplayFast.packedGroup 1 0x36146ec8e1d1d6605fc0088075130e278c952400f804e0014005800d0012001c00182bd000200542ad800f002600d46e8806b02fe038c00d4013801a) (ReplayFast.packedGroup 0 0x50800b001a0024002800f01ce001c00182bd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30643 : (runProg 6 (evenMask 217) (s30643,get4 s30643 0) p30643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h44 h82 h86 h88 h90 h100 h102 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u20 := (R (R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100) u102 102)
  have good : Claims4 f s30643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R Z5599 u38 38) u102 102),Z917,Z917⟩,⟨(R Z2108 u33 33),Z6272,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2917 49),Z7071,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4857,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6436,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3121 u108 108),(R Z7399 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z472,Z5011,Z472,Z472⟩,⟨(R Z1445 u84 84),Z5833,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2478,Z6623,Z2478,Z2478⟩,⟨(R u127 Z3257 127),Z7615,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,(R (R Z5151 u36 36) u100 100),Z689,Z689⟩,⟨Z1809,Z6060,Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z6799 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3830,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u20 Z979 20),Z5656,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u44 Z2137 44),Z6320,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2961,(R Z7094 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4886,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1320 90),(R (R Z5770 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2339,Z6471,Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7498 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5027 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,Z5890,Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6692,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7683,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,Z5174,Z716,Z716⟩,⟨(R (R Z1918 u97 97) u102 102),Z6106,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6835,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1075 u81 81),Z5704,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u34 Z2154 34),(R Z6360 u88 88),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u90 Z3007 90),Z7125,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z380,Z4953,Z380,Z380⟩,⟨Z1341,(R (R Z5788 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2367,Z6505,Z2367,Z2367⟩,⟨Z3211,(R Z7518 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z580 44),Z5051,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u86 Z1546 86),Z5983,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),Z6718,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3327⟩,⟨⟨(R u79 Z745 79),Z5458,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,Z6128,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6895,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4804 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z5723 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2235,(R Z6390 u88 88),Z2235,Z2235⟩,⟨(R u44 Z3085 44),(R Z7313 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4990,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5807 u38 38) u102 102),Z1401,Z1401⟩,⟨(R Z2396 u102 102),Z6587,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7561 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5128 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,Z6022,Z1655,Z1655⟩,⟨(R (R Z2694 u100 100) u114 114),Z6744,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3434⟩,⟨⟨(R u15 Z764 15),Z5486,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2065,Z6160,Z2065,Z2065⟩,⟨Z2885,Z6968,Z2885,Z2885⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z5607,Z960,Z960⟩,⟨Z2113,Z6286,Z2113,Z2113⟩,⟨(R u49 Z2929 49),Z7076,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4862 u36 36) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6444,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3127 63),(R Z7407 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5015 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1465,Z5845,Z1465,Z1465⟩,⟨(R Z2501 u108 108),Z6632,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3261 127),Z7628,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R (R Z5156 u36 36) u100 100),Z695,Z695⟩,⟨(R (R Z1815 u97 97) u100 100),Z6079,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2753,(R Z6805 u88 88),Z2753,Z2753⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3845,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z989 20),Z5662,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u34 Z2141 34),Z6340,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z2987 u26 26),Z7101,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4901,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2345,Z6480,Z2345,Z2345⟩,⟨Z3188,(R Z7503 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z543 79),Z5034,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5955,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2542 49),Z6700,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),Z7698,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z720,Z5189,Z720,Z720⟩,⟨(R Z1923 u97 97),(R Z6114 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2814 63),Z6862,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3886,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u86 Z1111 86),(R (R Z5709 u36 36) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2169,(R Z6371 u88 88),Z2169,Z2169⟩,⟨(R u63 Z3036 63),Z7154,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z392,Z4962,Z392,Z392⟩,⟨Z1369,(R (R Z5795 u38 38) u102 102),Z1369,Z1369⟩,⟨(R Z2374 u38 38),Z6518,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3217,(R Z7532 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z593,Z5056,Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5988,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6724,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3375⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2027,Z6139,Z2027,Z2027⟩,⟨Z2862,Z6900,Z2862,Z2862⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z5735,Z1181,Z1181⟩,⟨(R Z2240 u108 108),(R Z6396 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3091 44),(R Z7318 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4995,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1411 20),(R (R Z5811 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2400 u102 102),Z6592,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3242 63),(R Z7565 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5136,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6031,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z6765 u88 88),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3455⟩,⟨⟨(R u15 Z768 15),Z5496,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6168,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2896,Z6979,Z2896,Z2896⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5612 u36 36) u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2121,Z6292,Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R Z7082 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4867 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,Z6452,Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z7420,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z489,(R (R Z5019 u36 36) u100 100),Z489,Z489⟩,⟨Z1491,Z5853,Z1491,Z1491⟩,⟨(R Z2505 u108 108),Z6647,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3267 63),Z7639,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z705,(R (R Z5160 u38 38) u102 102),Z705,Z705⟩,⟨(R (R Z1892 u33 33) u38 38),Z6090,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6816,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5672 u38 38) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2146,Z6348,Z2146,Z2146⟩,⟨(R Z2991 u26 26),Z7107,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z354,Z4910,Z354,Z354⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5778 u36 36) u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2351,Z6486,Z2351,Z2351⟩,⟨Z3197,(R Z7508 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),Z5040,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1538 90),Z5966,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6706,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3299 127),Z7831,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5444 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1983,Z6119,Z1983,Z1983⟩,⟨(R u127 Z2834 127),Z6882,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4741 u36 36) u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5714 u36 36) u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6376 u88 88),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3050 127),Z7162,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z401,Z4979,Z401,Z401⟩,⟨Z1387,(R (R Z5799 u38 38) u102 102),Z1387,Z1387⟩,⟨Z2380,Z6526,Z2380,Z2380⟩,⟨Z3223,(R Z7545 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z608,Z5095,Z608,Z608⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6003,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6729,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩,⟨⟨(R u79 Z753 79),(R (R Z5469 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2038,Z6146,Z2038,Z2038⟩,⟨Z2872,(R Z6947 u88 88),Z2872,Z2872⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4839 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1190,Z5740,Z1190,Z1190⟩,⟨(R u44 Z2246 44),Z6402,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3106,Z7332,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5002 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1421 90),(R (R Z5815 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6603,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z7581,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5141,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6780,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3462⟩,⟨⟨(R u79 Z788 79),Z5504,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6242,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2906,(R Z7054 u88 88),Z2906,Z2906⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z975 20),Z5630,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z2133 u97 97),Z6302,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2953 113),(R Z7088 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4873 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5764 u36 36) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2328,Z6462,Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z7490 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z498,(R (R Z5023 u38 38) u102 102),Z498,Z498⟩,⟨Z1497,Z5865,Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6667,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z7670,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z710,(R (R Z5164 u38 38) u102 102),Z710,Z710⟩,⟨Z1911,Z6096,Z1911,Z1911⟩,⟨Z2781,Z6825,Z2781,Z2781⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1053 86),(R (R Z5679 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R Z6356 u88 88),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨(R u90 Z2998 90),Z7120,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z369,Z4916,Z369,Z369⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5784 u36 36) u100 100),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2358,Z6492,Z2358,Z2358⟩,⟨Z3201,(R Z7513 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z565,Z5045,Z565,Z565⟩,⟨Z1542,(R Z5975 u88 88),Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6712,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3318⟩,⟨⟨(R u15 Z741 15),Z5453,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2006,Z6124,Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z6888,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1151,(R (R Z5719 u38 38) u102 102),Z1151,Z1151⟩,⟨(R u44 Z2191 44),(R Z6386 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),Z7172,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4986,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1392,(R (R Z5803 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2387,Z6571,Z2387,Z2387⟩,⟨Z3227,(R Z7550 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5117 u36 36) u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1630,Z6016,Z1630,Z1630⟩,⟨(R u20 Z2660 20),Z6735,(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3415⟩,⟨⟨(R u15 Z759 15),(R (R Z5475 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6155,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2881,(R Z6956 u88 88),Z2881,Z2881⟩,Z3704⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4850 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u20 Z1200 20),Z5748,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u44 Z2254 44),Z6416,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3115,Z7341,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z450 65),Z5007,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1432 90),Z5824,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6616,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7587,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z5147,Z671,Z671⟩,⟨(R (R Z1788 u33 33) u36 36),Z6052,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2732 113),Z6792,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3517⟩,⟨⟨(R u79 Z792 79),(R (R Z5589 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2096,Z6250,Z2096,Z2096⟩,⟨(R Z2910 u88 88),Z7066,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),Z5601,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2109 u33 33),Z6279,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2920 49),Z7073,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,Z4858,Z275,Z275⟩,⟨Z1251,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),Z1251,Z1251⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6438,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R Z3122 u108 108),(R Z7400 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z481,(R (R (R (R Z5012 u36 36) u38 38) u100 100) u102 102),Z481,Z481⟩,⟨Z1447,Z5839,Z1447,Z1447⟩,⟨Z2494,Z6624,Z2494,Z2494⟩,⟨(R u127 Z3258 127),Z7616,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z690,(R (R Z5153 u36 36) u100 100),Z690,Z690⟩,⟨(R (R Z1812 u97 97) u100 100),Z6067,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2744 113),(R Z6802 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3551⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨(R u20 Z980 20),Z5659,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u44 (R u34 Z2138 34) 44),Z6328,(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨Z2965,Z7096,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4888,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1321 90),(R (R Z5771 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,⟨Z3175,(R Z7499 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5028 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z5918,Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6695,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7684,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z717,Z5177,Z717,Z717⟩,⟨(R (R Z1919 u97 97) u102 102),Z6108,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2806,Z6836,Z2806,Z2806⟩,Z3618⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5706,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2155,(R Z6366 u88 88),Z2155,Z2155⟩,⟨(R u90 Z3010 90),Z7126,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z383,Z4955,Z383,Z383⟩,⟨Z1343,(R (R Z5789 u38 38) u102 102),Z1343,Z1343⟩,⟨(R Z2369 u38 38),Z6507,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3212,(R Z7519 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u44 Z581 44),Z5052,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5984,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z6719,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3352⟩,⟨⟨(R u79 Z746 79),Z5460,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2022,Z6135,Z2022,Z2022⟩,⟨Z2855,Z6897,Z2855,Z2855⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4806,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R (R Z5724 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),(R Z6391 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R Z7314 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4991,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1402 20),(R (R Z5808 u38 38) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2397,Z6588,Z2397,Z2397⟩,⟨(R u63 Z3238 63),(R Z7562 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5131,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),Z6023,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6745,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3451⟩,⟨⟨(R u15 Z765 15),Z5491,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2066,Z6162,Z2066,Z2066⟩,⟨Z2886,Z6969,Z2886,Z2886⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),Z961,Z961⟩,⟨Z2115,Z6287,Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z7079,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z4863 u36 36) u100 100),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1262 90),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,Z6446,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z7408 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5016 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1470,Z5846,Z1470,Z1470⟩,⟨(R Z2502 u108 108),Z6640,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3263 127),Z7630,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,(R (R Z5157 u38 38) u102 102),Z702,Z702⟩,⟨(R Z1817 u97 97),Z6080,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2764,Z6807,Z2764,Z2764⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z990 20),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2142,Z6342,Z2142,Z2142⟩,⟨(R Z2988 u26 26),Z7104,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4902,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z5775 u36 36) u100 100),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2347,Z6482,Z2347,Z2347⟩,⟨Z3194,(R Z7504 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z544 79),Z5036,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1533 90),Z5958,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),Z6702,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),Z7714,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z721,Z5191,Z721,Z721⟩,⟨Z1977,(R Z6115 u88 88),Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6868,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4733,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 Z1112 86),(R (R Z5710 u36 36) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2172,(R Z6372 u88 88),Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z7155,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z394,Z4963,Z394,Z394⟩,⟨Z1370,(R (R Z5796 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2375,Z6520,Z2375,Z2375⟩,⟨Z3220,(R Z7536 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z599,Z5090,Z599,Z599⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5995,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6725,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3378⟩,⟨⟨(R u79 Z750 79),(R (R Z5466 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2028,Z6140,Z2028,Z2028⟩,⟨Z2865,(R Z6918 u88 88),Z2865,Z2865⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4812,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1187 20),Z5736,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2241,(R Z6398 u88 88),Z2241,Z2241⟩,⟨Z3093,(R Z7319 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4997,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1412 20),(R (R Z5812 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2401,Z6595,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z7566 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5137,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6032,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2700,Z6767,Z2700,Z2700⟩,Z3456⟩,⟨⟨(R u79 Z785 79),Z5497,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6234,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2897,Z6985,Z2897,Z2897⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5613 u36 36) u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2125,(R Z6294 u88 88),Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z7083 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4868 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1268 90),(R (R Z5761 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,Z6458,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z7421,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5020 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1494,Z5857,Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6652,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7640,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,(R (R Z5161 u38 38) u102 102),Z706,Z706⟩,⟨(R (R Z1893 u33 33) u38 38),Z6091,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6817,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5676 u38 38) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R Z6350 u88 88),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨Z2992,Z7112,Z2992,Z2992⟩⟩,⟨⟨Z364,(R (R Z4911 u36 36) u100 100),Z364,Z364⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z5779 u36 36) u100 100),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2352,Z6487,Z2352,Z2352⟩,⟨Z3198,(R Z7509 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z5041,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1539 90),Z5967,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6708,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3300 127),Z7832,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5445 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2001,Z6120,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6883,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R Z4742 u38 38) u102 102),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5715 u36 36) u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6378 u88 88),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3051 127),Z7169,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4980,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1388,(R (R Z5800 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2381,Z6528,Z2381,Z2381⟩,⟨Z3224,(R Z7546 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z612,Z5099,Z612,Z612⟩,⟨Z1606,Z6007,Z1606,Z1606⟩,⟨Z2645,Z6730,Z2645,Z2645⟩,Z3397⟩,⟨⟨(R u79 Z754 79),(R (R Z5470 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2039,Z6147,Z2039,Z2039⟩,⟨Z2873,(R Z6948 u88 88),Z2873,Z2873⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4840 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z5741,Z1191,Z1191⟩,⟨(R u44 Z2248 44),Z6404,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3108,Z7336,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5003 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1423 90),(R (R Z5816 u38 38) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6607,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z7584,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5144,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R Z6046 u88 88),Z1783,Z1783⟩,⟨(R u49 Z2719 49),Z6782,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3465⟩,⟨⟨(R u79 Z789 79),Z5506,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨(R Z2907 u88 88),Z7055,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3826,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u20 Z976 20),Z5636,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2134 u97 97),Z6304,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2955 113),(R Z7091 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4874 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1317 90),(R (R Z5766 u36 36) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z7493 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z5024 u38 38) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1499,Z5867,Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z6668,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z7672,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z711,Z5166,Z711,Z711⟩,⟨Z1912,Z6098,Z1912,Z1912⟩,⟨(R u86 Z2783 86),Z6826,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),Z5692,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R Z6357 u88 88),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨(R u90 Z3001 90),Z7121,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z372,Z4917,Z372,Z372⟩,⟨(R u90 Z1333 90),(R (R Z5785 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2360,Z6499,Z2360,Z2360⟩,⟨Z3208,(R Z7514 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u44 Z569 44),Z5047,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5978,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2598 49),Z6713,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3320⟩,⟨⟨(R u79 Z742 79),(R (R Z5454 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2007,Z6125,Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z6890,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4757,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1153,(R (R Z5720 u38 38) u102 102),Z1153,Z1153⟩,⟨(R u44 Z2197 44),(R Z6387 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3062 127),(R Z7307 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4987,Z406,Z406⟩,⟨Z1393,(R (R Z5804 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2390,Z6572,Z2390,Z2390⟩,⟨Z3228,(R Z7551 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R Z616 u108 108),Z5120,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1631,Z6018,Z1631,Z1631⟩,⟨(R u20 Z2665 20),Z6736,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3417⟩,⟨⟨(R u15 Z760 15),(R (R Z5477 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6156,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2882,(R Z6957 u88 88),Z2882,Z2882⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4852,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u20 Z1201 20),Z5749,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u44 Z2255 44),Z6420,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3118 u108 108),Z7350,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z5008,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1433 90),Z5825,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6618,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7604,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),Z676,Z676⟩,⟨(R (R Z1789 u33 33) u36 36),Z6054,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2733 113),(R Z6793 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3521⟩,⟨⟨(R u79 Z793 79),Z5596,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2104 u33 33),Z6264,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2911 u88 88),Z7067,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z925 20),Z5605,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2110,Z6280,Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z7074,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1254,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),Z1254,Z1254⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6440,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R Z3123 u108 108),(R Z7403 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z5013 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1452,Z5841,Z1452,Z1452⟩,⟨Z2495,Z6628,Z2495,Z2495⟩,⟨(R u127 Z3259 127),Z7617,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,(R (R Z5154 u36 36) u100 100),Z691,Z691⟩,⟨(R (R Z1813 u97 97) u100 100),Z6068,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2745 113),(R Z6803 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z987 20),Z5660,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u44 Z2139 44),Z6336,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2966,Z7099,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z4891,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5772 u36 36) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2343,Z6478,Z2343,Z2343⟩,⟨Z3177,(R Z7500 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z5030,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,Z5930,Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7685,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z718,Z5183,Z718,Z718⟩,⟨(R (R Z1920 u97 97) u102 102),Z6110,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2808 63),Z6837,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5707,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u34 Z2156 34),(R Z6368 u88 88),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3012 u114 114),Z7127,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z386,(R (R Z4957 u38 38) u102 102),Z386,Z386⟩,⟨Z1355,(R (R Z5790 u38 38) u102 102),Z1355,Z1355⟩,⟨(R Z2370 u38 38),Z6508,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3214,(R Z7520 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u44 Z585 44),Z5053,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5985,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6720,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3359⟩,⟨⟨(R u79 Z747 79),Z5462,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2024,Z6136,Z2024,Z2024⟩,⟨Z2859,Z6898,Z2859,Z2859⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4807,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z5726,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6394 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7316 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4992 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1403 20),(R (R Z5809 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2398 u102 102),Z6590,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),(R Z7563 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5134,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),Z6026,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6746,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3452⟩,⟨⟨(R u15 Z766 15),Z5492,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2076,Z6163,Z2076,Z2076⟩,⟨Z2888,Z6970,Z2888,Z2888⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3810,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z963,(R (R Z5610 u36 36) u100 100),Z963,Z963⟩,⟨Z2116,Z6288,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z7080,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4864 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨(R u63 Z3136 63),(R Z7410 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z486,(R (R Z5017 u36 36) u100 100),Z486,Z486⟩,⟨Z1471,Z5848,Z1471,Z1471⟩,⟨(R Z2503 u108 108),Z6643,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3265 63),Z7631,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,(R (R Z5158 u38 38) u102 102),Z703,Z703⟩,⟨Z1871,Z6087,Z1871,Z1871⟩,⟨(R Z2774 u38 38),Z6811,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z995 20),(R (R Z5670 u36 36) u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u34 Z2144 34),Z6344,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z2989 u26 26),Z7105,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z349,Z4908,Z349,Z349⟩,⟨(R u90 Z1326 90),(R (R Z5776 u36 36) u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2348,Z6483,Z2348,Z2348⟩,⟨Z3195,(R Z7505 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z545 79),Z5037,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u86 Z1535 86),Z5959,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6703,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3297 127),Z7717,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z722,Z5192,Z722,Z722⟩,⟨Z1978,(R Z6116 u88 88),Z1978,Z1978⟩,⟨(R u63 Z2824 63),Z6873,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3635⟩⟩,⟨⟨⟨Z172,Z4736,Z172,Z172⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5711 u36 36) u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2181,(R Z6374 u88 88),Z2181,Z2181⟩,⟨(R u127 Z3045 127),Z7157,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z397,Z4964,Z397,Z397⟩,⟨Z1375,(R (R Z5797 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2377,Z6522,Z2377,Z2377⟩,⟨Z3221,(R Z7539 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z602,Z5091,Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5996,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6727,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3380⟩,⟨⟨(R u79 Z751 79),(R (R Z5467 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,Z6143,Z2029,Z2029⟩,⟨Z2870,Z6920,Z2870,Z2870⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4836,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1188 20),Z5737,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u44 Z2243 44),(R Z6399 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3099,Z7321,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z437 65),Z5000,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z5813 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6596,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z7577,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5138 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6038,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u49 Z2701 49),Z6776,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3458⟩,⟨⟨(R u79 Z786 79),Z5502,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2080 u102 102),Z6236,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2899,Z7018,Z2899,Z2899⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3816,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5615 u36 36) u100 100),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2130 u97 97),(R Z6296 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2947 113),(R Z7084 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4870 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1277,(R (R Z5762 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2326,Z6459,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z7422,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5021 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1495,Z5858,Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6660,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7641,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,(R (R Z5162 u38 38) u102 102),Z708,Z708⟩,⟨(R (R Z1894 u33 33) u38 38),Z6092,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6818,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1051 86),(R (R Z5677 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2148 44),(R Z6352 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2994,Z7117,Z2994,Z2994⟩⟩,⟨⟨Z365,(R (R Z4912 u38 38) u102 102),Z365,Z365⟩,⟨(R u90 Z1330 90),(R (R Z5781 u36 36) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2354,Z6488,Z2354,Z2354⟩,⟨Z3199,(R Z7510 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),Z5043,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1540 86),Z5968,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2594,Z6710,Z2594,Z2594⟩,⟨Z3316,Z7839,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z734 15),Z5447,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2002,Z6122,Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6886,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3642⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z4748,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1129,(R (R Z5716 u36 36) u100 100),Z1129,Z1129⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6379 u88 88),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3056 127),Z7170,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4981 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1389,(R (R Z5801 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2384,Z6530,Z2384,Z2384⟩,⟨Z3225,(R Z7548 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R Z613 u108 108),Z5101,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1617,Z6008,Z1617,Z1617⟩,⟨Z2647,Z6733,Z2647,Z2647⟩,Z3399⟩,⟨⟨(R u79 Z755 79),(R (R Z5471 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2040,Z6148,Z2040,Z2040⟩,⟨Z2875,(R Z6952 u88 88),Z2875,Z2875⟩,Z3701⟩⟩,⟨⟨⟨Z244,Z4842,Z244,Z244⟩,⟨Z1192,Z5746,Z1192,Z1192⟩,⟨(R u44 Z2249 44),Z6406,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3110,Z7339,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),Z5005,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1424 90),Z5817,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6608,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z7585,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5145,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6047 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2727 113),Z6786,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3467⟩,⟨⟨(R u79 Z790 79),Z5507,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2084,Z6246,Z2084,Z2084⟩,⟨(R Z2908 u88 88),Z7057,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z977 20),Z5652,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2135 u97 97),Z6308,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2956 113),(R Z7092 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4875 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),(R (R Z5768 u36 36) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2330,Z6467,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z7494 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z5025 u38 38) u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1500,Z5869,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6672,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7677,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z712,Z5170,Z712,Z712⟩,⟨Z1913,Z6099,Z1913,Z1913⟩,⟨(R u86 Z2788 86),Z6827,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),Z5700,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2152 44),(R Z6358 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3003,Z7122,Z3003,Z3003⟩⟩,⟨⟨Z377,Z4919,Z377,Z377⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5786 u36 36) u100 100),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2361,Z6500,Z2361,Z2361⟩,⟨Z3209,(R Z7515 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u44 Z578 44),Z5049,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5980,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2607 49),Z6715,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3324⟩,⟨⟨(R u79 Z743 79),(R (R Z5455 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2009,Z6126,Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z6893,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4758 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,(R (R Z5721 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2229,(R Z6388 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z7308 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4988,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R (R Z5805 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2393,Z6576,Z2393,Z2393⟩,⟨Z3229,(R Z7554 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R Z617 u108 108),Z5125,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1653 u88 88),Z6019,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2668 u36 36),Z6737,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3418⟩,⟨⟨(R u15 Z761 15),(R (R Z5479 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6158,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2883,(R Z6958 u88 88),Z2883,Z2883⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4853,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1202,Z5750,Z1202,Z1202⟩,⟨(R u44 Z2258 44),Z6424,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3119,Z7380,Z3119,Z3119⟩⟩,⟨⟨Z455,Z5009,Z455,Z455⟩,⟨(R u90 Z1436 90),Z5826,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7610,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,(R (R Z5149 u36 36) u100 100),Z682,Z682⟩,⟨(R Z1791 u33 33),Z6056,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2738 113),(R Z6794 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3524⟩,⟨⟨(R u79 Z794 79),Z5597,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2105 u33 33),Z6267,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2912,(R Z7068 u88 88),Z2912,Z2912⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z937,Z5606,Z937,Z937⟩,⟨Z2112,Z6284,Z2112,Z2112⟩,⟨(R u49 Z2926 49),Z7075,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4861 u36 36) u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6442,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3124,(R Z7404 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5014 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1464,Z5843,Z1464,Z1464⟩,⟨Z2496,Z6631,Z2496,Z2496⟩,⟨(R u127 Z3260 127),Z7627,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R (R Z5155 u36 36) u100 100),Z694,Z694⟩,⟨(R (R Z1814 u97 97) u100 100),Z6071,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2750,(R Z6804 u88 88),Z2750,Z2750⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z988 20),Z5661,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u44 Z2140 44),Z6338,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z7100,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4898,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5773 u36 36) u100 100),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2344,Z6479,Z2344,Z2344⟩,⟨Z3182,(R Z7501 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z539 79),Z5032,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1528 86),Z5942,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z6698,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,⟨(R u127 Z3294 127),Z7687,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,Z5186,Z719,Z719⟩,⟨(R (R Z1922 u97 97) u102 102),Z6112,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2811 63),Z6838,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3885,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2168,(R Z6370 u88 88),Z2168,Z2168⟩,⟨(R u63 Z3025 63),Z7152,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,Z4960,Z390,Z390⟩,⟨Z1366,(R (R Z5791 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2371,Z6512,Z2371,Z2371⟩,⟨Z3215,(R Z7521 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z586,Z5054,Z586,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5987,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6723,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3372⟩,⟨⟨(R u79 Z748 79),Z5463,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2025,Z6138,Z2025,Z2025⟩,⟨Z2860,Z6899,Z2860,Z2860⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4809,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),Z5730,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6395 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3088 44),(R Z7317 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4993 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,(R (R Z5810 u38 38) u102 102),Z1404,Z1404⟩,⟨(R Z2399 u102 102),Z6591,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3241 63),(R Z7564 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5135,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6028,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6747,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3454⟩,⟨⟨(R u15 Z767 15),Z5495,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6164,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2891,Z6975,Z2891,Z2891⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5611 u36 36) u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2119,Z6290,Z2119,Z2119⟩,⟨(R u113 Z2940 113),Z7081,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4866 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2313,Z6450,Z2313,Z2313⟩,⟨(R u63 Z3140 63),Z7412,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z5018 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1490,Z5849,Z1490,Z1490⟩,⟨Z2504,Z6644,Z2504,Z2504⟩,⟨(R u63 Z3266 63),Z7632,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,(R (R Z5159 u38 38) u102 102),Z704,Z704⟩,⟨Z1885,Z6088,Z1885,Z1885⟩,⟨(R Z2775 u22 22),Z6812,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5671 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u34 Z2145 34),Z6347,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2990 u26 26),Z7106,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z353,Z4909,Z353,Z353⟩,⟨(R u90 Z1327 90),(R (R Z5777 u36 36) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2349,Z6484,Z2349,Z2349⟩,⟨Z3196,(R Z7506 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),Z5038,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5960,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2546 49),Z6704,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),Z7731,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z723,Z5443,Z723,Z723⟩,⟨Z1980,Z6118,Z1980,Z1980⟩,⟨(R u63 Z2826 63),Z6880,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4738,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5713 u36 36) u100 100),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6375 u88 88),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3049 127),Z7159,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4965,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R (R Z5798 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2378,Z6524,Z2378,Z2378⟩,⟨Z3222,(R Z7543 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z605,(R (R Z5092 u36 36) u100 100),Z605,Z605⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5999,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6728,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3392⟩,⟨⟨(R u79 Z752 79),(R (R Z5468 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2030,Z6144,Z2030,Z2030⟩,⟨Z2871,Z6929,Z2871,Z2871⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4838,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1189 20),Z5739,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u44 Z2245 44),(R Z6400 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3101,Z7331,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),Z5001,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1414 20),(R (R Z5814 u38 38) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z7579,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5139 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6039,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u49 Z2706 49),(R Z6779 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3460⟩,⟨⟨(R u79 Z787 79),Z5503,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2081 u100 100),(R Z6238 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2902,Z7026,Z2902,Z2902⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),Z5626,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2131 u97 97),Z6300,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2952 113),(R Z7086 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4872 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),(R (R Z5763 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2327,Z6460,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z7489 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5022 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1496,Z5860,Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z6664,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),Z7642,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z709,(R (R Z5163 u38 38) u102 102),Z709,Z709⟩,⟨(R (R Z1896 u33 33) u38 38),Z6095,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6822,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1052 86),(R (R Z5678 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2149 44),(R Z6354 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2995 90),Z7119,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z366,Z4914,Z366,Z366⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z5783 u36 36) u100 100),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2355,Z6490,Z2355,Z2355⟩,⟨Z3200,(R Z7511 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),Z5044,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1541 86),(R Z5974 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2596 49),Z6711,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,Z7852,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),Z5451,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2004,Z6123,Z2004,Z2004⟩,⟨(R u127 Z2841 127),(R Z6887 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z4749,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1130,(R (R Z5717 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2189,(R Z6380 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z7171,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4984,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1390,(R (R Z5802 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2386,Z6532,Z2386,Z2386⟩,⟨Z3226,(R Z7549 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R Z614 u108 108),Z5116,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1629,Z6015,Z1629,Z1629⟩,⟨Z2652,(R Z6734 u88 88),Z2652,Z2652⟩,Z3412⟩,⟨⟨(R u79 Z757 79),(R (R Z5474 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2050,Z6154,Z2050,Z2050⟩,⟨Z2878,(R Z6955 u88 88),Z2878,Z2878⟩,Z3703⟩⟩,⟨⟨⟨Z247,(R (R Z4849 u36 36) u100 100),Z247,Z247⟩,⟨(R u20 Z1199 20),Z5747,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u44 Z2252 44),Z6408,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3112,Z7340,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z449 65),Z5006,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,Z5821,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6615,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7586,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z5146,Z669,Z669⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6048 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2731 113),Z6791,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3510⟩,⟨⟨(R u79 Z791 79),Z5587,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2095,Z6248,Z2095,Z2095⟩,⟨(R Z2909 u88 88),Z7062,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3829,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u20 Z978 20),(R (R Z5653 u36 36) u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2136,Z6316,Z2136,Z2136⟩,⟨(R u113 Z2958 113),(R Z7093 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4880,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z5769 u36 36) u100 100),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2338,Z6470,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R Z7497 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z5026 u38 38) u102 102),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1503,Z5874,Z1503,Z1503⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6691,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3274 63),Z7682,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z715,Z5173,Z715,Z715⟩,⟨Z1917,Z6100,Z1917,Z1917⟩,⟨(R u86 Z2794 86),Z6832,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),Z5701,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u34 Z2153 34),(R Z6359 u88 88),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u90 Z3004 90),Z7124,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z378,Z4920,Z378,Z378⟩,⟨(R u90 Z1337 90),(R (R Z5787 u36 36) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2364,Z6504,Z2364,Z2364⟩,⟨Z3210,(R Z7516 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z579,Z5050,Z579,Z579⟩,⟨(R u90 Z1545 90),Z5982,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2610 49),(R Z6717 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3326⟩,⟨⟨(R u79 Z744 79),Z5457,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,Z6127,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6894,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4802,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z5722 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2230,(R Z6389 u88 88),Z2230,Z2230⟩,⟨Z3071,(R Z7309 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z411 1),Z4989,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u20 Z1399 20),(R (R Z5806 u38 38) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2395 u102 102),Z6580,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3234 63),(R Z7556 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5127,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),Z6020,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2678,Z6741,Z2678,Z2678⟩,Z3420⟩,⟨⟨(R u15 Z762 15),(R (R Z5480 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2064,Z6159,Z2064,Z2064⟩,⟨Z2884,Z6960,Z2884,Z2884⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4855,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1206 u22 22),Z5751,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u44 Z2261 44),Z6428,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3120 u108 108),Z7387,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z459,Z5010,Z459,Z459⟩,⟨Z1439,Z5827,Z1439,Z1439⟩,⟨(R u44 Z2465 44),Z6622,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3256 127),Z7614,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,(R (R Z5150 u36 36) u100 100),Z688,Z688⟩,⟨Z1808,Z6059,Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6795 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3525⟩,⟨⟨Z810,(R (R Z5598 u36 36) u100 100),Z810,Z810⟩,⟨(R Z2107 u33 33),Z6268,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2914 49),Z7069,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30643 ok30643)
