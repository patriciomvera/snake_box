import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s35648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 7231871364596804927524) (lf 57349)) (node (lf 1315073083908046852) (lf 1080959575597105176) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5436383245) (lf 108858027065352) (lf 5436383245) (lf 5436383245)) (node (lf 62129856946281) (lf 945864779774967878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885902347) (lf 3449251) (lf 990883183661023270) (lf 2885902347)) (node (lf 15772016811) (lf 864776896805077020) (lf 15772016811) (lf 15772016811)) (node (lf 1810581) (lf 1099000914021089292) (lf 1810581) (lf 1810581)) (node (lf 7986667575) (lf 738667307118723080) (lf 7986667575) (lf 7986667575))) (node (node (lf 114359947894926) (lf 12886237248) (lf 936859778536783920) (lf 114359947894926)) (node (lf 93696104730989123407855638) (lf 8855256906177794457646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 1098983323445657636) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 1098979471933243400) (lf 2105567) (lf 2105567))) (node (node (lf 18143888187405) (lf 7600815242275805528080) (lf 8707800059272789360708) (lf 18143888187405)) (node (lf 1581121) (lf 8855419042361449857082) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 129757338239024) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 7674674273965792755724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3293523) (lf 7231925407792333471780) (lf 1597579)) (node (lf 127005875314855) (lf 105558888153112) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967755) (lf 129755190755336) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107217) (lf 1004423676739420234) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944059559941) (lf 1597475) (lf 8707755006783841157158) (lf 15944059559941)) (node (lf 129753781928076) (lf 95668786282536) (lf 129753781928076) (lf 129753781928076)) (node (lf 67626072694811) (lf 936853735786283028) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332411) (lf 1044916484389896200) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 878307492936286266) (lf 7305793456577180106802) (lf 14161240211)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 1044940128051331110) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 1062970465587003400) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832345229) (lf 9664380944) (lf 8117504252211544850506) (lf 14832345229)) (node (lf 1728707) (lf 9298239982621621616704) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 882810542673657912) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 8707773006888699510796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 31338833174537) (lf 138546787385368) (lf 31338833174537) (lf 31338833174537)) (node (lf 7584096337) (lf 1004396184787566604) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 1044949469739343952) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 548888) (lf 8707691958588081111082) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 138549740404776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 1004393987374891044) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 828753594659684360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 1135020368882270286) (lf 8117450199120411656248) (lf 5838675991)) (node (lf 105565532897448) (lf 12885884992) (lf 105565532897448) (lf 105565532897448)) (node (lf 6778560549) (lf 1062954526829281322) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 7231862344203410636812) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 79171280355344) (lf 9003074085033454960744) (lf 1269903)) (node (lf 1712327) (lf 131949449314400) (lf 1712327) (lf 1712327)) (node (lf 68727060930661) (lf 1098979471933562936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195187) (lf 8560027921910960783380) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 7748569349845961801764) (lf 13356032135)) (node (lf 128105521160359) (lf 783712105122873372) (lf 128105521160359) (lf 128105521160359)) (node (lf 16309248211) (lf 1004413776973873164) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867123) (lf 1044956066809110620) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175837705) (lf 11274838056) (lf 945857082320945200) (lf 26939175837705)) (node (lf 63225878437907) (lf 1080956277062631464) (lf 63225878437907) (lf 63225878437907)) (node (lf 138553297944732) (lf 909832139095752740) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980484317) (lf 114354578391048) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107144219) (lf 1080943082922508304) (lf 8707854095871248138296) (lf 6107144219)) (node (lf 1532061) (lf 16912449632) (lf 1532061) (lf 1532061)) (node (lf 7047274535) (lf 122609103093808) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 7674611223571009454092) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 1134992876326060056) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 105014366601224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1004423676336767044) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 7674728321559367811092) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 765702099828031524) (lf 155659)) (node (lf 1315106069256880132) (lf 12482723864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315628101) (lf 114362027737096) (lf 7315628101) (lf 7315628101)) (node (lf 62129722695761) (lf 1044943978019749958) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 3219847) (lf 9002812839971183280166) (lf 10403029131)) (node (lf 129204361715851) (lf 927827291588378652) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482309) (lf 1004393986301149204) (lf 16443482309) (lf 16443482309)) (node (lf 66528440393833) (lf 882782497342062600) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 1597526) (lf 990906273405468720) (lf 1812111379)) (node (lf 135802102669491) (lf 864786794020339758) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 122606686961702) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 990899676335603720) (lf 2056415) (lf 2056415))) (node (node (lf 85837127537679366701088780) (lf 9297915697060171284496) (lf 8560280149878373056580) (lf 85837127537679366701088780)) (node (lf 96718788228421268019740704) (lf 927847084408291392) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860028456) (lf 860288695843356722) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490079) (lf 7305793435686459179020) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3473751) (lf 7748434241857140441124) (lf 1089541)) (node (lf 8486322024707362447522) (lf 105561169854488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 134148203995144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 1062960575552520266) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731940491) (lf 10939924496) (lf 8560226090190170095654) (lf 9731940491)) (node (lf 61026184060971) (lf 783718700582027304) (lf 61026184060971) (lf 61026184060971)) (node (lf 138003542139091) (lf 1004418175557320724) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 90163174998024) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 1135014320964337722) (lf 9002893911361545863218) (lf 15944596496403)) (node (lf 66524279136297) (lf 113262180548666) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990819) (lf 1098969576328912934) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 6051198665889813790732) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 9664659472) (lf 8707854105766852788298) (lf 221207)) (node (lf 1630279) (lf 981897974907617358) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1004411580903374904) (lf 16040960235) (lf 16040960235)) (node (lf 3195179) (lf 8707800028486463782924) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 8117450188125295378468) (lf 13221798021)) (node (lf 26940786647049) (lf 92369446043676) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771728) (lf 860285394758287372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 1098992671106433104) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 10939449368) (lf 8707746001783609655338) (lf 9731956871)) (node (lf 35737416622097) (lf 7084387486198430908456) (lf 35737416622097) (lf 35737416622097)) (node (lf 8389369947) (lf 90166329212964) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 990883183660941320) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100065692762246) (lf 131954482479190) (lf 7674737348549831868472) (lf 100065692762246)) (node (lf 11585104751532957909034) (lf 131955220676686) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638241445) (lf 105015306240048) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 8117306059743079727116) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 79172891050000) (lf 1826967) (lf 1826967)) (node (lf 15638077637) (lf 122606552866852) (lf 15638077637) (lf 15638077637)) (node (lf 139104396091627) (lf 1004411581708681284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 936830091722620948) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 9002947946860493013028) (lf 22541666230281)) (node (lf 127554691580068) (lf 113260167282716) (lf 127554691580068) (lf 127554691580068)) (node (lf 1810643) (lf 945832893937762316) (lf 1810643) (lf 1810643)) (node (lf 1675405039932162148) (lf 1098999263142862940) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 44533509398537) (lf 1080956280485314600) (lf 1098979471933243440) (lf 44533509398537)) (node (lf 102816619585683) (lf 9298239969427482083368) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 1004417077119418404) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 134148203610120) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 85771570872336) (lf 8117459212916736180292) (lf 10537361555)) (node (lf 16980123805) (lf 864791190456238134) (lf 16980123805) (lf 16980123805)) (node (lf 15638257863) (lf 122609505796144) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 882782497342357516) (lf 3277077) (lf 3277077))) (node (node (lf 12953329821) (lf 864783491727163416) (lf 12953329821) (lf 12953329821)) (node (lf 5436432453) (lf 122606686879752) (lf 5436432453) (lf 5436432453)) (node (lf 110620845065368920025317422) (lf 1062957277017636932) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506497) (lf 7674737328758622568468) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 891802890870849572) (lf 1204357)) (node (lf 1368103) (lf 16107044888) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479684) (lf 115455096930312) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 70926084153393) (lf 1062972120894373958) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13624270987) (lf 3506557) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 15906201765) (lf 981870487116922908) (lf 15906201765) (lf 15906201765)) (node (lf 1098999269451923604) (lf 1004400583371014164) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872528070710259515448) (lf 1044912086343319560) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 16107462768) (lf 1062964968028782640) (lf 5570453523)) (node (lf 100617327796375) (lf 1080959575597514798) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 882810541465698342) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 936859778536783880) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 783705505771405328) (lf 9003074065242245660740) (lf 10537361549)) (node (lf 1597507) (lf 1080969471202082880) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 891817741525762098) (lf 16175145189) (lf 16175145189)) (node (lf 3227941) (lf 8560172032700990390284) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 7231952429390097743908) (lf 4630585349)) (node (lf 1384489) (lf 113257751363608) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 1004384090159480844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1085498367919587536) (lf 1098989367538212938) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537246853) (lf 927820693310300176) (lf 882798990016774186) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 102265856147496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003407855819) (lf 1044916484390510612) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 909817289648668680) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243008891726479364) (lf 1080969474624847936) (lf 9002947954557074407474) (lf 1243008891726479364)) (node (lf 66524816023577) (lf 131953878499386) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 882798991828877354) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 7305577262904345001996) (lf 17249050865) (lf 17249050865))) (node (node (lf 778263) (lf 7600923328666862616592) (lf 8707809073069113884752) (lf 778263)) (node (lf 12027736546106338197510) (lf 119853210615894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 1004418177973239864) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 8707854071681992327180) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 7748524313849688014884) (lf 2617319431)) (node (lf 57727112224777) (lf 8855193845887406506012) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948497) (lf 1004403881369075724) (lf 16174948497) (lf 16174948497)) (node (lf 16443662515) (lf 1004423677276291154) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 878307490923020316) (lf 882803388063301680) (lf 13892706443)) (node (lf 62126769446953) (lf 8855301938875533361192) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321693) (lf 860288694903832612) (lf 6510321693) (lf 6510321693)) (node (lf 16980599005) (lf 936842186350477320) (lf 16980599005) (lf 16980599005))) (node (node (lf 18143619751945) (lf 702640708586242064) (lf 7674755362948341383224) (lf 18143619751945)) (node (lf 12550824091) (lf 16107044950) (lf 12550824091) (lf 12550824091)) (node (lf 16443547845) (lf 107756703440944) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 747674507178983436) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 783712100156669976) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 122608834625599) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 936856487451033668) (lf 16175177957) (lf 16175177957)) (node (lf 3522871) (lf 7231952420594004721684) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061028098481635332) (lf 3539313) (lf 8707854084876131860516) (lf 9740061028098481635332)) (node (lf 32438747488267) (lf 131951865233436) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832787653) (lf 1044940126306500620) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 1062977070374420584) (lf 16980549861) (lf 16980549861))) (node (node (lf 82209907429036952849072136) (lf 13087653934) (lf 990899676335603760) (lf 82209907429036952849072136)) (node (lf 837769598262853778) (lf 105564793733166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12987084341976450695248) (lf 990896932388569124) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007711) (lf 1098976173398310920) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 8855139796094808195088) (lf 7674755369545411149892) (lf 14698111123)) (node (lf 532543) (lf 100062001283126) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 120959097602096) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 1044912086343614476) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 1134999473395925016) (lf 319523) (lf 319523)) (node (lf 6241738821) (lf 14965669896) (lf 6241738821) (lf 6241738821)) (node (lf 16175194287) (lf 1098986069003329604) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 8707773011286746021908) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 990882084149395492) (lf 1204359)) (node (lf 100617059377319) (lf 1080963973643681816) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 122610311200776) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991998988336) (lf 936859785985917002) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 8117450189224807006246) (lf 7453250302387237781643)) (node (lf 1351821) (lf 85769960816668) (lf 1351821) (lf 1351821)) (node (lf 12618104422856248573974) (lf 882786897200971796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 81367081844744) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 983107) (lf 1099005860212703280) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 102266795671606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 1004417077253636134) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 990906273405468680) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832378013) (lf 100065222246416) (lf 8560226107782356140102) (lf 14832378013)) (node (lf 680003) (lf 9298140903429819285568) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 1044940128856637490) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162407) (lf 8707754992490189996044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 8117396144929766834212) (lf 2483200005)) (node (lf 57727112241189) (lf 1080983764853276696) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 860278797688422412) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 990906280049344592) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 1080953530431176720) (lf 7231952432688632627242) (lf 1140973575)) (node (lf 855780147877691534) (lf 119858042454056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 1062972117538930708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 1044925280483049480) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 113262784593998) (lf 9003074055346641010738) (lf 1237015)) (node (lf 105565532897448) (lf 12885606464) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315693637) (lf 945849386612178986) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 9002677717688710758412) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 864770301345923088) (lf 8707908152260916215888) (lf 1319055)) (node (lf 1035941177349128326) (lf 1080983764853325914) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 1062954527768805432) (lf 15772246187) (lf 15772246187)) (node (lf 3211569) (lf 9003074034455920082956) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 7748542328248197529636) (lf 11208351879)) (node (lf 57728185999369) (lf 6715398554930970476572) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668972421186) (lf 891789698409218060) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 1062972121699680338) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 1135014318951071772) (lf 882806686598234160) (lf 7600842263877932630150)) (node (lf 11216124835161333678120) (lf 8855364989270316662824) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16980353243) (lf 1004410480049553444) (lf 16980353243) (lf 16980353243)) (node (lf 17249050845) (lf 101158828245000) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330428900450345598984) (lf 864770297587499024) (lf 8560226100085774745656) (lf 10330428900450345598984)) (node (lf 16845856923) (lf 131956025983066) (lf 16845856923) (lf 16845856923)) (node (lf 1892455) (lf 108858027065392) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 7674593209172499939340) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 981870486713761816) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 76972189384712) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 8560117993903508357140) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812045835) (lf 3309941) (lf 828753594659766310) (lf 1812045835)) (node (lf 10994736874783047434250) (lf 819740902141902876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14161584277) (lf 1062926485121916940) (lf 14161584277) (lf 14161584277)) (node (lf 8121147495) (lf 1099008064269221996) (lf 8121147495) (lf 8121147495))) (node (node (lf 87970662170764) (lf 12214362166) (lf 936857579513495600) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 11677925422) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450596896) (lf 1044925280483532836) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 115457138689183988937637950) (lf 936849882931986440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 92368640737296) (lf 9002920942854914785348) (lf 8043618171440365453450)) (node (lf 1581247) (lf 864793388808405050) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 127550328922160) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 9002812825677532119052) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 864786790262095896) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 107764957872136) (lf 6241738765) (lf 6241738765)) (node (lf 16040911023) (lf 936857586962661446) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 9003056024455457079316) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 7674593222366639472676) (lf 155653)) (node (lf 1315106069458231330) (lf 95665565057048) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 7315628113) (lf 122608834625544) (lf 7315628113) (lf 7315628113)) (node (lf 62129856913457) (lf 1004418178912763974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5033385995) (lf 3506553) (lf 1044926379994775590) (lf 5033385995)) (node (lf 12550758539) (lf 8855301932278463594524) (lf 12550758539) (lf 12550758539)) (node (lf 2007237) (lf 860277698713649172) (lf 2007237) (lf 2007237)) (node (lf 16577880247) (lf 747674506507681800) (lf 16577880247) (lf 16577880247))) (node (node (lf 114359947894924) (lf 13087801408) (lf 990902974870536240) (lf 114359947894924)) (node (lf 93696104730989123407757334) (lf 864786791738638382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 1098968476817285156) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 909834881834975240) (lf 2105535) (lf 2105535))) (node (node (lf 51129505521685) (lf 756683908678221840) (lf 9002947964452679057476) (lf 51129505521685)) (node (lf 11806208975238511067168) (lf 927847082126590016) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13282160193960349040680) (lf 134153237332016) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 8117396131735627300876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3342675) (lf 7305712384087305895972) (lf 1335443)) (node (lf 100617059360903) (lf 981890277923356696) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 129749620613128) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074449) (lf 1044946177043005514) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946296333) (lf 89619861536784) (lf 7674755353052736733222) (lf 1946296333)) (node (lf 1433647) (lf 6715398561528040243240) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 936830092729516052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266907) (lf 1062930883167813640) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161436819) (lf 107214866661434) (lf 7674728338052042227762) (lf 14161436819)) (node (lf 35737953558553) (lf 12214796342) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 1044957720237375526) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 1062977062656868360) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117288054694580748428) (lf 119856431841296) (lf 8560226109981379395658) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1135012667536113728) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 882806688410271800) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 9002920912068589207564) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 7453367401470543560740) (lf 13221601413)) (node (lf 57728185999399) (lf 131949449314328) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223377) (lf 105012756086796) (lf 6510223377) (lf 6510223377)) (node (lf 7986896947) (lf 1044957723055947856) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723143) (lf 1597464) (lf 9002839863767970807850) (lf 5301723143)) (node (lf 35737416622121) (lf 7084369471799921393704) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321755) (lf 860280998322323492) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227619420) (lf 882796790993436680) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838921751) (lf 119859854393430) (lf 8560172056890246201400) (lf 5838921751)) (node (lf 12886417576) (lf 138551351017536) (lf 12886417576) (lf 12886417576)) (node (lf 15906709733) (lf 1062972119015325738) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 7453223273088327909388) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 1080943082923016208) (lf 1564827) (lf 1564827)) (node (lf 15638077639) (lf 1135039055815114848) (lf 15638077639) (lf 15638077639)) (node (lf 7584194661) (lf 1099000916973879352) (lf 7584194661) (lf 7584194661)) (node (lf 3227955) (lf 9002749779680795328532) (lf 3227955) (lf 3227955)))) (node (node (node (lf 891803995751956615) (lf 3244397) (lf 8117504231320823922724) (lf 891803995751956615)) (node (lf 128105521160357) (lf 100066027552796) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698569875) (lf 936853735249412108) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 1044957723861254236) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 44531361882121) (lf 13087604776) (lf 990893079265738800) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 92367030583336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1826911) (lf 1004413778584485924) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 120952453464072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644179) (lf 79172890460176) (lf 8707908139066776682552) (lf 3959644179)) (node (lf 2072763) (lf 16107110512) (lf 2072763) (lf 2072763)) (node (lf 6912794663) (lf 114354578513968) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 8560054939110678544396) (lf 3490065) (lf 3490065))) (node (node (lf 6509830161) (lf 783718697226534936) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 90166329114632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 1044942878508122180) (lf 7449960527) (lf 7449960527)) (node (lf 3375425) (lf 8560172037099036901396) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 801730896981262372) (lf 77978150488493595035746308)) (node (lf 11342749829) (lf 12885426200) (lf 11342749829) (lf 11342749829)) (node (lf 6241689613) (lf 114355585286152) (lf 6241689613) (lf 6241689613)) (node (lf 62129722695729) (lf 1044943972181205062) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 3375485) (lf 7231952430489609371686) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 8855364982673246896156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832672917) (lf 1004396185324437524) (lf 14832672917) (lf 14832672917)) (node (lf 70926621122665) (lf 909804095508938760) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 14631329882) (lf 1044949469739221040) (lf 3422724115)) (node (lf 101717107859607) (lf 9298023799943902789678) (lf 101717107859607) (lf 101717107859607)) (node (lf 876611) (lf 1004400584578973734) (lf 876611) (lf 876611)) (node (lf 2056383) (lf 1044942872669356040) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875818004) (lf 95667175669776) (lf 8707854102468317904964) (lf 10478164982626875818004)) (node (lf 12953526433) (lf 9298086860234290741312) (lf 12953526433) (lf 12953526433)) (node (lf 16175145191) (lf 882810542271004722) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 7453367388276404027404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3490135) (lf 8560090981101837107236) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1135012667535654936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 134155384815624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419314385) (lf 1062960569982378058) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537246859) (lf 9664225296) (lf 8707800042780114944038) (lf 10537246859)) (node (lf 61026049777679) (lf 8855220874082240544808) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003542139083) (lf 990873288258060308) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 801730896981164040) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496389) (lf 927848738507571264) (lf 9002902918560800620594) (lf 15944596496389)) (node (lf 66524279136281) (lf 12482953274) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 1099000915765919782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 666609713886167052) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 138548129792016) (lf 8707908148962381332554) (lf 221199)) (node (lf 47834057990151) (lf 113257751511118) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 909832140437930040) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 9002947933666353479692) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882795696851353733) (lf 3514795) (lf 8560172045895129923620) (lf 882795696851353733)) (node (lf 57727649128485) (lf 7084306414808068325404) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948559) (lf 1004400582834143244) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 1098992666073096272) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 13086933016) (lf 9002893906963499352106) (lf 11745239183)) (node (lf 62126769446959) (lf 8855274917277769089064) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869853) (lf 122606552743972) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 1044926379994693640) (lf 16980599029) (lf 16980599029))) (node (node (lf 13745439023113) (lf 119859854442586) (lf 8117459206319666413624) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 13825409102) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 105015708942384) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 1080943083460100112) (lf 1564815) (lf 1564815)) (node (lf 1908933) (lf 122606687084582) (lf 1908933) (lf 1908933)) (node (lf 16175177963) (lf 909834883244310596) (lf 16175177963) (lf 16175177963)) (node (lf 3359031) (lf 1044916484390125588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 8560235096289913225252) (lf 79790579942186610048679940)) (node (lf 127555698237606) (lf 10469687324) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728709) (lf 1004418175020449804) (lf 1728709) (lf 1728709)) (node (lf 1675407238955417700) (lf 1099000919389798492) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 82209907356971112272592904) (lf 11677319203) (lf 891820483057057840) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 1134999473396580392) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 945860936114782244) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 828760191729549320) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 7084252365015470014480) (lf 8560181070686570725444) (lf 10537361547)) (node (lf 2072733) (lf 8855301946572114755638) (lf 2072733) (lf 2072733)) (node (lf 15638257831) (lf 115461539381296) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 909804095509233676) (lf 3293461) (lf 3293461))) (node (node (lf 12953329809) (lf 92365419511832) (lf 12953329809) (lf 12953329809)) (node (lf 6241787979) (lf 105014769303560) (lf 6241787979) (lf 6241787979)) (node (lf 16175194347) (lf 1062957271447494724) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 8707754996888236507156) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 909817289648767012) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 983064) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12249124504285802479628) (lf 122609640030216) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 62129454063665) (lf 1098987173548294214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 3539325) (lf 8707691956389057855526) (lf 11476885643)) (node (lf 1400973) (lf 981870488727535644) (lf 1400973) (lf 1400973)) (node (lf 65426781003847) (lf 860288693830090772) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164280) (lf 1062926485121237000) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 16107724912) (lf 1044956066809086000) (lf 10134659219)) (node (lf 135801968418983) (lf 95665565466670) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 1004410480183771174) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 990902974870536200) (lf 1958111) (lf 1958111))) (node (node (lf 14832345243) (lf 783705506442493968) (lf 7674755370644922777670) (lf 14832345243)) (node (lf 565315) (lf 105561170034752) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 1004411580500721714) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260709) (lf 8707745985290935238668) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 7305739405685070168100) (lf 1409392645)) (node (lf 26940786663461) (lf 6443155480) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 860277698176778252) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 945870283775557712) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 702640716170477700) (lf 927831143100301328) (lf 936842186350526506) (lf 702640716170477700)) (node (lf 96218744414351) (lf 105564391079976) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 1044957719029415956) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 936838887815544840) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 1080971125838446656) (lf 8707854092572713254962) (lf 10537312403)) (node (lf 66524279021593) (lf 12483231802) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258181) (lf 1004410480452206634) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 7453151215494289850380) (lf 17249050817) (lf 17249050817))) (node (node (lf 86441664369572614215221262) (lf 864770299064221712) (lf 8560280156475442823248) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 131948912312406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1004423675531460664) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 9003001976861882023948) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 8117459195324550135844) (lf 4764803079)) (node (lf 31339370061833) (lf 756690507358601244) (lf 31339370061833) (lf 31339370061833)) (node (lf 131955422773392) (lf 882810539720867852) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 1044950569250971730) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 107212853395484) (lf 936846584397054000) (lf 11745222791)) (node (lf 62125695639569) (lf 864783495485456424) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057693) (lf 828752497765449764) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 1044928579017981960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 756683904919994384) (lf 8117477220718175928376) (lf 31337759285257)) (node (lf 16845856947) (lf 983126) (lf 16845856947) (lf 16845856947)) (node (lf 16443547813) (lf 107764957872176) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 6789149493632830849036) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 10469212184) (lf 2214830105) (lf 2214830105)) (node (lf 6107553867) (lf 129755190755423) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 936856481008582724) (lf 16980517101) (lf 16980517101)) (node (lf 3277113) (lf 7305739396888977145876) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740061028098951421958) (lf 3178869) (lf 8707908128071660404772) (lf 9740061028098951421958)) (node (lf 58827831894059) (lf 10469965852) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443482323) (lf 1044912086343999500) (lf 16443482323) (lf 16443482323)) (node (lf 138554908754148) (lf 1099005865245966440) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 82209907429036952849055752) (lf 107214061355054) (lf 1044942872669356080) (lf 82209907429036952849055752)) (node (lf 1089973376620322978) (lf 11677646894) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12986944728738600452128) (lf 990882084351082532) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 974959) (lf 882806686598234120) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 702640714760290320) (lf 8117477227315245695044) (lf 12550627467)) (node (lf 516155) (lf 1080963973643943990) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 120952655151152) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 1062926485121531916) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 11677319192) (lf 352291) (lf 352291)) (node (lf 7315480645) (lf 105015306240008) (lf 7315480645) (lf 7315480645)) (node (lf 16040943823) (lf 1099000917779185732) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 8117504222524730900500) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 1044925280483147812) (lf 1335431)) (node (lf 96218610196615) (lf 100063611633688) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 127556167467016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991730552880) (lf 936859779543466058) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1155085) (lf 3441023) (lf 8560172046994641551398) (lf 1155085)) (node (lf 1941669) (lf 1134992876326617116) (lf 1941669) (lf 1941669)) (node (lf 1794139) (lf 1004410478975811604) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 828743699054886920) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 1597560) (lf 1099008059235991600) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1044949469739221000) (lf 2105473) (lf 2105473))) (node (node (lf 10537312397) (lf 102264245534736) (lf 8707800060372300988486) (lf 10537312397)) (node (lf 1614019) (lf 1080969471202164800) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1062954527366152242) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 7674755338759085572108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 8560118002699601379364) (lf 4630683653)) (node (lf 31339370061863) (lf 1135026961187029016) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192783) (lf 747674510333100044) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 990906273606893648) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154255887) (lf 95668450738200) (lf 7453313361573549899818) (lf 3154255887)) (node (lf 1071961176664260774) (lf 11275075624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 1098959680724262932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 1062939679260966920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 113260637192270) (lf 7305793459875714990136) (lf 1677910035)) (node (lf 105565532897448) (lf 119859653066816) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315693605) (lf 990885382885965866) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 738667307924226060) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 8855364976076177129488) (lf 9003074071839315427408) (lf 1564833)) (node (lf 14027382981) (lf 119854821277786) (lf 14027382981) (lf 14027382981)) (node (lf 9224444023324234301610) (lf 1062972119954849848) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244337) (lf 738671705970737172) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 8117477209723059650596) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 7084333436405832597532) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12470404365078690807826) (lf 1004411577950584844) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 1098993765584724050) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 783718705078321192) (lf 891813885987192880) (lf 1187857)) (node (lf 11216124826914795094032) (lf 92365419888680) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832853149) (lf 891817740586237988) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 107756703318024) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 927820693310210064) (lf 8707800052675719594040) (lf 1269787)) (node (lf 9224227823600260169882) (lf 138553095848026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 122608834625584) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 8560036924712169029644) (lf 3244301) (lf 3244301))) (node (node (lf 2214797329) (lf 85768349646872) (lf 2214797329) (lf 2214797329)) (node (lf 58829979607051) (lf 122604941836296) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584211051) (lf 1004418178778546244) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 8707691946493453205524) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 882796790993518630) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 7084387479601361141788) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443400341) (lf 1062972117002059788) (lf 16443400341) (lf 16443400341)) (node (lf 8121147479) (lf 1099008059235991647) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233932) (lf 13087719478) (lf 990900775847247920) (lf 936836693155233932)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1062954526426628132) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 990893079265738760) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 6715371526736136437776) (lf 7748569367438147846212) (lf 1286173)) (node (lf 1564859) (lf 864793391090106426) (lf 1564859) (lf 1564859)) (node (lf 66527500754985) (lf 129749620351024) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440925) (lf 7231952416195958210572) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 927837185984806936) (lf 1400995) (lf 1400995)) (node (lf 7315480589) (lf 107758515421192) (lf 7315480589) (lf 7315480589)) (node (lf 16040714415) (lf 936857580520210502) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 9003074038853966594068) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 8117315080136474017828) (lf 90119)) (node (lf 10773348921001831055364) (lf 1135002771930857496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241787917) (lf 111063492804616) (lf 6241787917) (lf 6241787917)) (node (lf 62129856716849) (lf 990900776048754758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5033517067) (lf 3539321) (lf 1062940778772693030) (lf 5033517067)) (node (lf 15772115115) (lf 864776898415689756) (lf 15772115115) (lf 15772115115)) (node (lf 1613973) (lf 1004392886789505044) (lf 1613973) (lf 1613973)) (node (lf 16577781943) (lf 76969035268104) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 13826023502) (lf 1062960569982206000) (lf 1204243)) (node (lf 101717107957927) (lf 864786792409727022) (lf 101717107957927) (lf 101717107957927)) (node (lf 843843) (lf 1099000915631702052) (lf 843843) (lf 843843)) (node (lf 2056439) (lf 936856480001851400) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 8855193839290336739344) (lf 8560235113882099269700) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 927847082797678656) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004648) (lf 134148203995184) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 8560117989505461846028) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7453286336677250744356) (lf 1597587)) (node (lf 127005875364007) (lf 105559559241752) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967695) (lf 129757338238984) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347177) (lf 1044946171204460618) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946263557) (lf 107212047581200) (lf 8707773021182350671910) (lf 1946263557)) (node (lf 26941189349415) (lf 6862972514117985091624) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357895706) (lf 1004417076045676564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 1098959680723648520) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 981891933633462330) (lf 8560172053591711318066) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 138550679928886) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 1062954526560845862) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 1099005860212703240) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 9664462864) (lf 8707800062571324244042) (lf 270351)) (node (lf 1459221259480481796) (lf 113256140816462) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 1004410481391730744) (lf 8255266891) (lf 8255266891)) (node (lf 3506473) (lf 8117504218126684389388) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 57727112241161) (lf 1135039055815114776) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 76972189679628) (lf 7583965201) (lf 7583965201)) (node (lf 8255332435) (lf 1062963868517261392) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301985295) (lf 105564055535640) (lf 7674728333653995716650) (lf 5301985295)) (node (lf 26941189333009) (lf 819747497601056808) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725987057755) (lf 1004396186398179364) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227553884) (lf 909818389160312840) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 10939531350) (lf 8707746009480191049784) (lf 12282159251)) (node (lf 1531963) (lf 13825130574) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 1098983323848310826) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 7674584201973245181964) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 8855419019271705673744) (lf 1826971) (lf 1826971)) (node (lf 1908935) (lf 138546787582048) (lf 1908935) (lf 1908935)) (node (lf 8389533805) (lf 891820491177246788) (lf 8389533805) (lf 8389533805)) (node (lf 3277107) (lf 828743699055116308) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13745036271623) (lf 3211631) (lf 8560226089090658467876) (lf 13745036271623)) (node (lf 101166412513444) (lf 102265050841116) (lf 101166412513444) (lf 101166412513444)) (node (lf 16309182611) (lf 936825694683004940) (lf 16309182611) (lf 16309182611)) (node (lf 13724936103172250681444) (lf 1062970465587028060) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398541) (lf 864783498371137576) (lf 1044936275599491120) (lf 44533509398541)) (node (lf 11289920813158002606098) (lf 1134999473396383784) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 794719) (lf 936853736860024868) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 127550328537096) (lf 1056891) (lf 1056891))) (node (node (lf 6107127819) (lf 1134986279256260624) (lf 7453376426261984362564) (lf 6107127819)) (node (lf 1581213) (lf 138554572243056) (lf 1581213) (lf 1581213)) (node (lf 16040927463) (lf 114362027737136) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 8707628891700623392780) (lf 3522833) (lf 3522833))) (node (node (lf 6510092321) (lf 11274616856) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 122606552645640) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960495) (lf 1044942872669577284) (lf 7449960495) (lf 7449960495)) (node (lf 3408193) (lf 8707745989688981749780) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 828752495148138532) (lf 1106053)) (node (lf 15369314469) (lf 13825064984) (lf 15369314469) (lf 15369314469)) (node (lf 7315431437) (lf 122609505796104) (lf 7315431437) (lf 7315431437)) (node (lf 70926084186161) (lf 1062958376529264710) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624254603) (lf 3391869) (lf 7305739406784581795878) (lf 13624254603)) (node (lf 1400997) (lf 85768350122012) (lf 1400997) (lf 1400997)) (node (lf 16443482261) (lf 105013292957716) (lf 16443482261) (lf 16443482261)) (node (lf 66528306077753) (lf 936825693675814920) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 1335392) (lf 1062963868517138480) (lf 5570207763)) (node (lf 135802102669479) (lf 927837187193028654) (lf 135802102669479) (lf 135802102669479)) (node (lf 942147) (lf 860288695038050342) (lf 942147) (lf 942147)) (node (lf 2023663) (lf 1062957271447273480) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875817996) (lf 6715398548333900709904) (lf 8707908145663846449220) (lf 10478164982626875817996)) (node (lf 17248559289) (lf 981890277923536960) (lf 17248559289) (lf 17248559289)) (node (lf 132506789404841) (lf 882803389875388466) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 7674728317161321299980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 8707664933691781955620) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 113256140750872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 860268902083624972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 1062972121162809418) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9731940485) (lf 13087408144) (lf 8707854085975643488294) (lf 9731940485)) (node (lf 91277957943850287122169870) (lf 9297942731852075089960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733373595) (lf 1004423673115541524) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 828752495148040200) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 981891934036115520) (lf 9002920932959310135346) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 119859250413626) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 860288695306485802) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 6789068428839538032652) (lf 8657969217) (lf 8657969217))) (node (node (lf 778267) (lf 7084369458605781860368) (lf 9003074068540780544074) (lf 778267)) (node (lf 12027736550504854511682) (lf 1135020364117311566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726091) (lf 936853738202202168) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 8560235083095773691916) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3539297) (lf 8707745998485074772004) (lf 1105927)) (node (lf 31338833158153) (lf 8043537106642709839900) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448465) (lf 860288693293219852) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 1099000918584492112) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 10940022812) (lf 8707854088174666743850) (lf 13892722831)) (node (lf 62125695688721) (lf 7600923341861002149928) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605853) (lf 860285396368900132) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 1062940778772611080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759301653) (lf 131952334995552) (lf 8560181064089500958776) (lf 31337759301653)) (node (lf 11585104751532957843482) (lf 138552290541646) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676933) (lf 101161445556272) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 8707601870102859120652) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 1134986279257047056) (lf 1826959) (lf 1826959)) (node (lf 1908945) (lf 14965792816) (lf 1908945) (lf 1908945)) (node (lf 16980484331) (lf 1004413780731969604) (lf 16980484331) (lf 16980484331)) (node (lf 3424567) (lf 1062930883168043028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 8707809048879858073636) (lf 9739988966106397196292)) (node (lf 127555698237604) (lf 119857237147676) (lf 127555698237604) (lf 127555698237604)) (node (lf 2007251) (lf 990868890211549196) (lf 2007251) (lf 2007251)) (node (lf 1675407239156768868) (lf 1062977068226936936) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 82209907429028706310520840) (lf 11678277678) (lf 909834881834975280) (lf 82209907429028706310520840)) (node (lf 133602945163411) (lf 100067235512366) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827035) (lf 945846088077295652) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 882803388063301640) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 7600761199080276983824) (lf 8707755023276515573828) (lf 14698127515)) (node (lf 138551351525532) (lf 864791192066850870) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040911047) (lf 115455096930352) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 936825693676109836) (lf 3326229) (lf 3326229))) (node (node (lf 105563922071696) (lf 1080956277062172696) (lf 105563922071696) (lf 105563922071696)) (node (lf 7315529803) (lf 12818186248) (lf 7315529803) (lf 7315529803)) (node (lf 16175194343) (lf 1062972120760156228) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 9002902902068126203924) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 936838887815643172) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 16912449560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 120959097602056) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991999184976) (lf 1098987168514957382) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624369291) (lf 3359103) (lf 7453367402570055188518) (lf 13624369291)) (node (lf 1941675) (lf 9298140883638609985564) (lf 1941675) (lf 1941675)) (node (lf 47834326425623) (lf 1004403881905946644) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 1098955282677071880) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 983075) (lf 1062970465587003440) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1135002771931267118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 1004411579695415334) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1044946171204288520) (lf 1958079) (lf 1958079))) (node (node (lf 10805813397) (lf 8855220860888101011472) (lf 8117477228414757322822) (lf 10805813397)) (node (lf 581699) (lf 981890278326222912) (lf 581699) (lf 581699)) (node (lf 15638241449) (lf 1004417078058942514) (lf 15638241449) (lf 15638241449)) (node (lf 3309861) (lf 9002893890470824935436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 7453313358275015016484) (lf 2483134469)) (node (lf 31338833174565) (lf 131948912230424) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223439) (lf 738667311078342668) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731804368) (lf 945870277333106768) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1171471) (lf 107212048089104) (lf 1062942977795948586) (lf 1171471)) (node (lf 131403384971431) (lf 113260972589096) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407790235) (lf 1062954525352886292) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 945846087204503560) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 107215269593152) (lf 9003001997752602951730) (lf 10537312389)) (node (lf 94300641436780481776779288) (lf 138550948364346) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 7047258149) (lf 891817740988891178) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 7674512144379207122956) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 864770299735310352) (lf 8707854109065387671632) (lf 1319067)) (node (lf 15503843527) (lf 8053850198) (lf 15503843527) (lf 15503843527)) (node (lf 16846250187) (lf 1044940129259290680) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 8707908114877520871436) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 8707755005684329529380) (lf 2617368583)) (node (lf 57728186064937) (lf 9297915703657241051164) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728595) (lf 882782499154460684) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1044957723190165586) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 981891931620196380) (lf 1062947375842476080) (lf 13892706439)) (node (lf 62126769446929) (lf 9298023796645367906344) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389369885) (lf 882810541331480612) (lf 8389369885) (lf 8389369885)) (node (lf 17249050869) (lf 1062942977795899400) (lf 17249050869) (lf 17249050869))) (node (node (lf 84626873552489231146975240) (lf 783705503086870544) (lf 8707773031077955321912) (lf 84626873552489231146975240)) (node (lf 12550758555) (lf 16912449622) (lf 12550758555) (lf 12550758555)) (node (lf 15369543845) (lf 107758515421232) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 7231871351402665394188) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 819740897712504856) (lf 2214830097) (lf 2214830097)) (node (lf 5302214667) (lf 134153237332063) (lf 5302214667) (lf 5302214667)) (node (lf 16980484325) (lf 1004417079266902084) (lf 16980484325) (lf 16980484325)) (node (lf 3326265) (lf 7674674278363839266836) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9740061028098951421956) (lf 3195253) (lf 9003056033251550101540) (lf 9740061028098951421956)) (node (lf 58827026554891) (lf 138548935098396) (lf 58827026554891) (lf 58827026554891)) (node (lf 14832787605) (lf 1044957718492545036) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 1099005860212703327) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059469) (lf 981880382318559267) (lf 1062957271447273520) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 11677728814) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695200) (lf 1004423674189283364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974943) (lf 891813885987192840) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 8560199085085080240196) (lf 14698111115)) (node (lf 516151) (lf 1080963973644025910) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 122610311200816) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 7674647252368028483596) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 819750793317302296) (lf 417827) (lf 417827)) (node (lf 5033730061) (lf 105015708942344) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 909835982755938374) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 8707800032884510294036) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3227987) (lf 1062939679261065252) (lf 1204363)) (node (lf 127005338443943) (lf 864793387331960856) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 127550328922120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279994892218925104) (lf 1004417079669555274) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 15944059559947) (lf 3506559) (lf 8707745999584586399782) (lf 15944059559947)) (node (lf 15906152589) (lf 1080949680529866780) (lf 15906152589) (lf 15906152589)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 882786895388639240) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 16912769148) (lf 7305739413381651562546) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 12214517814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 990896932522786854) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 1062963868517138440) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 105562780467216) (lf 8707854103567829532742) (lf 121506572181645)) (node (lf 1630403) (lf 105561170116672) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1062972119552196658) (lf 7449976939) (lf 7449976939)) (node (lf 3227943) (lf 8117477196528920117260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 8707691955289546227748) (lf 4630814725)) (node (lf 26940786663433) (lf 131948912312344) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412305) (lf 1004393985764278284) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255348851) (lf 1004423677142073424) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301739535) (lf 107214061027352) (lf 7674674290458467172394) (lf 5301739535)) (node (lf 1071961176664260750) (lf 131952670539816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 1099000914557960212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 1098968476816801800) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 113262784675918) (lf 7453367412465659838520) (lf 1677910023)) (node (lf 12886417590) (lf 12885688384) (lf 12886417590) (lf 12886417590)) (node (lf 7852564549) (lf 1004423674591936554) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 6567779557548658819084) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 927820696129224720) (lf 8707908158857985982556) (lf 1826977)) (node (lf 1630405) (lf 1135026961187078234) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 1098979471933300792) (lf 1941613) (lf 1941613)) (node (lf 3309873) (lf 6789140490831622602772) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 8560199067492894195748) (lf 11208417415)) (node (lf 101716168335525) (lf 783712103512260636) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470512451469747699730) (lf 909832137485139980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 1099000918718709842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854093) (lf 11274616867) (lf 909828284765110320) (lf 26939175854093)) (node (lf 11216124835161333628944) (lf 981877084186689576) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 139103053766813) (lf 891802892548751396) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549869) (lf 108856349163528) (lf 16980549869) (lf 16980549869))) (node (node (lf 1946378251) (lf 981863889643962384) (lf 8560235107285029503032) (lf 1946378251)) (node (lf 1581243) (lf 16107044960) (lf 1581243) (lf 1581243)) (node (lf 7986815079) (lf 111063492804656) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 8707610877302113878028) (lf 3375377) (lf 3375377))) (node (node (lf 4362346521) (lf 1080949679992307736) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 81370235961352) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 990899682979577924) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 7305793440084505690132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033271307) (lf 3375481) (lf 891803990382477350) (lf 5033271307)) (node (lf 12550791339) (lf 864776896133988380) (lf 12550791339) (lf 12550791339)) (node (lf 1810629) (lf 1098983321835044876) (lf 1810629) (lf 1810629)) (node (lf 8121147447) (lf 1099008066416705644) (lf 8121147447) (lf 8121147447))) (node (node (lf 114358941237388) (lf 13087752250) (lf 1062958370958917680) (lf 114358941237388)) (node (lf 31339772796967) (lf 7084369475098456277038) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 1062939679261450276) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 1044936275599491080) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 6862945479326081286160) (lf 8117504248913009967172) (lf 15944730714125)) (node (lf 1564855) (lf 9298023806540972556346) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 129755190755376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 7305739392490930634764) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 981880382318559256) (lf 1466531) (lf 1466531)) (node (lf 6241787973) (lf 122608700391432) (lf 6241787973) (lf 6241787973)) (node (lf 8855513644349823500462) (lf 1004417079401119814) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260743) (lf 747687701318516772) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 8560036937906308562980) (lf 155655)) (node (lf 10773348921001831055364) (lf 12214255640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315529741) (lf 122609103093768) (lf 7315529741) (lf 7315529741)) (node (lf 70926084186217) (lf 1004423676470984774) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3187075) (lf 8707664934791293583398) (lf 9597722763)) (node (lf 15771984011) (lf 9298023790048298139676) (lf 15771984011) (lf 15771984011)) (node (lf 2007189) (lf 860278798225293332) (lf 2007189) (lf 2007189)) (node (lf 135805928259766) (lf 828739301008310280) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1543675923) (lf 1335382) (lf 945870276460675120) (lf 1543675923)) (node (lf 101717107957911) (lf 8855301942174068244526) (lf 101717107957911) (lf 101717107957911)) (node (lf 843811) (lf 105014500917286) (lf 843811) (lf 843811)) (node (lf 2056431) (lf 945863679390810120) (lf 2056431) (lf 2056431))) (node (node (lf 10477894764999764770828) (lf 756683910288834576) (lf 8707809066472044118084) (lf 10477894764999764770828)) (node (lf 11806492703664705503264) (lf 8855365002464456196160) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605860044840) (lf 134155384815664) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473695) (lf 8707691942095406694412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7674647265562168016932) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1080969471201902616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 134153237331976) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057856721) (lf 1044957722653294666) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887580933094851559428) (lf 9663963152) (lf 8117504232420335550502) (lf 9887580933094851559428)) (node (lf 26941189349391) (lf 7084333443002902364200) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 747687700647411720) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 107214866743354) (lf 8707746006181656166450) (lf 1220629)) (node (lf 31339772715033) (lf 105565599039546) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990851) (lf 1062972118746890278) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 1099008059235991560) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 131951059927056) (lf 8560280153176907939914) (lf 778273)) (node (lf 1613957) (lf 1080977167783477326) (lf 1613957) (lf 1613957)) (node (lf 7181262891) (lf 891817741928415288) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 8560226075896518934540) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 7748515306650433257508) (lf 13221666949)) (node (lf 31339370061861) (lf 6420223628153316507676) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192721) (lf 122604942131212) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332403) (lf 1062972121565462608) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956875) (lf 107215269134360) (lf 8560172049193664806954) (lf 9731956875)) (node (lf 62125695688745) (lf 819747499211669544) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555816989) (lf 105014366699556) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025498824900700) (lf 936839987327189000) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12282159239) (lf 13087014998) (lf 9002893914660080746552) (lf 12282159239)) (node (lf 11584834533905444192282) (lf 13825212494) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15638241477) (lf 1098971775352168490) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 7748371178268217606156) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 1080943082923098128) (lf 1237135) (lf 1237135)) (node (lf 1712325) (lf 1135039055815180400) (lf 1712325) (lf 1712325)) (node (lf 13429788193594314408036) (lf 891820484734795844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 882786895388868628) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 8707800041680603316260) (lf 13745036271621)) (node (lf 1044936279962468516) (lf 105563585773596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1089990970752647314) (lf 1004417075508805644) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1675407239156768882) (lf 1062972122370768988) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 26940249612297) (lf 107213658701864) (lf 1062950674377408560) (lf 26940249612297)) (node (lf 11289920815357025861650) (lf 1080956277599633448) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778331) (lf 936838888822538276) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 129749620228104) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 6198808649475800924176) (lf 7674737355146901635140) (lf 6107389979)) (node (lf 2072769) (lf 16912449656) (lf 2072769) (lf 2072769)) (node (lf 16577798375) (lf 114355585286192) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 828739301008605196) (lf 3178773) (lf 3178773))) (node (node (lf 10805813393) (lf 819747494782369816) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 105014500835336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1044957722250641476) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 9002893894868871446548) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 882795691481890852) (lf 1138821)) (node (lf 1026913085091496068) (lf 786456) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315628045) (lf 115461539381256) (lf 7315628045) (lf 7315628045)) (node (lf 62129722499121) (lf 1062958370959122502) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476787339) (lf 3416479) (lf 7674674288259443916838) (lf 11476787339)) (node (lf 11476967565) (lf 1080949679992782876) (lf 11476967565) (lf 11476967565)) (node (lf 16443285653) (lf 122605479002132) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955258445950943288) (lf 990868890009567240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422773267) (lf 1597536) (lf 1098992666072973360) (lf 3422773267)) (node (lf 135802102669463) (lf 1080959575597432878) (lf 135802102669463) (lf 135802102669463)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 1098986069003108360) (lf 2023647) (lf 2023647))) (node (node (lf 10537361557) (lf 7084333429808762830864) (lf 9003056050843736145988) (lf 10537361557)) (node (lf 1153027620231119008) (lf 105559559422016) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257833) (lf 1004410480989077554) (lf 15638257833) (lf 15638257833)) (node (lf 3195173) (lf 8117450174931155845132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 9002812838871671652388) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080977167783411736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 666609717040283660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837160) (lf 1098989372571549770) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537279629) (lf 878307490117713936) (lf 8707908129171172032550) (lf 10537279629)) (node (lf 91277957943850287122137102) (lf 100066832859176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003542139035) (lf 1044940126843371540) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 882795691481792520) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243006692703223812) (lf 107215269396544) (lf 8117504239017405317170) (lf 1243006692703223812)) (node (lf 66524816023593) (lf 12483035194) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315726437) (lf 882810541734133802) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 7231790286609372577804) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 8855256889685120040976) (lf 8117513262709334491216) (lf 188431)) (node (lf 12027664488512300269574) (lf 1080977168320561230) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 945860937456959544) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 8560280119092047478796) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 9002893903664964468772) (lf 1006706695)) (node (lf 57728185999397) (lf 756690505747988508) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178595473) (lf 828739303625916428) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662547) (lf 990907373118521426) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 13087506460) (lf 828760191729549360) (lf 11745222795)) (node (lf 35737416572945) (lf 864783493874843688) (lf 35737416572945) (lf 35737416572945)) (node (lf 8389402717) (lf 1004400584444756004) (lf 8389402717) (lf 8389402717)) (node (lf 16980599021) (lf 828755793682972680) (lf 16980599021) (lf 16980599021))) (node (node (lf 31337759301641) (lf 138551552344160) (lf 8707755016679445807160) (lf 31337759301641)) (node (lf 12550824107) (lf 786518) (lf 12550824107) (lf 12550824107)) (node (lf 15906676901) (lf 122607894986800) (lf 15906676901) (lf 15906676901)) (node (lf 3227913) (lf 9002749775282748817420) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627507527822) (lf 756690501989793816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127557309087940) (lf 107764958093380) (lf 127557309087940) (lf 127557309087940)) (node (lf 139104396091621) (lf 936856480001851455) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506487) (lf 1098959680723877908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061023700435124228) (lf 3506545) (lf 8560280132286187012132) (lf 9740061023700435124228)) (node (lf 1400875) (lf 10469769244) (lf 1400875) (lf 1400875)) (node (lf 1728661) (lf 1004423672578670604) (lf 1728661) (lf 1728661)) (node (lf 16980549875) (lf 1062977062656868447) (lf 16980549875) (lf 16980549875))) (node (node (lf 82209907429036952849072140) (lf 11677491246) (lf 936856480001851440) (lf 82209907429036952849072140)) (node (lf 133603213598867) (lf 102266258800686) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827023) (lf 1004418176631062564) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 1062947375842476040) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 702640713149677584) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 122609640030256) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 990868890009862156) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 92367030124568) (lf 303139) (lf 303139)) (node (lf 5436432397) (lf 6375735304) (lf 5436432397) (lf 5436432397)) (node (lf 16175194319) (lf 1098986074036666436) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 7674755343157132083220) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 945846087204601892) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 864791188308672536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 120952655151112) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225344864161882050265136) (lf 1099000917913403462) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624500363) (lf 3383707) (lf 7674728331454972461094) (lf 13624500363)) (node (lf 15906201741) (lf 1080949679992864796) (lf 15906201741) (lf 15906201741)) (node (lf 12618104422856248672278) (lf 882810540257738772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 738671705165299720) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 1335416) (lf 1062977062656868400) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1080959576134516782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 1004413778718703654) (lf 1876163) (lf 1876163)) (node (lf 1827007) (lf 1062960569982205960) (lf 1827007) (lf 1827007))) (node (node (lf 10805813389) (lf 783705508053106704) (lf 8117504250012521594950) (lf 10805813389)) (node (lf 614467) (lf 981890279936835648) (lf 614467) (lf 614467)) (node (lf 16175145129) (lf 1004423675128807474) (lf 16175145129) (lf 16175145129)) (node (lf 3326245) (lf 7674737324360576057356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 7674674287159932289060) (lf 4630618117)) (node (lf 22542605918217) (lf 119853210615832) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 1004392886252634124) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597586640) (lf 1004418179583852624) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1140973579) (lf 89619862126608) (lf 9002812842170206535722) (lf 1140973579)) (node (lf 131403384938639) (lf 11274993704) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 1062930883168428052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 990882084149297160) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 1135014321366990912) (lf 9003056040948131495986) (lf 85771907383428)) (node (lf 106115288719529) (lf 113262583201856) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852630117) (lf 1004413778987139114) (lf 7852630117) (lf 7852630117)) (node (lf 141304157569216) (lf 8707529812508821061644) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1319063) (lf 8855301925681393827856) (lf 9003002014245277368400) (lf 1319063)) (node (lf 13893165191) (lf 138546787385430) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 1044936275599810616) (lf 16846250155) (lf 16846250155)) (node (lf 3178801) (lf 9003056020057410568204) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 7674755351953225105444) (lf 4765048839)) (node (lf 57727649128457) (lf 95667980976156) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618214931) (lf 1004410478438940684) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1062964968028889170) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 107212853477404) (lf 1098976173398310960) (lf 13892968591)) (node (lf 11215908654132681310224) (lf 927833888658145320) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12839492374438441861148) (lf 882795693293994020) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050861) (lf 97859890708488) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330428900450345598996) (lf 9663873040) (lf 8117504242315940200504) (lf 10330428900450345598996)) (node (lf 16845856939) (lf 14630518874) (lf 16845856939) (lf 16845856939)) (node (lf 9003074085041038983332) (lf 122608700391472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178765) (lf 7305658327697637818380) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 864776894657298456) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 105012755791880) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 945863686705791044) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 8117396136133673811988) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3277173) (lf 9003074047650059616292) (lf 1138699)) (node (lf 10994736881380318601250) (lf 8855256896282189807644) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443400389) (lf 1062954524816015372) (lf 16443400389) (lf 16443400389)) (node (lf 8121147507) (lf 1099005867393450088) (lf 8121147507) (lf 8121147507))) (node (node (lf 114909770817677) (lf 12215148598) (lf 1098986069003108400) (lf 114909770817677)) (node (lf 1089973376418857106) (lf 131953073193006) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106390194929471084095471648) (lf 1044940127917113380) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 909407) (lf 909828284765110280) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 6420223621556246741008) (lf 8707773037675025088580) (lf 14698373275)) (node (lf 516143) (lf 9298239977124063477814) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 127556167467056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 8707664920497642422284) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 837765192095219736) (lf 1351843) (lf 1351843)) (node (lf 7315628107) (lf 122607894986760) (lf 7315628107) (lf 7315628107)) (node (lf 16040911055) (lf 1004413780866187334) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 9002947938064399990804) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3277139) (lf 1098968476816900132) (lf 1335435)) (node (lf 100616656707719) (lf 927847081589604376) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300615) (lf 127558314950664) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107241) (lf 990902975072010314) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946263563) (lf 3539327) (lf 7674737338654227218470) (lf 1946263563)) (node (lf 1941645) (lf 1134992876326813724) (lf 1941645) (lf 1941645)) (node (lf 51133398278171) (lf 1004413777510744084) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 936830091722391560) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 16913031292) (lf 7674674294856513683506) (lf 12013756563)) (node (lf 1515577) (lf 12214599734) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 1004423674323501094) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 1044956066809085960) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832345237) (lf 113259361976336) (lf 8707908146763358076998) (lf 14832345237)) (node (lf 1663171) (lf 1080969471739166784) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1098983324385181746) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 8560199054298754662412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 9002839860469435924516) (lf 10000375941)) (node (lf 57727649128487) (lf 8053850136) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434513) (lf 860280996711710732) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 1044949475577888848) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 1335320) (lf 8560118005998136262698) (lf 5301723147)) (node (lf 1071961176664227982) (lf 11275272232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 860278799299035172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 91262686642184) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 1080977171206242382) (lf 7674728341350577111096) (lf 3691192343)) (node (lf 12416630952) (lf 131954281152576) (lf 12416630952) (lf 12416630952)) (node (lf 7852564517) (lf 1044940128319766570) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 6789140486433576091660) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 9298086833846011674640) (lf 9003074078436385194076) (lf 1269911)) (node (lf 15637995717) (lf 9298239996915272777818) (lf 15637995717) (lf 15637995717)) (node (lf 8389501035) (lf 1098983324787834936) (lf 8389501035) (lf 8389501035)) (node (lf 3162419) (lf 7674584206371291693076) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 8707773020082839044132) (lf 13355901063)) (node (lf 128104447402149) (lf 8855220867485170778140) (lf 128104447402149) (lf 128104447402149)) (node (lf 12470512453668770955282) (lf 909804096918732812) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007157) (lf 1044956072647655516) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 11275624488) (lf 936849882931986480) (lf 26939175854089)) (node (lf 1466419) (lf 9298140890235679752232) (lf 1466419) (lf 1466419)) (node (lf 16980353181) (lf 1004411579561197604) (lf 16980353181) (lf 16980353181)) (node (lf 16980549853) (lf 111055640854536) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 79171279847440) (lf 8560280143281303289912) (lf 3959660571)) (node (lf 16980123835) (lf 983136) (lf 16980123835) (lf 16980123835)) (node (lf 7047274567) (lf 111057050353712) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 6789167508031340363788) (lf 3408145) (lf 3408145))) (node (node (lf 6509830169) (lf 85769960259608) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 122605478772744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 990899676537126980) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 7453367392674450538516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885804043) (lf 3424633) (lf 936839987327270950) (lf 2885804043)) (node (lf 11745452171) (lf 8043645193033766928412) (lf 11745452171) (lf 11745452171)) (node (lf 2007261) (lf 1098955282677751820) (lf 2007261) (lf 2007261)) (node (lf 7986896983) (lf 666609712007053320) (lf 7986896983) (lf 7986896983))) (node (node (lf 936836693155233932) (lf 12885426211) (lf 1098987168514752560) (lf 936836693155233932)) (node (lf 93696104730989123407855654) (lf 819750796135940142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942181) (lf 1062972118612672548) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1062950674377408520) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069845) (lf 7084306408210998558736) (lf 8560226106682844512324) (lf 51129237069845)) (node (lf 1564847) (lf 927843784262795322) (lf 1564847) (lf 1564847)) (node (lf 66527500738601) (lf 129749620613168) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522845) (lf 7453313345080875483148) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 95663954444312) (lf 1351717) (lf 1351717)) (node (lf 7315529797) (lf 108864469516296) (lf 7315529797) (lf 7315529797)) (node (lf 1974385) (lf 945864786217418822) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 6789149506826970382372) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p35648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5e16882cf05862d8c4d48af908a248aa989ca13157e2d9c1a1838b05320d741b28b3314e60dcc0af81d316be2d4c272872109a6050427a9217108a02d4440877302b201a498947838f0606ca98ac36514e54c4e07c89a8a62300ec1d2530f82624a941d2530d821a2b1a985c5450b324c2628e8672a60f1f3c415c84b10551f3644087cca60b17c4317530382564bfa980c22704520034288820ea5ff19a497ec3a50fea21e297dc10b158d4be63b58878a5ef17242e7852aa5eb05d490052f380c215d41dc52f181a6033c01343a587260e92977c4e50e5e13d2976c1d725d7057c0c5477f8fda1dfa96dc1e525b513e627284f8a5d317b42f5852aa5cf211443fc88110fd4b9697292e713d20c944f352e786620cac56152e586660ca41978a16a5c715ac2cc4fa387e610347d152e182061fba96fc6fd0e0a1b8a563c393007604bc95283a494372b1c50d52dd8e6249042b9852aa5b7139439784f524960e1a96cc39f0b7214aa3d7c5a100f6143c13c88550fc21eba563d2d9065a0c8c56352d995a60c9c5b64a1b943627bc1908a288ae715cc2b7871885cb07d417252d7859a2c22920c73124814b562af80530b0a4b4e03892d190b61d4e41f87528ff307e42b582288f631fe43d852cf81760aba07fc1e7015e03fa15fc37f057d4b362998584a59703844bb897f05962612964c2bb0bf317e42fa852aa58707cc03d827aa5834b049618f8f07e63ec2961d2c125860fc47c952c78a660e92962c1f704ba0c6411752c387ee4b067d08f9d08123e2a95fc40508020fbc8b952bda57a3b640718f66a57b03940748e8696474af495f8b1b06622c8a95fc32306562d0295eca13140e0c9450552bb808a04da7adc257047a3d6a95ccecd1dce08fc79152b78e3e1b0a95ad07b048a43ca959c37b0c9a19441ad52b187f20fd48c552af83e6021413d47f5907e1fd2956c5550092083a955c5530ce54aa608680392432484c097476b907e1daa953c54b0dba19ca952c7f70edb1f843b652a38812102c74952a18a36147435b529f8a26145435b51d78aea475a94ec5e106ee0b3405d82aca5371c8c1c2529989ca1cac22384f6a52f1e9c3c652958a92150c826529382061d9a948c39d09de0ee23dfc08504f1040e44387be81fb040c0dc80fca51f07dc022820e931f0b1c168898ea51b4a3429f853b23214a368268537209d4006124823d20014a2e807823720f54a2694491810a7a46ea944c5370a72460a943c12308cd0c061ba8300a50b1d343f85283806200ac7c6524786e2491a940c39d00b6035c1dc5257873a13bc92b8d18a4ff0c148eb527d804e477c1768318a4f702341f05279912e1ec20c4c4e509ee062493bc84324eb223c3bc46a78d521a9c295527383d6032c0805271a02a41fc11b8ee0a4df16c42fe422b83f208aa936c08d07c5475e0fc91d6a4d744341f99100a4b749ac8c0925b22e149ae93583f507e63ea2935d1a5081a3e6a934c5b507c60f7c00f86ad0a55499e11b90669e233c1478e83f31e2149961bc838ea4c715142cc5261873a07ac080805b019a0ee292fc1eb020549760b084a4a4b70fec1f98f8c885b13bc06b842ca4b302341f2525780c20ee292ac6ad08c212ea929cf051e3a10347465251a4a246042058fa8a4a310242078f8ca49f3e948da840d22f9493627281e5248e13dc925c7e91093212c424524983d60402923c1e5071147ce01f91f3004d491635281670695490e1bd86b3248317ac38c523f89da0dec35a8718a47b196c09182f4a477032c91cc1eb01f148de0858130840f14d410352358ac6015c1d95233846e48c6102922f80de48b63c7874d91121d32915c5f10c6548a60f7878d040d489e41288970edd48961288204a4471cec3f752218496081290fc1ef006a0822431c87b10c51d0e3a188770cd54876312861f0e31486e0868130a43314fc104521783b206cc27a8781112e210290ac13124271e4c3b4c8670ed148460a0867b241f056434a920d8eea212c441520b8bde18ca904c1b9036e0afc386831aa40f17c415f520586ea04fc33e83030d2a480e3e5889710f9480635584baa3fb0e7c8fe51ff8ad60984185805d045918de8f981368c6318c437f8636a3fb16e404b83e2a3e7045408981ce8f3347cc3cc442d8bf610b28fdc37f057947e627785fb08611e8e277842c8e931d243d151f78f421ffe41f87fe8ff3225c434473b8e761fe28fac7f923e7221c42b47a7910e1e9a8f8c3f721e11f563a487d4903f1d0c40f48598abe0ec23fdc5850e7f1cfc42c46658b0a140c33247c58e861f123e0c73f0ff51e6e3cd88890f8147be444879aa3db0a6c7b942b986fe0ae28f5c79b11121ea28f4c7250d21479e44387988f5721ec3d551e58ac216128f1c1df09ca110c03484f701e64786423876190da1d828efc147028a009a8eec4ed019a03240138463097612e42da83e2a3b71aac0b684baa3b318cc2a18634a3af018411651d58fae225c445438786e20e1a8e9c11705e947467c180e11df5473e309860f22c547368e6914107ea454a8e6c3f9081644f28e5d1cb22aa103489e51cb87f60fd48a251c9860a0cf2102c1ef0409471e0fc851d05d608ba8e2c05900ba073a4cbc2cb05aa265a794d1c5238e00ac0178f28a38f471474b80351cfd4716016803300723a028e1c1e50709) (ReplayFast.packedGroup 6 0x2d8c4d48af9267b032c13e933b8be247ea99cc5fb23f54cde2f382aea66b210c43b927510821f5c1ae8b3302be1a7c1a6818d0d8a09bc04d85bd05414cce40f87f2a65b1a7425140b5942602d499653318d8a4cbe43b88428cff091480d40b58cfe284c05a932d96822afc5af8b670e46077419683850fd2212426792eea6571fd43c452c98a92083a927c443135102d605a8b6725924c74927530390a22102927d1ff157e29cc927926503d62d7c4d48a1309a601a45098a731db63b8c23f8ee90a7a12049818e98a64b1d1c42052c9816a4b2498ec1e924c94c6e3a28788a627150c2cc52e5836621523b2c0ef0c321d9443852dd8bde10ba964ca13157e2d9c05a8a73249e4b2493252cf8a7a4bfa964c1eb135201a475452c78a864b8a927c37924ca07440dc81eb16be26a439084d3058a0b4c98e8af916c609bc1ae8295166648ac0af869f0866493a05ac0b506854b162f7862ca5631a7444052a98bde18d294dc7212517134c97a527d888613da934c4510c6149764358618a4a317c415d524f89ee49361a692418fbe2132919c1230cb60bda05ac31f016a2d9c1b28a731426074c5af872109a64bd4421887724661de634f8778a46f026c07e52338d8614dc362522183f24b728eec0c723b91ebe0f987aea4334b14115521786fa49f2904c4e5242d19962988664857b07e415e520586fe4b220c4c1d90311470e0179232a003400494544f58e4e13d250dc3712499263e1959204913f4944927489d87f64ac244dc031258d22663549240912f0ddc9674895a5ca286a447c2d3131d22361b8929a911307bc95447bf8b4e1efa443c7350c652206273925c90f706ec9044859872a2162436c0392431081e0f7820690970e7c934483f807648da41bc53524410b8e0fa82e2840307bc100438986e20e22156c377055909de0f9827684f707cc13d427983e609e227bc4e509ed0eb61ca83ac87670e541d9430386ea0c0a10bc1f1042d084e0f88212842b07c410a42af86ee0aba17fc37505fd0d261b9834885630ddc158420383de080a104c1ef04110b9e0fa82e68fdb0dc48e1438586e20e121c1c371070511761cc845c875f0e541d743b1872a0ec222cc39908b1116e1cc845a894b139c252441b89d6106a3c2c7ed0f091fae3f687ea8fbf1fb43ef47d18fda1f423b2c7ed0ec906ce42581b28efb212c3be480b9096202a3f0c84b106d1d8e42587628eeb212c3ba400b8fc2002a3cbc7e10f2d1d563f087548f931f843e44745907e1d1240ac83f1029208641f882090d721b4435480990da20223d9c86d0f65209e440882690ef223c4464831911e20c2401c88f10051f6644787d890a3225c4284747912e1d1a417c897105d209644b8824900b225c40247d7912e1f5a3e5c8970f95219e43388768fa7219c3e9483d90f620f2409c87b10251eee43d87ba8eb721ec3ad45e9911217a2408c88910211ee644487b8909f221c4274739910e1ce240cc88710311be644f86f890cb226437c4855913a1be2429c89b0df1214644a86f88bd321942f4450f90a2143a427c84f0a1d1e2e42a850e8f13214c28741b38f1206ca3c3c78703651e163c581b28f031e140d947478f0206ca005c74700151d163a2800a8e831d04005473d8e7a002a39cc73900150d1e1b9834686970dcc1a5434d86e60d32251c4e70945125e2748496893313a424c441d89d6107222fc39908bd4bd627284f489e3139427844f389ca13ca979c4ed25e94bbe0f292eea40313b490052d983f64b6294ac547252949fe2ba927ea533078c94c52478e5e491a957c5a7255d49ee1cf927aa50f196c9435259873e496290fc53b243d49161b99244a4db0e7c9365235872a48d292ac4ed24a9481e1bf9206a3b713748ed42bb86fe0aea160c37f0581083e0fb820e886313bc21844b789da12da1f3c39f07cd0f861cf83e087bf0e7c1ef51d383fa474a215c4ef085510a62778428885f13bc217431786fa0c5a18dc37d06350c761be831c86b70dec1ad422d83f208b2114c1f9045108be0fc822e85e307f417842f583fa0bd2233c3a108cd089e0fc8226862b0df418a431986fa0c6217cc1fd05f10bce0fe82f285ef07f417b428b83f60a2a1dcc39d07710f8e1cf83e287cb0e7c1f244bf89da12fa25dc4ed097512e627684b8897b13b425e52ad873a4bca91ec553251d47fe0fb92aca07307f491e4b5383f247fa33fc365142629cc5b3869b03a62d7c5a984e50e42134c33f814109ea21144218881111e209c44684970c7e1b0a1c7c5450ce502d65b3931326360de45099325016a3ef481c8a7303d20e3a81cc12b16be134c81c847f08fa40fc97f9030816b2d9c98d8a13157e02d498a5329878e03f2993c10b05ca4a4c09847738202016411540b583a60e2c5af8b5309ca1c84269814109ea2114440877302b201a44d480b50ef30d7459940b589ca13d4421888f0ef20dcc0af9217031a02d404d80f8a64b0d940938a1314e6074c5af8b5309ca1c84269814109ea4c8e0ab9321908a4c7e4408772857b089c116856f05794c6e5a09313157e0d0c668900d05a20b3c161931716c626a457c82950be2032c15e5313a6264c6c1bc8a13157e0a341c781b903d626a40348ed9263b0b141698af916c617c415e531ba626245c9568abf16820a6414d93172633439c86c840d1ecd)) (q (ReplayFast.packedGroup 6 0x1d020b4c16902d6009a9c8c31105e91e1e3b08786a71f20c4403538d90d218629c2cf6f1ed20fc47b5537f87ea43d29bac3d3268f179c20d53418caa1c62976c585249f1cfc3c74b6796ce102c1fc90ec96cf43c41fa910296bf1ce43c68208968302ec2f0876496674d040774af983aa4ddc48d4a738b2e4c124d4c0bb059203ba48dc4d30e4213da05ac15f0d3e0d3204fc91b013e02d405780fc92371de422880b596be493c05a49178e6a18d248ac6c510ee1f9205ac09f13522d7c9768a7316820dac5b3836116661a7c3bc82c915f217c439781e3016a246c48b84cf09ee210c42688770fd61b143f685bd063e2c8c10c932105761bf4342868305022454982532184320c6c0e39206a5db4c849768b66a6430dac04f52ed94e62d040f184cf268549f606580f896c7214c413849894e70d9404f477996c6027c5af844106d62d9c5af8b63099e1de45a081e526de29cc4d447798b8a133c395877894e72d040f2872b016a246c48b934309ee0b2c4268af90fd64e14446491989f24c840ac49158b2614aa3aec15f0d43063493a884309e50d1e102814d8f2e1fda060d1e109f1029693c875c813f2d7c93e937f0ba602d41c18a73016a49f41b1836716824dd44d484d10e5e2ccc0af81d706e2246c48b8919122a4d1c27b8841108621343eb92750fd6063497687ed014a027c5099385025205341918af924120a9c060834d068e1d1435087c705c94dd69ba8b5ea7171a941e984a4a6eb110c93e836316660d9c5a08a7309a24dd29c4c2810b754dd63978a7302be075c9ba84f6a6ff4dfc5af5387815a03f29c2c0cb063e2c8c9c28219041609929c2c31f1646086415c82bf04fe1c349c0d1df06354dfe5b1844126fe2d8c93e836316660d9c53984d127014e0e062841ca7032d04396815f03ae02d427b93431082213416587d70fd62be43f680cb063e2c8c10c82b9057e09bc386834705be0c5a9bfcb6314e649f41b38b4113520b545af8447268d4da635a84bea4fb02d49b48b6324fa4bde22892f6a6fb4b6c318537b8ba214aa9bcc0ad0152009a9b2c29924bd49f69b48b6314e62d9c5af84d30e42076405a89a924fa2d041b68443014613dc98a884d15f21fac2f8827d111a4d9415d527d89a61c840ec835d166649f49bbc15f09a607649bac84324ea028c0c6536994e62d9c9b48b5ea6df111c16a9342a6d3134c39081d9016a11042e284f71086211c426887710d61fac36286ef0d3e1864599835d16822afc44682d515f226a413e80cb05724d9610c8b228ebf177c3af5315859202ec98a533f807e02ca98ac38726b603ba97bc0ff25b70a7c07e42ef8d5e05bc177835a957f17841658abea46f032c5a5c27d23f52afe9b288710c31224e2e2871f09aa058434e83d30d8a4da4252477f8d8a1dfc4494383886603fe2cb8630816b02d49b780ff262a02d4398838316be2afc0ec84d116962d04397934309ee091c42687eb0fd92d2e1b380b48dd348dc0c640ff88664c5405a873116be246c48b8443086a26a45a584ef0bde033421787a30c6618d41da86e10d9e172497b80fd020249640da81bb2402194c90e40b5a5b62d7c3748b4103ca2d9c3909315157e133c27b93431086213416182cf10ee1fac57c89a9111a4cfc2f880cb04aa091c1b68b3323f602d407f80af0d3e0a3413f82810c56113c36283e320ba0fec7a5536d82ce129296dd2db26da2d7a9b8c26f054103fe16182cf15f226a406580fea6db10cc221843513522d2c06680fea5b72d7c3748b6714e60db42698b5f16822afc99f92da8dd30d945af8b670dd22d7c927937116be07ac21a936ca6e74cc427b537188660d945af8b670dd3133c98a8735070607fc3908a7303b21ba29afc56b04554d2e0a08158a62b4d7c5b18abf16be110498a934b268e4dbe1b58a72a62b2d8c5af84410e362d9c39b85c5099e1de63bc84f703b24c523bcc84310ee1de4362536d96964dae0668100a6d31f844485345a68a186299ac1770d6a12f2374d33509ed18761a6826f23f5185e30e86e90c2d4d9e0ec84f6a6cb075c9ae535f96c60e0c55f8b5f0e5611049af8b6726964d1c5398369168207949abd35726c71fa49b0c84909f14d1e0ec84d1268d4d7e220872b0b8a133c2788843108e21dc43586c50dde18641258614a6bb1cb41c3535b8ec61fa21c1c0b506d60e0a9acc0cb23f54d5e3978386a6ab49dc0c65347a6864d1a9a9c16103194d36065933aa6871cbc1c391e3a49613da3afc0bd08350e0e5398b5f09a22afc05a8a7316be284c1c189a9269a01a40ec84430146478c079872f0ebe2d0493a835f031a057c599531782be06321c1cb5f14e613441c18a1314e62d7c0ec80b5157e4c5c9a19019221247fc14c9351a1e210047b75317816a2afc9a593170ba62d8a1c1ca1314e62d7c0ec80b5157e1304370931726860e0c0f58b4106860cb480690e721be47fc14c8407269f0ffc7b45349831a49dc27b4383816a29cc5af8a13157e1b8498b81d909824d0c9a4836706c62d041a18b330706439c86f815f0fd2101c3be818ca68710cc2288b630e5613dc42687eb26864d1a98bd317268d21c63f58870a69b0b3c9a3534b85a24d1a3b8d2750ee14d2618f832d24ca2d029a3c36716814d1643784f8a6870cb43f6486f909221ba9a0c8050eb94cfe16882cf0586) (q (ReplayFast.packedGroup 6 0x384c5ea8d011cf20e4c01e86431a8a10341f98c7d1c5e0234a254e3f8fee38e63cb82068c87157c02981f50b4208143c687950f1e1cec42787530e7e21641d986490c8e190c03885830b0a177ca06872510562152719c02f040d38662af83950e76213c42c85a70b4210541f18e289bf3493c2c14ca18b42213a631c25d251d30269b087ce9377147417c43d5864226eca2783c707a9271622e88f5903e1ff23b2c53525da081a1eac37d06f20f5444a83411b590f56a2a8df91812014c1ca81cb0e2a10bc631837f04620f2c235848508fa120c4e28e3f1c66328471c8e4924f6157c086863f005a14c470c849d07ee117c411881b0eaa1f0439f807100de21642c1858502a202f41ea84170e4a002c3b282cd11e9513e19089bb289d515e27580c50365513ea2a871503960f1c23e89c5085e38e4a2783f91c31484e0859212a89b1d143ca49bb886651344dd944f138b1c2c0e1846b08fa12ea4ddc433289a11f44e283eb0796301471184330e2a072c38181bb0c6a04046ae80e90c26271c21a89baa8ab0df41bf94538aea018411749c5879610cc0e581bb020210cca268c151cbe070c38584bd0e0610cc38a86351ae203a430989bb138e50444e254518072054c909544f86fa0dfc1ef83e10a36005c117544d8e2a072c1be837f085e0ed41db822ea87f16b492c5371802e02ca97cc41f23f934960a682089a43157c1d64d1d894e4962688c7cf0eea055a686c37b06fa048c32d82f89a0f16b42eb4cbf81364dc261cc15325a92f9e1928323091b04bc97c866886431234a1f8cbf053230e4683832101c22f9a643cb3f05922bda190d44d0642343464381cb03762f9c07c815312ad0c8661c8d071a4a50fc65f83210e2a072c38181bb04c62f9c07c8d210c5e038430589a6891f1944179448da87e32fc68e848d0b7a123c1bd943f197e1c2c381837906da1b8c14c8c39081a122c688448fa87e32fc2478d1d85363492247d43f197e0a640cf8c39081e3472246d44d1a4a123c6888409091a3472a26d43f053632faa25c5b9051550fea1f944986fa0de419e5447830a04c2909c12f2426081aa22c55f2887014c1d95441807204bc9098204a59b157c966543f864207fc132543d841219a4a1dc8670f2550de1bd837d05e60bc428a8011041d0c86190837d06fe0de458d8aaf286e2bb2190c37d06f20ce41905439a60e1262190c3791a1a50e41908327141550e64f28323156550de1618d06a86b154c10753d78bc24f5a96ec44f25b950ce1b9869f10a150c63e587e2a85f07ec0fc82baa68319649a0542d933a110c59e542b8d3e1b129d9c02725e24ecaa14c0a303aa0632a13c66f0ce217e2a12d1fb057e0a0410e852a8ecf1ce43b3812ea68f03149a354238dfa1c3431754218cf6050424c53d183c602f49e884f8a83f00bc126853f283b01c4916d22d0409506e33d81410e4e077c0ab876f263e1dd441288451106126427c8695075210cca0cc579079d505e0bb86b509754f2e39093caa82b031c0648026a6b74d6c1c4541382be1a7c1a5541189860f4c21a91a0a733078c21e9398a81f1a040a18302a81b050433d8496a81713543bf5409a22e3c8c1249072a80f093480d54058a820e92a01d32f0d8d47ce8f9940320760924872540384ae094480651f39db23bf41258eac8de72114423887f10d61a5437986148fa313e49fe87d11099022e04581fb23e550061e6826ca7ff07640b084c726ab4d5497a53f586564fd2926c15f03b2246c34f924ca7fb0cac09f867d0605278626289e0a7f71a749b953f983be05629fbc67b0d214fd609f93eea7e74b0444e9173081a46a208ec121023a073a54ac4cf09a2130c54a53f1899e13444f053ef8e4e24660ef8918937b4fbc4e4843513794fbe221843917554e7e06a85ef273d4e468e39390975f2ebc5e053ed8bf6035c217536d8d4a4db25d7c435175d497626a85c50e3e0764220891b24ba4dca9cbc1d50e3e028c9cb538d90a24e329f5c0a303aa110c48d93e9a3c203ba9f3c1430d0206cc3e78300a64b034c11182be8f0f1e1c077477b83c60304078415589ca050499284f881bb057c1b981d50ef6061c06e80e10f024c7c0aa477b8ef61ddc98f874701be05529e9d3d302e20bc29f2c54b0ce54f8e0288216a78b17ec9e253e185724f7e0e3831ca7a740e49e982f2a7bb0f0421853db83b2110448d53d98d3a1b129ebc2cd0c314f5626784d515314f4e32c84baa7a3106c9e7c809108d4f3608b82f0a7974bd499786c28df31f4437c53738e424dca9e4d2f1057d4f1e1d0839f09714f1606b82bea787006409b53b7a76e05623b8c771030d20363c2880ca78305c40e753bf897a4ef60e087a2a7770cdc93293b98dfa1bfc9d7477f82be1a7c3bf818ca76f4c7c3c0525d908e1bbc92e53b580a2158498d53b384fe47ea9d8c3730fae1d1c1a5813905be0c629d6c21905760ae438693aca75f086415f93ad838e0c6a9d5c27d2673035c99c47ad8e8a1eb29d4c2110af209aa9d3d32f25e94e960e08100a747174c319534383ca4d0a935d26b21dd4e86413884496672ccc20d539f876e10ba9cec83110854e6e1c3818d0efa1fa29ccc0bd01dd05360a683a4a72f17145a053958e62174c91553938b2e17bc48b4741904a210427c413d83ce02bc07c413b827a04ec172816b8f8a) (ReplayFast.packedGroup 6 0x50dc6f78d0117ae0a646294bd785320e4c17081f1189a30fc13185a117ae31c444d8561265537be14d829918ed37a68f382149b7f054c5634d019bae340429e853719aa314c14e8de89a03375c6df85391bfe340463e829d1cf1375e16f8dd70a8214fc6f74e0d802200740594dd79bae37749b04e0980a211ea6ffc37b06fa123a6eec2e1046e08cc5f64dd79b5e375c64b4d538466354a6ebc2e11aa608cc01c8d0d1bae08143c988670f2a1dac3c68819021a36fc31f921b0cd6117c0bd86b9093613342708ddc9b7f0b7c6f74daf86f60df49e64dad8d1a19a2697cd2f054a354a6d5c55f00a6160c037843f0761369e03792d10b05368630985829b13157c2c143d5859a0b544fc436f821a04ba190c10d243619ac266845e85c30c841ea836f05c134b61e6810086df38641b74c9381b602ca5fad285074911ee01883a5250a01ba1b7c37d06fe1fe41308da106fa0dfc3fc82611a962fd412f8cd1007a08c42b5822f009a150410287950ea601bc07483cd1b590b861ea832128aa0dbc6ff8de31c32384c118825d1b422fd46d3945b0726157c6c481f51c120b842cd884f0c8219246df846d1b5d0b86a2a8da717ea014c0fa8da100620e4c7068dbf05c201dc39c81111b5e11ec0858c9285c3369c39d83b1082a1e9c0fa837b06fe0a2c72483e31a5a213c6d58085255e0b8439c4e0da8aa369c5fa80530e7607d46d08031072619049768c93109e39240fa8bf528aa369c0298da100620e4c03b8739022211bc6d74e0980621d2c42b8e0d053a3822976c64103ea0e4c08583a50fde1cec427873900ee39261bd837f0516369c69683b10b4e10541f18daa9c7f1ffc3c44e2381c2269a70cc37d06f22c8a69ac02b1a69384e0fc837d06fe4c02706cda71a9631340298d349c1336e46d3855f2895378e7048de3081a0a646384dff9bfe378c29c8e09853639b26ffc52f0a660a6c6f4436f87aa0dbc6ff85350a6633526ffcde30a8233da1b7c3d506de0c826e2c51b0bad36d640488289b33044439c4d91a41a055a3d8c2cd27ae1ec444b4c838bfe160a60dc5ad24d90dbe1b7837d06f22c8c19e8cd086df51541b78c1b1c12384ca2a837d06f2027c346833d1b4d306e5ff8c1b06fa0de4591833d1b69306ea248c1a97d700f45f58204984f014c0384c1b807a0e5404f8c1b184e1a345fa4c058d1a027a5f9c03902a60934a0e436f86de2fcc01e8c051906014c67894491b6a09341028795053e1d4c6bb8c711a6b03840374cf18726094471f889a990700f41c994551c12306e12892ec980b306c5f99361049e51245fa4bf38dba2fca5ffc37d06f22c8c5fcc33d1b412fce6f194551b8a2fe4017855f0a960944102878f0e7e160c2ff8bd58bae26ee29086728c870df42dfc37906750dbea2a836f1b8a378c66a8de90abe2fe4128802f28ba08121b7c36f28aa16fc3208bd50c86336c4dd94551c1a0fcc5ff8c050b42392469a464397aa190c67d89bb18412fae3c7873f259926ee01e82511c7e0e92321cbd50c82190c5f0855f03ea0e4c1f98ce11c92330c2d08bcf0f11190e320837b06fa0dfc9b0823104a2089c1148bff002e146c2d0828b17d516fe1b785bf19ee366401e89bb046205322dfc39328aa190c66d8d911c1a07bc01e8d0d137637fc118863f040a1e343ca87930fea219c44d866b19e216fc42746438c8626ec1188bf326c233ea5f9c9bb046234342af839306f60df41bf936119d618fc5f9822f0a36147417c801d022e0a2c6418cc3007607cc2d0932b07492fce1c9837b06fa0dfc026801700320be45f0852111360a2c3f78cc303e638624ddc37b06fa0dfc1138229003226ea1b7c36f17e6388aa2ec78f0e7e160c3058d529ce7014c0a980708c8751546c586431b212fcea2a8e731bde516c321cccd1b3600f45f982510c860812a2dc37b06fa0dfca2cc2f305e21474a27c019045d37be1bd837d1bde123c6c54e7386f60df46c8848f1c25388e1bd837d1ce6123c6cc436f86de378c5eacc1b28aa38240298cf7007a39b41be837f1aee0924102878d0f2a1cec3a9806f01b6038420483f318e2397c711808d17aa08bc0068c0f834202ca5eac51b0ab249b420a83b086df0dbc5ea8bf918420fcc6028e49181e16845f54c159bf20822607c3f3180a2ffc324837d06fe4d8411882270452005c28d8c0f07ca129c2048c14a89735146a54bff87e600f41c98cf103ea143c3c587c10f2e2ffc118820697ff51541be837f044e08a402680170a362ffc60283e3082a2162678d4550abe2ffa5eacbe106df07d4a2a837b06fa0dfc1b7823104a2089c1148cd519b6340467d804d002e146c2ac83930516330c2d083f319c20f8c20a88590f8233c4287436fa8aa2f541b78dc519b64d8601e814d829a08121b7c36f19aa33ec1f98ce10abe0e540fa8e49198616845e7878919e31924675840908e633c26e8c51b045d2f3e0188b338fea0e92321c03107fe10341f98b3286df157c029839528aa1c540e5836f005e4d845e78de9040e190c3c687950f1e34bc39d87530e7e392442c806f0b0610c406d85ff087e114c6e84e3f805e38fa9b0c02f072a4bb61a3889a9667157c029878d0f2a1e3c39d87530e7e2164038806f0b06076c05e860b0c022cca724c37b06fe38be2dc809705153516305858297ab0dec1b7837f1bde)))) (q (q (ReplayFast.packedGroup 6 0x213a287c3c7197a21842768cad18622efc65c943f193e0e5c251885f190a14d40f78c89194a312c287873f191e316e29a824b1b41312e2768cad18622efc65c943f193e169e2d3829719152efe6568c3109da13bc5df83ed194a0f1c1f98c9a988313b4277808d07cd2efe93d8c9e90bf0a6442f486189da18fc3208ca928ce3242109c4810425217e1098cad090230c2384c1f30a5e3282109ccad09461c2438084ef0536390c5df86b90dc648f4146829904620d8c1b58c4118f6311c6f385a10a5e182c62585c710be21848f3873f18c631441098c3d255a316c5ed855f1a89084e2b082a505fa084a5dfce43053632b45df8487294a0a6464054a5a9561afca54548185ea0d6a5dfc29b195a128c38987010c5e52945df948129570a646374bbf89da52ac5df5481a94a5204a55c60b29530a6463d54a58532311aa40c4c31785390e6568299186136761e38c66995b390ca328d9d290232b423e94a4995b52046ce840f195952962068c9aa90336742409480a93b036c2295481890a52926cec4a31972367429984851bd936762518e431972520472c947f1a86527427684ef07be166c2428ded006e36743f783a49b3b07cc6ce54a7854a3332a4ec4ef0ac2157ca4e4e7d803a04da6cec3990f4e213c96186490c7e0d146ce8de71cf9470e02891c2a94b10342078de0a947045c09b5473806a20da721ce43090251caa50c56100a2091410a549f8a6a4892a4ece11255a349aa4dc5610abe525666092ad19bd51ce64f947307ea326aa39c3c707de3292721d4731c85322627785610abe32249568c9ca8e71214a39840b2929526612b8d6ea92f1dbc0ac480d901a106a22bc45707561ce2a4ac3f91b99524e27785610abe524668992ad1b9152161258d569c2f13bc69592ad1c2d51ce710848528e30fd46f052fd89de11ec2c180db0bfe114a73bc4ef0ac2157c731cd1f255a381a72ac051183121be43786189c87327c1fc8cac9c4f12746754de78ca2330e08b82f699674ccc6754c1f89da13bc93d44a3983e11fc73184a31bce0fc4a394c7580ae158c1d84c1f8946379ca388e2707e2398c73b853d09da307c0188c75196611a472a863f021a390c33586b919861382721c4a31bce307c73b80310a7a4bf263ac4a31bce51c471383f12909128e721949118ea0fbc20384a2a92313b4277927b1c4e0fac23e8e62a91f077ca46c72725ea522e97386949ce313b441cd21b106719ac3efc17b0831128e7388e2680ab19043b6853d072620fc085866b0cd2074c0b0864705ce0b9426684a3027e20cc41c87cd0fbe1e149fe805501692ea627184ed09de2ec45d48143281a030ca44c8270f01521e320866aa90b12047315483866648423a1c7430fe5520627684ef07c20f7c00e852108cd51fe27684ef012e16e41f3547d8ca20bda738d4651ce1125636f84e088331ae42704417892a124c20c841725c951ee2208a2e818702fc0618738a8f321fc34a54778bbe02f4972547589da519a631c70903921c04387829b25761b8c08b855306ce318c51dc31d067927664ec9475146e134c51d5475898e13345205473a8e2389a721c3c71c8551c627684ef24f6519463a840d1ce1186e437861aa45b48b403a546f854a08529c2d38518e951b62768105021a042c6358c4b0cb6119aa35c1172575519e1d09286a70b4e1414d8c370496311a9c2d4670a6651ac9c24cd18b063344037546b8fee1e5c14d8205186d51a662d92ad1879519e01e829b186d4e16a32938518de12041d2803b1861519627684ef28c716b41ef538587e2102c6304b6796ce4e12323c6470d3e0b9aa30c1f903ee099a4f0c44b085d27664ec89e113b5351612b8d44a8bf015c10a545d8ad63862a2dd215243d515e1a7830505e1515647a8458a897184c41b824b1bf150de1e5826ca79b1aac25b539b8b5a0f8a987c3c70c6121b60f7886ca5db146c11552938b720f928f7c257203d39e60f788230f2e21b2724c55f00a60ec270cc3050459384e2b093e29bdf157c2c24d8ba3de1cf26a9c30505e934be01a802f1d11333610a82db0f761e7264bc23304091e6e5f38daf0f35314e3948385199a1a425fcc87d0d291e6e5f38bd705c20df41bc8d8b18a6325c3cd82fd17f11e6e1708d530072042c1708d2f0f3530b629f8641040a0b94081878c8f3730b43c6820509fe13ec172879b042530b68f38103185934be1498d2e98ef0fcc63b4dd783ae4e6a6d7c5411a4b00f46924ceb822233aa680c541007a082267dc797041133ae324845e99cb515c42a4cd1859a0852666c7eb11091f263e4878a97cf2f5c5f3944919a1330e0bd930e98674bf4335405583e201fc02a800a97cf30cc66682e105fa0df41bf829315da2f9c6614ce1821600ec097929305c9336e942807099ab1d243fb49e782a6279a616c2130a060b925ebcdd71a022f5c6168c32987f1fcc1d24c2d9a1a33ac66a837b06fa0dfc17882f3020a007431c85210516330c14f8cfb0b4230b41c982e103e21e242b1856107fe336c67b83c319c930b6410845f09360fcc92c8ce097cf0a946634bd79bfe2f5c14c8c7c97af0dec1be82f105e614841bf801d051618e40828daf1a020b845eb8c2d0532314c61f8c43054a00ec1be837f06f22bb45f38af0985b0a646164bd786f60df417882f30a420dfc00e828b0c72) (ReplayFast.packedGroup 6 0x7bc0bf8395017e214c695863f090a344c41c83a50fde120440c884f1a3e166c9488c411a4e345c6488e271a15214e2bc8c6300ab214c6898579107214cc1d287f310ce1fdc3b680551a36284c68f847f1a5618fc7384a1390a6344c27684ef07e2345ca32927b1a4e103c61e4853878e11f468f8d1907d6345c60f8c3d28ca101c693405580aa11ac689405582fe0e542bc853310720e943f988670fee1db43f7810309da0e849438d0b03ea11544298bcb09c611a42368d1f1a56190402a485389da04340858d1b28ce342a41cc03b007a217c66047ff860a1c5c0e68c8a8f9f10dc56b46479c92180e3ff87948a0736cc60c8183805a39ca0bfc17f0a62385c2998d9282ff379c2bc86030c8e217c0bf818302a61f3c687418382fe060c70b86030c8e47fc281825d1a1e1a345094503877a34520c1c48302ff140c701846d0a06380c2778183255a495c1c98de711361fcc43387f70fde15e4301864710be00b40bf84691a3d140e2818de70c06191c2bc885f24ae0e4c44d87f70eda13bc0c192ad190600b4098847f10a6347a281c45503060e7492b83931bce226c3f988670fee1db42bc86030c8e217c016812709da385c2488c031071060e92b83931bce226c3f988670fee1fbc2bc86030c8e217c641802d16c605fc70384691c06060c2818ac71a2a379c2bc86030c8e217c0a98d0f17530974182833e83070e4c44d87ef1032040c6df8ac7029639da0bfce170eda040c92b83931906049c5e884e309da130424883a108aa4a1c601850303ea015641f92ff158e19ac172817f030601542698ba896c7345492b83931bce226c3fb876d0fde15e4301864710be00b405f855308da380c23f8e0716c6054c687825d041e003c65c833f060a140a65cc81909da13bc0fa86491c4e213c6fb859b07cd2d8e641812d10a7061414c8cb88c8f13bca4a46039bce00bc29a92250c8e380c4298e170c7e34241cc8de7005e094429a8bd1017e138c2bc878d0f2a1e4c3c788190ed61fd4433873f1136160c2c292570c061a242428b630a1d356e01785351a8a21743cb949e90a715e44298c629a1313bc6ad92ad1a11214e64186471c06379c01782510a6a51444298503242608140a5878d0206206473b48539bce191c70183990a6a02fc27786510906495c44d87f10e7e4a9c42992ad1ab635147084d938906495a429c651254e14d46f380bf1a12349c6a2924f1b25191e323846d1c2d191e27683a1250e140ca1c8de704a238cc3c98867005e320c616878f0e7e1e3408186410a6a2f4405f84e309de19a433592131c861a2c34493fd0c8e4ab43e68d5b10a6180c2c154398af211bc28752918b36167c6208d16a4af13bca484e778c920b9422e940f0d0250e2641c10d0216320c701865b0a05390e68a8de704a200bc29a82050f2a1fd41d283bd1a25364e6d08de699170d3c15e4c8389da041408684671c05300e276863f0c82380c943850297d3320c22948798a6a512a281c4ef17d102fe2af85610af202fca498de70a06141e242850e8a07157c2b085071c2e02fca498bd10aba156c27d850309c600b443c8c8b244a1e343ca879310321dac4338b6308d6380a5b1c10d08ba04bc22f86690cd60504345869d16c521e62b0855f10f202fca4987cf877a141468a4507817e120ca49450584ba47fa05fce430076157c2b08879063e2f442ae84fb0a061414283855909c613bc73b8e17074a1fbc3fb88190eda364c9569291009a379c3e78d0b28ea380c086845f08ba2b1c098873902c2050424c8151180602fca444d939c8600ec27d88790abe158473b8e17074a1fdc3cb87ef02060c7c2ae85030ab2345492b8de70f9e364c32882f5013e00642bd822d040a097464547cf80760e943f788190206042c56382e502960c0c3e7846d1056380c24c845ca4af0bec1828d9302160b9273bce4300760d1c645855f0ac221e42ae855b09f6140c2ac92ff0d1615ec73b8d1525220f0492b804d1bce11ec0748d089cef00ec1d287f310ce19ac97f831f17a2138c27792ad04ba39dc42987cd270a364c17f8305155d4e1601d83a50fde040c08582e527fa2b1a73bc25d09da1a7455c4bd189de2f449568bca868f13ec28183469c87157c2b084fb0a0615e442f850f1916121c01e8e17068f4bfc1d2857b068d3226a1d820497d3364c9568d0a90f315842af8d0f17d251d46f38c89005a380c08688789c0713bc68d92ad1c0532266448da98af2318a644c5610abe343c6028e16980713bc5a3847f098e39da5f4c5610abe343c6d48c8917d2390c0168c029c8736a4644855f0ac2343c5f48d930216379c43cc1530abe158427d85031b7e04bca49876b090621e46d68e1697d3158427d84ef255a342c5f483bd0216054c56394929bcf13bc60192ad17d136a62438579024e084c64585610abe343c27d85031c2e1a342429493007a4bfa687c4ef1b524ab46874da184a238ca65cc4ef28d132868f3874a9923143c08b8c91193f00fc0cd81369923143c6569385090a315a645c4ef2935318e243850e98971d544004bbfa70a315a2d3c24b04a22fc2287c85f094632142d3850e90c30c1417945a78a6a120c64d803d074a1fdc3cb8837191d143e6568c31177e32e4251885f0a1e326c642803d197a218429a83a509da50fc64f83970a6a07bc64487ef0b4e)) (q (ReplayFast.packedGroup 6 0x3ac2a03c60b20c9500e029847aa7f74ff4a188384a7d300b47574873818621ca9f3c71d26ee4a2a9edc38528f21f9a9e8c1dd26e94f0699184f8a76715842c1539f83ca4dd29cbc1c701f14e46977938ba4961fb29bac72f26c61fb29b7d2d100dd4c560f59264a60717ec22953018d4a4c0a97fc44d02014ae612b92b8a5fb10848fe52dd8eb61e72965c67d0d294a46948904907ee410a948c3f30812416a943d2e709f1495e06582b8a44b211c4358614a42f0ad42fe5215a42a410c1fd8f40a42b10341f98f42a42706d40e080f8a35b46448d683f51f714776018805129423286650806ea3b710849364e7782822462739c64102160b9a738c1e701f10ece08583b299a301443f787f70fe2479c3aa873f19a1390e166858285f3145428883051c32006417c4e3983824772719c03528b5389e2998dbe9c2f50bc9d94e138bf25092708c4e927cd05560ef815496830b345a04e038a4e485a6d6c5311b590d1e01e83469a8b14bc6a24de7898a4fea6ddc43d27a11ec62f087b097d714cc5f54db380ba4e426d4c445272d2afe3968abe9b27078498a48cb83b2232a429c1e310a5360601a82049ab700e41024d4f8a664c42697c0c526e934ae0b3938a935307844d44d2783c64dba691c1f7260113d627284f49a371c9c4c74d198e6a4992628c14718a1345e1228e1293c317bc4f04d15807a34ba48dc1d91235226e1c9889a8f7f07cc3df47ed8e5e1fb2109c1270425344e06692dc9a1f112c9cf4d0b89da476a02ac0551a4534268f9824704aa3ae267fc07b0b4209e2665c4a707c933062b285670e310c0633e8300997309942a4826a995b13dc9e7841c99231cac2e2940327b5322e0b684ba99071c34383865d25d1318e0df81b70345016e02d81ce98a3087c18d4c4784a60964a034c4183ce03240e746458216191261ec5610429300e8b6916f0d7e45a25fbd34105ed2b5e27780cd039d232e26392f491932324465852a9437075c0f081dd12a1284e2f9852a90a70b3405d844727d24a6241cc72f14351ffe04a84ad07c91de637f87070dc51d0627693c08c3b056c0e0861c8a0707640c644a18e4e4fda1d9c64105c9053639381df0e825032096c57918c6120c0a6812d19b214d42368ddb076604342818c570942191238bc6510ce5191601c92150409140e0a6812d090633642368ddb0a0637b401c810d03de2ff4322878d293d19160bf805309da50fc6e683950e7202142d3c2971a65140e0a68483025a336405f8bfd1ab6355a24ace3910b904b6241857910be0ecc0a6846d00aa05fc6ed810d17fa00b424a8da502a639cc3a88769025a0a6462b84a1830a11fc6f0449597fa1c4c0e68701037a20e412e804118ae0a6c250828d1aae03e431791fb25950ece0a683b3092a2ff412b8d56892b08c48ff43b3829a120ca428cd8829b15e4631814d092a1de42d38533007604341d287f70eda1e5c10283b2829b12540a6831f0ef2169c0bf85330af2217c01d810d074a1fdc3b687551ce62f6c23f94470a05125656b814c876704c4276817b092a19120a6c3b3029a08c41a18055029a08c41d9847f0af2121c287803b0a660e943fb876d0ef204342d384a10e2e092c62394471ae91c5e665825717c9128625087170e2607340e4870f10720034146836723f64aac28e92188c8b30dc0c28cf48943194418282f505e600643ff43b3942605361d9803d0a6605321d9c5a702fe14cc02a8579076630dc628885f04ba00ec5ed83a50fde1fdc3f8873b0eaa1cfc42943b382fe12845fb80bf0a6615e46568033074a1fc439f85850b061c943fb87550fde1cec32f80531c9236ac1d9847b0bbe4fdc05e847f1106140c40583f9083512860bf80bf0a6615e46568033074a1fc439f85850b061c943fb87550fde206439d8779021a197c2718c0317922f940298e49184e0ecc23d85df0296054424993f7017a21f4442878510a21284322845e980705fc2998579195a00cc1d287f10e7e1fdc3aa87ef0e76015412e885308fe102c60c4853817e16142c187250cbe014c6138dab076605449fb8883109213e455d47798b4e05fc299846d0cbe02fc2bc8c6b195a00cc1d287ef0fee1fc439d87550e7e1de442985850b061c946098053184e0ecca068bd1a7ee2f2e412887c90a711b4a4c8c128ef315e4656803302fe14cc1d287f70eaa1de412c8c128ef300cc7398c128b4f05fc2d38da9007611b43bc8c130a660e943f8873f0fee1d543f7873b017e014c12b8dab25fa38da3bcc46d1add169e6d488530ef22f442d38bcb19fd169e42985a7180611fc67a4c0389da50fc1f88ce28b4f1de442985a717a30a7c299803b074a1fdc3cb820519fd2f2e1258d8090a71de40bf853300aa15e442f803b074a1fdc3aa80411072154c107829d046230947398dba9073154c41c477980aa214c3bc8553008220e612e820e8ef315e4243850f007614cc1d287f10e7e1fdc3cb876d021a026c2de85790e261c0431784ed026220e43bc858116b22d745b1c72727fd20e605f883890a7214c5098ad784b209545f84a139a9e095c5fb485382fe14cc05f857910a6217c01d83a50fee1fc43aa873f0b06182c6a78e7317e1214e29980bf0af2121c287803b074a1fdc3f887970e7e20e62c1860b040a332a02ac57900aa143c6568c3d10be33042378d1b0a6a) (q (ReplayFast.packedGroup 6 0x18a51dd54904d1285e51d826a93eb285c16589f4ab1b1c543869547243209aa54eca9d1509562e51482cb140549169228a0aab1309a42ab81f91425561e198924594220b2c4f94fef9fde3fd41f98fe094f729ec9228a7eab0b1c1c386826904da07e4aa48027060a049424384850cba155c5095583947a289416589fe9c0731447015581a512080c704557f8cf620c2801c903013e0cc44614e09a0063acc7049044aafb07f429582ed26f1547e0db951eaaf70a841b0828aaaf328940e98a80aaef0cf412e831caaeb08342ab557383f607dc1504c098bfa16cc1504b87970e110421b8b8497270a641324a9d94c20b2c54e4b6d973e2e745c98a8516da1cac0ec8c08aadf55bc54b55718a2617f2ab7c2cb14b954ce59e8b6396762d8c53347eda7221fb426087e70ef221fca99556d8ce21de2ab5c67b163955a68ad913f2acf0fcc8a855658e0e1c34293865d08ca009aa90c51f2a41552638a87070e261bfcaa4556386b60db25e0cbc1273e2e7aab0d39f2ab1557e2d883e2aabb556459e555b97822e741658b12aab32d74aabc2cb15e955569cf8b38aaa71944955555196062e0c6978b8caa9f022404381ce9303110c21a8980aa9b047c1a882f0aa9710d455a55498ae608baa6dc67d29b5551e2b2856f04d555165158a23143a133ca87939d1a55550e22880fea9ff139438e950f1082281ca7f8a08a74b06d49d255418b6249b2a9fc119026d54f64978435125554ee9598672aa7311fc2348c82901b0f4c0a0880caa6f0cc4a9ac4d1272154ce32f8692a3ab4754a1553018cde1972465c4e52602232a97fc0cd25fd131e26381612411364633d81411b221a520c4c4d10311536e0ec94daaa6315e496554d189b65342a97c4d324112fe61958bf8a91753ec33d948aaa5b0cfc93253e183f607e40fe93e09d8f3b1c1249002901b0584406552b83f207dc13255298b2e09b2a93c51d0a4217f2418c4eb1a561a94418552582be1d1aa91c319062e051c11554b1a9621e02a8fc1c702014e0ea8f831c97f3077ca7d92e70e4e2fe2041c377100a03149c193470e8e014c041874caa43148c2fe551f837e0d6a34dc66f0dc50c060ef84e50cfa04fc1ba872509a64bd44228841263e1f34a19885102ae0c049fe869b025200b4173805100de1d4c3e3551d807e04daa8dc1f903fa0c5a0c5c1d325ea2114421931f24ea062c0ab483190622192a8cc5650b31545e017922f1b41545619b9314942717dc50954d188c2322aa07c031281d1b1ea6f884310ee1cac2e284cf29a21a3436353bb83fa0e8432d852a90f70cdc9dd821910f52fe6a7093a9259520961e682688dcf20945fc469783f607e492b43ab83be53ec4228827263e19ec0a0849927de055c1d5802d00dd1a4e34b86e70d25544e33d86949a13342412991f2aa1f1c84a875511899e478c446550f899e13c2a86c45101f9542e695938fa71e34ba991c1df027e4c8aa84c269255a0f3a1a4c69f06914e9e9d3942aaa0f092c1198ecaaa0b1c8448c5065aa0a4192340c69f0d0142a622885910c614196832823321515416125823f2005540e12b823d0492401a4b6c96f086a25b2a80cd910d214ec60af869f276153fe33e9432a9fb110c21c8b0ca9f71c9c27c5323a64613caa7cc4bd29ef11a425f4fc184923f02a7ac4d101463e92a79c13f263e21fc0ac8257259553c60ef81db130553be3938ae6a9db2c7c53794ed165d4c1e2488455260e077ca775307963e04fc98354ef8fa253ba983cb1f169e19f49fe9307092d53be0a68b1ca81f014ca228c4b989601ba3bacfa70d1a3eaa37cc13f0e4a4fd49fc86130eea220c965468186ea1a0437c940ea9db057c09f8770a44f489c0ac53d186624f42a75c127092153a639794bb83ca52eaa73d04b04923c2a78dcf1b04ae092c75954e5827e0c023a6c06f0e7b1d3439e4f1ba0ca092478d538b8e5e4e2aa71c72729c3077c3e854df8e5613e2a6ec72b09e11dc60e9877102ad4d262689348a9b309a4a6c826ca9b713dc42288430f9a49d418181a90a05536610c833c98133024a0754d78abe1d92a63d4c71b115356029936fa6de3622a69c67d06561a52a68c72b244a13e2916c02f2459533e08f81cea41b48340ac51cba3963e1c7bd83f31efd533635d88509def0fcc743926d1ded532e15287bea99300bc6d08053245d531e42b94c5a3ce517a8f0c03d040937a66f4878c81d74784075545f8ac6517aa61d1ab1f6a0fd48c654c1823e516aa5fc7b90f1e0812a5ec1d7111952ee268938ba71613daa5cc8310fc952de4178d2a831706a40c554b58d3e511aa59c15d0e8952c63e68300a5034ab494082b8a95f2d244d3843d16b952b604f895706562662a55c09f16420cac50851cfa39e456c305915895b32b6421a8ae0a9530ccc51354a5a94a3bf411f8ec0a94b095c11e9090a93f094c11d8ea6a93748cc18e4f4da09a3d341fa905ea933134c9c84b87973610d45c3549582ee0d6a948d29120be41341f89070a927018411554919d4e08fc75c47998ac252843cc8582a7f71ca40ee93faa9132cfc9cf8b5ca90b289c9c88a3ca8f32cfc9c88b5ca8d3050409f8b72a8b70d4417b54518e9601baa25c60b2301511e33e813f25c950fe39381df09f150e621a93d0a86347ac10a5407a862183ca035431a0e6184c833542587e6) (ReplayFast.packedGroup 6 0x48cc25f8a2293eb1c1c2ec8a6715e22cdc59e81d329be1b1c4208b43100a0d8c6979233097e2cea47fc3f51fc91fb607a80f70fd9232e22695430106551c031926f04da0f1c14c91ca8fdb02a410587150e261c3462891df2b1a4862041d543089a549c1e3843300c6036c11887070bb21c3418f808303ce0d94057813d067a484c9cb80c7142e0becaaf8c0905420974abb836b198648cc0d184bf09821dc439287ed2b064e7c5c047ed8fda5572406c2cb16291fb6392955503be4bd433d941b0282211448c882710fe00b424c869500a6182c2be806f08f61d2c84e91e71a2d1dc6aad958b273e1a060ef8ba3172e17146f34083863e550c2269521078e10cc38386ff010607aca8a836706ba1a040fb820b0532484c07c80c7282a557c3a084e10ee227649f9477189c21dc42708b5714de2d8426693f28ee31dc453a84cf27e51dc60ef94df108220bc3b884d327e51dc65ad8b4d166a132c695474188c612fa373c5c526e51a06aa1844d2a4e55c433983c70866018c38a87130bb209a4108959b2a92003400c80c9026e03e40e7809b02b6027c39282ff141e53fc50a42ffa60e130417f8b1f169e2cbc5b084e90d010bfe0ef87d10d42298a041c31f2a861134a909527078210cc38385d90e1a1b9caca9213272e55dc16f8741013e1c9404182f724660074aaf84bf05fe1dc45408b05170a2e545c781d306ee13ac062880c8ee34feca7d88410fae201453d955115e22c9c59d867b06ee232a041d543013e11341e3843300c6036c11885d9142e03e40e89245167a1c9453394fb1082139459c941b029a0504094812b0732246447f8af101062cda3a0d5a526ea5562373c33d063e550c22695210866018c38a87070e261bfc13481f90ae6087c18585fd0b660a8404d80f501ee4de43a095612a650bfeac189d709a22e02031d5430e2a1c1c38986ff0e1a15e466083cd0b2a0f2c1e280fd2a3e4e94057806304c24c545a282ff06da1b9c62883192afa48cc2d884bf0ee2568404f8b3f0fda55623b8c0fd0dfe4c54057809b0ee2561ca994771aad2183c8a283e922a91b9e10880fd015e026c5919549019204040e886e70ee22e6c5138b9f1a362daa3b8c7710fda2dd4ac14771aab654d454e46e796461b9c04f87250ee2560c4fa89d708821344a6d47718e4a263c58d46e7859629645ac8a6109a2556a17fc3630e1a0f3407e951f00c607e41309543078a2d143739387079616542bc82fe8dcf314418c82e926f10bfe37f9315042203f405793a51646552400c80c9026e04040e882ff290a1b9c5ba8b3f1a364e4453b84d316ed0bfe591870705260d6ca9d82df207212442608b590ee22bfc392867d2596480c17f4b59859629649c88b1295ff556c2208b6c94b30b2c9ed867d13ea2bfca9b8a58968b0e7ca908a39819a10aa3b8cb6916de11048ad4063879a03f414c80628dcf56645cf4063878a0f34a8f806301fa02bc04d93a50dfe1c5438987071982550c38682652b4654842fe926f0a4a4de43739515063a0b7c09182e9097e0db45ac831f0af22f0470487710cbe1a4c43e88850fae1fac5a28a392b061fb45134e098e4e1ca45cd4bc1975e2f025acc12305be2d625c0c9f91442287c50e8a2306ee55fa5acc7070dfe1c543898cc124de12fc18f8579013e1c943b8865f0d26220c43e888510921f5c3f58b451472560c9fd844129bd2d1653d87ed2add28e60e983852a651dc618f8779098254cc9c895588dcf0f3407e86ff0e2a1c4c3838cc12a86568c2fe85252a420f14a8f806326f249bca938265063e02bc04d93a507961654118833d06ce0d7417986e70e0e176404f8b45097e049427081270ee228bc51c941114791dc6a348b590ee205840af8b8096b32a5ca0d8a8e968b118c5ac46e7aa4e1bfc38a87130e0e33042fe85b306ba0bcc1b3867307020f3407e85252a420f14a8f806326f249bc3734a89886e2a22373c3cd01fa02bc04d93a52a3e0f2c06d87070dce12fc09284e1024e41c44ec809f168a506ca764b4596aa3b442678a8c8dcf0f2c1e6857908aa11bc2318469013e1c9483889d91c121b9c21b8b448dcf19ec373940c9da313545aa4e0987960f3494495811c121e4498387bb23860b5c1528ed0a0e3429c307918b215a41c479085412385429e9448f1920c6470c85353db8e524f6aad2c2cb03ba075c4e84b6f8b8a2dba031c0c900c5568e13283cd01fa547c1e285950dfe1c54389870719821c342f980cd08564924031839f067a55f418e53018e0e1c342329300ab43561c59f4cc3a8d60d84661559581ea03dcaca4b738abe35125acc09f16e62d62ac3d587013d567e029959d805e48c25accb2116ba2cc45388b5906ea1c9c465522f805e48bc100559b80ba55225b9c67b0cfa2dcaaccd55b153a52645e353fb83ca56625bacb9b27f62dd2a42d58327e25212accc1d903be275aacbc7150e2618daacac1f7015202b438a87130e1a0cf412e958f23be0c74ac6d4cf26f130262d9828a942f0324a9093972ae6285c136826b2b1a082caca9548942f54849cb95730e2a1c1c38986ff0e1a0cf450b857304ba302250bc269142e082cacac2e928292cb60b0815f1659564eab78a80ab2313443505533aa66027a9cbc1b7272d563e064814700c5562eac58a42aae31444ab8401b8036005c006821f23be))))) (q (q (q (ReplayFast.packedGroup 6 0xc0438385d90e1a1ef405e8dbb07a20e5c032810f066e49941ae81b5036e330c18c837702d70b7c9199413097e2cac5968154821f4ddc1ae8b1880cb077ca7d884510fe1f34420872709ca0dd433e813f27ea5384a7294330d221d1c032806703e2190408782e702ba05aa3dec5ef26ee0d7459447b78562110c53a809f056225b418087270bde2d3457d80bd06ee0d7459a815f02aa2d521d5c35d24650ac64b68063013e26ac4b483010bfe0e0411882dd0f7a1d4c3db873b0f4e077c27285ef00c61c344d6884105620c7ca56898b133e0d7406293b113350ac62f7898b133e10d406281df0e4e26b4420880524f2134c27282310bb21c34463841b075648d43e882b113324abc19b93b092db018c18085ef12da26fc58649cd80ae085a4dfc063060217bc4b6809f137e299c18085ef0e0e018c4b685d9013e26fc5a1872727f626b459b8c871b760f441e98b3b02ee53e24dfc443199925b64d28afd27f625b44ac895112ca256c44687e9109210d448d496d933a1cbc1c287e9109227349e889bf135a25b24e1ce2f054126be0a0920d27ed0c06180836513850c0603186ff0e1a0c044e1833724ca0d741b381d1036e0c6416f8b13135e295c1668a70935f027c4d78b6516ba4f9c59849af859a2bec58089af15dd2c4e4b4809f133626ac4d289afa82649044d6c71d25150c06031823113860d741b38301013e2c4c4d68b21059a2bb24d6c9af14e22bdc5988b6502be2e543bb89ac935f0cac5808447135d0c064ab8999134e176418046f98b8a50aa180c09f295a269437c8969060226aa5cac7cb0fae4ff415280b496ef475405a49af83c653ec42084e5172a2c845388af716620dd409f80bb2a4926364d7898c94570bc400c8b76940b28141648a2aa60f1db442e4b0da48a2cf2501c0bd01762c324e4ca0313914b5e14c8268a48b0b2457a52038e3a1dfa853c26d061609a24b5c1dd03a625aa51dc337053228ea838c5a90bad3b469bb8b28937f10d44df4ce583c653ea666cb171745330e52b8af915dd321e5339377164d31465a18b27286619ec59c4bc1859252ec4e84ba383c64dd25cac1e329f6211443f87cd10821c9c27282cd11de23ac52b8aed06ea04fc37c94e129ca4b2c9e080df00ca019ca50810b0e8e52cc3d04b9189a250a24e3c5d50a5526be4d782d5138d2d160f2872f2a2125ce4dc94e912e527364dc89cd168a0794397888d0fd221244de84f681d703ac27b4b818e4e522a5bbc0d914312dae706951c962f0cc416489f295fb027c4ce833112ad26be57e8b6a864b19f419293da935b1354a14498d935a26344d74afd859a2bf2463c721195922f646382c911792c4e5088b0f859a27ca580caf5059a2d724e1c0631367270c4d949c785922c024c6c2cb131926ce4d9898a9387321c16a82cd15e126ce4d382cb133926464e389b31321265e4cb89c2938f271c16682c91721265e4cb82d51729271e58182d5161d270e5c089c6936726cc16589c294072c4c1648b9c939728a41648a02932f2e6c1648b1092c325844cb8b9f05922c5a4cbc99725ad25865bb89ca87ab25841ea8959059625525cac2cd160925865138961059228025c0c993059626d25bbc99713712dd6009801f01652dbe93281b706352db619b835d05e12da6006937096b3383417b469b8e0e1bfc34d4b4593922734269897295ff193c9554a9d818a0ac24eac9d7064a275253dc7150e261c3418e81cf1432516a53bc0571999298626993a694b3152c2eb4a198e2a1c4c08d94ce8d8f29bc57a8b61168e2c7c3638b2e942f458c7c2840d22851fb60498c088d8f074c1bb815f0d3e19f42758ce48acb183c8de40838e520e12031c0630106188496d408381064b6c03142ff88da12ea041c0630b5211342fe85650ade0a6c134406380c6020c07e82ff13e91a0692a925885ff020c03186ff0fda020c07e954300c60a6407e93a5067a0a4c05787070d01020e04195430dfe10cc17f93152b42522217fd543089a55c4a909527078e020c03187070dfe0c7c363836503d654541b3835d013e19cc17f826903ee082c14c921301f2031ca0a955f0e822d742708a7109a24fca17fc3c708661c5438985d90422566caa4800d0032032409b80f9039e026c0ad8b5d0e4e0bfc50c89dd27e2536a17fc72705fd1b1e18f954308665224041c063010603f436389f5853209b2363c06301061bfc36387edaa2a49249b280c914751dc62b683b88d8f018c04180fd274a0cf414980af2a861c1c14c868184d2472410f835b06da1a0438386ff2a1211f424186e28d0303f414c80fd01524e94a8f93870d8e2d1434083ce8d8f09a40fc80fd01524e94a8f9387073a0ef49bc9585260211b4ac4468188d65612041c0632a86036c11887150e0e1bfc2ec870d086611341e3952101064c54aa3826d28c209ac937820b0fda079c057813d24264e5c0648a17282a48641b59233022e12fc0d184c10ee2561c34086c72b06551450f46c7967a2d0c0ef86c68d03556c340958a8ee31dc4392955d273e2e0439281df29be5554422867b0282209c43f869512321264305857d1197014c23d91448fdb1134aa180832a8e49bc031826b28c209b437f93152a4210cc38385d90e1a232c59195870fda484c9cb8319013e27d4ac189f9143e4feca6f86c7108228ac40283631a5e) (ReplayFast.packedGroup 6 0x2722555d30702612a9e39581e3088e13e203ac331248d01ce03a800100e525de4bb8aab130a0b2456845718ae21c624bbcaa705aa0b2c4bb4aa7954e0b344bf42c183f20b029abc1e112e50e1e0f08386a4cf179c9a39267055d4d269ad80eea68b16d41ef531b8e0e1bec31752f38b16164435352c1a1b2438c20490e692db07944b652af8e0e1bec319528b898213d2943c3430631499e40587b48b2716342c986a6825b04b4251525b8a820434a20524180a6182c297825726dd2ee65238a510596292a5d0c72b0e422e82589cbb91786133454b4b1196222c4a6d9c11b1b6536a61668da8a13f16cc84f4ccd8a8233324fdc5bd13f525ae0ed896a9c131c94704523586565392917c6ad29a148962ba9492a3b716c48ed441789d6105a22bc39508ad04ee09f813aa42f101c1f68f7e9f43496c7d083ff080e0fb47c55209a412483690683ff080e3dea906cf81081a44fa904d15b228a10047c351e387da44f28bbc40b07fa3e02832c3fd07d643b27d0cfa107de10048bb4fa19f260fa47d04f57a0ca3d5a8eed0151b5e43ba7cdc3f11f35475604a84b302f14546220886ea14b101420590ee95b32b643e7c4410f9d3d5e80a910b047241fa5b8c32f147d21be395886f29b915be2b78228962f04fc0a08b7096232c5c16182d1162113ce39584f28cff3d5c33f4b1396262b3a4f1c9ed13d20b2c4f1487190e22722850c72b244a13da84fc56f242d420e76c90e5048a41e283ecee704a2407282fd0ab24ce3c725d5c437175525ce9ae887190e225ca82bd2f32735401e02b931a969f0a945a74f57aa06541ca484ed1821a14f45634ecb8a7a41d2753c249245d3a761268ebe9baf14fc88d4b959bae2e5475c8ea704863ab25cacb95049e08d47654b95972a3bf26ebcdd704b2090412690069baf375c7ff82452075375e1288237212134be78883e907fe3c5a666c5390a6641ca661c3e907fe417a643c5350a7615048c64c5187d242925e0c56f04552e8e83383f320ad2e5611c8ec0969f09148ee467f8cfe3b945a78ea88cff2e5433f8ffc972b094411b908297233b941278ea896ab4044a01900e969f094411c8ebe965b18fc3354a77846e29da595c4d10d4307643504b29858e27e258bcb9b058e2c12589cae105962aa253cc5f324b228e253bc0510a765672532c05300a23d5a515c05300a2428250cc03b259d2816029805120f927fe01c8e9c93fb14ec10249fb8a724a324fbc05300a2427a4e8c3ed07fe43b2463c8c713a11d760ec875c93ab4f3c9a347298e52057c6eb49cb9f0e0fbc8aa48bd939622f24e8d3fb2af1272e19889d493931cb41c449bf821630b24b9c72d0c3125b69b1924692cb1cac9a244f390de13ca4aec1e512b71cbc9ab49558dda0d32463d3fb03ba075c4ed48c58e0e05bc50c835a917b29e419189de9177032c09e474182e21d02452c56314ed228e2208bae913b0fd48a847ed851a09a23e8c727250e12823dec9a5135625a4a4c899c8f6f16c421083de87071c5438985b305161fb404781ce8603136437142b183c626fa032d2c127e62274207840b22ed018e0328365060217bc2f685eb0e0e0ac42e985d100c60e0c50289cb0f7a22f438e87b7118a27e4512852b03c6110c26784f71082201469794d114451ede1b287bd017a272c38e88bd0e0e176416481e1117627fca7e852b099e13dc420880508360f4ca6889fc8707018c0328365161a0e0c03181db060201941b285ef0e0e1764221809f0e4e53ec4208805166e2bc46dd8d2f07a22cec0b684db09790e0e031806506ca2c3403183010bde0b24a7e87d1013d018e18082b10ba2174c03283650bde17b42f580630e0e1edc4b2895912be22944aa896312b6228c267871d03ca10d429584f71082201469794d112b90ac6032836b00ca0d9418080630562231c4b28afd12b2257c4b183830e3a133c0f291e301050ac603287b706ca2c343db844300ca0ac43db809f0fa2076ca7d88410e4e13941b285d918a11f461988ba28f6f01941b283010bde018c57e89a5133e50e44ce42b186c20196032836700ca0c042e980630b2e18c421982b112da272c3e881d506c61edc0af8973144a1c9c4dfc0a3269125ce58b82c90e522f044ff496d95fa257c4a894e912b10ac618080650ba6165c31884330bde25b44b9809f161a0ac439381db137e2c5c59b8af1164e02f41bb815f01461344904814f01d526fe0ed94fb108649d49cf8b2702be2e424b6c30100ca174c2cb86310866018c57e896d134a4f444ce497386c601924b6c9731391231e4f982c914151f464eb82c913a11ef64fd82c9143d1ede50e82c913ed1b1e178801d14550ac653382c914ad05ae7c080e11df1043e5a182c915f501960328a0f00ca29bc180896d00ca043c5b085ef1406027c0ed8b4709d61c7437f870d15ea0ddc0b5833724ca0d740db8b2f0632057c34f82df06961f740d98141169d05ae2ec8b1f027e0d74363410f80ca018c4d2406592da01940878a150886274c48d937706ba2822087c06312ad01964b682b1013e1edc221806503be53ec420872709ca17641ae8a65286619ec535406583be53ec42087d70e4e1bfc18085ef0e0e17643868065063e0cac932835d036a06dc661837701763b446dd83d1021e05ac18c410fa6ee2c62032c1df29f621043eb87270dfe)) (q (ReplayFast.packedGroup 6 0x13a42738bb1036210cc2448a8d0bde18b491786b90ce512260d886b90bde05ec47a84330c5a19ca0d3c1b109ca13a42738bb109b2136c37485ef11ea2a345db84890982251432f86f1035a069c37584330d8622443be9429031a2704200840707de344c9548deb1b9615a440848f589d213942738bb109c6192c99b923f06f20db2374c4e909ca139c5d884db151a13645db81b10982197c37886eb08662ecc2e284450d822704448877d035a069c374462d8a961514316487995b621e46ef481588661e8c40a89150bde41c447a4adb87fa100c6f54811873e152c40849158362152c2a8881511eb38ac1f48dea902b0fb41ff8dca8ffb05c401343ad922a0e121b7c4b709721c1c9de434782ee4da20d8c3ad06de0d1c3fe84eb09ce13a42728433128e2ec45d2894503621c1c509846117c612fc0e0842a836313a42728bb5146613ac5d283ad06de10cc3d181b903611ac635686b10a550eb629684e709ca13a45d883dd128a0eb41cf836f068e10cc5198bb5036206d40dc9255142614ac37ac3b5085d06c627484e50dea2e3c0d8831f252e34644e08445176506c627484e50dea2e3c21981b126d62704222806917664e4c56d46f58dea069c37584e909ca10cc1988695036222143f5838901d24dac4e04555819a10ba296c4eb09d213945d243ad8ffa0dbc29684a711ea0f2c1d68dd907fe100440a43ad8ffa0dbc29684a717c623d41e58c0f0aaa0eb2607cdc717b230021d6c4eb09d20eb41d784fb0002014ca348bfa91eb394c5f18e0b09d613a460e8053276223d41d74be3877a0f1460e8de51ca62f6601889fd8a7a51a240bc09507c906c637a81a703621bac90748159cae0a7c63448138b8a37aa1b7c4330af20dbc30485bd09d213943188bb28a5b139c27484e517611126021808d01650dbe224836f0a5920462d6852a901f33cc6d0436f8ffa0dbc1de847d08d638147278d210aab23d49d8436f8ffa0ef4235840506de4ec4411881b0f2e1f046908cb118b2368414e8cdc86df0dbc7008c691a4220043cb8da1053a33b2296c4490a5a206c3e08d21102d14b63fe93b108d6395a224c4490a5a1ff4298855528d200c4611455587fa395c2348e648a5b1ff420083fd053e14c4636846918d251a40188bd8889337ac14f8c551aaa204c14d8cd686df11ac6084347868e1554296836f13fa203c5f18cc90a5a15544fe880f192636844fe860907da204402184eb09ca1e343ca873b102a348422480db181e0ef46fa4c0f811a303a649c4031ae52f8e1a3836f0a5a15544fe8bef101f182427584e519262f8c074880f0891324e304824b1926080c3c6873b1a4232c61de8c00992713ac2728d2493fb15342aa84eb09ca33f46bf86131a4a308a40bc3bd1c1d20462a68555102233f42038c34901f203c39d8d21077a3372408c54d102231e45ec802f04a227f43c6873b1a420ef462c48118a9a204c2038d7e86df0d1c2a3836f18e6151c2a684071cdd0dbe1a385470a9a39bc1b78403034239821b7c347008615542a38cf90a9a39bc3fe84eb09ca35e4307836f0166036c22488170f2e21b46588403091639821b7c08d07da38921a3c5130ffa13ac272834727f64f9c6f5840707da31546e58d1d1bb24ec4411881b0eda1e5c4088c931bca152466b836f19761122649c7fd068e4fec9f38deb080e315428983ed1b9634746ec808d2762068440d881109d613942bc86090aae11240208c92a7cf150c9f38de4902713ac272861328e60394409436f81b6144c296808d1a3a37640d080b300520dbc102806917f54fee1a393fb1bca150c6f584031bbd4fee1a38ddf080637ac9f3c54f19ae355427584e50c262fec692c0e927ce1122679c6031a410d1e3fe94611a4a0d1c1fe887987fe39921a3c54f07fa33cc01e834710f235ca692c4011a4a1ff429693fb28d200c41ff8be30a9e308a9fdcd2527f6153c2348ceca7f7130428983ff07d24fea692c52d1a4951863fe94850a8651841ff8c22a8c30ffc296803128d25182a42cc1d290a0ff473054858a5a00c4a34948388d2394aa30c3fd08020fa4a305469874a4ccc9d854618a264fec2a18c731cc2389468e8e52a7f7399463c8e2b1a3a395a1b7c029007e0dbc64c53b18c7e139c27484589977183c6aa47fda76232ec27384e90ffa37c401d840107fa0ffc1f48c7f1cd239ec71885ad1a3a396c086845b103e1fcc1d28541053a340a3fec3cb1cea4ec465d846b1cb64fec3fe881f2871348627584e91a41516e1278d5aa87b4ccca1cc4e709d2043422d53fb89d20ef461494451c294fd639d9444a7e7014c1d753e7a742205a9d8d3b1090a37c29d8c40107fe31fc14f8e7a90271124409879082c71e9c040827b02c61ce2324c64905c9325e2a08c96a74f00bc05980db24614e863cb8da0a717537c9d08498a4cf0314933537b888e10fc5a3537583ca4e2a5eac54b17a9041e0848107021652c294bc1eb25fd4a4e2e5937aa38b076c03494829e2b025c9494ed3a38a08ba75cceb91e2a3a44769853f006a1efc94b8208a6e34d04179536f8a7e50f29b2c6570ca61c629b1d1f51b11033e9cd91fd019e47ea16cd47304961e443dd82d8a6bb52fc16c535b8ad608b299bc64d0c961c62983c0c5266d271e2e689c6a48f0a4c9a646198bbe10fc30c40f183c24d6c07849c985aa) (q (ReplayFast.packedGroup 6 0x4dae0b693c6a3f3035c8fc5215a8fa48cc08f920089e711042e284f29e9b48547a65333a666117a9b4c011001e064c0bc5361852a01929aacaa905922b3a823c44f0c6139b6736840d18e138a620683f51c5116de26981d926e50d5e2db8357051512a625486b6a04340846759046a68b12c424848e5a68a2aca46dc8e911b60b2c4725345957a0b2c55045a98b5216ac38c52ed827e0cac9fc52a9a932259a918cab312f20b245504dc58a2237128acd231167e45644d35231a46226741698ab2a4630b4416a8978a44f4e444c1520f87fe0fb482151f7a78a557c8fb49bb8a2626ea144c2890bea4d628fbd1fd057547c65908a1106462cfa643cc87199a4134297904aa3832d7422189a68c1f183c309944a8c1f45fc307918ca2b30b3c55e512fa78a47f2803cad115d252645dc4fb1854a168461e800504f13786a6590c4970b0ffc1f69174960f129c27047418e8213824dbc439170926562908de0911f223c4ca82c5058626da4cac995059e2c1a79fc0cd018e0f8a765d15908023e1274ecf3f080240da735c5f100c5399e37e870d0c69398e1238e558a824d82728d22526724ab2727c141244e50823b8c5ef0ee138f606582be9c4b1cc49824db58cf6050421f85df017a106c6da84969c4311149eb46f58c821bd2703c44d0aa937d61428de98d660d6a6f0c2812409365ea2a944499fb33f4206840722460f3467e840d21a24494206840719fa448c1e09121102a3bb23d4c7a90f720b6a6c5ce4923ee52826bac3e51aea4bb240ac02b102935fe2da84ab07c935d678a933907c134f6048842307c1349625593449a3f08b43fc805923f533f61e38407081e11f48974cc78e7639225a0c219057d20d60ea80a31681202612894c88d4b150c31385d6894b0a94a5041a58a2a175a0b3c3d30d4a059c69584a5106a0694404841a891b08641a141718c7e043424640f382e2118c25c40ed81da06940794be186ea04fc3c24a2d97c228f421b8a2c97c310d4a3d46c185c22f8411e8cc68b83198c2e086c099eb130c1e984a589ee4e742524cf387e647c2158c44305611be638f86f899771cd498a4cb180a2324e299847a846b08d411b8ed8954f3a7483c461b859a17843958aa7088e186a60ccc191f723e541ff8faa99130d0c18d4c6f880a100c7c946498222192260ccc19080210348dd4c19a322101c8c14c0f8b5a0f9244ec89d1ef63e041f48f7e913b227489f83ef22792276200889c8efb0ffc3be4be38a8214d48a14bd38a7214cc29e91c0976b14cc7654ba58a86257c2eb4b9f865e52a256dca43065a2e7a4afc51b0a2616624a2c51f0a2e166228cc5250a32175a48ac5230a2e175a160c1fb05811ff6974862e842b362c10a476783e201440a987668efb0e8c44f840107fa3ec2384c1dd03c2257a37ac56105fa090c2c2885723ce040c10b800705c904b609686f5183e519463784071ccd1bd671086f51cce0fb409646f58ffa33d414e812d07de31ba096ce3d078e37843fe8cf5079a217c01d84a3017e14cc1c983a50fde1bd40968e6b0efa2454710947f28ca34f43848e66922b1ff467a83f507e631bc14e8e668deb0f1c6f084ed09de1bd403b83e11c420fd41f9808518de399c14b8d3c8deb0f1c6f087fd19ea0f3442f803b0dea0e4c0f88e550e7123d60f9807b0e7121e60f89006902b038492047fd902a128c29a87fd122a21e471e86131ae921e640a87fd094623d427784531832036c43c9516902b20541e58de091eb20546f088f50a6a0f2c25148f58bfe20546f088f5122a128c1e48e3d183200bc43c82050f2a1d4c03780e91ae9245605f858310ba1e5c6d08c1891eb245460c4815902a251456d84ed09de23d493d8e3d1c42189c1f98e6695b725142ff8c190a82128c3fe80bf14b337e46d04945983221e42a0803d102a13bc47a8e3d08a6036c6ba8249246123d627684ef07d249ec710481598322054735853f18de23d448ac2491ae923d643c8035040a1e543a9806f01c235d240acc6f1aea092407088f51c0e532425188151c420fd46f083ef079238f247ac24910f200d427792ad1a3e23d4710947f1a7a0a9427e48f5a8e20fbc1dd8e3c90f313bc02880531cc52056a328e67081a120c6f048118a7e322459646f5821a042c37a47fd8946092c6ba477d8c8218fc37acd9728ea3942374c10d0c5b18fc22f45f78a9a341a280c043016513f603d850109fa13eca1882788a030814244878d0a021e9c13c44899bd2081223bc7350c5d109e26981d927950dbe9748634836307649aa41a7834e14b20bac1750ff9069e0d881a706de120c23f88790a961b4c339436f89ca0dbc27384e917610dbe0d386fb0362193c1b79417191606c43378521090621e452c873506d90dbe23f81b0834f06c427384e909ca10cc5d88947128a069c1b78bb70cde1aac3388a13277e0f7429586f509ca13a40d8836f176e139c5d881a70d560bfe0e082fe86df13a4272848917661ae40d384e7176206c4219844513820334213836f08ee2052213c4e509d2069c244862d176617142fb86b9128a251c2738bb10362138c1ee842714b221e45e98551266e14aa316c4e509d22ecc22289c1019a171435c84e7176206c42198a39085e0f743838a5910f2399423b84d519162a322fbc4e509d210cc2fb844513820ed42aa448989ca) (ReplayFast.packedGroup 6 0x3aa293c88f12ed148e7b590ed081a441228fc5430bad145e29e83a489bf014c64944c78e5e25b2262c235154d061e3a38777030d10e68e68f82882744546799102874346247c883f922e90e7ea15932f25dd0e768d68fa322f20fec7ca416786e61c940b3439b8e7a01c21b4c33103ba27220b3c5df1061055e21a88d0804b39ac23b83cd110d005600a809e8043077c9e0401582ae1c9c00a8021004a149c28b85230736147c1ce88c91286077c1b4894907420f3c2bc89450882130c118943f1086200c21c89390bbe0f4c6dd81670b7a253a0b3c39b08820e7c1ce83cf0af210e449c83d322e23e840b38f110136014c20985c308f510e61ce839f273a28e4479861b11690e864a481df004a250c219943f1082211c417886b09860e8426f88d308724e742db88f3128222d221cc9391a560d8c49143a189860f344a4872707360e741cf83a10b7a10e449c845307a6253c06d8f13232a45cc2c0940e88734e742db88f31c4222d2209c4c308260f4c21c89388743130c4a4839b073e019404d83a108734e742db885311e50e861cf894912720f4c8d391a90c16440a1c8c5331a9e157c995436982ae148c28f80150a2e149c46481df004200944a1872706d2130426f92f511a62114420816110fe20141c8843308a2112c45a8939017a0f4c67a86ef08350e460ef872707360e7444983cf127215e42cb843519ea239c37683330d290da60128943073e0da4449941112710da61cd839d073e112c1e6893909860f4c8ca91731e2613148d34157802a251a095c06308510056461814106d200840128937119e005448588ad121e1c9c49684c6804b136421c401586d200540128137119e19ec0a081d311f6243c0a68727114224dc01086b9072216dc48288f102ae0e843e88b81025604a426c863f0a62242c3358873098d23c618f90030e671ccc98a43698042230c1b488f111f7243c47d8443115923ee219890f073a0e7c51c88fa91e3008426f890f074305041cd83a10e4e077c3e893c10cbe53aa1b4c3692005238e1e6863282af0e6c1d0872703be54040ab865f263e1244422928a8043008448f44c5924a226a010c09f0e3a24dc46184c50042240c478890f1212050449588fd1216131c47148fd926e0e7c1d083471bce23f4467815f2a5d131604f833103ba243c262884d0fd62232262d2ef098a52644858de7119d4376199809ea143032c5a04de789b64daa685d0d921ba0fcc873485390a622d25afc49b09c12736150835d0515253e21d85df2141252e1a384e0906b111441a49418146214a49ec3d3256124de1b88377004223c249ac1c50e3124ce2a091e0925f07bc01a807d16bd24b605e892b120a4e74478492b8176031445685b7120913f601a84fc9253097c11649278012117a492d3f50fdd248629e847a9227158c4e648fb886a2412468c4c32a1516de1ce839f0b6d224e1ce839f272516de2268a3882cf0e6c1ce839f2326459c1f9919a80434e74010816711f6244c49588d1126e2494499889312421a7c2e284370b6e24ba449c8fb0042059c4898937124a24cc9ce892b11a20e7c1d08347112624b2492c167004223ec48988d1125e4d341378937124a493499e8920924b059c01088fb12264e74a9e4913813e149c28b8673002a009409b835d07360e84467891f11fa230c38e81d3092248ec04d924712261714260877e922b0a4c9ac48fb86ce240a0b3c8bb004300840b388e386ca233a010c167004222b41ae88c3122a23ec9ce887b124a01a4471492583aa241447e890911c6027c27580bd06e6057c0a08333276d2456461835d115a4e7447e813f06ea0754260815f120a13ac05e87470eee50a246cc70d0575235e0bd84e0915f01a47424021915a059c1b280209103078c4b2461da36a45f416cc3f3234100860b38021002a02cc440836705b110e61cf83a127990b662de939d122a0d742f88439052a187499d88d903824f1c16c461d83aa4e7421c861d1252249c6f388af124a056c9e34439888610e449e461da73a187449e894111ab1a7c2db461d82be028c0ea839f115e253c26a8d0b0d3e3e743bb83d30fae252c30e93c6915f028c0ea959091030e6c1cf806485b3235c46a81e31bcd059e49788af273a24ac21c839f0742078c16c84c1110224b41a3892102ce24dc39084f7108649d449a8d0b81464c5a0b3c1670e62174c9e59394926b136c4684881a73a24ac16c84c1115e078c21c80bd126a13dc4408840926b1c9c49a4881a73a24ac1e98805105e106c69586ef124222041b088d085b322bc0f1939d125610e40b382a300420e6c00a839f1a160b64059936b125a130c1e9910322e64ef49df93cb879a4c129dfc4c3273a24ac38d84f706c22104a5b8920a77b17fc313829d234e416c299824b007a4d7216cd39d125610e42ff82a307360e7c032862716ce4ef449684c307a63e748d382d90536416a9dec39f07420d1c9b593c7096e248446881c10d564cec49b826f2499342e4578439004200541cf9411125a4dac46880b329e9059e49988af273a24ac2ef843f07360e74497845303c61cac9df8167126e171426793bc82cf4e7449583a11a160d8c49689210986059a9dfc8af03c6177c21f8021073600541ce839f11a202cc2688fa10b7a4ef6a0c90a0a73b17ec1ce839f01ae10c29c9c5ef0851)))) (q (q (ReplayFast.packedGroup 6 0x36c5fe8d570b4e128c6c7829d19b1127648381c5093a0f1c1f58c0c893b120c28384a31222241c0e283f907d611ac1e38c671c9a38dc24e810d0c5a208c3cb8da1053a33a2488c907038a0fc41fb891d078e37b2483d465120d071641b84ef038a30cc6e68e2d07fa102c70e8c6108a6036c6038d6112220a5c69b49118946095c2998b4f280605fa0e2c4a3106e13bc0e2891108a60eec6fb89711c5a182c6b04971980e036c0e681bd1012338c14e80f8922338743098d60838b301c25180bf038a338c29a825114b1071641b885f0426244426081cd037a071414e8d6118c203e40d180e1030a25c2488c3c7123920de38987011b5218bc6d487130e0218d460a84ef09da24441ef8d9d182a13bc276891107be36a4205883718c1379e028805302fd20de251853309de13b41ef8d61017e17fc14e8ce3049600f42c1885d0f2e20da6d4cc1509de13b448883df079630cc6e68e2d07fa189c70e4d8f805e20dc404878d1b1e05fa60ac4ef09da24441ef8c1507e20fdc3898701123a37b41e4862e9b274e8442e4c159b52189c1fc8d931b52189c14e84a3017e0fc42ff83c71aae2ff466c8249005e14d460a4da987e20fac38987011baa0f2c31a49119222146c290852519cd36761e38dcc9b270f1c5df4d8fa3ce129263dc63f0c82376ca3a8d8e92231c04483891d122230cc71683f11bd930ce20483f71b99247648e840307ee387248ece2d07d6391a488c5130a4a14841e487fc920f13b4277927b120e2444201840f1b3924464838c7b080a0f1c7234907920e37b42078c56920f10242058c7a895712ac9a249018e624e8a46fc3790e6a4d92468c2c9059e2aa2127c549049d233608b8c9e82e3054c0b8445d821a1172461c541007a30ca45fc5450e2d22a626784c916ad007e00f891d1152230c0fb81f9120e027c45f871d11a219fa00fc01f06d6233200fc17b003e004c45489011bce2442461c8a911be2474461891112030d9c480836b1b262332461c36b1185237e45488df1b5207dc0fc88b89b5336a422289109b531ae44888dfb058236a44664dfb86ca37ea710c40f21e9386e38f85c51c41364e39682c1088a028c6c94e179a2e0bec19e4e138896482a708c1e301dd380e2668d66928313444a04dfb85820b342f0891d120217149ab4de78ba602ccab9405fa71e236a02dc05f00b5377639593669ba705a40d14dad81aa009a0acc1af02b1359e0b0932d297252f2127c263251d080e29f824f1b5a50ec10140018002001c09747a98f5233fa1d8ce3f07612a76086845e8b13179c54e4587a4da0d1a2b8c71f0b8a4f62279c4cf09e513ee2c484fb0b0d15b62b68570938f11943288124802b00544e34d2f802a4f224cac01513291ac600a86b08ffb00543fe4175802a05d21b7c01506dd05a600a81688b2700542c94d2b802a4e0267ac01525e5339e00a92928037005400d4ca3802a55f2509c0151425325e00a9538990700546414c91802a509a632c0151c2d302e00a941497970054709408b802a022a2fcc0150bf12ed600a9378974300549744b75802a48825a0c01524091a9e00a86a6954f00548ef4a79802a38e2013c015004d14ae00a852a94c30ad415049c99ffa36bc83d49ad8c824dba49ec3fb081a425249ad20106d9242e38386348387070c49a439f8e460e7a473c1d91215236e264893c8efb239c46d46ab88661df211ac23304690c06355830092ef00f464b48fd8a5223f2174c16f05d11b066ee86c092db17c45a0495b8a822ed24a7c73524551c2629a945a83cb0794384494d83c227224a4c72f1741251e0d38ca2928b069c6b34943834e374a49fc1a7181524ee0d38e409273069c71d4937834e339a498c1a718c924b60d38e449257069c70d4925834e38d2491c1a71c95247e0d38dfa921f005415182c125e124361ba9446864f0c9ca79490b8e422982484c5292ac904ee0fa813a920b0e8c697490394f2155245ec381117923f63418e0291f70944a8b48f7899e3242479c3751c2123c60e989ac91db4ce494048e9898a3ff480682411d51239e16082c3058e24c2469c4cb2a1523462bc91c4919f51346d048b98b2e09a245bc3f71e1122ce4059346858323b40fc81fb24ae0b02412c6ff0372499221dc1f703f22092160c43b11da0b0445b8452887723b448688b30d2e10ec468843d116e22e2459c8ed11661a5c45448b39166237c476942f0e1a4f8447b88ed121a233c480942f03f607e415c81b90dfe49440fb9265063e244445f809f0e5650fc422826910fe54c2467c90d03c622cc47688cf116e23a40fb81f9273e0c7c13248d1858207e40fd9251127d233e16a895a916f07e40fd9250916723b40fc81fb24a223b41608697116622dc21d88b9087a24fa45bc8ed03f21a5c0fb927112220b4c45448b391da1a5c0fb81f9129a22dc1699271087723b416088b3087622da459c8ed0582111c21f893a887710ec45948c99d723c92160c0d70bf60b02461c5d316ea55ca45ac4d1268516de0bb85b6915b07644d648a1a25e495a174c2e906b5224e39392ca911f17ecaaf4879aa262f2ca104873833a214e046933e9063014c2b1823d294d1dde3108629266d1cf62a0853320351bb6376906522060fa487846eda20244241f890ee8b87158c43c45b783fa07ec35a835a81d7076426884430146) (q (ReplayFast.packedGroup 6 0x41c3344109821205f409840bf91462eaa03ec563109d015602a81c900fa319c66c407d80aa07245f280bf186e0f6c25183c519be014c3168c85072600ac5e481c5025a07340de84ef08fe11a46828cef0a7a241c28b810d261a28643f787f70fe623d40a888190eda219c662845d08be486c596947f079a058434e871d19c633a407d807d082e038c458873887b718b464283a30056138a0e4cdaf038a04b40e483db0902143a1edc3cb0c5a326a0e4c1c9005e07bc05f8055038a04b427684ef07b6518c6338c571b9a0e5c03e847f08d237cc6ed853f021a115c2518de7119d115e27784ed28c637341cb83c51b92014c49743db838a04b4276847f08fa11a462b8ded1be64a346ed921f18f604343c98e3310ce20ca0e4c1c5025a072423e8bfc839302fc5ed83f5081a301ca328c24817f02fc0e2812d08d2304c23f8c2b0c7e11f45fe805517ca230c0e2812d09da1ae40d084e0817f115c0e2812d08fa015423984a3017e37546788ce8817f015422b849d08e6128c6f380bf038a04b423e862d14b2143c27181ef0a6a36840e4878d0f2a1e5c40c8397038a04b423f84691be6376c63d810d08be1e2c1ed874489c7071409684ed19b214cc23f84691136341467787f70fe6241c086876d10ce19ac3ef813088e7333c0e2812d08fa141c2a0862d0b0a138c1e68ca508e601a472a462d838a12040964473838a04b49868e3708e651d47268d4f1b2916161e28053079a37f2271c3cd0a8256741248d68893b307c0e2812d08fa01546038dcd19c6387424e81c98a82379c128959d01b6072222bc457183e0714096847d1b9a0ffc14f8e2c88af10cc0e2812d08fa0154389870109de115c31a83cf255a19fc1348ad888af0714096847d00aa0f141f48bfd19b237240298d57042703a475341c98a8213bc05f82511b421e3c39f8be882ff14542cc4057805e1d9202ac055038a11a4096405580aa015c6d881c5025a13b4630805500ae370c31f847d1b4a14f42408a590a2e1fcc433866b0d72235c64a405788ae0714096847d0426015c63081c90946217c12c817f13de1d5434687f7113637ca0e4c05700aa1c4c0e48701037a1c3c2a483cd09c60a749328633112a4b8c18d44e398c20714096847d08d2120422b84e3042607340de80fb0b0a038c4ab45859862315c640946d02b9138e6528e4d1c6e3b446ea4457838a04b4240847d14b211a41098c6100aa054c5df885f193632a41e2853d0c7e327402992cf066611ec1e68c8f1949084e6308c2b08ae128c109868d18c230ac0e2812d08fa11a452c8c130c7e34da22bcc611856015c02a81c5025a073438081bd09de11f4234848114b22ff46098bdf0a7a043431f9265079a2b1c69b8101181a0ccc198897f159e10f4566415d8a7a36fa083c7fb10e9015e02a8701037a49940e2812d08d211f4630805503921c3c04f8b230636097c251885f0d1a30ac6f98e5d021a389a02ac1c5025a11fc471823104c6217c12e805512e2041c2518533007602fc22b8c2b12e2238c13184a30a66097402a823110be041c01d80bf08ae0c7c0e2812d08d2304c31f810d0a6600ec05f8457074a015c5638a190fde1fdc40c876d08ba486c0e98e4e820f128c299803b072607c405f831f038a04b42718bf1179a379c6308d870a2e11ec3f787f70fe61fc48f388190eda1d54433873f187a345c03885850b06178405d867d02a2052c34581070e7204c4234815d1ade4b94596869d0c5925c663388e31aae0734389825d057e098c02a84a30e0231ac14e862f12e22bdc152828f1a6531ae4718d5717fa073413181bd09da13bc07c8c571a860384a3189a3133e0f4c6e648e391c60a64635829b23fe350e5fe8c5709461c4c0e68701037a03e46ab862f12e2388a635c29918d5235e08687f70eda235c0984c6b91c6128c42f803b038a04b423f84691a862f6ca368c8118d6226c3fb876d026205ec6c74d4391c60a6c2518d450fee1db46a14d45913635126a1c8e310be128c14d8d611a8635162068c249a8700ec08683931bce226c3f788f51a8a0a346a14d4591361fc439f803b021a04c40bd81c5025a11fc05f8d451b0e363e44d87f310ce14cc0e2812d09da10645964d61838a04b4234829b11c6128c05f8c131cb2226c3f8873f1a8a35ba6a7c53d25f5238e2a4820f0022238c14d87130e020f346a786330a3a16626a7c1bd03921c04387834306ba0bdc18e952c915b4ddc4564d3797fa4b3c61548e3839a1524107800d0e261c049af91fb0522238c9714c67838a11f40964457847e319a1c8c2fb067d015e02b81f1021a02fc1ca84ed09de353c1c887ef19a2166c40c8739153a01dc1ed83e7180d0f6639d81f118ea0f6422b4ccf879a33a20b2c16511e5323e0748c8e997b0984a2e4c6799a2226a630c1c508fe04b2619c00d278505fe12c802d00e2060c0bf4bbf9b862efc65e4c158a92097c9474bbf82a630aa52cca59007600c45ef4a59993600b45fe49298ad624a24b9c2fb05e925c66f6860b1aad2476a0d8990922314fca4349078c7e19046779475199d20de42387611c21169e165897282ff01440bf40218282008224ec3cd0945071648381c50b4e12746e683fd079a38722d3c3f1093a07141f58507879a375224ec3cb038b241c41b84ef038a0fac1fc83f1122212746ea8bbf08a6) (ReplayFast.packedGroup 6 0x422a921c281269948866be921f881a310a90eca9526e905be0b78ce882e700740b99480a42f2254667cccf15754816779840d1dfd48061e391caa107529484151f3a1be43642008f669acf39648a04a41853e543251bcb3d141e2d844edc1dd07591c8e1fc812c875b1c8c1d649d99482276c51b89d91acd4796358865c91b72d0c46d8b3aa3c3514c13451dfa5ee0cfa6eacba11ba942062e9926881e713040798a949d173c5c74583f31d253c5e20683f51e2d024e049828a9b9337247719081046e40628ecc45126f946b6a7b84e0a337092483749e993d252644e74a87899e1344543519586ae0a82801c7212662543a6cacd9520053d5e7ab8eb89b2b4afc6ca45938b2606f2452c2a51149464e78c81531fe5173e1be87310b9e18ca8bcc583249e24ca8bbc235201a3ab411e8ffe898b17c42b74235898a08d412482471d8145ce1a982f2a23302541f051038cb608aa85ec46909021d92764c3ed1e0537266e48ec904663ada85dc35309dd428e91283ce9e0f003c6074eed9e0e1924776489da736227283bd56d20ed42561088229039b0b840e650778d362e82832c46b190540162988b74a00745f495f8f8e9fe305d425c4099837e02645534a4d898613445264fa394922acc4f2809f2a6e2aea768c4cf1da13e76243879a9f1730c40be4f33860e05f240bc175102d3c965668435159d3c4e20283eb07fa3e2a769cadd0996293a0b0c16123e53b4626a8a4e9d732ac455a8abb1542055c55c4e5d813e0ccc1978a0a9cb345dc8ab84011f053936ace900e9c970dec0be4e478a360ee2722c3ed1f3d390629a802f1c812dd61228b749c830944a6a4171805a05c2628cc51213938fe4828f0c950b0ccc1968a849c77023425683e09c73425c1f990a28ee707ac3b94e3787c63e8271ac37d0a56310420b95228b870e542e14e338c8241a25b8cb711449272e90b89ca9c5b027c5598abb27a22792713c5670d0d173e2e485cf0d4e338a711c83308020fa47b54e1d8a6614bc87a4dfd981639c26fdc03b1f7537de18c8df30dfa1c348ec4dd78a76375a6f9cc410631344609f8d1127f901561bc8055094612426f6c3cd129d379e9ef92069bb707a468c4dd58b7614aa6e6cda704c93726124823d2009370e23084e09b7f115c9314db1aa962aea34ac7250d29319e393871d178527ee29e854113f641da357c35b0d5e319a6d4c545094619ca6d3c56b093936960a9925a994b0ad413241c586f606f40e28ca49b271abc1ad44af8e0a364a1acc359095e4da26cec68d218d36561f48f9c9b2716ec62046b58d6a52526c7c7310c5d361e0b7817d02360d6a6b7c4a327c930c600b8c309a6f34dc4614d698376072c07c490b8df6242a517c777145d358625192aa962b0cdc1364b13952a2c4a52eca9514ba135458a4c139826027a6abc01d01b1351632d82269a87079c0d14d3786260c241354d338e0a0d4c18e4d05839a1272677c63700c9315e3688c5699d303dc07a817c99c731040de4cdf8e0a0d4c18c4cd980b208b2668c4e108d20d1a3a0c74100c9333e9cf8ab2998b0acc18e4aeb9e8a39547c64a5594aa2b544f88aeb2a6e2b92660c30d037932a60928026994b1abc2954c9d941e0cac58f4c9b964a0cac50a43238646266264ac45103d9323e42287cd190b027c50a93fd164932060ef895898f723b41e74c6ba6b21bfc98a4c678d6614aa630cf950d1a3e4262bc6d9037923fe47f8ff0988f3cbc79b83f31e65310634286830a5530f60ba84bc8b6b16d40de4c378a421a1a08ec11d0cb930c600e8148985711044d24c25824a243a60fc4b9253d304e5088b51029a2d72606c6cf0dae06f2604c0310a6653523bac7751f01301e85d90b907d242f237ac68d0a621bd25fec3cd01f92fde8fe8fa097e34b8428b4be984220b8420b83130a0e14aa5f2c4e10d6253da5efc21105c205f4553849c9197232c8a74bdb800e04c25e6d33908a52f2636984a2977f364c6c44bab854a531a5c8c30528a52dd602885611b4d29660e6822e93df045c01345e78bce36ea4eac09502f927460ba84ba93271ac425b49718dfa1c34319487590ea2922497c17902f9241e08d814891c70b141678af091bf264c16189b486ab0d5415048d78a7e356a22fc5090b36117c24d83e6919f505c71748c3882e0bd2458d233266a519a451c3790e6a115a44cc1bd0dc60dec1b6487595422ad456087771575217e0b9816f004d20fe2a18d0690673da487783ef21d91fee93587df93a244141f490f48f17113c905477793aa246a3b2c145024903ee60580fa80eb50fc92580748cd307fc334824904963c9232dc05d00b205f2091c1230cb6354a22ec63f08b91c6612c81828e2714c48f2470f8a7a4c42380c2570ac2334234ec83f254a145a06bc0d713c1109e34f84268cd3407c88c82511dd118de1f183e10b6a12ea316c2b5181116a60be81690a1d015602a88de80b7015402d456d80aa15b22c2c0550eed15ce02a93708a1f015431b450780aa16a2277c05517ed13b602a954e89c701549b244a380aa4cda24ec0551da511ce02a8c4088af0154660441780aa4d02045c0550115047602a811c87b7015444c41cf80aa2dd20e6c0550ae5072602a921c838b015492141bd80aa1c620bec055039d058618f8c471a122e42096cf131e06102c74541078a62))) (q (ReplayFast.packedGroup 6 0x2c265c48b09172e542c5bd5293888210dc5a34e339c66409a701ca6f16ae2cf47018b60a5170c1c1a8817ca50f1b4c3648bb8a5031cdc2834f9b88163e6a216c42d2559064e0cc819302f949ae2d687fea4d31ac425d525b8c1244528e6c197032205f2257c70d095d468628893088653027c194809f155e0cac4f249e386ca02ca277c2f72a4e13ba168c9e305a228041618a26a127046c8494b299caa40322d4c1f9061616a2168c2d116513f7e4588490988f05b46234f7f9562468455d4ce3942a274c9268a08858f0b1c4724439a39a10e467183f11efd0ca61998328988f136c6a148ff988e23fc1fd840d1fbd3d567aa82a0a49f092c72a524789b60f7a921c5b507bd47d655984c71575392e08f811b1c960bca854c5b507c924be1bc838b06ba24ba710d0a91ed2388487850a9a15210242058f72a15344542068f6e94bf322c1b6452394be148a163d0a905a20b1c57850b3851a42ca8efc35d1c5d16d62d885b4a3b325e455e844715754166176831c95cf557c5734f2ba0b200ec01b8f2aa3432b044738a48a2e73e341fc9170904b10ac4128428a20352bc9bd8c2aa1532cfc1618af69ed72d7421a8b489cbb39744f28ab30662027a7aac27d06d936e66dc8abd12f20b345504db99b720b141698af69b73269c163898a86530ca450343ef9b723d541f78f729eab101c1f68f6a9b733db488083fb22190fbe1f79104989b31342068db899c747347bd4ac995920b2c552493d927a3d525dcc37d19c5297e52f937f1ee52b9e42581bc94bf0fcc5734a5b94be296c1688bb8974f10d45d3505f8e4a20d25cfd55f1afe06f2573c3fb1ed12b6e56d89ed15ce2b4256dcb9f15b5416e8fe935895074fb48fe4a5f94be2a0a5e1c42f0e1a1c1c32e8a1297371cdc91f417f8a3a05fa574c46113251df634b877c875b2e6c1d68bc2959747d49664a5194a22ba457088e7159541667b480331f8d2b9e1988ae6a08f4c946324a5f97720b0c52f4a5b97720b1c52d5043a5420732812d0ef21a6443c34e8fc89f471a748054f43988228720d2c5210349388e18284171c453c968ba8f139b5e4172659d04320b240942998cb307493b2e29a824b26b93b167628ecb20920fe47a04ecb87e20fd47a44ec59e86410c205905a8d0b1a0c3428ce72845015e128805693d310cc4f4469d80761a72084c033021115c626485709a5f50bc69749958a2626525e5c69717952d0634b8b408cb319648b94c678e4a319a75cc1d9253538fe01e94048ebf10fc3af46978d2e007a0e6c21103991d9e0168766842b07c410a46f38e4a1bca0b1c1f302c538e616a93568b831c942e04799848a1e6271ad0d91b5e4032167c2cf098d388e2e881cf003e339c5d085769303260455d48339c4620cc88083f51ed937ce765914293730ccc4dc4dd581b205f26cacd9507fe559a6cad15507d2456a3b9c1cf003e3752228c6b10391073ea86829f039d07ee2049108839f4bdca868293269a49a42c5845103f625c40e7951f063a1dcc9434d13a2123c64124906299770c64a8d8aa696e32dc479243159be607e418a4c51897e11c425e4a4193d246847d283f522f927a67898d9491470a8471a828a8ad315a47628c51047a38fa2b4cf1120be08f471c444f889e3dcc9a78f6c889f113c877840d2219113e203840121e9073e0e792f71a2607ec2f78a41208e113c4b88887114627a4912924300c215a4854950c93d30c6c0db92fe91470c141838c888b1349e440285888b9f27a486f45898b124d1c13783d10b75073e0fd8a412a1a228c8ec8cbb015207f40568aa7015e4bdc228859112e20c6c10881cf267a0bac5d086330e36173a695cef9049240da2e7c5791f4639741e585cf158b496c56283fd080645122e7ce5d118e13042e7939125ea211443f809f2a262ce22e7c8c7167a34ac57a41cf914607ec97b91d92a1a02a40fe80ad154e29042288971063648cc2c893a5255e162c0578cbb06fa0a4c1b6934d0e62173c0e7955f0ca212fc37184c11d720f2c72e87fb23be4e4460351df95ea0b0c60351538662292a762d20f07da09241198ec49147114497b834323b207aca8681fb14824abc0808887114603242f590a98b22328a840c017045538d61a782a0973b187c312856b1c6928c6197832d14612dc65b8832d06662e72792cacf15c60cc44f54e9d9d3a40c26b3d0371caa44fa695c3850fc649e41619307168d288e5ab8b4715ea542c5974a1daa3634aa4fcca23143a28944fc8157143d301e5788b2716762cf40ab8b36914b2cdc9a38af0864b229485c41fb83f6165c1924ac5a2b644fc204915693d3439c1ff90d8914b44ec452908a8f1739646b384051ef50c960fd83252a851a6e1469562864b07ec8ef950d053a09b20fdd1df19762254a868c0713d242041e587f9015a02bc2bc85d30e621e2c8ef8cbb08a2162c85489010bd6083c8bb832503f62b12192c8c70a561a6c26083251c5a4e44792508188a24e52768c3630515301e84089e993d2491ca8649e993d2477c65d889495a70fcc8a949e9aa1a0a6492791d9015e15e48ef8cbb13d12b1629282c124da301a4f4c8c714aa0c9476889e927222b4c561867d291d0c965628acf064a2b8a92dd16122820ffc8ab524fa3b21fe48ef9176a497205c0be5093823e05f2603cc070ff60a94847909307fe) (q (ReplayFast.packedGroup 6 0x6542378481067a1cdc1a1837d04d2087c18685a9004e141c6d680910bae307c366442381a2371414d881706da24241bd81a5067a0d0c85382692392087c35a84e109221154233801d181e27a42708433084624764ec8996921303441b6848108de505c619812706f6371414d8817063e0cf41a1891d214e3354211c1ed003e114c2118b66902f4ce42298c7a8bfb4f7422940d1803e17542e680d10da62aa419e83cf06fa4172068c29b157e17342ea801f0d9e1b8436b836306d61244919833d177207b41be804b0b9a0d0c1348221214e087c10c8015121217f403180d102fa205c5b34abf85362afa66accd526a2442266ad0a51ed20ff47b6491d932e0f5448e8960984b335468b4b13a8d64aec089831c957f11bc00f8a5d8d9e17342ea8343067a09a46208221060a46aa4edce991db63b5c34e8ee893b30f544b0814d1321236615c81c1038e3092406c8d920b10eb6463921d13b2564c52e89db101a0eb252eca5d157e2c4a6fec133026a37f2903cf1b202a442c1288ee0a407406488982511dc547ce048939aa0b32d0415c81c720b2243a5e6d27d1799478e53580a31341420e7598daf1e093c1e7f08e551f7d0e8676284251b5e1e341d0810311f63bb25e3cc670e421cac5e346cd8d9a06f26d6c0d11b593b4e8be8e5520c52aa6337845321060cf2527caa9149d29365268ed288473c1c21151c18c2e2cf42618b3a8c2f131c5ae861715e92aa64c18ae11552417c57145778dfe15da8aace551d89415e82b946292cb073400a486fa2aa25923d8d12d07ea3de2366c1cd0bf9195e437872515ea1ec44d244a98d9a195c2544d978c7e365a8d5c65d002945e622b9312a2ef2a9c18e51558bc22bc2821c95b0a7e14d48c74d01a08608aa212cec51a2a3404104853507410bce178857305e6424c212952690e3006470c46178bc221c22c0c5810c2d45368c48faf07ea469a848c8a916c1423e0b684b88de7160437948ad96ba269c5388b65115a2cc2440d1d9157a2aec4bc8aa10bc222024b1c9a714e22d9459881d512c503b605180eca11b0bcca938572a107284c943505d8cde1b242b6801499670fd401b8cb320b9392e72582f4884716b4211924a936f26dc8e04b8987ea10348d549df865e277a518c09f141a0cc459b4a1f94622e241998a1e897f1ac425f4ccf8866333a83cc0510ac24b4a7a9c44b25893bd659e8b4314ce2cdc3bb8af09dab295c57780a30eb93b3e83d891321d53b360b589789d8322546a54e9d80220bda0b8c68d0a6205c24b1c0a32405254e4b189529be70f342274bab81c23c225bacba10c652dbe34289789313006406c90928d0b2b045588abb1d722922192c325131209ac72e81cf003e34640db83290d0a0c6a4c4c597131239741924989864a073c00f87351312150c2e5829b04ca0ca46208b6e93130c942cb873506520f344b88b6e92fb3b341528ed492cf3b8480a910b19e243ba418c1531f8d0c9674e85ff12ce420c954898912fa45541e0883116ea3bcc1928f7a96eb14cc5ba8ec11dea2eac7674b758a662dd40708f53240e3d7a5bac0310a6630245ba908c90633bf48488f85229a42fc070883092fb420c2ff829b12f9262614d8df292fb436483c90e5201a1cf42b0917892cf3a740e786270b2e4aa40b591f312ce1e2c260908f23c625f420092e892fb3a1c11e8f5292cf174c2de81cf06ca0d7414d91771306259c4c488e712f94aa614f8e9ca2ab0a5474ece9d22aa09ac8418631244f10cc7165207854a1e624bfc97f273e260a8b0c97f13064aa44c4432581c20c928aace9d0b2e0f3490481cf053245dc2e78ac50982423c8b08e5522aa40f28b0d13f01d23bca8aac3ff25dd423e913897e864b478c1924f87a40a3a1a74ec73524ca06e490381e9036a073c74e826b21064c6c318844b06ce3e0c1e893109f0746b45694e9d8e6a0f34319920b0bd648249368d949be72e542ff8df31d3a14d47c18d15040902660e380989f071e3c39f85830ac2422c84784011ea52ab64738aac937326e47c1840b081a45827c1cf8708123e0a89ec09f167a0cc45074ad3a2aa44f42048ad2a2ab45148b083f122a9322e2318c8a92a3078c0ec8950a623027c55a8aa1157625e439385e6a5a74b4c2c1530d8cde19c4295513da2820fdc89e530783da4bfe27680b2937345148a0840f1ef5258e4b1832d1371258e4ac832f12c5287e5188a1ea08f17c482352fb95762b04524924d15614bde21180d8a5eb091c1298eb2a5e7010496452f18d6a1382977ce55206d4ba677c823d211d478e86c8ef3047a422a6cacd95228a478c89f529b80324a6a972c3f122094b869ad82349d734ddc75c52cd9d524b2e6d78eda81ab10bc06a935e91d34054770824d21bd08d64749177046a527a0b5d2bd02d6437a95fc4570a554ac62a392e2930f1c9c3bf495392a6261c198897ea54b39547544d1f8ad6347a594cb2921b14a6e00b81790cb50c5e6208316a2e7548c3fc4f9b882a5272036c03100d93966299853922c519b6018803b1d35199e33684ff0ccd31be02989209857196c9af4a5f8bc225923c5c78b1cb244fa520c42908561c349ef49b7888a30aa44fd41714bd1aae44f86ab148126c64db8443086a26c24dbc9b713692906637918b080e3e3a4f4c9e914823e6c8b94b97850231025bdc5070a3d) (ReplayFast.packedGroup 6 0x2fa273ec7072175176e2ed85dd109d31ee2c7852a8aeb163c1e7857504d124264848268876f0edc63d4099988202625d5cbab1f1d29ae0078e7c826b04d4099802693a729ac537814d13a5039607480e51d1d47d61e2826c8133026418c4183805a060c942851692a3077c4a851ef8a3a1a0ca91512f8bf247ea7b3d12f013d331e66387ee852339741488b229777438c7b3840b21b12a6654c84cb17752d068348daf230505fe971817f1681478e8ac91f4a3c32aec9a18ab2a3ab05849718234952713442618a92a3831c9430a4291a75a08641488264a357088418d512f95e20cc44f950a594ce0cc44e95075967e0cc4508505fa06e36bc89f505da1260bc20d2c4d5034929b626184d114d9252e4a5836ca0b30f2c33f480d81a20f2c406504f8cb255346825003885210ac02c954897a30f1c068480d86860a6c40644998cf605045e88498901b09a410882e1003e03442a6833d060a0c34110900308d62032821c02d137d400e94085d69f4b37d41b64f6f9dc6038c7b74f4fa9463d3a7cac21b18c93d3e09b836d022a37a27a4c0111c33354c28e8e189d332d0415c81c11b25258e5388b6509aa258a4add04312b6413c298904a99cb0a7c66a4c8fa0223954875435386120d4c0de4c7b9b5a10ba606d0f31caa406a5e6c37b05e12ef613f8e9882df0dec0b74b7b871a1cda587c67d2ad52bae5088b0f12ad297694d822a85df2d041778e988e4726dc4d991dc81a30a7c068456794ba40620d2c4cb177903462b380d1174a034439183370ace0692473c9a5135625a4473899a834b0de41c681a4906708f41198eb28e4703445fe80d1079a1c8c2b388329243526c24848338a86341c41947238ace03445d280d10ace098400f851f132a26ca0d2c1a51c4e2dea2b3c3670acd04b6490812d0e460fc4744492196ce09247624567853e03445fe836b0acd22be00692c88acf22bc06885432626546419d856706fa303246ad12f1c5d22be14f80d104c608c42bc831f136e027c46383cd15d6420c8ee91e301c22e044d248ad9d4e411449090688cd319a483a91ef1d79064e78780e11f2903460688193053e48e4064921324760d941c5835d06ce0a6c2de8dc50bfa08ac41bc67f1efd17f61bc8337093a09a20c9c5fd03260a6c14a8433115d1bce5248abb1582235455841938bfa03441b3836507160d7414a829f053616f46e286f3115a19fc0c98836915b39441e746f3979a0c7c04f8cb318f6319c67286f28bfb034414a829b0bfa10cc1e78a4f2672440232bc09f115a3b5c6338a5106e6057c60f81d50cae283c58f8b61168e19f409f869f09d651da32bcaad11ce323a2fec29b01a20d9c1b2838b06ba0a5414f8dc517aa17f41e78193149d17f619b8dc504d208441bc8bcd045e127400c80591866195c2fe91d5092117f62fe806316cd195e2de84c124d617f42ec8063013e195c4564eed94de25a42238a708de725e44d386f312d22ab44d24ed794c6274ca718a6e9d33243c15c43b5876a0f3a556c1d909f12a9612b824b1d6d297e0a693f094a32c6450494e3165d293e19b91e0948f04d4025483793ca53c45278a51106e297c4bc4837954a293c5568a4689e320dc2784e0381c237526fecf091b5e3ada6eacf491f5e493c7c74dd3a2123e940708f1894bf0b3452f4c7b813e36e463d86f314e228442d489a69967027c57a8a6f16ba417c4d24c7b9b722202348c7270d21307e4cc895729c62692609c25704963aba55fc37329692aa650d80828e031c0444d49db80d2276a216c42d079d034614a80d0875b0eb48c449d9967a0b545ae4997a01e43cc1288eda8c2f02ac05880268a330c14a2c40d1853e0342246c48d067903cea8e8b6b0226045467440d18536034490980f30dba11fc95392b3090e350c1b644259d8a108e72a83ada2d2202478443a1861a0cf2079c0d10c2e0e8421180fd086635a418f833d089a0d0c39b82690432472418685070d9a175c34c8abf034a16f41b688c70d6a1384a31849108aa119c70183ad01e64dcc5a144238742012c30b80d101fa17542e686cf0dae0cf4211834300c610ec5dc43a188de120406889970a3237f41b69417068a03f406d833d089a0f041a182fb28c608c413491c907423b1421280071caa1e340818eed05c6014c890461781a2276455480fd086635a42de831f067a11341a1873704d208648e4830d0a0e1b342eb86990c2e2afe1b08c47253d185e1b688c70d6a185c8e08b4320062cf2554c9d90096034407e8d690baa173436786d7067a11342118343087609a462086cc93b30344240846f132e14646fe836d282e276252ece5521e1276624080fd089a518c5b3499781fa11bc1a1843b14b924760708f4e915f440445791d89213514c1e748afa672428c33f486f8cb60c2c6ea481784ba49fa406c0150d4e19723d1ccb3201d16a605188ae83272f3463d40d181a22f540c944b198822c4a211c33d0686086440641d18686065610c8268832703446e2829b102e108c1b081950096069400f85bd063e0cf439b834306fa09a410f90a7060a0c340b4850703a20f3c95681930922374c0dc8cd500c606f43d184b10d6d074600f81690866114c0c9849108aa24740e8419386fa064c85e8dac83a312446e9845503a2304c30b886f167906561b0829b01a2007c0998135031e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c0f182cd14ae13444c3418d8132039602a829b17a25002067d2f106d9026602a8597053609b4067833d00aa165c04c831f0536007c13483050442339c14f8295031a0d8435a87bd09c20694072418d86da48bc02a85971216399c14f85bd038a11fc0c641c5a45e1974234818d82ae03941cf40cf80aa026400f829b0ba20d742cb89170be20cdc1348909149e3bec28c90648133007c31485d10b96188404c8365067a2ee434c8361089610cc18f80550b2e0a6c2de819504d2088435880cf02af22a484840cf873e28dc9ba81e326e6055a04cc6210c5201542cb85cb0ba20a6c00f8099067a0db462081c5044209a204cc6210c52112c02a85970ba208c414f82950536007c1bc809924a24cec067821d0382339c27184bf09c206941e383c1084902661ae805505360cdc22584330b2e09a4108809f1dae1e0c04f8c1f0a5a027c76b80a303aa063202ac29500aa026425485d306ce173436b86cf0a86007c0bf951922f2149c5dc8ec0895723a497a8d2a8953026402a8295003e2e941e683cb0a86172c2c586250c3e0c9468f8b9d17d24cec0e38df6813312a41b280550536058414f8e5d12f205ac2de805505360584254836501320a5422993390a4e2202254c0550536058414f84a909560d9c2a644ab8952015414d8161053e153402a829b02c2141a254c09909520d9c72e86e100aa0a7c14a83c708a64ce42938bba8953026402a829b02c212a472e843323c512a602a829b02c212a204cc055053605842558365053e397476686210c5210cc2558365003e015472e829b02c20d842e585d30ba217fc14f8295078e0f044bf9217064a2ee42878a470131143e11292a109b62eec6049355273e133c56a44ab80aa12ac14d8161053e143c2a6ce5d1d99143e02a829b02c2174c283c5bd06ba3dfa255c05508660a6c0b08e2d0ba612a61ae84330b7a1bca20bc5d3082d1146959836c81b3466c78f405580aa036420b8ba480ab036420b805506ca2f54406405581b2105c02a854d01b2175c19f834306fa0a6c2de838d0a0e0c344ca867f1069105e1b386dd10190ed69f88a0e874f25bc267897481b301541e5834300aa0e9c1da89170be217bc485835d01b20cfc2e5854d0536007c241846b19063ac41828f570cfe26021dac3c700a90dbe2f88bc083930d941a140d988fa015606885cb0ba6174414f82950536007c19f834306fa31041b2873500aa17c4928933b267235bc5dc8305044a47cc3588ce71b86036431389e881b306945e285be80ab03441a1838b0e6a0d741b2801f0ba2172c19f8c4106fa174c14d845101b2162c313861f0392339c02a84170d5a29ac52e81a5181e0f146e48a41025b260476940d981a20d0c39a801f0ba2172c19f8c4106fa174c06c85850e2e35bc77d87710bde4ab409640d988a203441a1838b06ba0d9400f85d10b960cfc62080d9076a005c6878c3307c61244458836e876b147439a83650b96174c2e8829f0536007c3b8822b0c42112c33f8bb910961ab42df436f8a3a0df402a84910c4211843b88a5d025b051c18e40d988a20d0c1c580d10e6a007c2e885cb067e31041b78e230ba60d742e5801f0e6a17445d08bb90d6e126c67383b506ca0e041be85ff053e0a5414d85bd025a29ac61980d907c6143c014846f0f4504b62e9835d0b96007c39a85d117422ee435b8365053e0a6c2de84ab1efe04b45e2445186860d9400f80d10ba2172c19f8c4106fa174c270845108fe03442e9834306ca0d7400f85d10b960cfc620829b0b7a12a428e8dc30a3220da254c0d10ba60d0c1b284e109361cd41ae8381003e17442e5833f18820dbc711801f19ce0ed42e885cb17422ee469284a90902174c2ff829f052a0a6c2de8f290f473dfc47387a31d8a0b145408ecb11910ed62c5844b07692c2e2298a9ba202359a548c1cd045d15de37e8576950f05a465447018a661c02454c8a909862d6a0abcb7d16162e2c0ab8b98884b37f48a68e03084919369cf8a868b7f06944bc8b6722aa2eaa2c2d3e50c9a152c31486210b0a2ee42df41a5834a2a5454d84c915213bee24183ce9c07380c5b3418981d606ac0c44ec58492095c0708f4a95470b245514eb18976274425b80951a1e0f8a047c28b0126023c7c54bc596ce3b14125914c953f4f5454f84d11789280e134821105c209b4501833c89ab133c26a8a6e8ee30f3c3b88916930f295c57a8aef15f6028c4c347a3932e36bc3d18f3a91c7238c91842c392f22674161898a962f429404f4a03a14e4c1a3c1c4d11d61063604f8ed714a2057c1b9818d0d4249d45078a03162e1e0a52fca5f1d6313545b04c099812438a04cc6290c42112c5dc8be910960262711c37d0c5218841e08e229b8713846e191e49ba713840ba8be488cb02c40558169004e11943b240e59ba603947b74c099df6452c8a0915f23a23022228c58b08a10e7e1cf89a49d2f092c12b8e969347262c4d1899b2a16267a41acabd15822a8452489790e3e20d2540ce811d620fd47574a7f9502130c53f50038ea6001c03849658cde1b243698964873f26744d5839f13351c0601887009f6308fc7d841a589a2069273ed1f9200516ae37d8e7c895316ac2544c8b89b6322a4cac69713293a3e260806493df07f44f74d378dfa34da1d8c3950761015639a805497bf07e45ef4be983fa) (ReplayFast.packedGroup 6 0x2a9406c456994ea13445b04519a5263daa232ca6d08c9141e1bc921324763512246cbb5272d119653784cb16ad11862688a7e85db2ed407c42c38c0253320f2c1e50a0d0a9e0f2869903b626d2142d0f52236435434e8fcc82d3501c72a860e810b43d472a901c80ab015400a801f09020214049c7310dc633d498d4085802a024c2cb863100aa05a408b844b0866024c2cb846f0902005418f931b16da0cf48e4889f04d2082ca35904706c202120b4c055050e112c21980930b2e11bc2408015003e55d498d94231906197423b833d113e05a413482a1043e0884142852a850f066c5b54285850e0a1409a836c82d3508c98d831f04ba0a346f39383010b055c042409380aa11bc049801f002a0d0c19f894f06ca221c3188a6b0bd617b42c8824f139a14ac64182ed2a39024e02a83cd0686005423b85eb0e6a4c14a11931b067e0d945b58c3301262f04589412d91c60b0a02ac055025a00541b380ff068505569c88b62825b015400a86310b2e0d0c1b2815500aa0054318859706861cd49058971129e190c92181a509c205a45b492f326be37240964155803e015400a86310b22165c1a18735255e25c432181bd174211849178491002a18c42cb833f12e2007c2c883430e6a4abc32181bd1742197418282eb098217ac905894f054e4bcc936815513021fec00a856882ab05548ee42a7802a18c42cb83430e6a482c95789710c8606f40b491fd2abe0a8400792c882d300547d0408f8082083a02ac05506d600541e6805506ca0d0ca11931b067a0f042258433063e007c04780ab01622a9c15381a109221234a33831d04ba087c110855708ca05a429581571bea0212246cc8b004e006c02c92d6854f0d0c19e85f1091a065414782ba811f00541e6805506ca0d0ca11833d089610cc04782a718c612441b09233063a0974263c2a123fa4d82153c31f0982136c1b08085980e02142638a22811f0d941a1833d0be212340ca828d057502164d18c0705924e4457a4055879a005400f8055067a0d0c04780850532155c13483050c51021604783cd00aa0d0c19e837d192a112c28c8491010a023493d84b3054d021600f8015079a01541a1833d06fa023c5b4844b0782325498d85190aee1bfc24888b1284608c414c8293140600a404245778922508c98d81bd1cd6104c0d28461187a1ff402085568a330df4234894b011a38ec153c0b300821464134408f802a0f3402a834328464c6c19e837d011e1cc418086e318ae1edc7358522811f00541e680550686508c98d833d06fa3254225808f037a17ac7358e21067a0df429192fd0ffe2e7c06780911e65023e00a83cd00aa0d0ca11833d0782112c219801f011e12340ca896d132a15dc6f3820d0416243c176852a811f0c7c153806507a2023c3268e210f7a491477a42a7863e1304234894b07a2023e04f8ef515524e443f48af511662d1a02ac3cd0896005439a8477260a01540478b691475023e1ae84771cd61cd49828e21066e17ac1bc801f0716023c150820d0d8e325a02ac3cd002a11dc1b385eb0e6a4c1498d805501262da45e0867f06ba2dba049c2a106ba4bf404991ad00c9015614c835d079a005423b83670bd6176439a930526360de42258433071601542488455002a388403283d1013e21d40aa82a713a60b1452f8af280ab130419f8433002a1a141e887ff07c602440be8307013e21d40aa82a700aa283c3108a0c854f262c4d289ab133e1ddc4b4415582aa0a9c4cd815f12d11a1626091ad0a46056c0aac09f054e25a40aa8956854f1a141628ed515e905564cd898b134a26844d58373249a0a9c39381548d3307942838a248caf0ff487a464592a25232314d31b0e621b8c64b862e8c4b4ddc47846218e4e36ea2fbcec91e19175e864807b1f251756751840d1cfd02164ad85570b76175479283970bae412c8928f0b218e3f8c8b581ef0402042c04280532899175e72a83f320e517562ff85d52522395410087930f1e219c39f8d8922de448460189108bab17fc23484e10cba126c29585590b06215c42d885d10321fd43cb83a5040a40822e8c1c12675172e60994e68b7f3c3445b8f028b533c3478183fb1d11161639e900f0a6a43ca2a6c219278914660ca886e8a1f281423d442d921210b4134450783c63202271cbcd118512fe9528eda81cb03948078fc70c8a4342072ce5501ca407a254c6370971063e0c78136884b4cec66c82ba882f29a4537843d12d10ede17b8d5714f50a4614890f6873f3a141228f5085233f1c86889bf201d039672a8fa31f75026635a8309247d01562d489da802b026420b8055053650dc04c8417002a03943708367053e0a443c540158132007c36b86cf0536015420b8265039a005407285d50dc2173414f89e9073e018c66a439f84220b840e68bb909c608bc82b800d00320eda072c0990ba603920e2c393072a45920c6ca1b13ad026614d8055073e50dc0c68099052a071421293390e4510960e2829b00aa0e7ca1b818d01320a6c880905f05221c8a0e2c29b00aa0e7ca1b818d01320a541b2835d084a4ce42de89b7038a4772212c35d06ca0a6c02a839f04ca0844a1b818d013216f488091dd0cae21ec0e2439f81320344241809901a20f2c14d805504d208441de85f7031a20341b2835d066e39f42de91010cad071604f8cb311ce)) (q (ReplayFast.packedGroup 6 0xb6620482d88953073c4bc4465837a0c242b9446384be0c92216c02f2839108e0e78014875b174c0684383861a08a2174c30d0dad05d69e285fb1981048695c86b6823b066c0794119823204845fe4119824203f40e78bd1024255cc9cb9213023a0ba40ba825d02320d9c19e8b13090220d208cc11d0242484c9cb957305d205d4146820d257609741c19297090204645359213078e33ba1c1c045067a3d3c25842e988e604f4063813482eb04841508269023a073c535817506ce0d8c19e862d032a0c343ad8c57078e01920bac121054209a4909811d039e2dec0ba847505d207ac19b92392476212a174c4e1067a0db44a5830d25fa48fa0bac11d14d6048415092130462036c1e3844d23fa059e23783c1095206945b383ad0846414c6ea838320de205475b4155837a0c3452c4121823a066ca8e8a6b01e6046408a811305320a7c09081eb06ba0d9c56b815514d6073c24083cb0c6e059a0aac38d03d62b5c939833704d2055468292a1090212a2090c19b053e547408981151866233419e812104c205d418e848125bd0486118819b2a3a046408a8299053e0c7c0e78481090a15dc232856702d251e208ec11d17fa0474130826304620a7c174842d252e1d0c1e683c50241059e26a85190c3904860e780db02ce1464090442d885a0d8c05788c7023a0cf42c7859505d209841499257053e02a42bc831f079a0f14a8f958f08c607f418492331946124429086d918ae284c57380630ff5118e18e86750dfa1c3404f83010aaa4f6c603442d823a098419e83cd078a4e94a8f958f02e90ba61e5811c82eb0a4c057833d06da34cc1ad82e903fa2ed20b3c4bf140a143c7264121a10627dc456411d823a03f4057812082ab4e940f592730bf904860b3826902420d9c8e4829f02ce09a40fc811d274a04841b3809b04620c7c19e821f176a1d9423590bd08c6073c04f846502aa159c0ba8b5c824b184c92d4121824a04740b38269085a0c140f59273024110b609281671101049614f811d02ce049419b836d274a0a4c13481f9043e08845da86af0eca11ac2ab4125823a059c054826903f2547c9d29387067a07ac93992490bfa2b5c605851b07c60494235842c8e531c1c62846a1821a0d4a10dd10b202a3b8440490f882eb501c6d7860e823b04740e78bd082430e34827411d82420cdc0f5816704d20474909923b01f2196c406838d14b1047605780f5013604841b3833703d6059c134821106ba41741e38557023a10cc04f8ed714a2057c22681cf013e135476b8a5118ce1a845a38af5141e2d745b08b1f09d6177c06281d3157d047614981f9043605d49ac8bcb176a1c3408e44df981a12fc5aa8e55101243aa1c1d07320aa137c75d41758e0e2452090c383078e02b4057844d0136059c13481f9063e0cf48538195043e0c346748bb502ea05bc090836d0922130462b809f180e05540318a6f0e522cba44fc60b05b522068e4826887070f1c1c1487595262a623adce2f1e2a0d8c5cd438382ce09a41c182a12426073c3ad8167067a0c3411081f90aae11348fe806518ae2f921c1c2a1272e484c13481cf03ce39c41b588bb06c2031c40683832af6146c24e830d16f606f2425c80d1a091d6e226909e8acb184c2b2474d8c163c7a379c0c9019a391c79f41678532059a2acc10b06a5059e14d921302ce350c23e855902ce03f46238e711a7a148a2acd21302ce350c07e8c471ce234f412e82310ab2036c23e83c10b5223fc1ce802d14ca01bc3aa87f70a2e1bcc7c84559a426059c6a180fd188e39c469e817b04ba08c406d847d07820a342d4839d00561d34342840d0ab224f23a6c02b145601bc3a787550eb61fdc05385170bad1566305900486a70e54029874c82cf4ca40b381eb01f2031c909939715ae48ec0fb83530ab2082c53c455987c201921a9c38d066e11a40f58ad703ee073c105835d181642340924167a72e484c0b383531c4209741469257039e0db412e833d1a6620d439b806303790d4e12e8167051a495c1b6834501fa08c40e780db067a11341e082fb16f6033c668835324de018c2ac8f2b10962f4c1d287ef23ce143c75f89131db9212e8588f6920f63b6c87a85a1258647ac9f1416786c64e5c909825d067a059c41a892082cf1b6426c84c1067a0974146836301fa0c7c226884b02ce0c24921852282cf03f42269257272e059c18e484b89b2130412e828d24ae0d8c18f806318ae059e33a81cf013e301c9c88b2f168e2d5c0b38b5c906f16d479f48358e0a0c2496f869a906720cc763480d818e46523ffc2990f351ef65d190448b533a2c2d447718a321dc22e5c5cb132d02fe05f8bae8f473a442068f228f173c3c6028f0a875b0eb48244783a1e24624305918a8de73e249208f9283873c248b48f8f231220548c540958842025437981c28eef37341364771a3663c648cb880920c51d0e4fd928c8e7b07e403080268e4702541f146f3896a0f9236bd09f03791b3e5448a968d8f2f4c363918f0a6e4632363c52f0a62464235bd1171e4608f48574569957a2b042e28f7e89ab13542b4406d80da00c45fa44239caa108c8c446ada84a3aea34cc4ad22311a165c483fb22e9193606882a08c53331c44d46218a7a1d0a2ecc5d91f223ed42048fae8bb317648c6840b23791766207840d231115dea0b893481b3) (q (ReplayFast.packedGroup 6 0x1c2e0e588368b5707e44b242a78a3a27da045c711011507960f282a6872f1c2c2d541c5872e071250dc22d0a3a07e4288912f044d21be1be886e925f0d944974a058e1a34da501c23123a927ee527826c93ef145457449db86563442079c71101e51b8e0d582b08d9f4c6c0e7801f0e621b8c33787fc886b1b3c220843515150fa61ff83fd07d246a24acc59518f5075e0e981d503ae25620e8c1d106792756134834293a70f1480849b5802a26c614f93289347032c5e549a194d627ba3adc02f00723a7a060c1e301821d6a4cfced1054122b613188ac932f265c7fb899f1ff626841ff8fe6932f3a941e08fed1362267c7fd89a11fce265c7e780310c1649047cd89a2933f274c7fb89b51ff20a6c7e1801501b6267c75249d393423f9c200829f1e7126d64d08fe705363f0c01e85411f9e26d410287950ea63a941e68ff701d201bc02983c51fd926d614d8fc31f9e0924752499f9012267a4d0c3cb1d4a3f3c4d080e913a526867fc89a11e72275440489b493ab0ef47f649d3878e3fda4d0cff913423fec04d83c7137f03f400a49a1902a3fb420383bb1fed265e75284231ff63f3c4d08f39137e3fe431888151fda10344cb49bf8796108c7fd89a11e7210347f349bd88464c3a4d0c9a1136b0a647e149a193423f9c1e584231d4a17fc7fc863111920eec7f649a188463fec1ff8ff7134226c61e68ff89343268475249a38a66095c9b18e48934317fc464899f87823fb24cbc3bb1fcd261e1fd91a2821f043c4d546358e061c5431a4889911245ea4bfc1c70632336224ad35f06490af699d82bd092a08ba4bac1f51b3125be20492e4901b1fbc8f38e168beb17d4406496da5c6257c18b4899a2a6294a388c4810336121c38587150e061c441bc829f1131258ea2482e104220f2c135495b884618ba49ec59705c208441be837907960d0419249358336214a490d4491a95245e6e8828a922b2d0c1b58a66922309fc15a870d194a082c50e48e5825a073c47244c996ba073c4d244c389861324572490b9caa3ab48198c6f207d24264848ead207640c46588ffe92132f8c72a8ef32386422a0c7c115031d23a608c834291cf0f1c24848b796e2110456d48b3823209b2458c29f17f921c60e78b231cba2ee410c9526909707e4849831113aa009a3d8c36514910e0e38286fd039a0e0a2c6cce708ed0cbe4de89b1065e260224ac58d04d91226124959c878709346d242979bde362472494451b6a309a11cc8b3205e212c8448297226222dc89b82390ac23bc401790d7092a316a14bd0d710964224459902f052e1e344bb83c722510a5e244912d0f6222cc81782972272212c84482330f4e479ca2f912b25f242dc7d883c2891322cc8178297227214ec425908904660fcc89483c9226e15843058df9052e44e41f991290792122489b43c3878644da3d8c297227222c44259089054a0a4c85b4489916640bc6d08ef0852f212c84487b109120a9414b90b68913212c84488e7116640bc244912912ee1e348f3823328be21c2473c8b3205e212c8448489225244dc778856112ee1e3c39f878d23ce150411994a11c86470a244c84b211222cc8178233079244dc77883bb0a6a158401780512256470c24482cd11911ec67bc83c72252239c7bc87b1081644d442590890b5a1b843529137052a42dc5a78ef091cf0384778484ba1ae22dc89b88e70c1644e442580db0029239e459902f21ae22dc89b88e7249e44a2473c8b7226e22cc81788e71de223241dd912a91cf212c86b913101d23bc2425c8b3205e435c45b91370496212c89489330f221eec4748ef1101244ac91282a305b6184c47348e99de222cc81788b7226e212c8948d9f101209b48958119002a44e41ff88e7878244c2425cef1116640bc45b91371012212a471c29323f522de86b8ef1116e22cc81782490a820f341e291312256234e074959e919314d41288bbe918714d41288053085922de1e5912891670a6c14c9139116333f47bc48af84be22b6457935e9153108c068488184c64b22438c3c32255212e1de912a906b1cd41a14629a22e3b9c31490fc9067444c771862921f5203635493888ff7225421c43d3a6222ae41e98ab48eb703bc70882a68ddb40d41f9903c88c7098c231401b867a006c1a145db9e8e41b4828906b102a3ad220dc10d005a157c39d88190bb6213c7248a9d07ae030c20d46d78e6a4c1235bc1770d6a36cc0be461f8a2a14444388d528b931cc42a286c90b92187c5e492be8c5b40e4a0b93d280ab073c02a461d906649c22fec7e9070912861e9875e865b06bc3bd406782820b3c39081df09f22114413942110fe053473b8b810042128403385311b12043455542cf80d20ccca824133865a0b3a011c16700460d9409b402380460d9c0e780fb86ba15a2011c02301f5047608e872b29dd0476570872515c503ee0b381eb026604740cd80fa823b059c0f583790266302c08e80f882cf18742fe836506f200fc90981eb272e2b5c07c923b008a003c0e7836705422734406833f071a0d74717851b0a26257c174867f007e484c07e8045008e004c00780db17ca059a30ec379090e04622fec047039e034213dc5a104f515de7148c7718b915ce29f8541228d0a0e150828306d9143e3768c1b19a912fe5c18b0316f22e344698a7c896346048b883f722f9) (ReplayFast.packedGroup 6 0xa646b483ad04760a6c146841117ae10342718cb518423504082807b0ecd10466248cfd1b350eb62088bff0536313211dc2e106fa0dfc1bc823b05fa26342318ac3154625ea1d3c39904660e9c5ff809b080248846b28627075912965ff829905364882208c2630c850e9e3ff8c42873308cc388839918860e9c6be893d075b2ffc20583f51ae23574370883e874f2ffc11983990e22487a1ccc7111ad20dfc1bc83990a924a3c23189b287331b041bf83790732165c47243998e220a966b4837f06f226ca119cbff04660e6420584811cbd08ce1708bff1aee378c67b89770f2a1dac1198caf073200dc04d821106f60dfc1bc88e51cda099c14a83ad1a7e0db4152817b17b613f21cccc71070b1c443ff400785c215845ff8bd71f3a2f9c3cd803d040e1c443c68c7d1892479c17e800686bf2714a2142bb8ad645ca0fac1f9174217c48f784c4831f1a3412c8dee830b39ac23b41819b5a10aa071cf7301c64432053c28d1e1a0a647c9802b219207cc2eb8199231a07d484e825d21ea095c07080a71a464894182916d224e0d4c08581111fca11bc8c340a7833246340fa909d21ea095c12e82991f26038425490c9014e0c7c15182bb031e3f940c28181070a0d7c3078abc86bf43d4070802b06be01ba1c2c74b0e9e1e9c3dd87bf05b60b5c3088613070a104440187e4831f0adc12e80a702f64a3c91e861f008a1c1c2409597031e1de41c5869a8577463487a825726b225e20fac2991f26066487a918d048a014401590c901c2328425240a7814e0a647c940a783ea43d4786825d213a06648c6828d0056038404d90c90bae129496e80a683eb06648c682991f2607d47f2928f051a43d486485d71e1a038401580a70eae479c252909d0c3e449c23791870732014c728916c83eb0a3478682bb224e042c0fa82991f2600cc0cc918d2192175c87a825701c2029c3ab875923ce1ee4252909d074e0a8c9128864874f463487a90c90f4e038412b803304f20b6c285860f11ea0d7e02983c122d90aee14c8f9303320a3487a90c90bae07cc019918d1e1a095c07080a70eae479c252909d024649fc8c386a122d90666131888123fe4bcc006801100520aec0cc8f0d1f260a3487a90c90bae0384053875723ce0d7c8938e19213a16743ec435f84c647fc0cc835f23224bcc7c98f0d21ea0384440802905760a342eb80a70eae040c2ac839107650d7e13191ff25e606647c98f0d21ea038415d847f23160a1498581cf03920e9a142c3670685066613192f3050a3a4c0cc847f08163c820ccc26325e60a147498f2725463c5c2008f211e3a0a3477382bb1102003c13192f306be25f48fb8a5709b60d940cc8d3d01f204b21afc55905762204014800d125232f417d8a371ddd0a16440801104c60a1429e947d117e0d7c1a1453d84c647fc9798881050a00441cb8df304c615248ff92f3051a0f3407e8598850b0a1413192f323fe0f3423f86aa850b0f142ac82bb04c64bcc8ff824f0a921a742e8888514560a14070853c910b0154971469d9eee1a747dc453d8a7a1a7423d823d210d0aee15d855984c6093c9798f3723fe3f9420083cd1fe90aee0bd8263110200a4008800d25e647fc2a483c505760a342e8847f110a15649af92e30be24cec1e6888712020704957869a8ab34bcc2ac8e9323da3d947ae8f9914ca08f42ce87a10ea601bc1e6862a8ab30614790919d219a42b488a913303e601ec11e80e10ab117461e68c18857705ec440800d04c6152415d8cbd26be4b8c2f883cd1202221c957828d0ba21a6a15dc28d04c64bcc8ff82bb21ea3dcc20083cd22190aee13192f30cbe47fc2a483cd01fa0aec2ccc0550b3118ae07080e91f5116662cc817f0a4e0de41c6845685771c1c95782bb1b71188e31586231b512216a3e8363117d21961a9916c8fb70f347d047d9878a45b235ec1cf13d91aee25489848c430e4c320802d021607d434e8d4f0e1e286431081510fde1c74081804f076639cc0af8884818714dc320802d0c421c3c50c86bd0d761fbc06187f08c03107c93645e9807618822cec0530ac608f4a3742ab80aa114a061c69d1a9e074c0818e7302be0ecc320810b03ea00ec1c980c3069a1684427804f110a156c486404f809e01fc39c40c38cfa0dd409f810b03ea00ec1c987db0fba1f643e6887f036621949c294d30186156c300859d055617a23bfc15f28561dfc5bb889111ea013c0d94a378c824c9a4fbc033005a00ec744488597c22214a6946218c42145a03ec39500f91d6e3ad8fbf005a3aca424c849155923fe8e585a902a623fa10bc1cf05e25534846811b15ad001e6168007042d25963428407077a0f1c8cc468588fa3ebc20183c71f4d106629d8cfb10450fee34283f307f610647c883c712c925d617d83b288331a141f98a37083227dc23f918e883327dc0d0868507e628dc51d8fe3130e21b43c9886713ee14ec234918512ea2cb424d8418947712044fb4a3788fa27da511c03911ae5104801879493ef1a141f683f307ee27da4c3c68507da0fcc1fb898713ef46cc1e39188930f1a141f9847d20961a141f983fb05323e42342c9f71f3e16f44c3868493ef261c8ba82991e25261e4c383c72345261e5c2840308fa469a4bace790dd125964b284071c8925964c38fa687330e644ba483786f6361a16cc3ff05b1)))) (q (q (ReplayFast.packedGroup 6 0x334c9278db6835b00d437083bb08160a6c1e6819d035a398467c851f0f1a20649d89482835b00d437083bb052a0a6c2de819d04aa1a3430181ad078233720d6c68d081600dc37881ad0dd6147c10189ad0f1a1e4c284863f0f4e219c33386c511161f5c1a592c31a7611a469c4035879a1b8445483bb033a37946d1868d05360a5466b8d31006a147c10189ad0f1a142431f8d8d0f4e4b0c6ec834524651b861e6829f1152313c62a83bb033a31cc12a868d0c060f0462c460395963482300c9311272102c4a1451f8a7e091c6c043bb877600521fcc517244634821ddc29f033a073c6228945053633241fc8d5f0b5a0eec0688d551a9a102c6b986e10a3e05846bc868d17d60f046ac43bb928a036c1dd8bef1ab220241e48d7887f30fd41fc8d5508fa35ca1dcc8d1159e0b14582419d9852248c30083b91cea06744078d0287730f34491419d833a0a6c73d419d9852248c30183bb1be206742068c7e833b248c30187491c620eec6f883b91a064be40ce47498c06248c1f983bb1be1180e70a8c290772340c301829918fd180e491840d1be20f2473a88151b090ee61dc8d8489d713ac27493f28773248c1dc8df1185214ec1d786018782385220fc24904090ee6614802f0a76248c1e48e7504a248a449183c91cea13ac39d8e49077638521d7c03d09d613a41248053040a180c1d7419d924636142048e691a8e010429c808d23b6067405980db26b203dc3a48e15083e180434c851b00b60ee23a4c03109d613a40299241075e39d440087490eaa16740378d2904a622b46e0419d806206744cb84691cb650e4401c81f187d1ffe22680148fdb261ca6144e3a6161b5427147e5879a0f2c90444079dfe3be42038e868e9b0fec8dc41e183c24d220acc3c50796035419240f182b203c21bfc4d306fd1c7e790874d1dc5106e909869a829b1c7ca05402183be050433d872529be4e2c48c88451082014c43f8805028219ec0ef938b029a1c949fb8b810042246431f857d005a106ca2847d99c92014c6254609a1b6439c86f8ed921ca403430488c882ab088410f86a702a9196618286588f73265c3468fca830f053c0a981868c47188c200840d2155188e7ae83ff1eb1001e0038622842f001c10b479b800e36a215ec00705791dde003884a8ecf001c4594759800e23a22e4c0070b911ade00386b68233001c08c4465800e11923abc007251505d6003817485d3001c1744155800e05523a7c0070eed1c56003905c8e23001c8814703800e4bfa37ac00722f11b3600386cc85e7001c17946c1800e30aa350c00721511a7600391cc8cff001c57345b5800e16d232dc007173d190e00392428c6b001c62b4627800e358230fc007140918460038da68baf001c67445d1800e196a02dc00700b515b6003856c89db001c27644a3800e128a24ec007093916660038ad688e7001c2394457800e115a1edc00707b5164e0039218837b001c0de417d800e05f22bbc2d5088e257224ad2c923fe003424a455983d61cda29ec4d303b2246c93b931689df001c277801d1311142e2fc935889fb2c3426444e3800e36fc365930a87db003c00e83ec8823003c20844c58fce1f8c3e687d712aa0c0a1bfc84324ea21043eb837f262d12a600a80fe85df097410682ee894b4eb410c89111c790bbe105828d05dd104600e8bbc87db3e5469743ad879a48aa1d3c7310ba618ba1cfc01503090e162e9942307090e660e78597002a508a1c2c0070ba61cc42c9862e86ff32fc05a437d800e115c0e6826a86f73f047504245878e43ca11fc6312201048633f824506f608fc14d840d024108fe122867f046208fc12b823d23fe426a11fc2450cfe08c41be823f23fe3b0a1bec67f046247fc785437b86f6091433f837d047e0a64741437d8cfe0a64748437b848a19fc14c8f5a848b19fc122837b05323dc21bdc24506f608c433f91ff256a0a6c2069116848b0dec33f824506fa0a647a8437d86f608c433f91ff256a091414d840d21090dee1be837b1dcd0df614d867e86f73b9433f837d00820e7c118837a86fb19fc1be82991d090df633f8231041e153c773837ba3fe103476d4379822e547219dc25d0c3e083a16cc2d9234a0fc48da40d58bde4fb406a42e1a766215c3d391e71f61029605280ee854b097c9714267911e4d62121c00700864bfa11dd10b0abe43e2119c007023209aa0ebc53b0a6a445a0e5c3bd21f906ee80e83ed2025063616680bb1c21041e2f893028203075c4b5818c800f041c00381cb03760dfc1bc823b04660f1c08086350a4d08ee4b18006820f24840838d7704670f2c0034107846635246ff82331a9234346b582e1048615846c1868d0c7e041a119c23b04660b8417e82430af20c7c108837d054a099c55742a5863e0b84108826b247908ee11d82e084670b8417e823284771bd46c14233991a0b841218579063e0cea003c2e104660a94a248d4b048608ec6218299000d0cee108837d04d6279c5f6423b854a129411d42a5854a026c1c242a586f60a941708211046615e41be83790fda0cea152c37b054a193411985790e2a1c0c4ad437b846615e4170821106fe0de413583251ad2149a152c29b0e2a1c0c11985790c5e0a92119c39904661e6c11dc09b1ad200545ff837b06fe270c2bb4233874e0e641198bff07260b8438a870306fa) (ReplayFast.packedGroup 6 0x133c22b446395762af42208a4909a2123c2318ac0891f2af455d8aa10bc229240ec86b90b8a13cc7bf835d058d118e1b388e523c1115e55e8aa10bc217148a88365058d0ede8e489d4861316cc0de41fd86120c4c132411b972a242200cc019091e1944a6081fd076e115c2eb811b028e2ed222bc6dd0daa1b7c2478019076e0a64241845707e20c24189931504ca397456244578daa1b7c00c86cb0dba123c1db8299090619c432881fd0bf2118c182845704d20f3c1a1856d24c1115e0e7845709d5118ea8f870d039e0c6c0e6846309d7498c03181fa88c709b485143b780324ca436f86dd00ca1aac1b180190ca2530436f923305ee007422686368033123c36a86cb0ca207f41b5836306ce0bdc00c811b08c6218423286711922284c0f683b688c71b741b186df242a120c275846305423c5403244638dba19441b182f70022120c275848f0dbe154c146820f275a118c13584ef879a1aaa231c1fd0ca21b7436a84830aa60d8c17b8011041e118c1b3836b091e1b2c0e683130a560fc42f981ed09dd118e23187fc891f0d8c24744eb86c619441b58b5889d3073411543c3a362419c8ad8ff523020f0c78e44e785460b042fc44e58d921b4c2e486f4830f0e0c09040038006061a26fc0030c41030e00180c289bb000c3bf42c380060b0a26bc0032719116e001943288b3000c3c340dd8006037220cc0030f0106ce00181b28817000c3a343f980061e121fbc00310a90fd6001885087e31b5436581bc874309b41d08268847f10cc11f43bb877637ec80743bb807a00e47e341fb83f6443432b911483f707ec877840321e107ee1ff81fa875f27bc65d4203840617441344203a9b2429c0be809125ed07a62238580835b161426f41a78be247bc2b7832481e73e9c3058fa8806b0c1484a4003806a0f1401a8003079a247a01ac003006a247c07983c71b8d03ce00180351c1607a41018cf119b900d601a83bd0782250a01ac1e9006a0f0449d80f3128e06b40d340f383d20f0449d8203126e11bc07941e9800630041e0893e835b50f444d419d8a5e1e62079c53300620e943f78819033a139c274924f1ada116c0828c9e800703cc00181e91bb235b40d68ced0a820ebc60841ad800607a46b681ad0776395c60884eb0e76215c5b983cd1ca50eee14e819c84070a640ce41e988da00d20d6c0350006069e2368924800703cc0018035034e121c64c41a7a872206c3e083f10007000c3f7873b034d000e27384e9035a116c22c800309fe0e920d6c81b0f82069e2758203079a24fa0cec1ad03d20674226852c833b00540d3819d081a102c73241e9833a069c01a840d125a152c0f486db07ea24ac2118d0683d3069c1d18600834f0fdc0ce84e909ca069c546852d089a028c4e041a787f20fdc0d384e709d213945d8852d09ba11342258bb7002a204c5d941a787f20fdc1dd8ddf098206740d386f709ce13a42728bb10a5a05b4207844b089a068c5d989c103d238e45c743f9878e0fde079894287e313ac5fd43bb890e00d2101cd2109d630720cec035033a121c617419d806a067440f943908da31a20cec0f318aa06b4636840918f21e4c1018c4501e631542a0819d18be16b401a893112ee356c61d824b0b561a946394203853630d20d6c47f0069067601a819d08fe31b20cec0f307e23152079c483006b0eec1e380f3035a00d4101851f033a0fdc204893507e238aa1fbc1ad0406147c079819d006a0fe4732419d835a080c301819d0c8e00d46558409196d080e07981ad040600d40ce84e709ca31546f58ddf0d7e0fdc6e5808d08321e3441d84d702f6214c0598c990082142220cc73b0776180c27583c11b8d0fe61f989351c3d03ce0d6841907f206b410180350cce31546f58ddf193203cc2378dd881e7067435f83bb09ce13949d8881d107a135c0bd80f28ccf199c01883bb033a10241e08e0509d6488c28b4667806a32dc01a83bb040631e401f80f50cce395c09e953e8ccf2f640ce43f9835a067430183f90c8f1b14333864707750fe630183f902a6073c01a8deb1aaa1b846f2860b14211b861e683ba87f3180c0e781ad077600d43708deb1b4604646aa83f909ca182c12b8ae08dc30eec0ce86c50cce191e20486468ccf0eec01a86668d8b13ac911870e8ccf0f04707464787823812301c1ad083300d420c8bfa8a3f080c01a8c79081231b220ccc170812308a1fcc3cd1bc906b60d683f9090232640ce84e708d237643748419104514264368cd688331e5c436829919ad06b624083bb033a10644fe81ad078214220d6c19d083227f40d68469194d06b638787ef08d21cec0d6450988d2380220cc03100762f721fcc20318aa12046178203007606741dd83c118b20fe41e68c728777147c1018931033a10644a183bb124a4ec441187970916251c14c886d126d0eee28f83bb0833147c0ce8035125a180c49b8509007a10649d8460384060a64498451f806a24b449c851f0812250a28fc19d079624ec27384e9127e11ac1de89251b2e247a1ddc4711285080e1018035077624b2284c46912490eee2068943081e11f449c434b8c8e3682101c03504060f1c1e683c11bd6371c6f28bfb102a3552101c2030782067401b8035081a0fe47074203806a0f342068e6e835b13ac6084035936a0a7c4df829b006a0f3445483bb035a)) (q (ReplayFast.packedGroup 6 0x27c17682b500c62bac0278039052612da027c1c7078a0f3481b842f220100e601c82010f1a1e54081876b009e3c041d98eea809f00e40f781390af2054402782390a7e0f141e6911d11a6447a027c10302160ecc17182e5026236f486186930a1a057c0278418856b3b64867900d208643a20fac14505d9022e1e5854516a6009c200805d038e06dc0df81390422022c9ad89290c22241c1188597069a2f2c0fa8b4b23f6128c137871b165218e432f85790cde027c587868f10fa1f2c3eb8303190a2c8458c80b508b64c9c30283cd223d07d602e808b02924d6c2a281c7037e06dc3088bcb0b2e08c4483892916a61bfc15a85fb118a4994980836d027a2c2a045c54516a60c44045840304be07d415244038a8a0c445a9840303ea4b8a201c2310432018c594408b828a01740fc808b080606045da856b00ba2d4c0e391fb045608c42cb83c5079a10bc54d4403852606065a981c7036e03e425b408b8a8a01740e3825f054a100c9af4027838e01740c0935f004e4cec13f805d03024d7c5a98027078a071c0db933b01160f2c089c3cd01ae22749044027804e00fc5a983cb0226150c2314113830201742b58b53045a07e4188896c804f2d4c02e811303020f2c2b5822d06224d7c0fc802712da150c2a4827f054202342408ad2899b147c124862a8303097c2cb8231022601745a981c7036e07e41e283cb079a34b425b803f004e02340c08a9a896f00543f2442ba4ca1bfc4714403851a4cea1b8c4e723f50d3601d803927d10d264dc927b15a50c5e43d8b3f06e22d4410c8a1103ba050418b8a71094a269c9e28403275a2d24137827d017a2cc40af834d03661b942fe4317880621ec59f8a1103ba086415182c106d64eb44ca8b6504de09f4598888d0fc61f5c1a482df19720c5a201c87b070f41d404f42c985920e1a1f5c4e902410f4e02180fc824b04948894287a20e443c80a84cd1f9108fe20183eb2209010e23e83cb078e010c318823f0029010e0ab83cb053209b411f804302ae0f2c0b091d907a5010e21585ab053211ac0ab83cb02c212dc1de83c7047e1b840ab848307961214376828706d6010a2d5c157079627d2215c157079627d421541719f92437c8858ee1221e05c4883442b82ae0f2c21584c385320582215c485047e0ef41e38707085244042418157079611ac376804306d6423c1434043803e010c5b48ff114990f4e021808d13c638b211fc299078e0a7c0e7815709060f2c1de876702c208fc1b38e5d0c12473c55e423f82ae0f2c0b084830ece0f1c14f81cf077a02bc11f8ad927da033492488b70c122c448e79006847f0f1c0ab83cb02c2120c3b393a5077a11ac242847d060e0a1c376415788fa0f1c0ab823f077a4e94235830681b303649014307897612e4383808d0aaa18da0abc3c7047e120c08c91ff07960ef423e834306ce055c375423f853212142358043060e02cc1e5823f04d2007c0c8819706ca174419e83d3004d0c1e1e5823f002e0074183842b00860e2c2d6442b879608fc0438307036e2c5434e81ec87a70c143b2430789da429c6184287898617cc56f423f847e010c14381c90b550a1e1c583650e0508fe14381c7037e0f1c8ff804307960ef4235847d03920a4c22480b3053e12e42158c31047e0c1c185861d11b20f4a376cff322ae46bc78c91b302e246da375c0db039e240c3b846e193024e4c8ec43f790560fda36ec1f127691b6e5e384f8891b051424646cf853e484a35ec2c71c690b460e786bd13e2273c168925d13d50d360af81b30fba0d32362ca110b8a2852336c60b07f5184e270931b18a110062008fd50c260f1c7e8461388023f541e68fd91f8a3a6c3368f2d08023f5407082571926014c309466d8cda0a7c7ed466d8d9e19b474d8fd90d8a1fc439f84011faa3f145b986128d9f10041e68fd48c270f047e9440188023f441e58fc508023f442198612880310041ff8fda8803100414f8f2c8c273a6c3098fdb1faa100c23e8fd68c273f647ea8613077a3f4c4648fbd08fa3f5c202829d1e591b1629c83a48c5f102ca4b4037806e00c401e8e808733190450c437b9d2e0dea0f2c6c5063e1b2413586db078e1b3c18f81cf0d8a00541cc83610db6112c11086c91bb64c8457e8f67280208441468299041a44f40f2931b08661b741e8862f24ce28c2317ce6b059218bc38d84f91082201445246dd9bb61dcc0328523245e067c16488ff13f11b6e25486c48da7108c31846cf863e376c59146c5863e1b12364c31f0b2e1b166ed8e5c8d630f344b846a588fe0152350c5970ba6363cab686ce8953073c2544667889617bc32ec1cf002a221a32bd0f519e643b21dcc3b911be260a328c29526b1045e08b94568c8f14c41288a228c573bcc77f92051ded188688582591dc1180e1c785450e6217245ba4601943604822fcc11904c917ce2678adc8b5b007c30b81490b5707b4381458184ba48922b7c9951e8515b61508361033e38bc032454b938e19ca296c1bd0d621a8228fc6ed2061142620483ff20c513fe01789fe81c718ac07144cd80721332279c91d203d133646b87950ed61e3440c88110dd2133490d441990fe1062275d2d90b72228c32e44b185b212c2247c09f14a2327476b924d1935118e24089b8865b0b4c223872700d20ccc19693ee88af2aec231836b1582) (q (ReplayFast.packedGroup 6 0x4fc02281390b2e1934068815704c205749e2808e82bb04fc01f8045008e04e42cb864d01a205742dc848100c90576023813f0272165c068803f008a003c4e6833c82af059c19e413f8272011401f826d17fa011409c826d007e12dca568139008a09b42ca800d04ca15ac117803f002a0a841598bcb002209f41788a61008e004c09f826d09de09b42ca86df0c6a194ca008bf7078a2f0a09fc045027209b400a803f096e0034132856b045e0a8413e826f0b2e084402384ef013e067c24794ab088e327209cc045007e003409c833f02ae04fc150835d04de0d9c1b2832925f610cc95e925f12f104fe19f8139008a011c006813f1a320c9414a81b9057904fe09c803f027e48ec00a413f82720cfc0068047008a055c1948367174a089c00a80db1211037609f80dc82730ce409c4157a5c2342209cc8950272108c023803f001e034400a89bf089a12049cd87fa827300fc0238462825f121c08c4037806e3454757802b1e8104962b28124821317c42f685ef2102557a077cae127222b42065c1eb24e603f4a8f93a5262a2e4c37e83190939023e2298bf6800f1cd4251800723421632038c5a904ae1fb202bc21701961c52000c07108d201c4235818100e2084c8ee80010462015c7e4901511ae1e3c39f878d0e7614fc770802d00e211546b180ef21f20f2c885808f0c8e535ca228e491b1218f431d868b281a177c1fb40ef877a4772047cee1221640546d0878f0e7e1e543a9878d0e7614d401781ef240e01c422a8d6321f208ec10d83951bde39246c4884f052e1a2434585e30b3e169426b400180023f2402bc46f00e10006770812f02a6437c01680710002023c09c833f0686443c3f782fb02060ecc1d590d280033b84097815321be00040389015079643bc72a861d08da443c0ab90151caa18740388ee1221a030c09190d280033b840978151029601c422a8d632216000480a817102ba1da487c823b1b42086c02b878d0e765114724940d017a20a4416876107f204240774001a3fe00020aec3bd12cd04be770802d02ba1da40df812f0216434c80a807108d643bc72a861d024612aa0dfd1ff0002442c03892f308d206fa0aec15d02e1084e236910e82e31fcc3c98ee1202a05c46d0821282e338fc877415d8fe63b8401681398272443c8ff851721dd04e6236807180e2443c241813908fe060209cc071221e120c8ee4071827201c480a815d090a3f2446b81658796481a0aec0710272197c0b28fc902ba259a0b2c9670902442480a90ef12661024118861d221a055e21192c680e3197c0ab8001221605747e48001221601142a490ef1dc2083c60a823120fe059403841578796121423e865f02ad04e632f81390472121423e83cb02af05c40ab81be847304e432f8001221605747e484810303335414e81fa82731e543fa865f202a04e40c0815d1f92120410041818a7e3b84017879310ce1e543b5878d1032441c31f848508fa3f24190910882733b848859207113643bc242847d0271023e2a9808f0301084e1e5910a840333940fd4139850e4422038c21300a2442c12790df0062145c3f787f723ce1d54038813905fa0cac86992cf0c72474a09cc1392215059683f90ef1dc200c417d85170fde479c09cc913078a43e2000d0ef1dc200c42bc83931ac60f3c44d80010fde040c1008fc90472197c09c84c102ca434c812810b0c820e646a78e730bd2030c345814b03a613720b2c89b0fee1d543f7881923ce0c7c018857907260b7c40b82ad20fe048488381f103ea0144a50810d0dd21174649873900e202ec0ed8164827315e41e7800121de3b8444d87ef103208047e482390fee1d548f3831f0062442409c82df102e0ab483f8121220e07d402894a10dd2117464980710176127c0ed88f2827344247e490ef21a6190409c85e8855b40e440b82fb1a2e41fa11cd10f08fe0a640df4201842643bc770853311361fcc433846f220e18fc2409109027219aa000d0ef1dc200c486f85790c42226c3fb876d0eaa08047e48153000201c2100c57921be3b84877889b0fe21cfc3f988670c420804109c487221d080634686650272120488441f5984a226a0dfd1091eda0a6c207910c830311fc2418cd482bb441c887815d23ba043477090ef00760e4c2a48263078a023c87c8f6d0e1e014c3f788f5216505768779107021a3b840ae90de828b1ecc15641398d7e0a6c88641319b3a432a089c75d156103a615b870d03f2088c18c81b703e9022e00c871680bb0174074804f809e3ab202ec90b1de640c489d857311a5013e72a8ef280733bb476b402780ba2d4c01c935f004e15248ff820f25e60a9400783c50225009e0e3805d0ad608b40a2935f004e013c823933b07960a4c025404f83f206dc0e3805d0ad608b40a282ed26be2d4c9588e3522b210ac0c040398072086412f8b53027208442bc809f009e022c50383cb079a2c3c58f9031206e0ff4a47408b813e165c2bc867d06061f2c43e808b0d2a2842045c67d037d013e04f80390432097c2cb808b16a6009c02e8139042215e4027867d06061f2c43e8131037f346c34a8b5c8263027c2bc8893141d013e2008b1f0b2e2c8439282310af2281c0ef8907163a0ad443c8b812422014c109403984be165c118808b16a6009c200805d038e06dc0df856b03f2127417d81450622) (ReplayFast.packedGroup 6 0x73c1634045815e2c1c07280af015213841ee84ad0526148428981bd0a4a146c14c84c1015a026c0e78045013216d438d81930e6e0d7407782650e9e17445ef8aa7075e0c6407a82df039e013c0c3811b0225061e21a83c314e2171453a411b839e057c0d88b6128261f5c44586f916b9044e02781cf01a22cd41e185c5166103be28d81cf01b6257c38882950235026614c8513039e280c05782930a4206f437e93150132027c1688a5b162254dc55940998dfa4c54290851b053202bc34381fd1f49011614985210a2606f42d881cf16f616d408980450ce60462022c1cf16f60c7c14980af01360cfc18780990bae08a492480ef118e2954564804514b5039605780a909c20f7414985210a2606f42d88d7f0982073c0d68b7b0b6a0394089c23112be061a072c299013603944dd875881cb073c5bd804f06ba26ec2328743023208e455d8ad9022603920d6c0af015213841ee84ad0526148428981bd0a360a6405681cf14062ca40d681eb24ca1bf414a8bdf01ea14640004295943a099419441ad809e0a6428981cf140602bc27083dd095a036c39b85b5259a02140d6821114ee0144132900f12be333423d41ad8a42149428d8299039e036c4e492ad035a1a1c4af821f03fa42f45da4229839e1bcc79f895f079d013e0e782d917aa26c414d82d9039e013c8388651058222c4136816108ad013e16092db078222c42a7826d039e0b646e282e3009e08a413680db0652046a027c8b1058209b414a80db18d6058492b8895045a242c027804d228623ec81842e385c60b04458854f04da073c16c8dc5052a1b3c17481eb18d61c42174c8b10582153c1368161244e4b6a171c2c11162153c13680db053e4e5c18d86fd02364c5472e42d9a5b60b04219836711620a6ca0082c382c238b2160c0dd11510afe2f085a6857b1a147da42b7867600347a442b5993a027a159c1d501460112156c5971cd60e12153c2a3058232441f842a5853a0dac56084cf15750a7655d84d114910a5e39086e327d50a461ce91cb180a1fb2143c2310c01092e02183ce847741f412b824b1d7508e608c80230685089e4678f14843b12a48ff421ba7ee4b9c27a421783360a82109c9b7000107be38c92d11b11055e2218156822f16bc08b418d888e063206ac59701a906fe1f482d8837b1a5c285418f8a62063a03ec1f100f90656017841e807b00f427f4193839e15620c4c549054906062e685f482f314a415341758a4221c20b8c3bb0521059e30382c282bb07ac28341578146062204ac5b5012905362f88424827f3ed434285d88273133c37341019866001c4d040dd878e0f4a068c1cf0a31023e82c8980808f14fc29d91ba808b17140a6403f8d56341c4f440139bd21ad41f2401187b6267a003c481000e011c01f800f19aa38845b387ff2735001e06e808f008a011c01f800f0202001c19b81950b2e0344326827d00220f3409c4011820203740238045007e001c04781950b2e193413e821901a2067c0ab400781ba0d0c06e8167002a0404023801306ce0e3400885f12456001c02a401189020044386810101ba023c18682bf0382011401f8167071a1c140ba801505420a04023800f00ca0f9c23784ba80230374022803f02ce0e2c00a836502020a8413e808f008e0044007813f0e0e0e5c0b8815d06b205e425a806482e3071c662415d857e0c2c0be413f81ba059c00a803f008a023c1c6810105420a04023800f02ea0ba471b843301ba059c00a803f008a0d941b38101054209f41e68015054209bc09092fa820303740228047007e003c0b880d10c9a0d5c09f810102ce149c4e6838d0611040609f80dd007e01140238171001e19341ab808f066e018c0de81010eb20fc439b410181ba00fc022804702e2003c3268357027e018c0de871b01a215b40478337024e04040c0815d13a9060619b83d512c20c7c2bc8d91132104fe023803f008a03740b880d10c9a023c009830d0d060604134813f12b1060606e81711b72059e0b3834282e30374022803f001e073c00a82a106ae05c40c08971079a508a0c0c2a1037a16cc73589cd068505c6007803f008a03740e78015008e15b4047838d0e620db41aa818102e212a40f6844b10dd060645c883482e30d0c06e415d84420114023803f001e121c23784810aae13ac032415791aa019209cc1170d560db41458bf70da21b640ba40dd81ba0114023803f001e04e400a89bf0ffe4e6c1e684811a1210e472e81cf06ca0d9c07d4139808e00fc09c814989021aaa09cc045079a342409c843301ba38b209cc433007e0114150826f01ba0d941b3835d25f503760478045008e00fc009800f04ca09b410c85970b2a018c06e82a1027204fe1e6811682730a841ab89cd1772267c39b41178b723e8206ec3cd137d023e09c80dd011e04fc0ab839f0679037609c8045011e09a4108813f02ae0c7c1188047007e00a40098011001e003409380d10c9a321c08b826f067a0d941b3835d122e0a0410e82b3090e120423795750d5614ac219863902e205741e08149125e126c06e85db030233ac8118eab1e7a40ac40a902c8303206c40f873f0fe6145c820904b1d5e2dcc82640dd840a1e4c433809f00722944335924d01b905c64d2895119c6027c4ed899882bb064c72a84f31d79037650789a501ba2c7a047c03f008e))))) (q (q (q (ReplayFast.packedGroup 6 0x1664782829f05da411406d8119002a45fc1348809255a459a17fc04f057e14ec8c0429f800203f417690451e0a09240e78abd05fe0a7c30742ff800203f405782ed208a3c14124829d22fa0bfc29f847f23050bfe00082ed208a3c1406d82bf8912014c15f42fd823215d400a92611df50bb614c80fc85d7183c12b8abc857f0f148b342b5802a17e2117c75f279e4a62116c1cf01b6252459e872d0991089e59e84c9057e2bd2104c60b233906fe85c8f5f081a43020d3c1871371056616381cf025904ae01e8208818327745228a3d145e2802045ca83044d017650f8acc807f098c1a14039860e00e2013c0bd087a030200ac47f07960f3402e8545011600fc0138015078a069c0ac812b13760392095d3ed0256018c21781c1071e26ec34041a780ba4c2c045c54500ba11b4013801f07960f342cb858b030e1aac045894f06ca221c333815916d22f04aa082e9096206fc4c98981034a08f484c408b8b2e0f2c1e6808b06861b24562408b8a8a009c02e846d034e2da41e583cd255e25c4116808b05264cec0e0835b05b108b62c585970456087e1a18324834f2da42c58597003e0f2c1e685ef0bd617c45e0815924da0ee42588993152a260414c8dc880bb009c00f83cb079a151402e85970b921cc404583670c66180c1a181a680bb0d9c1e6802700ba26cc0ac405d804e007c2a2805d0b1e1a9c1e583cd030e1aac1e293ed220212c493d91fd2a820bfc8fd405d804e007c1e283cb079a13944af86ab00ba4fb4072d10124da12c202ec3cd0a4e056201cc90324f5009e1e680fd00720f141e6802703620562013c47f079a0f2c1e2804f004e01740e780e5096249ec23693a5060d045e78281531fc103965168b87017e0cc423f8ac480bb00e4023c3cd01ca056201cc1cf09c5009e02781cf078a0f2c1e68545004e4b8ca8c895f08fe381c355926d037e0ba40e784b10532400456c4027879a49cc2a280fd02b2547c9d2804703d6499404582990dfa0c643a740118022097c2b5805d045e009c0fc8c41030e0ad41b583cd0072018608b82a080bb004412f82b5043e01841168b23079a08c402e422d8022087c12f82b5164638d2008c36b26be005c11681cf0ba62da445786b100210ad6130935f001a220400b8383030e0dac15a81cf16d2004215ac261045b4b8c013c02704c20a1208fc453056903a612482e8804f165417e856b060608b417682eb0b220d9c2a38549052638d48ac9339004e151c2a181f926b22ed4aa080e9023e175c6ca430385da164428982eb06ce151c2a48543002e016417e82931c6a4ce48fd888f0a32133471642fd8a92164417583670a8e38d45fe915885db0bac2c883670a8e152435e42eb86ce165472e42e99e2224142fb414182be0dcc19980690e3a075433d81412696471472789af0c5e1dbc2bd857f0cc202e405e87d708b60ec42d180b485c719f4195869085bb45c46f0909685b30fc41b642d1a38e364a165c23924da3882160c7351ea50ad688084b0852b275c4ef89ce847308e4209427f895e389a11cc96f0cad08a62898a0283fb177c3958dba83634fb40318554835b2fdc150412ba7da04aa072c261078a0f349d280fd023206b41e5818701ca11fc25840e5878a0f342cb80e5035b023445080631c0e11fc236863681cb28e428c40478796061c1e68597008e4e9494b8119249211fc23680c70c6e1464258404787020f2c0c383c5079a09841318597046206b415193ed132a104488083e309623c443de846908fe00bc72a804726ba46040729182835b07f403183cb030e0f141e6826104c6165c0d884b1090211fc0d641b1879a165c1b38b7b06ca1e6c0d841fd8b2e26da0d8c11904c60f2c2ca858f0b2e05640d891df0c9906c62cb80630af202341b3801f063e2dec29681130cea1354322809e835b1d0c11881ad00c610a488084b10f7a1d6c23482051caa1e348b391712302460c8bd90970b3e18fc03e41ad87021d0c11882a3278a440425887bd0eb611a472a935d16824604072d17b0b8a204201cc5950b1e165c1188159078a0f2c2bc8039035a0a6402e4039aa560d9c01c81b1274a032c5f288cd1fbd00e6a95808d00724a5c939926f01ca49b201cc36704622dac059820b04ca084402e81fd27da08641ae9101056a027c4a886db193600e41bf8a5080bb01746b341fd936e3c1c57581531d66398c78241b1904a36541b3952b04622da45b5910109623c445f28dd3036a0704105842b1e0e054c57540e586ce381c9d280ad249249ec0728a78835b54ac4638387227a2c8c395844109f2210440281ad03623d9c30d82cb15fa381c9d280ad015223f4295829303fa0f4445241fd896216ec3548be483634ebc5cb93ac835b018c48893ac82b30f2c00081590402061c06b81ad2a3e4e942cc81eb08fe06c408c85cf038f0e1c220913c836305641e58187035a547c00093a50b3207ac06b88b70686173a0d6c1590002061c06b89b682b30f2c0ac850f03f5056600083cb02b2013c07e87df24f649b426c804482b30054000910100020f2c3ef844f2a82165c3198735065e1a942e740d792e2165c1e2815901ae278406a920b038e1cd4644834081ab165c91280d483271484175828a830f013c00a411b8cda0b72089cb01134903be9d6827f0add0396057851b0a2614940228be48133) (ReplayFast.packedGroup 6 0x4c647c3860b119500f601e802100460a6491d81eb01f2484c0fb93150df60d941b3804f078e057424e820b0a36302c79f8740807b00840118299247601c41e681cf04d6115a011c021262a1bfc03883cd039e09b40118e3d08ad008e01083cd04da00f4219807113ca027c10880231576538c557403d878e001c12f402383f201c4010836506ce0f3413689e5009e076c98a86fd03d60f1c65d8aa70202008c90982a111fe16648fe4023804201c41e6826d03d6073c07a842b08ad00861b38021023226ec2268071079a0e0402783c701b60f0423f848703460b2c0be8c8703b6131c01183e3015a00f41028e550f2216fc3dd93a70236014c053919e82fb013c1e3836700420464226847f08da10ec2a9824705320192010c44d06ce01c41e6804f078e073c55e8365054a00844dd846d08fe1e0c72a8023286a003c056921319dd008e1b3804f078e076c1f19290804301c40e78021053248ec22b40218042013c1b3807106ca076c1c68023067e11340f583c7039e47f41f183e10c9a16d402280f5061e239c259817c804301c44f283c7013e073c55e831f01b610cc1e081c511ba2aec0108ab680e30f3402783c704620484226829b067e0c2c03885d70532172c0da840907e6036434c823b07f6493c12b86ac847708ec1fd407183d603e490983cd024208c491d87110a363cfc1e380c7009e27340ff807103d603e4027923b24260f3409082310e22146c1e38f3f0a450a6e1e68121046207ac98a81610dfa0a649cb92132476057418c87110a2214741ae8e9d041d0a0e219891b108e21ac2e288f70272197c37787670af2470212ac43304aa4dd49e88a9e84bf02b40254255839e4e7c513425184a228cc5128a3f0cf6314a128d39f14421f445144247937646841ef872324d108ee80982511dbd076e05480c724720a0a0d1c1e7027a02bc0e081a2836b08eca04419daaa61a6a053c187014e4134404916c832b0feca61419381e600020b2c915014626720b1c60b0a5e0b8208bc195000101862428002805308c400191ff02ca000a004c07b0f5a33fa001c003078a1b4c00082ff001245fc0148f8d00c208c4151800102c6411414d828d2302431408b87a882c708c415194730f221eec16d811781c23c12014c29322fe00040018009030e183c0308029230214bc1519339022e4ab4134406180c2000208bc25d1e0a1e6484b4029853200048bf913f04aa061c307826d157900260148003022e27ec004414fa3be0a4c7d041178002061c3078001022e3c1407082991f19045e0da89a68013000c000922502420bfc55e4003800200240c3800322fe1b4c3078061957a095c78240038012000c0da80011b720184035c01500a90186192800900064d7c02c8017001a061c4b882bb0ff20c440da80610a26152403588a280c3061c192800900064d7c02c8017001a25c415d87f9062215ac0da801f022e14ac03588af00c1045e0c38009000606d40c992c9054201ae34e80b2805306d44d98000801308c48b38f0500a6002401487a10ea6053a014c3cf0012097c84b8f0522ce00042ce81628013061c8c091671e0a014c1188001208a14ec00480e12b39002611881872302411429d80011e0a00bc102878d23ce0f3c8b380531f1a0a4c862859d212e098489f80152306002435f917d090211a47f0811711110026130913f23020a4c86285a1046214ec0008f05005e08143c888630f1a1e9c2e38ea7059a0022001c0010546000c0358187230200a4131825d22fe183c782819d212d00a67828187000200a48bf86d305d500a68b38053000601ac1ca81b500024b24979824f002a00340148f8d1fc2460c0708979114e08f484b82b71252448c181810b0f8e1d1403d8163851a4312035c003036a000489f806b05323e34782825301c225e2035d13f00064fb41519167036a007c0008231041608341e7825f212e26540778f0500a2517c3d0879d0ea61eac3dd806b051e49b416e406b836a00047c6928301c201ac19182d6829f000414c8d351f19002614990c50b421efc13c91710012053c7f081172881053e0da89348007091c82282a30002061c8c0853b000644fc11891671e0a0f3c0ca82610f1a531484b4003863e091c14f82a305264eb4782818723020a4c86285a1208a14ec118809b22ce0e540008dcf005e014c0ca8bf3085a12243c68fe103b6053c06f81630336000c1fc88bd109a4d74a6f8a6e848f0a7c04d904522ce0e540008dcf05da44fc1238f05005e014c0c383cf230214ec0ca82bf17e610b43c680df01ce3f84149819b218a16840b1800314910bb61a183071fc2001c14f819b0546459c00090451e0a09240c391810a7606543c691e728be1e3c39f8b730f2a1d4c081802f07020d744a7935d0c1a45fc84b90451e0a00bc8b3809f25c60be4613953f2246263c17643079e0a061c8c091670002411429d81950f1e1cfc5b9917f002a460c15182490f1a479ca2f909702060cfc181c2fb060a0ecc89142ff830e183a176c64922f50a7e9f68187035906d618181b5053e4e1c11882ed208a036c0008f0501fa02a417f81870232460400a853b22fe09a40ca88090f22459c3dd873d113e0a8ca298b91090e11b43b242ff853e3c141769045000209b406d82fe86070a7c176904501b60004782830305fe09b2181d51f274a)) (q (ReplayFast.packedGroup 6 0x6404b804f078e1d9c0ff8290814f11cc45d801109b6340204bc0210eb211fc02d407180b60044010807108d2252a038c05b002213842268097009e0064ab98021078e073c06d91fd1a4a0db423f83c1079a1cdc3ac86c70cb603e40388411018208c4aba8105037a05d40538b5d04aa289a060c021009e0f1c0e780db1cba4c6450b8257014e2af2038c011039e008439b923f0b6a00649cb80712a4e08cc6448172812f120402dc0190036016c04b813d018e051a04bc019012e03d407b804f00420f1c3ac80c081ef013c1e385952ae903d604b805b00320044010804f039e15142a982a11eaa076c1b683571e2a03d4134873700e301c491f40f5803200841a1804f00420f1c060ce5d1371025e06080970a3a0044339409781ea3c5404b80c10a3a016c0088021039e03dc4d181190516551c5cd40f781ea025c06080210eb20064010804f078e03dc44a89b881ef016c00c9397062a0c6c112834f051503d60608019009e0a84010801106da03d435a94170c5a016c9cb846d01ee083c0078147889a0f8a07bc119235503d60608019009e0a8402d83e5001e083c07a8119004200441b69397009e0f1c0e7873706fa26e466f8b2281eb004498480c180b6013c00c957324260044010852b0182193c9348f1508a1030602d804f003255cc2959213002200841e392551e2a0db435793bb02021242038c4210d99016e00c80110042073c0a3801b878e013c0324019803601c429080f701ea0044057802106da0a4c28983710a4a1acc41b8bb500b6030414c81cf0032051e39b85b48037057400880af00420db40388525015202b455385d706a2006c65d405b804200441b684e1019e05dc35b8e4b00b6563a038c29300420044057836d00e2138406781770b6e175c0a39039089a161a038c2930532008400880af06da03d407b804f078e073c060925900e205743ab801b03f20c7411c877d008e429a0aec0210679006e00880af00420db407a80f7015202b455387570bae05bc8bb885f0e7a006a060c1770b6e1ad42eb81470c5901c614c9259003300440578021118e026c02783c7039e2b4c72e8b17070e44f4116809f27fe0a0c5ad401180e200841a180c10022005402783c708fe00641d082991c41006600883f100e200440108343067a1c3400c822103f21bfc060804f078e4c3423f85b504710066038802106860cf4008801500320c7413481f7028d030601080710686004433786711346018c1f880110ce20084038833d002a0d0c33789a30e0a0e840fb820b039e0c341b588c7063e197c02783c708661134236847f0782563c1b1829913a209442ec80c10042073c463843301b62d74305822681834e7c0e28b09097e382410d407182ba01c40108e5d01821c34008804f078e113423f8ad320b602620aec071004239740ae847f0021030606082a70021030600880c107e1057602783c72581030603880c100420262060c0710042397402783c71a1601c40108e5d009e0f1c8ed931880e30f1c027815d002211fc060807104d90306a9580c100220084591814700320c620aec015002103060088015089a073c01080c1070e10cc89e836b162e13446ee8841164612947b386fd0e0a0df4386952b0462004402783c701b609ac1368211255a4c3423f85890f061c7c14c8031106617643ec820881830f34008804f078e09b423f8071853226e2008c17d02ba0304038831f0042397425283c704da0044132417d809e057406081cf00e200841c38433227a0dac58b84d11bba2104402844d063e39742528f672a56083414684af07a24d1c518415d804201c472e831f2a5603040a384a5009e0f1c18c836306d6040472e831f2466239c26c94010c6a0a643db80630a4503060388021164501c622680710452057406080210eb20dac0e7817d047613641ef83e10a26003c1078a028477013c1e389b905320f3406c422986d6057406080710042013c1e381cf09820d0c0be89b924da0a6411441c590ea4f44230415d80421d640ae417d804210cc14e9375156505760608021009e0f1c21991cb1a1602640c0862b0532147c1248e2c8183057408c804f078e03048e5415da3fa013c0be935902b905f63bc85b109b20f7a0aec07102ba13041b184d9004210cc9ba8c0682bb046402783c71372030614c940080e301c40604147828e1232060c3c70182013c8e5802108660a641e6813184da0b0a060c021009e0f1c06084d90eb21de44dc829901ea0a4ca0091fb02b238d2060c0210eb20304226927a8183073c5ae8021009e0f1c22683df07c20a2498c95571679025604a872280e300843ac403d8bf64282011c1cf16b9008603883cd009e0f1c06d836700424c541b286fd00460a649cb83c1007a0c6408095530d8e030407c8105820a04c40a98fc71fca3f8c7ee88151e5d04c650b8401014e44ec4fb94d4820b11ec029810502a63df4206914e820b3fac2068f3081f33e1c3c5815d180a1e8a060c02100460a649cb93150dfa00f418c835d03d603e406392130b3207fc1e383672aa60f34027836502020a441f1852105ee04141e883c10d8e0bec91d828d00e20e0421981cf01b6030405381310f162b1c2ea415d9e4e103474a413180e61d443aa87d30fee0cd408d8c61026200ac03d81f306a645bc602916a823700c41d240a7942e) (q (ReplayFast.packedGroup 6 0x1840e78873004100a63698299005100861d181871f420a643de400d8da6061c00680210092419c060c0c101910036006802185320684010818712e2049c3ad86d3002a010c83480030f7a035425380cb20c1035692c83db09c1032e00a81870e86126c40186e8801b1b4c006840d01930f2c00140c7a0d23acc7df80c3204d030636985410746061c0069253081a030431180e3238503060c38049007e03540d6403f807e012601486d2807f1b4c1e586d3078a0a7a014c00d0052061c0cc821d081a000a014c0290b2e125201dc295150a2262014c0290092061c4a78597007e3974906915a8053165c964400d9d1a00a40068f450a8200ec5e78794807700a40068f450a82045a006c0c11d1a00347d3803b00520e8c11880310a6600040c380f320f23d6412e8f810d5611fc6028faa818300040068fa7030e032412b8e8c801b00347ac80c11d1a098c01d8001047a2792006c0290182093c79a80151f562204006803b175224a47ba82fb0c823382060c0151f56030479a8f8100523a3400082530306032a060cc1500523e04746803100763d64120805119b600a400a8fab1d1a00c428b403b81823cd401d80290746061c355403b8076031c06d8f8102a63a3206dc02904c609747468fa700021c047ac403b818e00a474681531f020cfc17d847f1f5600ec7ba8ba91eb207d47d383c51f2e1c3c3f791e7122608f4000403b80523eac74681531f020cfc17d803b17e20eca065c3c51f2d0326000863101e62af2063cf451b5e00a2060c18700520e8c0a440299f1a12147c68f3509063e340608029018e3d1474683cb1f4e0ef47cb80c9030e14147d480011eb2058c1468f6081933eac7d385311f021dd461c40c79f1a0f2c7d380c700c23cd2063c0290182081c3c7873f0a6a15e40638f971b12061c0c940c7877a3e32060c02d1d1902b62ee87ae814f1614606858310b621743fa8797074a081c8074097a0323b8c88988c921f501ce2cb826a80e30ef4956832480c743f463a908480b7082c106821901dd012e15a826880733d14833840f20c5004e0038011002600e414c8eb28073001c00880219b5e006e021800280270374009801b0042120400393a50022013c25883c5000e00e2010c011015e02b4a9f401b8042004c00c8011000e000406e80a9003600540038003009e073c1e2895f0096092483387bd19961422025c0072512000c152804b1a3a015e6d787bc8097001c06d90632b3e465a00dc0130032001c06e804b095600540038003009e0f0c29c80db0035012e01083430042004c00c8007274a0374001804f039e49cc92481eb0d8218744af8f3f1caa1ef2010c0210032001c06e8003009e012c83384810a11012e00380dd0462011672a80028043004c02382310032001c06e8003009e036c010928900370f1400d804502a63efcacf8fe8808b001c06d8073245a1d547df90690fee1c3a010c0150027001c02780dd0006004c0008019280e481c72a401985320042009c019039e004c55e800701ba000c008804f0002092414c8f1b1f7e1ef4833895f002a142492c90691a3a126c38790610fde20643744019839e004c55e800701ba000c0188011015e013c00082490532001c00181cf1e361ef4833895f002a14e4284925908ea126c1bc90611c66409c08893330749004e06e8011015e02b4009812f0032163c01080072946032a010c12f009e001c0e7838709022b1200cc12f13e9004e06e8011000e006402383cf002649cc17e858125ad004e08c8007008e4e940008011015202bc027847f05320a4c19e81d1076e12c4134830d00c6004c16c40198022006400a89f48033004400c829923e9006600c8007009e03749448011000208c400180a90362006c0a98ff51fde008420483e30e6601148c94021839e0e1a00dc0070006036ca0191488033001c02780dd251208c4001803101b62fd4039401181fa001e1e680190e0a0044010801b014e01c4025805b000e015a038c01b00321c3437e80110c4e029c080805b814e016c03880190e1a004401083c70686397404b8401246e026487490d921c2124438787ef10322d7c37440a7809600843ac805b117602bc0108e5d009e0f1c0ac931880b7006c0fb80710416029c02d80af027a4e5c06380c9026a2a1a02dc05b014f006438286fd009604641be801b0466083432a83130c3e268ca27405b80360a6400d80190e0a0044010841a80af04dc08a869a8097006c00c870d0dfa0044313401b803200841d080110042006c00c80a70c96016c0b081cf157a197c46386750866397404f811d23d2314c4418a4b10922b3a00dc07100321c3438286fd0042013c1e380af027a22ec9cb95730542031c06483611c5e006c0cf804b150e119402b40a78042013c1e385570866073c1a18a031c5901c60108433014e0f34098829900e1029e00c86530e1a1bf400880210eb20d0c313838f0741025e010801106d901c60388021009e11b43ac8e5d078e11a44dc407188da00843ac83cd2426006438286fd002209ac1be876700e20c4c234846f03461a6a038c6530d0d016e1a192ab0741006602d847f002200840e787370031015e72e91ca803300649cb809700ae0c64038813d0e16008402783c71646472a02bc071027a1c2c04b801924264e5c0f3805b06c2015c18d80a7079a) (ReplayFast.packedGroup 6 0x61c01081b502420dec23f86690086172c6d7870f07fe1fbc78d810310320f0406184e100b611a4096849b16f60cfc99c86e9006a0bec1d990288043006414c802101f62af40c38043078205a207dc3c10da5008600c80130256016c07d824b0526008202dc24b030e112c02d86a48257023c1b380fc81b3053c044808701f2016c27087290861030e149808f06ce0086163801ba67200a200cc01300320084021801b09820f3c21991e10096292455d8367052e2b0200dc019003600840a382990086004c061927f23ae0bec23f8e5502e1030e0c381d7077608143c691e71caa3b6c879907b0722345a02dc14f011203e430980288043010c1e280190036051c14c80ef030e00546eb83bb040a1e543fa878d23ce38fc19f82fb02e232f4767401b8032051c14c829301b603bc0c3901d1d5240247dd85a1003615e400a901f0042403c02d8ffd197a137c805405b802a407c011c3c5201e061c80e85371d52404438780c30fde402c8f3807d122618e44b94021830e03e41e481bb0001006e14c81471f76006400980db01de010c754900f030e407480d852f11361fbc3f891e70e7e11fc80f80c3201638647fe8021101a528468b93b300020e2c1c6835d05f617fc15182f28033004c14c8019003611fc80f401b828e0a6400c8fbb1d52061c80e829301b603bc00d81210046053c80780c31c32402a011c121010e0a1c18584ed0716032200dc299030e006480e85371d52051c7dd802d052640242d0801301de006c7fe805b00ee11a480b8023021a18fc1df85c32021016e14c801901de004c1499009028e3eec00d814f08d2008e80783931ffa061c80e85370b4207cc80b863f00461e242b189d28047403c5e78ea8803715e40c3901d0b42130418f821126be32f49ad825b0546402c17d87a507661f843e387c310421eac3df827904ee404c9b680771aea1ba425390168033010c14c8147002611fc07781871bae4b2c11b812b0f1a040c4e48daf0b963f1c87b8cbd26b625d486840138686004c011801900860a640c38367003615a40da85cb0812036200dc04300a9004e00c80430526061c1a1801b00aa0f3408280128037010c99c8ded12be49b400f4007800e006a008c01100b5009e003802682bb00441234155800e05920a7c0070a01039600380e48227001c089414980220ab20a3c00716d504f60088616826f001c1014107800e041a09ac007065d04c600386ba825f00444ac412d800e0aaa087c007021d049e0038644824b001c20b411f800e2baa08ec007136d0466003886e822f001c8b0411580224c32088c00712a504160038db88203001c8ec40fd800e456207cc007089103de00887fc81eb001c4d940f3800e2bf2077c00716d103760088c9681b7001c70640d5800e50b2068c011154d02ce00380b2819b001c45540cb800e229a064c00703d902fe003899a815f001c4d540a9800e2672049c0071349013e00389568097001c4bc4047800e262a01ec007134d00e600389688053001c22940198032008e1ae83428033001c00a804316d2061c00c828513760db4936838d003e4c140658b6e803f001c08f4019800e0a4c5b48285267200540c391a106da08ac09082c10ad1004e00382128023007c003c00701fa02bc0148093252e02a401e804f02320044338866f00321b5402581f914260552008c0930052008c0279297008e04640088187002611fc092801906da0a4c0d283b70d69008e01c802281530cf40274039809e024c08c865f063e004c0e78039015211044ee929703b213445138a350e5e086c52140a9813e013c04981190cbe011c18f8013000e073c05f84411df60ea40548a8e817f1c9c0ef804f0126046432f831f09a2086c00981cf08822d42054c727093100e60278093008e004401c83a9039e004c51681190cbe0c7c05f8727093211045d34093809e024c1a14099a01e093476d404f809e024e0098007039e49240668518809f00640498011009e001c06e80c901a23654054829304ce0262068c0dd009e001c2e740c981ba013c003826d0b9e0f1400381b10051024e00981cf038d00d632c8034811f024c14c80c90e62061c1d6836b0192073c5b4859726be035404780d081ab1cc40c38e1281a3165c0e78325046a0f244c0800c811f061c398836b0192073c5b4859726be01541e4800d2416023a064c0c901271b7c04940c981a20324254829900aa5002068c36b039e03245b4818726361cc49828367053222e4a948a91061607b412140c980860322065c18726360faa064c367030e073c398930506d62da498d84e9043d024e35083670686073c00f818706d62da414980c9064a11240498731039e007c0c3855120ee19bc3fe827f07e10326398818701961b2c06484e88197073c00f81870125032600a93048183165c1db952880c3061ca11403f9f9a39cc86a4039800e092a014c0d10025008680e83ff201d006e5b08b4d087a26aa006c1870052003400d80390da6030400dc00d004200fc00d84090052344c72a403f8002061c07f91b5054a092478e40218036003401481870a12419a006c6d301920004010800d04923952006c3a3007e00340c381cf1d3e21cc174403f804203043694021801a00a40c380ff039e3efc03083a3004200fc0248001029e04b2024c1870541008600680291f7e)))) (q (q (ReplayFast.packedGroup 6 0x21dc02d85711685016e0548b3b167e2cdc250880724ea0dac53381d50146132c9a9404182f610cc59e80a900822bc407a8023011e004c1e0859716862cdc77a8af900be0f445938b3b266a0a6402d952880832cf4020802927562c9c0af80c08083041c0bd80db01de31940208b3d09a210cc04d80a9011e2d0c04f891b108649d400185032a5206a450582cf156502d61b58b42813b02a421e8447017100660548a6701d6055c00c80a9017a02d200cca671416231c59f80c3018e06ac04e8018818f02a4223943f013d030e59f872b01d602a2060cb3f0e560ac405440bb97f22c6a04ec0a9035e211c3b08b3f0e56111c5058919013a2cfc054844701d9027605480bd166e03f42a68b2280332cfc39580a9088e282c57880f501761dec0a584f900322132004c4d32532210c43b927510821f5c42684470e420dcca15941302be4c5c34f924d013a1b0c320813b0032002420540b9967e02d60098b3681630f6c08a400981720022055c9d9012502562da8094814f061c0c240a5830e03da04bc19b028d02260c38e24810f061c23b4085a77201fe0c38a7280d7061c0cc4063830e4c6a02bc187129d012e2208138808f0b4c0f44045999e1b4a01ac1870dad00860118035030e4cec92881b900420a845d48d19244e06e468c8e5d02d6045a010c023006a4ce40108023006a4cec06981b924a210cc06d8e191a3238b201ac02326722b6416f80fd15822aec1ae87b1123621043eb9413156100961e6800c8047011401a8023004a05641b38ac0808b008c3d888e4806b008c0ac835d156100960128023013e27943128aba804b012c011c15906ca0d9c1ae8105013e17fc01282c5017e02bc01c80cb019a013c86e84c903a61c7426988f1108a2104213818b064e1f5c01186610cc604a405a94130cf20b9413987c8804b056404f835d06ce0d9452b8aef11d6011c57d89f302822bca011c69f06ee1f5c1fa82a9016900866d8800c8027112c009401f95622b04524853d1575006e2ff85c5005218540718579049500661bb80bb07f1004e0c380d70da500165b884430221000e00f80130032006c0018191032e0a640558004803f07240014019879a000c00986d30b2e0722009c01b002603f4001801906d62dea00cc0030526006c00981a1030e0064130801f01ea4ce44ca804301c9007e1e680198526006c009801f003200d4014401980060dac05580b10526006c00981910342066c0c380190d3a03d44dd9339121e03942a8854a803f000c05582930036004c0d0818701ea4ce428c8029008655d4258926d23ee146c10c801e80370d94001401986ca02c4068833c802700640098043000606440d08197030e0a6411c8365067a04dc1a140198086000c0d082008027010c00181a1030e0f340fd400584d2061c07f844b03a2046419e40038006004c118814705320a4c06d8187000a00542cb826100860eec3a18019040a1e3439d83cd078a000428c841500c60ffc8758c7520f5006600a8187203a40247dd901f1ffa168401140058006004c11881470532061c00285ff011e03fc98d83c1003203e40a780d9011212f40d28096803317fc1dd8c0d014e157c64740058086000c00982310532061c00c808505460a4c99c82990026000c0a38231013600141ff8029000100162c283bb1aa2403c8588edb1f8e43cc10285a10f1a1e9c13c8005010201fc47d842d02a2052c28c84588033000c00982310532061c042801900061714538803d052e2d7200cc0190532000c009809b04d208445b280af088a2d9457d8a75015e02ec2f082af03aa029200cc367067a0a640098003028e09a41b38231030e0bec1db830d003200840b8801b0109008636f83f123b607ea00dc3ff081200048ed86350acd006611c86df02e200641f9808480333954809400380060d9c04782930532004c021801901ea0d9c0e8401984c20d9c118818701ea4ce420891f7079a146402287bc80070a64009800300320d7402182930136061c012801b04d2084419b809f086600a45288ed709aa4ce43ae811280370f3c2ba88ed13f5000e00982930532051c021801906ba15e419b8187004a0c7c010809f161e135408e81270006006c089402181b60cdc1788187004a08c400a8187079a395408e80c720cd007e33f8c3724d900660218013028e0a6414980db030e0db400c80cf003e008498d835b02b6070499d818701fe10cc2ff809b063e043c27e8b451656299a010c02104d100d699c80f4803f1ad400a859704c2007c2338490803f145474c80f480330db400c800f00260a6414980db01de007c2708057117200d4134405786a2354c091852105a24ce42c3403584c203d48fb8cd0803f0db41a88019001e010c14980db01de061c02b803501ea4ce48fb801e806b061c6a9830505a24ce401a405780260a6406040358a3200a407284b10a4249ec17a86b480430984a6c80f4803300641ae80b3010e004c14c8293019213b4618830b057222e407a40198166004c1b6838b066e30c4276401380860064095801300320a64149802106ba00540c38055079a257c0828569267249b407483cd24da14643de40218026006414c8293030e00d41639339079a257c0bf926d00420ba412487bd241e330c94a403580d6004a010cabd0f9e015c00140138032004c0a382990526) (q (ReplayFast.packedGroup 6 0x3c0068003030e4802007c0050006061c007801300ca027c346847f0739004e1e3800c801f003c00680050006005c0c385ff00260f241fd82bd222e094c07081308027000c0c383cd0329003e0018005030e00341e385a8801b00140018017030e003402b802307dd0036009800d000a000c00b8187026a272a002c013000a47f40018048800b0074007955f0032001432e4019802e0d0c00c401d8032005c964943523fe04b43694019800e006400b83250212007401083cd0cb900860038019002e0c94084801d026a009200ec017010e397200cc019000e0c9400b8109030e000c04380412632285c12b80448033001c1e68003030e4822003c3cb137900161e680868007000c0218325003200740f28013000a15ac0478017030e00541e6800d026a0d7402b82991b62027c092800704561d0c9668333013201340368a091d72283a00ec005008600640c383cd0b9d001600c801d002e008c1e6800d00ae001200ec043002e00640c3804100260f3400692f3003a09246d8401da0620ffc81e40198026018c00b801d004600d40218325003222542f8808f002e061c14991fb029a070402c851b004e49b47c14019803a010c1928019002e008c1118225053201840318017004617c4047818702c20a4c8fd897f0042009e09e81a119160d2200cc017003a0064011401d80860c940c385ff002601c400e804121b2439c87290db0a72046c3f8873f0986362200ec6d30866026c00b81e501de00744ad80870e362dc401d8111004e22d402e401d802e0dba00cc0351cb9005e00c95290532005a00cc003002f005c00e801904ba0a34928401d802e165c01a80851646010400e805b002e0a8c11881870bfe472c00991fd037e00ac8a28f7b01c21ea2015c187003a165c2548041005608c42ff8e5900620f0401b8f7d1b122ccc42d40378062061c2cb8e59005608c42ff840d01c253548a7401d8032016c00b8187002600748fe925104ba4c6400b8013003a47f492882190b2e00d4591401d830e016c29140198026006402d80170be2061c1f682a105020f8c2914019aa520c7c02d8037030e165c643801700fe1c6c04482a3095210cc01582310bfe0a8413e801323fa16a47478f4d1192081c76587910f1e4dd43dd873f05b613ec2c180df01ce020c2ae855b0fd21f8c405841d16fe116c5d6401789520f1c0098019003a017c106801700aa11b423f815c80bf47f4024401d8032165c1d38061095217b400e87b68033061c00c8522802f00642548187002e0f1c291401d8e62061c0588300802f12a41e380170e36007400983d10032027402f40178032016c02f81e50b2e01cca94801d00c612a4009895b2abe005c5488091001e018404a864301921ddc106859712b6029406e9254803b12a4009952900e6165c030806307021cd41b3931d24ca021c0e681b72abe005c00e8a910b264aec17d83c12aa60f1c2cb8019005608c40c385ff1c3a017c795806709f6216c42e87f50faa0e9419a88310f15019e3dc868d1dd207bc87f40198b2e029c00c8067063e165c05384a908664e7c2ff84fc80cf165c053808d00f61304254843300cd02362cb80a71cd6256c38d808d00260f4404ecf6701e644f42f38a3080f7165c02d8e6b074e54a403d808d013a00ac0c381a703ca301426a81c31f6610348df409d88fe2bfc2a9801302b9023602d952903fe061c032847f030e165c148407b878212a2033c5ff00324dd427e405f830e4c62015c4a9078e00ac0018597030e017c053814900c6004c01585d9032a47f415080550d3206744dd924680bf12a42cb818700be3dc488b840d0489017e001802b8b2e08c40c3801300be0fec8fe80670136103c03d90e5011a00aa03dc05f00ce10342548597078e43cc78580a701c203ca015c40f01363bf485f8a1722be457401580e103e601ec245896506a60434200408d942e11c48af40678b2e54a403382991f09019e0f280130b2e017c1fd91fd2a52082c0c38067057a3e44748813f1ee2052405385391ec60db427080cf160e0d1424d95531f5a046c7db863f0fde1e9c40c892704f5019e04680b280bf54a42cb818700be0a647da405f8b2e061c88b8f2322c603842cb8187222e029c079405b878e12a2020c05b1df201041e38ef280b7010477981870866010c20340418082061c77f40418746010414c8ead1b5e3bca020c5bd1f0d006e03384c10152017c53381d5008210540c38019167e177c21f80bd00b6136459e8b430e5613dc65680eb108e0ea4435801a80cf017c53380a90146010420a801900b6061c59f843f017a2cf4014872b128213448da8af1045e13c42e283d101fa182c5a181790e9a0604097405f813e017c02084150032136c02d405f8152006459f8041087e282c59e943f108a209c0fe83d1082a016c0b6805f0971010600c8b3f0152111459e8b37013e006459f80a914160cb4a1f8ab3108e1d84435804116361534578818d1c360552020c2fb067a2fe200cc019016a02a45058b3d01aa027c00c817b0bfe07940338b3880332cf404f872714ce282c0c380a90026027459b800d287e211442088470032028c413882f0ec201a49cc8ab30b2e39ac1d380411686236c3128b2700be0d1c1e891fd1dea494415082ef043202ea02fc455281a2ce202dc0a9167e2cec59b84a1100e) (ReplayFast.packedGroup 5 0x2d1c9e2933927561534108826f165e131458f400d801a003a01bc00f0126005400d894d0fd21d8c00289a9001b024c00680a306d629ba007c02b001d00c600a809315760b4c018818700020d9c0064031812600540028abb00361cb41698a0f00d200c201ac003000100c60ee83890fce4c7c078400380061b12017c003157900b600183168057000c05540298006047a013c00323e1009600180fc8043000c538401f80062cc200ec00315ed0066001803c802f000c508401580062d72009c00316c9003e0c38000801b000c5b085c516b9002e0018101003d001e00180f4800b000c08e40019dce001c2428005001a010c006901d005e002c0da9117078e0ef400080e321fa1f6421b8e40801b000c80e800b222e003422783c1005243f420a834a801b025c003400b800e002c00680971be5003600383c909160efc0008479222a101411f8f7301f2022c10b400b800e001414c83c909163dcc00084052229001e003800b08d64442005cee7001a003c0359117077a43f41ca8505210a158402881f10906446c29891ff04623f340168d7b021a18fc1af849300261b7439c800b042a17943a588571002208c3898d891b561ba434586a309ad004e006800f0906446c31f8ee71f9a004c0a8814b00d6445c1de90fd0a0a4214028853123fe08c40168d7b00ee00543a5885700de1c4c6c4868b002e01e40408f73051e42d200bc0b70ac201440f8840b036621a43da86191b160ec413a929c802b18fc298873b103201f442c86e90b360f5c20a849b07ce4412009cee7001a003c0359117077a43f41ca8505210a01440f88483223614c48ff82311f9a00b4613874b0e76479c40c8859288a345c20a82fb00260e6c03b8015222218fc374807d07b2117c88240159dce0ef487e8395001a003c035911723fe08c4282908503e201447e6802d184e1d2c8f38d1705f6004c1cd873b288a050ca508859018a120c88d853120f2177c08192d50d12115481c8497007e20a4138814480270434085911120724352007d01d079606d40eb91171f9a3b9c0168207078e1e343ca878f00021cec3a9873f1b56072a006c0031dce439c006800f04b2090488b81892109003e00690e7000a003c1e59116801f3f347738153005a0ef487e8c270eaa21740c78483223500367e68ee721ce054c80e800f222e1c2446190fd077a3b9c00690f4801f3b9c7e68153002a446ca0f8053078a43f2006c7950fea226a003c00521ea36bc80e4005800a000c87a83c1079a18a420a8028800b0a642274003800a000c0c3800d000e1f6a006c6d3078e00140018017030e148c0118035001a005c1a1400d800a))) (q (ReplayFast.packedGroup 4 0xcb40018046801f007c0088005001a21ec00d82d510720c7c007401f803e0084592802786ce003400b8010804300340089299003e23e442687eb108621dc93a88410546078c3958005140e027c1b4801b06ba2c6434f85c106ca298c01093172856493433c86770f5d007e0068011003e005a00ec01d29c5007e00680112532210c43b9275108a1f3442081e3003e027c002800d0cfa538c4608365002200141ae8a510546003476b802106ce3212010c7d70e564c5c34f94132856116c92685c1256e1904056401f84220034008929910820a8c002809f0cfa00749e2835d001a00443958a09141a177c22d83671429007633e83752532210c43b884510fe1f3498f88410e560cac91a92ed26460b8ca698641021615f4a50879f10ce1f1433582e702ce50aa00cd41325d6042c98b80330011005e693801a802b178430d93a9112d004e0078b2280230014006801100360d9c009801906ba0d9400f8af90041004600b800d0e5e00640f184f902662134017939f0fd61cbc1c08019063e009c01682c900390036006802b001a0d94537801501260acc1ae8b2e801b44f4006400f80220864132400d801e29bc006801501260d7459782b300570d9c5b0400f86ca00360188015000a024c00d802b0e5a253401b8af5001a07840d581af017a) (q (ReplayFast.packedGroup 3 0x29d2001c00100060d9c57d40018022061c001800b00460002005c09f000600340f18011000a0d94005943f1082210c3eb9275001e0b3447588ef14ae134c1ae801915dd003e008818700031714000400b80160d9435c8003002200344f98029076a4a6442092790029002e35c8003030e0cdc00580290069002e002800d287e211c435800f099e002a007ce1b0021002e0018011000a003400e8aec8007000c004836506ce1352004c00d003615dc0084003801a004400b835d004e003c00189e506ca2b0455888dd11c200340089299108649d40f1800b1492028497581290011000e04f8027001a004494c884710d6) (ReplayFast.packedGroup 2 0x1a00040038005013e000c004801a800f002c18f8003004a004c003400b8016000e1b3836506ba00040578011001a00e40ec800280170014006939f0035002603a804e800702fc34f804a800300241b38011000600341b280011282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35648 : (runProg 6 (evenMask 217) (s35648,get4 s35648 0) p35648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7178,(R u1 Z3 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4963 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1937 38),(R Z5995 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2860,Z6579,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R Z7316 u88 88),(R u1 Z211 1)⟩,⟨(R u86 Z1053 86),(R Z5144 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6100,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3037 63),(R Z6714 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4378 u26 26) u90 90),(R Z7539 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1364,Z5440,Z1364,Z1364⟩,⟨(R u49 Z2514 49),Z6230,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z6828 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z682,Z4776,Z7752,Z682⟩,⟨Z1606,Z5699,Z1606,Z1606⟩,⟨Z2665,(R Z6396 u88 88),Z2665,Z2665⟩,⟨Z3460,Z6975,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7217,(R u65 Z30 65)⟩,⟨Z952,(R (R Z5006 u76 76) u107 107),Z952,Z952⟩,⟨Z2006,(R Z6022 u68 68),Z2006,Z2006⟩,⟨Z2888,Z6616,Z2888,Z2888⟩⟩,⟨⟨Z258,(R (R Z3918 u26 26) u90 90),Z7368,Z258⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z5208 u26 26) u90 90),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2314,Z6142,Z2314,Z2314⟩,⟨(R u63 Z3137 63),(R Z6745 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4472,Z7588,(R u65 Z450 65)⟩,⟨Z1399,(R (R Z5518 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u113 Z2534 113),Z6282,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z6879 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4820 u26 26) u90 90) u107 107),Z7799,(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6454,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,Z7014,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7248,(R u65 Z67 65)⟩,⟨Z978,(R (R Z5053 u76 76) u112 112),Z978,Z978⟩,⟨(R u38 Z2044 38),Z6044,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2921 49),Z6643,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4067 u26 26) u76 76) u90 90),Z7432,(R u15 Z317 15)⟩,⟨Z1181,(R (R Z5234 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2348,Z6172,Z2348,Z2348⟩,⟨Z3198,(R Z6767 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),Z4648,Z7648,(R u15 Z519 15)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R Z5540 u26 26) u90 90) u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2551 49),Z6342,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,Z6907,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4890 u107 107) u112 112),Z7852,(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5869 u112 112) u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2764,Z6491,Z2764,Z2764⟩,⟨Z3555,Z7050,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,Z7272,(R u65 Z130 65)⟩,⟨Z1005,(R Z5100 u124 124),Z1005,Z1005⟩,⟨(R u106 Z2115 106),Z6072,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2966,Z6691,Z2966,Z2966⟩⟩,⟨⟨Z365,(R (R Z4199 u26 26) u90 90),(R Z7506 u88 88),Z365⟩,⟨Z1254,(R Z5307 u112 112),Z1254,Z1254⟩,⟨(R (R Z2398 u102 102) u112 112),Z6202,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u94 Z3223 94),(R (R Z6799 u68 68) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4748 u76 76),Z7683,(R u15 Z622 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2598 49),(R Z6372 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z6939,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),(R Z4920 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z5962 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6556,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,Z7130,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R Z7188 u88 88),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4967 u26 26) u76 76) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1941 38),(R Z6002 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2871,Z6590,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z225 65),Z3868,Z7331,(R u65 Z225 65)⟩,⟨Z1065,(R Z5168 u112 112),Z1065,Z1065⟩,⟨(R u106 Z2179 106),Z6108,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3073,(R Z6721 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4400 u26 26) u90 90) u107 107),(R Z7548 u88 88),(R u1 Z411 1)⟩,⟨Z1371,(R Z5462 u124 124),Z1371,Z1371⟩,⟨(R u49 Z2518 49),(R Z6240 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z6844 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z693,Z4783,Z7763,Z693⟩,⟨Z1631,(R Z5730 u124 124),Z1631,Z1631⟩,⟨(R Z2673 u36 36),Z6402,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3465,Z6992,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z7221,Z35⟩,⟨Z965,(R (R Z5010 u76 76) u124 124),Z965,Z965⟩,⟨Z2024,(R Z6027 u68 68),Z2024,Z2024⟩,⟨Z2899,Z6622,Z2899,Z2899⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z3994 u26 26) u90 90),Z7380,(R u86 Z276 86)⟩,⟨Z1133,(R Z5218 u112 112),Z1133,Z1133⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R (R Z6750 u68 68) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,Z4512,Z7596,Z460⟩,⟨Z1403,(R (R Z5524 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u113 Z2538 113),Z6291,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),Z6884,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4824 u26 26) u90 90) u124 124),Z7813,(R u15 Z731 15)⟩,⟨Z1765,(R Z5828 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6460,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3519,Z7020,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7253,(R u65 Z71 65)⟩,⟨Z982,(R (R Z5059 u26 26) u90 90),Z982,Z982⟩,⟨(R Z2055 u36 36),Z6050,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2932 49),Z6650,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4098 u76 76) u107 107),Z7451,(R u79 Z331 79)⟩,⟨Z1190,Z5247,Z1190,Z1190⟩,⟨(R u38 Z2356 38),(R Z6179 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3208,(R Z6775 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4684 u107 107),Z7653,(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5563 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2571 113),(R Z6350 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3328,Z6913,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4899 u112 112) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1856 100),Z5886,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2781,Z6536,Z2781,Z2781⟩,⟨Z3561,(R Z7088 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z158,Z3826,Z7277,Z158⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5107 u26 26) u90 90),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6079,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6699,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z372,Z4242,(R Z7511 u88 88),Z372⟩,⟨Z1273,Z5311,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6208,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6805 u68 68) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4754 u26 26) u90 90),Z7737,(R u79 Z645 79)⟩,⟨(R u94 Z1542 94),(R Z5604 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2623 113),(R Z6376 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R Z6949 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z787 79),(R Z4926 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1925 38),(R Z5968 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2829,Z6562,Z2829,Z2829⟩,⟨Z3618,Z7138,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7206 u88 88),(R u65 Z21 65)⟩,⟨Z917,(R (R (R Z4976 u26 26) u76 76) u90 90),Z917,Z917⟩,⟨(R u38 Z1945 38),(R Z6007 u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2877,Z6596,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z233 65),Z3878,Z7340,(R u65 Z233 65)⟩,⟨(R u86 Z1109 86),(R Z5183 u112 112),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u106 Z2187 106),Z6120,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3094 u44 44),(R Z6728 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4410 u26 26) u90 90),(R Z7555 u88 88),(R u1 Z426 1)⟩,⟨Z1381,(R Z5503 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2525 113),Z6254,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z6856 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4807 u107 107),Z7768,(R u94 Z705 94)⟩,⟨Z1659,(R Z5740 u107 107),Z1659,Z1659⟩,⟨(R u100 Z2685 100),Z6414,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3491,Z6998,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7228,(R u1 Z39 1)⟩,⟨Z970,(R (R Z5034 u76 76) u124 124),Z970,Z970⟩,⟨Z2029,Z6032,Z2029,Z2029⟩,⟨(R Z2908 u88 88),Z6627,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u86 Z290 86),Z4017,(R Z7401 u88 88),(R u86 Z290 86)⟩,⟨Z1155,(R (R Z5223 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2338,Z6159,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z6756 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4542,Z7617,(R (R Z484 u26 26) u42 42)⟩,⟨Z1413,(R (R Z5529 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u49 Z2543 49),Z6311,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z6892,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4851,Z7821,(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),(R (R Z5853 u107 107) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6472,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,Z7032,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7259,(R u1 Z91 1)⟩,⟨Z986,Z5070,Z986,Z986⟩,⟨(R u100 Z2075 100),Z6056,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2947 113),Z6660,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4148,(R Z7491 u88 88),(R u79 Z341 79)⟩,⟨Z1200,Z5265,Z1200,Z1200⟩,⟨(R u38 Z2363 38),Z6186,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3213 94),(R Z6786 u68 68),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z576,(R Z4733 u76 76),Z7660,Z576⟩,⟨(R u94 Z1479 94),(R (R (R Z5574 u26 26) u90 90) u107 107),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2575 113),(R Z6361 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3355,(R Z6918 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z758,(R Z4906 u76 76),Z758,Z758⟩,⟨Z1871,Z5918,Z1871,Z1871⟩,⟨(R u86 Z2792 86),Z6542,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3579,Z7108,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3832,Z7288,(R Z165 u36 36)⟩,⟨Z1037,(R (R Z5112 u26 26) u90 90),Z1037,Z1037⟩,⟨(R u106 Z2167 106),Z6090,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3008 106),Z6704,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z378,(R (R Z4316 u26 26) u90 90),(R Z7527 u88 88),Z378⟩,⟨(R Z1282 u90 90),(R (R Z5420 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2475 u44 44),Z6218,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3239 63),(R Z6817 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4765,Z7741,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5639 u107 107) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6386 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,(R Z6956 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1929 38),(R (R Z5976 u68 68) u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2841 127),Z6567,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,Z7150,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7211 u88 88),(R u65 Z25 65)⟩,⟨Z948,(R Z4988 u76 76),Z948,Z948⟩,⟨Z1990,(R Z6016 u68 68),Z1990,Z1990⟩,⟨Z2883,Z6602,Z2883,Z2883⟩⟩,⟨⟨Z244,Z3882,Z7358,Z244⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z5188 u112 112) u124 124),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R Z2214 u44 44),Z6131,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R (R Z6734 u68 68) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4415 u26 26) u90 90) u124 124),(R Z7565 u88 88),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5509 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u113 Z2529 113),Z6268,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z6865 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4813 u26 26) u90 90),Z7779,(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5746,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u124 124),Z6438,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3498,Z7007,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7234,(R u1 Z43 1)⟩,⟨Z974,(R Z5048 u76 76),Z974,Z974⟩,⟨(R u38 Z2034 38),Z6038,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2912,Z6638,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z4038,Z7424,(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),(R (R Z5230 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,Z6164,Z2343,Z2343⟩,⟨Z3177,(R Z6761 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4628 u107 107),Z7632,Z512⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5536 u26 26) u90 90) u107 107),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2547 49),Z6327,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z4857 u124 124),Z7830,(R u79 Z744 79)⟩,⟨(R Z1817 u107 107),(R Z5863 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2745 113),Z6486,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3546,Z7036,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7266,(R u65 Z126 65)⟩,⟨Z990,Z5089,Z990,Z990⟩,⟨(R Z2104 u42 42),Z6067,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),Z6668,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4188,(R Z7502 u88 88),Z349⟩,⟨(R Z1204 u22 22),Z5289,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u106 Z2380 106),Z6196,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3219 94),(R (R Z6794 u68 68) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4740 u76 76),Z7670,(R Z590 u44 44)⟩,⟨(R u94 Z1483 94),(R (R Z5578 u26 26) u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2594,(R Z6367 u88 88),Z2594,Z2594⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z762 15),(R Z4916 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R Z5955 u68 68),Z1886,Z1886⟩,⟨Z2806,Z6547,Z2806,Z2806⟩,⟨Z3591,Z7115,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R Z7308 u88 88),(R u1 Z199 1)⟩,⟨(R Z1046 u22 22),(R Z5125 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2171 106),Z6095,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3023 63),Z6710,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4371 u26 26) u90 90),(R Z7532 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1287,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1287,Z1287⟩,⟨(R Z2479 u44 44),Z6223,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3247 63),(R Z6822 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R (R Z4770 u26 26) u90 90),Z7747,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5657 u107 107),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z6391 u88 88),Z2647,Z2647⟩,⟨Z3452,Z6970,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4955 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),(R Z5990 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2850 127),Z6574,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,Z7171,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,Z7181,(R u1 Z5 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4964 u76 76) u124 124),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1938 38),(R Z5996 u68 68),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2866,Z6580,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z212 1),Z3863,(R Z7317 u88 88),(R u1 Z212 1)⟩,⟨(R u86 Z1057 86),Z5145,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6102,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6715 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R Z4380 u26 26) u90 90),(R Z7542 u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1366,(R Z5458 u107 107),Z1366,Z1366⟩,⟨(R u49 Z2515 49),Z6231,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6840 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z684,(R Z4780 u112 112),Z7753,Z684⟩,⟨(R Z1627 u30 30),(R Z5726 u107 107),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2670 u36 36),(R Z6398 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3462,Z6978,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7218,(R u65 Z31 65)⟩,⟨Z960,(R Z5007 u76 76),Z960,Z960⟩,⟨Z2007,(R Z6023 u68 68),Z2007,Z2007⟩,⟨Z2891,Z6618,Z2891,Z2891⟩⟩,⟨⟨(R u38 Z262 38),(R Z3974 u76 76),Z7370,(R u38 Z262 38)⟩,⟨Z1129,Z5209,Z1129,Z1129⟩,⟨Z2318,Z6143,Z2318,Z2318⟩,⟨(R u63 Z3138 63),(R Z6746 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4492 u107 107),Z7590,(R u65 Z452 65)⟩,⟨Z1400,(R (R (R Z5519 u26 26) u90 90) u124 124),Z1400,Z1400⟩,⟨(R u113 Z2535 113),Z6284,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z6881 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z719,(R (R Z4821 u26 26) u90 90),Z7800,Z719⟩,⟨Z1712,(R Z5752 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2713 49),Z6455,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3506,Z7015,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7249,(R u65 Z68 65)⟩,⟨Z979,(R (R Z5054 u76 76) u124 124),Z979,Z979⟩,⟨(R u38 Z2045 38),(R Z6046 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2927 49),Z6644,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7433,(R u15 Z318 15)⟩,⟨Z1187,Z5236,Z1187,Z1187⟩,⟨(R u38 Z2350 38),Z6174,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3200 u30 30),(R Z6769 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4676 u107 107),Z7649,(R u15 Z531 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5541 u26 26) u90 90),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2568 113),Z6344,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,Z6909,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R Z4891 u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1850 100),(R Z5870 u112 112),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u38 Z2765 38),Z6492,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3557,Z7052,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3813,Z7274,(R Z139 u68 68)⟩,⟨Z1011,(R (R Z5102 u26 26) u90 90),Z1011,Z1011⟩,⟨(R u106 Z2116 106),Z6074,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,Z6692,Z2976,Z2976⟩⟩,⟨⟨Z366,(R (R Z4200 u26 26) u90 90),(R Z7508 u88 88),Z366⟩,⟨(R Z1256 u26 26),(R (R Z5308 u112 112) u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2401,Z6204,Z2401,Z2401⟩,⟨Z3224,(R (R Z6802 u68 68) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4749 u76 76) u124 124),Z7685,(R u15 Z630 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2610 49),(R Z6373 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,Z6943,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z767 15),(R Z4922 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),(R Z5963 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6558,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3614,Z7134,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z7202 u88 88),(R u1 Z18 1)⟩,⟨(R u86 Z902 86),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u38 Z1942 38),(R Z6003 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2872,Z6591,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z226 65),Z3873,Z7333,(R u65 Z226 65)⟩,⟨Z1075,Z5169,Z1075,Z1075⟩,⟨(R u106 Z2180 106),Z6112,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3082,(R Z6723 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4404 u26 26) u90 90),(R Z7549 u88 88),(R u1 Z414 1)⟩,⟨Z1375,Z5463,Z1375,Z1375⟩,⟨(R u49 Z2519 49),Z6244,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3256 127),(R Z6845 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4799 u26 26) u90 90),Z7764,(R Z694 u30 30)⟩,⟨(R u94 Z1644 94),Z5731,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u100 Z2679 100),Z6410,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3467,Z6993,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7224,(R u1 Z36 1)⟩,⟨Z966,(R Z5011 u76 76),Z966,Z966⟩,⟨Z2025,(R Z6028 u68 68),Z2025,Z2025⟩,⟨Z2902,Z6623,Z2902,Z2902⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z3995 u26 26) u90 90),Z7381,(R u86 Z281 86)⟩,⟨Z1148,Z5219,Z1148,Z1148⟩,⟨Z2329,Z6155,Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z6751 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z470,Z4524,Z7604,Z470⟩,⟨Z1404,(R (R (R Z5526 u26 26) u90 90) u107 107),Z1404,Z1404⟩,⟨(R u113 Z2540 113),Z6292,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z6887 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4825 u26 26) u90 90),Z7815,(R u15 Z732 15)⟩,⟨Z1783,(R (R Z5833 u112 112) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6462,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,Z7021,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3763,Z7254,(R Z87 u68 68)⟩,⟨Z983,Z5062,Z983,Z983⟩,⟨(R u100 Z2062 100),Z6052,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2940 113),Z6651,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4100 u76 76) u107 107),Z7452,(R u79 Z334 79)⟩,⟨Z1191,Z5255,Z1191,Z1191⟩,⟨(R u38 Z2357 38),(R Z6180 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u94 Z3210 94),(R Z6776 u68 68),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z567,(R Z4696 u112 112),Z7656,Z567⟩,⟨(R Z1470 u30 30),(R (R (R Z5564 u26 26) u90 90) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2572 113),(R Z6354 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z6914,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),(R Z4901 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5890,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u86 Z2783 86),Z6539,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3572,(R Z7092 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3829,Z7280,Z162⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R Z5109 u26 26) u90 90) u107 107),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6080,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6700,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z375,(R (R Z4313 u26 26) u90 90),(R Z7522 u88 88),Z375⟩,⟨Z1274,(R Z5312 u124 124),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6210,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6806 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4757,Z7738,(R u79 Z646 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5605,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2624 113),(R Z6378 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R Z6951 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4933 u76 76) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1926 38),(R Z5970 u68 68),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2834 127),Z6563,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,Z7143,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7207 u88 88),(R u65 Z22 65)⟩,⟨Z939,(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),Z939,Z939⟩,⟨(R u38 Z1948 38),(R Z6008 u68 68),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2878,Z6598,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z237 65),Z3879,Z7341,(R u65 Z237 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5185 u124 124),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2203,Z6122,Z2203,Z2203⟩,⟨(R Z3095 u44 44),(R Z6729 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4412 u26 26) u90 90),(R Z7561 u88 88),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5504 u112 112) u124 124),Z1382,Z1382⟩,⟨(R u113 Z2526 113),Z6256,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z6859 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4809 u112 112),Z7769,(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5741 u107 107) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2686,Z6416,Z2686,Z2686⟩,⟨Z3493,Z6999,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z7229,(R u1 Z40 1)⟩,⟨Z971,(R (R (R Z5043 u76 76) u107 107) u112 112),Z971,Z971⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨(R Z2909 u88 88),Z6630,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z295 u102 102),Z4018,(R Z7404 u88 88),(R Z295 u102 102)⟩,⟨Z1167,(R (R Z5224 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2339,Z6160,Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R Z6757 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4544,Z7628,(R u106 Z492 106)⟩,⟨Z1414,(R (R (R Z5530 u26 26) u90 90) u124 124),Z1414,Z1414⟩,⟨(R u49 Z2544 49),Z6312,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),Z6893,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4853 u107 107),Z7827,(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R (R Z5857 u107 107) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6480,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,Z7033,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7261,(R u1 Z92 1)⟩,⟨Z987,(R Z5071 u124 124),Z987,Z987⟩,⟨(R (R Z2080 u102 102) u112 112),Z6062,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2952 113),Z6663,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4168 u107 107),(R Z7494 u88 88),(R u79 Z343 79)⟩,⟨Z1201,(R Z5266 u124 124),Z1201,Z1201⟩,⟨Z2364,Z6187,Z2364,Z2364⟩,⟨Z3214,(R Z6790 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z579,(R Z4734 u76 76),Z7663,Z579⟩,⟨(R u94 Z1480 94),(R (R (R (R Z5575 u26 26) u90 90) u107 107) u124 124),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2576 113),(R Z6362 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1873 38),Z5947,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u86 Z2794 86),Z6543,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3585,Z7109,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3842,Z7290,(R Z166 u36 36)⟩,⟨Z1038,(R (R (R Z5113 u26 26) u90 90) u124 124),Z1038,Z1038⟩,⟨(R u106 Z2168 106),Z6091,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6706,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z379,(R Z4348 u107 107),(R Z7528 u88 88),Z379⟩,⟨(R Z1283 u90 90),(R (R (R Z5425 u26 26) u90 90) u107 107),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2476 u44 44),Z6219,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3241 63),(R Z6819 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u124 124),Z7744,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5640 u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6387 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z6957 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1930 38),(R Z5978 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2846 127),Z6568,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,Z7154,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R Z7212 u88 88),(R u65 Z26 65)⟩,⟨Z949,(R (R Z4989 u76 76) u124 124),Z949,Z949⟩,⟨Z2001,(R Z6018 u68 68),Z2001,Z2001⟩,⟨Z2884,Z6603,Z2884,Z2884⟩⟩,⟨⟨Z247,Z3883,Z7359,Z247⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z5189 u112 112),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2295,Z6132,Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R Z6736 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4416 u26 26) u90 90) u124 124),(R Z7566 u88 88),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5510 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z6866 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4814 u26 26) u90 90),Z7780,(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5747 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6442,Z2700,Z2700⟩,⟨Z3500,Z7009,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7235,(R u1 Z44 1)⟩,⟨Z975,(R Z5050 u76 76),Z975,Z975⟩,⟨Z2038,Z6039,Z2038,Z2038⟩,⟨(R u49 Z2914 49),Z6639,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4062 u76 76),Z7426,(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z5231 u26 26) u90 90) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z6167,Z2344,Z2344⟩,⟨Z3182,(R Z6762 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),(R Z4634 u112 112),Z7643,(R u15 Z513 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5537 u26 26) u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2548 49),Z6335,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z6903 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4880,Z7832,(R u79 Z745 79)⟩,⟨(R u100 Z1845 100),(R (R Z5864 u112 112) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2750,Z6488,Z2750,Z2750⟩,⟨Z3547,(R Z7039 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,Z7268,(R u65 Z127 65)⟩,⟨Z992,Z5091,Z992,Z992⟩,⟨(R Z2105 u42 42),Z6068,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),Z6671,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4194,(R Z7503 u88 88),Z353⟩,⟨(R Z1205 u22 22),(R (R Z5299 u107 107) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2381 106),Z6198,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3220,(R (R Z6796 u68 68) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z618,(R Z4743 u76 76),Z7671,Z618⟩,⟨Z1499,(R (R Z5580 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R Z6368 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,Z6929,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4917 u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1891,(R Z5956 u68 68),Z1891,Z1891⟩,⟨(R u63 Z2808 63),Z6548,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,Z7116,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R Z7310 u88 88),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),Z5127,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2172 106),Z6096,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3024 63),Z6711,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z401 u68 68),(R (R Z4372 u26 26) u90 90),(R Z7535 u88 88),(R Z401 u68 68)⟩,⟨Z1341,(R (R Z5430 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u49 Z2509 49),Z6226,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6825 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4771,Z7748,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5661 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2656,(R Z6393 u88 88),Z2656,Z2656⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4958 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1934 38),(R Z5991 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2852 127),Z6575,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,Z7172,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,Z7184,(R u1 Z8 1)⟩,⟨(R Z887 u22 22),(R Z4965 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1939 38),(R Z5998 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2869,Z6587,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R Z7318 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),(R Z5146 u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6104,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6717 u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R (R Z4392 u26 26) u90 90),(R Z7544 u88 88),Z406⟩,⟨Z1369,(R Z5460 u112 112),Z1369,Z1369⟩,⟨(R u49 Z2516 49),Z6232,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3253 127),(R Z6841 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,Z4781,Z7756,Z689⟩,⟨(R Z1629 u30 30),(R Z5728 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2671 u36 36),(R Z6399 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3463,Z6979,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7219,(R u65 Z32 65)⟩,⟨Z961,(R (R Z5008 u76 76) u112 112),Z961,Z961⟩,⟨Z2013,(R Z6024 u68 68),Z2013,Z2013⟩,⟨Z2896,Z6619,Z2896,Z2896⟩⟩,⟨⟨(R u38 Z265 38),(R Z3976 u76 76),Z7375,(R u38 Z265 38)⟩,⟨Z1130,Z5210,Z1130,Z1130⟩,⟨Z2319,Z6144,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6747 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4496,Z7594,Z455⟩,⟨Z1401,(R (R Z5520 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u113 Z2536 113),Z6286,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R Z6882 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4822 u26 26) u90 90) u112 112),Z7801,(R u15 Z728 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5824 u107 107) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2717 49),Z6456,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3514,Z7018,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7250,(R u65 Z69 65)⟩,⟨Z980,(R Z5055 u76 76),Z980,Z980⟩,⟨(R u38 Z2046 38),(R Z6047 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2929 49),Z6647,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u76 76),Z7446,(R u15 Z320 15)⟩,⟨Z1188,(R Z5243 u112 112),Z1188,Z1188⟩,⟨Z2351,Z6176,Z2351,Z2351⟩,⟨(R Z3201 u30 30),(R Z6771 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4678 u107 107) u112 112),Z7650,(R u79 Z550 79)⟩,⟨Z1447,(R (R (R Z5560 u26 26) u90 90) u107 107),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z6346,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,Z6910,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z4895,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5871 u112 112) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u38 Z2767 38),Z6534,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3559,(R Z7083 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z146,Z3820,Z7275,Z146⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5103 u26 26) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u106 Z2119 106),Z6075,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2986 u42 42),Z6695,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z369,Z4210,(R Z7509 u88 88),Z369⟩,⟨(R Z1259 u26 26),(R Z5309 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6206,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z6803 u68 68) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4750 u76 76),Z7733,(R u15 Z633 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5585 u26 26) u90 90),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2621 113),(R Z6374 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,Z6944,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),(R Z5964 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2821 63),Z6559,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3615,Z7135,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R Z7203 u88 88),(R u65 Z19 65)⟩,⟨(R u86 Z903 86),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u38 Z1943 38),(R Z6004 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2874,Z6594,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z227 65),Z3874,Z7334,(R u65 Z227 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z5179 u107 107) u112 112),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u106 Z2181 106),(R Z6114 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3086,(R Z6724 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7550 u88 88),(R u1 Z415 1)⟩,⟨Z1376,(R Z5484 u112 112),Z1376,Z1376⟩,⟨(R u49 Z2521 49),Z6246,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3257 127),(R Z6846 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4800,Z7766,(R Z695 u30 30)⟩,⟨(R u94 Z1645 94),(R Z5738 u107 107),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2680,Z6411,Z2680,Z2680⟩,⟨Z3488,Z6994,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,Z7225,(R u1 Z37 1)⟩,⟨Z967,(R (R Z5032 u76 76) u112 112),Z967,Z967⟩,⟨Z2027,Z6030,Z2027,Z2027⟩,⟨Z2906,Z6624,Z2906,Z2906⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z3996 u26 26) u90 90),Z7393,(R u86 Z285 86)⟩,⟨Z1153,Z5221,Z1153,Z1153⟩,⟨Z2330,Z6156,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R Z6752 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4536,Z7611,(R Z481 u42 42)⟩,⟨Z1411,(R (R Z5527 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2541,Z6302,Z2541,Z2541⟩,⟨(R u63 Z3273 63),Z6889,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4827,Z7817,(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),(R Z5834 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2732 113),Z6466,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z7255,Z88⟩,⟨Z984,Z5068,Z984,Z984⟩,⟨(R u100 Z2063 100),Z6054,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2943 113),Z6652,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4134 u26 26) u90 90),Z7484,(R u79 Z335 79)⟩,⟨Z1192,Z5260,Z1192,Z1192⟩,⟨Z2358,Z6182,Z2358,Z2358⟩,⟨Z3211,(R Z6777 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z568,(R Z4710 u112 112),Z7657,Z568⟩,⟨(R Z1471 u30 30),(R (R Z5565 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2573 113),(R Z6355 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,Z6915,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),(R Z4903 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5898 u88 88),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u86 Z2788 86),Z6540,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3575,(R Z7093 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,Z7281,(R Z163 u36 36)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z5110 u26 26) u90 90),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6087,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6702,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z376,(R (R Z4314 u26 26) u90 90),(R Z7523 u88 88),Z376⟩,⟨Z1277,(R (R Z5418 u26 26) u90 90),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6211,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6808 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4760,Z7739,(R u79 Z648 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5606 u124 124),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2632 113),(R Z6379 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z6952 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4934 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1927 38),(R (R Z5974 u68 68) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2837 127),Z6564,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,Z7144,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R Z7208 u88 88),(R u65 Z23 65)⟩,⟨Z940,(R (R (R Z4978 u26 26) u76 76) u90 90),Z940,Z940⟩,⟨Z1977,(R Z6014 u68 68),Z1977,Z1977⟩,⟨Z2880,Z6599,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z238 65),Z3880,Z7354,(R u65 Z238 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z5186,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2204,Z6124,Z2204,Z2204⟩,⟨(R Z3096 u44 44),(R Z6730 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4413 u26 26) u90 90) u124 124),(R Z7562 u88 88),(R u65 Z437 65)⟩,⟨Z1388,(R Z5505 u112 112),Z1388,Z1388⟩,⟨(R u113 Z2527 113),Z6260,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z6860 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4810,Z7772,(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5743 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2689 100),Z6424,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3495,Z7000,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,Z7230,(R u1 Z41 1)⟩,⟨Z972,(R (R Z5044 u76 76) u107 107),Z972,Z972⟩,⟨(R u38 Z2032 38),Z6035,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2910 u88 88),Z6631,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z300,(R Z4028 u107 107),(R Z7409 u88 88),Z300⟩,⟨Z1168,(R (R Z5227 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2341,Z6162,Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R Z6758 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4548 u124 124),Z7629,(R u106 Z503 106)⟩,⟨Z1419,(R (R Z5531 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u49 Z2545 49),Z6314,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),Z6894,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4855 u112 112),Z7828,(R u79 Z742 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2743 113),Z6482,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,Z7034,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,Z7263,(R u1 Z100 1)⟩,⟨Z988,Z5072,Z988,Z988⟩,⟨Z2083,Z6063,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6664,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4172,(R Z7499 u88 88),(R u79 Z344 79)⟩,⟨Z1202,Z5267,Z1202,Z1202⟩,⟨(R u38 Z2368 38),Z6194,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u94 Z3216 94),(R Z6791 u68 68),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z586,(R Z4736 u76 76),Z7665,Z586⟩,⟨(R u94 Z1481 94),(R (R (R Z5576 u26 26) u90 90) u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2577 113),(R Z6363 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3359,Z6922,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R Z4908 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1875 38),Z5951,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u86 Z2797 86),Z6544,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3587,Z7111,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3843,Z7291,(R Z167 u36 36)⟩,⟨Z1039,(R (R Z5114 u26 26) u90 90),Z1039,Z1039⟩,⟨(R u106 Z2169 106),Z6092,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3018,Z6707,Z3018,Z3018⟩⟩,⟨⟨Z383,Z4349,(R Z7529 u88 88),Z383⟩,⟨(R Z1285 u90 90),(R (R (R Z5427 u26 26) u90 90) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2477 u44 44),Z6220,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3242 63),(R Z6820 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4767,Z7745,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5647 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6388 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,Z6964,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4953 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1931 38),(R Z5982 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z6571,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,Z7156,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3701,(R Z7213 u88 88),(R u65 Z28 65)⟩,⟨Z950,(R Z4991 u76 76),Z950,Z950⟩,⟨Z2002,(R Z6019 u68 68),Z2002,Z2002⟩,⟨Z2885,Z6604,Z2885,Z2885⟩⟩,⟨⟨Z249,Z3885,Z7360,Z249⟩,⟨(R u86 Z1121 86),(R Z5190 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z6738 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4418 u26 26) u90 90),Z7569,(R u65 Z447 65)⟩,⟨Z1393,(R (R (R Z5515 u26 26) u90 90) u107 107),Z1393,Z1393⟩,⟨(R u113 Z2531 113),Z6278,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z6867 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,(R (R Z4815 u26 26) u90 90),Z7792,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5748 u112 112) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6444,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,Z7236,(R u1 Z45 1)⟩,⟨Z976,(R (R Z5051 u76 76) u112 112),Z976,Z976⟩,⟨Z2039,Z6040,Z2039,Z2039⟩,⟨(R u49 Z2917 49),Z6640,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4064 u76 76),Z7427,(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R (R Z5232 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6168,Z2345,Z2345⟩,⟨Z3188,(R Z6763 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),(R Z4636 u112 112),Z7644,(R u15 Z517 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z5538 u26 26) u90 90) u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2549 49),Z6336,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,Z6904,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R Z4881 u124 124),Z7849,(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5865 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2753,Z6489,Z2753,Z2753⟩,⟨Z3550,Z7041,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,Z7269,(R u65 Z128 65)⟩,⟨Z998,(R Z5098 u112 112),Z998,Z998⟩,⟨(R Z2107 u42 42),Z6070,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2961,Z6672,Z2961,Z2961⟩⟩,⟨⟨Z356,(R (R Z4197 u26 26) u90 90),(R Z7504 u88 88),Z356⟩,⟨(R Z1208 u22 22),(R Z5303 u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2384,Z6199,Z2384,Z2384⟩,⟨(R u94 Z3221 94),(R (R Z6797 u68 68) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4746 u76 76),Z7675,(R u15 Z620 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2596 49),(R Z6370 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,Z6930,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z764 15),(R Z4918 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R Z5959 u68 68),Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z6554,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,Z7128,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3858,(R Z7311 u88 88),(R u1 Z201 1)⟩,⟨(R u86 Z1051 86),(R Z5142 u107 107),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6098,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3025 63),Z6712,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4376 u26 26) u90 90),(R Z7537 u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1343,Z5432,Z1343,Z1343⟩,⟨(R u49 Z2510 49),Z6227,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z6826 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,Z4772,Z7750,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5662,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,(R Z6394 u88 88),Z2658,Z2658⟩,⟨Z3456,Z6973,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4961 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1935 38),(R Z5992 u68 68),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2855,Z6576,Z2855,Z2855⟩,⟨Z3647,(R Z7174 u88 88),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7185,(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1940 38),(R Z6000 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2870,Z6588,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7330,(R u65 Z221 65)⟩,⟨(R u86 Z1059 86),Z5147,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6106,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6719 u68 68),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4398 u26 26) u90 90) u107 107),(R Z7546 u88 88),(R u1 Z408 1)⟩,⟨Z1370,Z5461,Z1370,Z1370⟩,⟨(R u49 Z2517 49),(R Z6238 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3254 127),(R Z6842 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4782 u124 124),Z7757,(R Z692 u30 30)⟩,⟨(R Z1630 u30 30),Z5729,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2672 u36 36),(R Z6400 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3464,Z6980,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7220,(R u65 Z34 65)⟩,⟨Z964,(R Z5009 u76 76),Z964,Z964⟩,⟨Z2015,(R Z6026 u68 68),Z2015,Z2015⟩,⟨Z2897,Z6620,Z2897,Z2897⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3993 u26 26) u90 90),Z7379,(R Z268 u22 22)⟩,⟨Z1132,Z5211,Z1132,Z1132⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6748 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4500 u112 112),Z7595,Z459⟩,⟨Z1402,(R (R Z5521 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u113 Z2537 113),Z6288,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z6883 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4823 u26 26) u90 90),Z7812,(R u15 Z730 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5825 u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u49 Z2719 49),Z6458,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z7019,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7251,(R u65 Z70 65)⟩,⟨Z981,Z5058,Z981,Z981⟩,⟨Z2050,(R Z6048 u88 88),Z2050,Z2050⟩,⟨(R u49 Z2930 49),Z6648,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4080 u76 76),Z7450,(R u79 Z328 79)⟩,⟨Z1189,(R Z5245 u124 124),Z1189,Z1189⟩,⟨Z2352,(R Z6178 u88 88),Z2352,Z2352⟩,⟨(R Z3203 u30 30),(R Z6772 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4680 u107 107) u112 112),Z7651,(R u79 Z555 79)⟩,⟨(R Z1468 u30 30),(R (R (R Z5562 u26 26) u90 90) u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2570 113),Z6347,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,Z6911,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4898 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5872 u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z2775 u22 22),Z6535,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3560,(R Z7085 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z7276,Z152⟩,⟨(R Z1018 u88 88),(R (R Z5104 u26 26) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2135 u107 107),Z6076,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6696,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z370,(R Z4232 u107 107),(R Z7510 u88 88),Z370⟩,⟨(R Z1260 u26 26),(R Z5310 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6207,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6804 u68 68) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4751,Z7734,(R u15 Z634 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2622 113),(R Z6375 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R Z6947 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z786 79),(R Z4924 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z5966 u68 68),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6560,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,Z7136,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7205 u88 88),(R u65 Z20 65)⟩,⟨(R Z914 u90 90),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1944 38),(R Z6006 u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2875,Z6595,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z232 65),Z3875,Z7336,(R u65 Z232 65)⟩,⟨(R u86 Z1108 86),(R Z5180 u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2182 106),(R Z6116 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3093,(R Z6727 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z7551 u88 88),(R u1 Z423 1)⟩,⟨Z1377,(R Z5496 u107 107),Z1377,Z1377⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R Z6847 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4802,Z7767,(R u94 Z703 94)⟩,⟨(R Z1657 u88 88),(R (R Z5739 u107 107) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2683 100),Z6412,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3489,Z6997,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7226,(R u1 Z38 1)⟩,⟨Z969,(R Z5033 u76 76),Z969,Z969⟩,⟨Z2028,Z6031,Z2028,Z2028⟩,⟨(R Z2907 u88 88),Z6626,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u86 Z287 86),Z4008,Z7395,(R u86 Z287 86)⟩,⟨Z1154,(R (R Z5222 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2331,Z6158,Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R Z6754 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4540 u112 112),Z7614,(R (R Z483 u26 26) u42 42)⟩,⟨Z1412,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2542 49),Z6310,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z6891,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4835,Z7819,(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R Z5835 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),Z6470,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,Z7031,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,Z7256,(R u1 Z89 1)⟩,⟨Z985,(R Z5069 u112 112),Z985,Z985⟩,⟨Z2066,Z6055,Z2066,Z2066⟩,⟨(R u113 Z2946 113),Z6659,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4136 u26 26) u90 90),(R Z7489 u88 88),(R u79 Z340 79)⟩,⟨Z1199,(R Z5264 u112 112),Z1199,Z1199⟩,⟨(R u38 Z2362 38),Z6184,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u94 Z3212 94),(R Z6781 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z573,(R Z4720 u112 112),Z7658,Z573⟩,⟨(R u94 Z1478 94),(R (R (R (R Z5573 u26 26) u90 90) u107 107) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2574 113),(R Z6356 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3353,Z6916,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),(R Z4904 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z5915,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨Z2790,Z6541,Z2790,Z2790⟩,⟨Z3578,(R Z7094 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3831,Z7287,(R Z164 u36 36)⟩,⟨Z1023,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6088,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z2997 106),Z6703,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z377,(R (R Z4315 u26 26) u90 90),(R Z7524 u88 88),Z377⟩,⟨Z1280,(R (R Z5419 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6212,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6816 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4764 u112 112),Z7740,(R u79 Z656 79)⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R Z6380 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R Z6955 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4935 u76 76) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1928 38),(R (R Z5975 u68 68) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2840 127),Z6566,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,Z7145,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7209 u88 88),(R u65 Z24 65)⟩,⟨Z941,(R Z4980 u76 76),Z941,Z941⟩,⟨Z1989,(R Z6015 u68 68),Z1989,Z1989⟩,⟨Z2882,Z6600,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z239 65),Z3881,Z7355,(R u65 Z239 65)⟩,⟨(R u86 Z1112 86),(R Z5187 u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2212 u44 44),Z6130,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6731 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4414 u26 26) u90 90) u124 124),(R Z7564 u88 88),(R u65 Z440 65)⟩,⟨Z1389,(R Z5506 u124 124),Z1389,Z1389⟩,⟨(R u113 Z2528 113),Z6264,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3262 127),(R Z6861 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4811 u124 124),Z7778,(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5745 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2692 100),Z6436,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3496,Z7002,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7231,(R u1 Z42 1)⟩,⟨Z973,(R (R Z5047 u76 76) u112 112),Z973,Z973⟩,⟨(R u38 Z2033 38),Z6036,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2911 u88 88),Z6632,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4034 u112 112),Z7422,(R u15 Z302 15)⟩,⟨Z1174,(R (R (R Z5229 u26 26) u90 90) u107 107),Z1174,Z1174⟩,⟨Z2342,Z6163,Z2342,Z2342⟩,⟨Z3175,(R Z6760 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4552,Z7631,(R (R Z506 u76 76) u90 90)⟩,⟨Z1425,(R (R Z5534 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u49 Z2546 49),Z6320,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6899,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4856,Z7829,(R u79 Z743 79)⟩,⟨(R u100 Z1798 100),(R (R Z5859 u107 107) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2744 113),Z6483,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3545,Z7035,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7265,(R u1 Z104 1)⟩,⟨Z989,(R (R Z5088 u26 26) u90 90),Z989,Z989⟩,⟨Z2096,Z6064,Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6667,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4176 u112 112),(R Z7500 u88 88),(R u79 Z346 79)⟩,⟨(R Z1203 u22 22),(R Z5288 u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2371 u42 42),Z6195,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u94 Z3218 94),(R (R Z6793 u68 68) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4737 u26 26) u76 76) u90 90),Z7669,(R Z588 u44 44)⟩,⟨(R u94 Z1482 94),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2593,(R Z6364 u88 88),Z2593,Z2593⟩,⟨Z3372,Z6923,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z761 15),(R Z4910 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,(R Z5954 u68 68),Z1885,Z1885⟩,⟨(R Z2800 u102 102),Z6546,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3589,Z7114,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3847,Z7292,Z194⟩,⟨(R Z1045 u22 22),Z5124,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2170 106),Z6094,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3019 63),Z6708,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z394,(R (R Z4370 u26 26) u90 90),(R Z7530 u88 88),Z394⟩,⟨(R Z1286 u90 90),(R (R Z5428 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2478,Z6222,Z2478,Z2478⟩,⟨(R u63 Z3244 63),(R Z6821 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4769,Z7746,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5651,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z6390 u88 88),Z2645,Z2645⟩,⟨Z3451,Z6969,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1932 38),(R Z5984 u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2849 127),Z6572,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,Z7157,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7214 u88 88),(R u65 Z29 65)⟩,⟨Z951,(R Z5004 u76 76),Z951,Z951⟩,⟨Z2004,(R Z6020 u68 68),Z2004,Z2004⟩,⟨Z2886,Z6615,Z2886,Z2886⟩⟩,⟨⟨(R u38 Z256 38),Z3886,Z7363,(R u38 Z256 38)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5192 u124 124),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2302,Z6140,Z2302,Z2302⟩,⟨(R u63 Z3128 63),(R Z6741 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4420 u26 26) u90 90),Z7571,(R u65 Z449 65)⟩,⟨Z1394,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2532 113),Z6280,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z6878 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4818 u26 26) u90 90),Z7794,(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5750 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6446,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3503,Z7013,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7237,(R u65 Z66 65)⟩,⟨Z977,(R (R (R Z5052 u76 76) u112 112) u124 124),Z977,Z977⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨(R u49 Z2920 49),Z6642,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7431,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5233 u26 26) u90 90) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z6170,Z2347,Z2347⟩,⟨Z3194,(R (R Z6765 u68 68) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),Z4638,Z7645,(R u15 Z518 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5539 u26 26) u90 90),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2550 49),Z6338,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,Z6905,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4882,Z7851,(R u79 Z747 79)⟩,⟨(R u100 Z1847 100),Z5867,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u38 Z2761 38),Z6490,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3553,Z7046,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,Z7270,(R u65 Z129 65)⟩,⟨Z1000,Z5099,Z1000,Z1000⟩,⟨(R Z2108 u42 42),Z6071,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨Z359,(R (R Z4198 u26 26) u90 90),(R Z7505 u88 88),Z359⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨(R u106 Z2393 106),Z6200,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u94 Z3222 94),(R (R Z6798 u68 68) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4747 u76 76) u112 112),Z7682,(R u15 Z621 15)⟩,⟨(R u94 Z1530 94),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2597 49),(R Z6371 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,Z6934,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4919 u76 76) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),(R Z5960 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6555,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,Z7129,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3860,(R Z7313 u88 88),(R u1 Z206 1)⟩,⟨(R u86 Z1052 86),Z5143,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6099,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3030 63),(R Z6713 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4377 u26 26) u90 90),(R Z7538 u88 88),(R Z403 u88 88)⟩,⟨Z1363,(R Z5439 u112 112),Z1363,Z1363⟩,⟨(R u49 Z2511 49),Z6228,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6827 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z678,Z4773,Z7751,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5683 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2662,(R Z6395 u88 88),Z2662,Z2662⟩,⟨Z3458,Z6974,Z3458,Z3458⟩⟩,⟨⟨Z864,(R (R Z4962 u76 76) u112 112),Z864,Z864⟩,⟨(R u38 Z1936 38),(R Z5994 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2859,Z6578,Z2859,Z2859⟩,⟨Z3649,Z7176,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35648 ok35648)
