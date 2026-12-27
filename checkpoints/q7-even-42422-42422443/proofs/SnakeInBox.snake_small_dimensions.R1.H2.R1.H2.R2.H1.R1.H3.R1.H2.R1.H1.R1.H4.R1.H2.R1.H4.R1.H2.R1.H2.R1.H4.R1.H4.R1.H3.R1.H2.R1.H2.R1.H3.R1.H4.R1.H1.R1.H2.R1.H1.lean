import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s34906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 765693303332306964) (lf 57349)) (node (lf 3557072901) (lf 1116999922186387510) (lf 9003056040948131495986) (lf 3557072901)) (node (lf 1459221259480481796) (lf 1080966172666970140) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 936830092729516052) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 3228021) (lf 11140382756) (lf 1138699)) (node (lf 59927477723149) (lf 131952335093872) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 95665833541678) (lf 62127843434513) (lf 62127843434513)) (node (lf 113038991888536552793096246) (lf 14966816828) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10035389081661512712200) (lf 1080971122617221136) (lf 1062964968028782628) (lf 10035389081661512712200)) (node (lf 93089501971846011145191444) (lf 7896044212248988041232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778331) (lf 8855401025763917086774) (lf 778331) (lf 778331)) (node (lf 974959) (lf 127550328922180) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 878307491996762156) (lf 129754318340146) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 8321925144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781927) (lf 14966390792) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 97865662087176) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3211601) (lf 93468420816916) (lf 1204363)) (node (lf 1035927981061849222) (lf 927847087293972544) (lf 891816085010546748) (lf 1035927981061849222)) (node (lf 15638077577) (lf 783720896652492844) (lf 15638077577) (lf 15638077577)) (node (lf 132507192074449) (lf 1826852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944059559947) (lf 3391869) (lf 12348489764) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 79173158895632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 1080959576402952238) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024345) (lf 15571083368) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10134659219) (lf 102265520603160) (lf 11140792358) (lf 10134659219)) (node (lf 135801968418983) (lf 9150548910053085855760) (lf 135801968418983) (lf 135801968418983)) (node (lf 876579) (lf 963875879816708160) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 122609103208522) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 819750800632234030) (lf 127555966140476) (lf 270359)) (node (lf 68723839311925) (lf 1116998268757737496) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117024664621465828) (lf 1099000913752653832) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260709) (lf 7453313342881852227592) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 129752305074196) (lf 4630814725)) (node (lf 1333122668064702472) (lf 963883583041880142) (lf 945866977925742660) (lf 1333122668064702472)) (node (lf 1053955576127045770) (lf 8855256905078282829868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332435) (lf 129757338239012) (lf 8255332435) (lf 8255332435))) (node (node (lf 774698310208405636) (lf 102265520676922) (lf 97862440861732) (lf 774698310208405636)) (node (lf 92487031319406406334308386) (lf 774698306785083408) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 102262903357492) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 1004418177570586674) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836929063844724740) (lf 136352529055768) (lf 936839987864404006) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 131948911755288) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 9150666037728258162766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 127550328922200) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826977) (lf 102265520603188) (lf 134153707094086) (lf 1826977)) (node (lf 516155) (lf 8322285592) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 1004411577950584844) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 945832893064970252) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 8560136008302017871892) (lf 10134560903)) (node (lf 129205167055019) (lf 117658683932758) (lf 1098989367538155594) (lf 129205167055019)) (node (lf 43435743043599) (lf 963864884700430380) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 860285396771553322) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 115454224400420) (lf 11745222791)) (node (lf 33538661834789) (lf 819734300642934800) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553853078) (lf 1117010363385823284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084797) (lf 1099000916973879352) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759285257) (lf 117660831105052) (lf 7305739408983605051434) (lf 31337759285257)) (node (lf 16644571321) (lf 837765192095219736) (lf 16644571321) (lf 16644571321)) (node (lf 1892455) (lf 1117024657305698416) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 936823494652755976) (lf 3244301) (lf 3244301))) (node (node (lf 4362346521) (lf 136350381572148) (lf 16375513176) (lf 4362346521)) (node (lf 1153027620231151800) (lf 963865983540641820) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080994218402152620) (lf 747678908379611156) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506491) (lf 129751768203276) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 81368424153108) (lf 90119)) (node (lf 3691372583) (lf 878307492936286266) (lf 9002857885863061717048) (lf 3691372583)) (node (lf 12027736550504854511682) (lf 105559559241756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946281) (lf 122605479329812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3252619) (lf 91264028819492) (lf 5033517067)) (node (lf 130303739125901) (lf 774698303697911824) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271052884099088) (lf 864786792007073838) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 13288333382) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697043081) (lf 107212048400400) (lf 134148203937828) (lf 114908697043081)) (node (lf 31339772796951) (lf 7896071233846752313360) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827023) (lf 7600923351756606799930) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 134155384815684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 102264984453258) (lf 963877534184423468) (lf 108863999754296) (lf 102264984453258)) (node (lf 35738222026805) (lf 1116992771199516696) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642343) (lf 1004406080123928584) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 108860778528776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3277139) (lf 765693306419363860) (lf 1597587)) (node (lf 7046750245) (lf 105559156588579) (lf 7748524327043827548220) (lf 7046750245)) (node (lf 15570878600) (lf 819749693805723692) (lf 15570878600) (lf 15570878600)) (node (lf 9445818464107210014928) (lf 122608163455012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 13556596772) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 864770297587531792) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668770955282) (lf 927841584031383604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 16376127604) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 113260637044760) (lf 9002812839971183280166) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 79173159436304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 105561438502976) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 945870277333106768) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 927848737299611694) (lf 13556596804) (lf 221207)) (node (lf 33538661785629) (lf 1080977167783411736) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742763) (lf 122604942032908) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 9002839845076273135624) (lf 3424553) (lf 3424553)))) (node (node (node (lf 81373256810629) (lf 3440993) (lf 7305712375291212873748) (lf 81373256810629)) (node (lf 58827026571307) (lf 1080977171206242382) (lf 129749620555844) (lf 58827026571307)) (node (lf 1663117) (lf 7896071249239915102252) (lf 1663117) (lf 1663117)) (node (lf 16846332147) (lf 1004400584578973734) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 10939760707) (lf 101159633616932) (lf 3154255887)) (node (lf 102816619585683) (lf 774698309066784784) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106488855) (lf 105559559241780) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 1062954527366152242) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 107213926793244) (lf 101166478721066) (lf 1237015)) (node (lf 3825639449) (lf 94561490010136) (lf 3825639449) (lf 3825639449)) (node (lf 7047258181) (lf 1080981565830070358) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 76974940848136) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 113260637044788) (lf 129755928952906) (lf 1237135)) (node (lf 1564859) (lf 783720896249823260) (lf 1564859) (lf 1564859)) (node (lf 62129722712109) (lf 945860934504169484) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326259) (lf 747674509863337996) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 81369766592532) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 136352529055834) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 94564443177004) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101522781798452) (lf 1004418177033715754) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 864780748316999696) (lf 134148203773988) (lf 1187857)) (node (lf 64324987412517) (lf 963849490866274320) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882073) (lf 136347495645236) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419772) (lf 1044938474623066172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092911641) (lf 13087014940) (lf 9002902914162754109482) (lf 48932092911641)) (node (lf 94905178124558541550665754) (lf 1080959575597105176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927751) (lf 122607492390962) (lf 7449927751) (lf 7449927751)) (node (lf 3440913) (lf 1098953083654012936) (lf 3440913) (lf 3440913))) (node (node (lf 6510092321) (lf 837769597188259894) (lf 6936804531906789441586) (lf 6510092321)) (node (lf 1597507) (lf 95665833492508) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 9932890132) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 7305739392490930634764) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 81369766330388) (lf 1138821)) (node (lf 30239724199943) (lf 107214866694202) (lf 101160975892536) (lf 30239724199943)) (node (lf 14430101703) (lf 1080977167783411740) (lf 14430101703) (lf 14430101703)) (node (lf 70926084186193) (lf 1062930883168428052) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11476770955) (lf 3408249) (lf 1062940778772611108) (lf 11476770955)) (node (lf 129753983303820) (lf 837748699420622864) (lf 129753983303820) (lf 129753983303820)) (node (lf 16174948559) (lf 963865984212058158) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 13960208464) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233928) (lf 107213926793240) (lf 93469628776486) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 9150449830861283524624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450596896) (lf 8855364999165921312826) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 1004418178912763974) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 1080958479508570156) (lf 127555697705016) (lf 33537050976269)) (node (lf 33539064504365) (lf 1080966172666970136) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282196226605860044900) (lf 909801897895477256) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 9127526408) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 103364025614356) (lf 1409359877)) (node (lf 3825508361) (lf 105564055797824) (lf 7748569363040101335100) (lf 3825508361)) (node (lf 50033081278475) (lf 963864884029063212) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153054011731804368) (lf 122609103093796) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9887652997286160605188) (lf 3408255) (lf 15570108452) (lf 9887652997286160605188)) (node (lf 855780147877691534) (lf 1080943082922541072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 1116992771199516724) (lf 16309182611) (lf 16309182611)) (node (lf 136905775554793) (lf 1004403883919212594) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 10939482136) (lf 8560118003799113007142) (lf 14161436819)) (node (lf 3825655861) (lf 9150666003643397701648) (lf 3825655861) (lf 3825655861)) (node (lf 1990887) (lf 9150666030031676768320) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 1044949469739343952) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 95668451147822) (lf 15570108484) (lf 778263)) (node (lf 106115557187757) (lf 1080981565829988376) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040960235) (lf 12818939916) (lf 16040960235) (lf 16040960235)) (node (lf 3260715) (lf 81373255860236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 9002812830075578630164) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 113262784905294) (lf 1099008059235991620) (lf 90068884478223274941366282)) (node (lf 15906513037) (lf 9150449846254446313516) (lf 15906513037) (lf 15906513037)) (node (lf 16577880243) (lf 1004411579695415334) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 107212047613968) (lf 101160975794212) (lf 5301723143)) (node (lf 837769598262853778) (lf 7084333429808762830864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 963883575726948404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615675) (lf 1099000916571226162) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 100066497314844) (lf 111062083518506) (lf 12282159251)) (node (lf 8120705081) (lf 927836086473162776) (lf 8120705081) (lf 8120705081)) (node (lf 7315693605) (lf 1117010363654537302) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 6567707497755597504520) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 10939482164) (lf 127557308317776) (lf 1826959)) (node (lf 11806208975238779568160) (lf 927836086473162780) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68726792429613) (lf 122604942458892) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424567) (lf 7748398199865981878284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7748542319452104507412) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 131954482479200) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 94566322274348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136355885498596) (lf 1062972119015325738) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 18143082815497) (lf 927848735286345744) (lf 1098987168514752548) (lf 18143082815497)) (node (lf 64325524332597) (lf 1116971880478572560) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248486510616) (lf 8322285620) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056891) (lf 122608834625604) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 136352529055772) (lf 103366038880306) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 102258474123288) (lf 138001394393267) (lf 138001394393267)) (node (lf 108203214782563847118569510) (lf 666607518017028104) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391763) (lf 6936723444023752441864) (lf 3391763) (lf 3391763))) (node (node (lf 319523) (lf 927848737836482614) (lf 9002839868166017318962) (lf 319523)) (node (lf 680003) (lf 113254932578332) (lf 680003) (lf 680003)) (node (lf 110620845065368920025317422) (lf 1004400583371014164) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3522881) (lf 9002857861673805905932) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 6567788569145960087572) (lf 1138823)) (node (lf 127005875364007) (lf 1080971125435793466) (lf 909828285704781880) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 136347495694364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242064) (lf 122606955348004) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624369291) (lf 3539321) (lf 909820588183601188) (lf 13624369291)) (node (lf 1433647) (lf 79170877194256) (lf 1433647) (lf 1433647)) (node (lf 1712273) (lf 1080959575597514798) (lf 1712273) (lf 1712273)) (node (lf 70926621122649) (lf 778328) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5570207763) (lf 4496719896) (lf 103365233573926) (lf 5570207763)) (node (lf 135802102669491) (lf 9150512881256066826256) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 927847082797678656) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 1099000917913403462) (lf 2056415) (lf 2056415))) (node (node (lf 10478020867438799962124) (lf 94568939749420) (lf 108864268189756) (lf 10478020867438799962124)) (node (lf 68723570860077) (lf 963875879145439256) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803301) (lf 74773166751752) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 6789203534629336137736) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 114359142055956) (lf 2483134469)) (node (lf 1333096278577676296) (lf 1116999922857476160) (lf 909835981346619460) (lf 1333096278577676296)) (node (lf 12175328519691862294538) (lf 94566321913900) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 6376063012) (lf 7852679251) (lf 7852679251))) (node (node (lf 95117487743109) (lf 3539327) (lf 846774590507466788) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 6715389541134645952528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400341) (lf 102260621656116) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283577) (lf 122607492431922) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004497941) (lf 131952334995480) (lf 8707709970787567370278) (lf 29139004497941)) (node (lf 35737953558553) (lf 3489890328) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 9150548944137946316878) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 122609640079442) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 1116999921649516590) (lf 114362497499206) (lf 1319067)) (node (lf 105565801365676) (lf 131948912263192) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040943819) (lf 860290892316508172) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 765688905285795852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 828743701202665492) (lf 4764917767)) (node (lf 129204361732267) (lf 1080981569252753494) (lf 9002956972751445442630) (lf 129204361732267)) (node (lf 44535523139655) (lf 8855364991469339918380) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 122606687289382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 89619861766160) (lf 891816085010481188) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 783705506442493968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 113258019799092) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 1004418177973239864) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 105564055535644) (lf 129753781469226) (lf 14429905047)) (node (lf 12886417590) (lf 1080958476085461016) (lf 12886417590) (lf 12886417590)) (node (lf 15906709733) (lf 131949717749850) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 9127100424) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 131948911951907) (lf 129756465823826) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 1080958476085461020) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726061) (lf 1062972117002059788) (lf 15906726061) (lf 15906726061)) (node (lf 3359035) (lf 9395798028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3506545) (lf 1044916484390453268) (lf 9739988966106397196292)) (node (lf 59926403964941) (lf 136352529055840) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 864786790262145070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896983) (lf 12819300408) (lf 7986896983) (lf 7986896983))) (node (node (lf 82209907356971112272592904) (lf 107212048121872) (lf 945870276460675108) (lf 82209907356971112272592904)) (node (lf 33538661720085) (lf 8855256889685120040976) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844703002650) (lf 9150449851752004452406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007735) (lf 122609505796164) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 94568939159596) (lf 114361155321906) (lf 1269787)) (node (lf 138001260109995) (lf 6040223768) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 122604673597448) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 8707610875103090622472) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 100066497658934) (lf 1098976173398458418) (lf 1400995)) (node (lf 178127595151426) (lf 131948911951900) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194287) (lf 860290892853379092) (lf 16175194287) (lf 16175194287)) (node (lf 3227973) (lf 891789697939456012) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 9932406804) (lf 90117)) (node (lf 6778429477) (lf 100066497888310) (lf 846777889579302968) (lf 6778429477)) (node (lf 1630279) (lf 102262903357468) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 1004417076045676564) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 3277173) (lf 801731996492808228) (lf 2885787659)) (node (lf 11068532865973856010252) (lf 131954482577520) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62128917192721) (lf 819750796135940142) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130803) (lf 1564740) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724190736521) (lf 1116982327450206224) (lf 1098993765584617508) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 837748701971038224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 100063880413238) (lf 778327) (lf 778327)) (node (lf 974943) (lf 129749620613188) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 927836092177694764) (lf 134152364916786) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 864791188308672536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15503777959) (lf 1004400582565707784) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 101164197019656) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335435) (lf 3244369) (lf 6567806583544469602324) (lf 1335435)) (node (lf 8486322024707295297670) (lf 927848738507571264) (lf 945859281344299068) (lf 8486322024707295297670)) (node (lf 15570960582) (lf 7600842279266732589100) (lf 15570960582) (lf 15570960582)) (node (lf 141303419347177) (lf 122607492284452) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 24740152582155) (lf 3416479) (lf 12616957988) (lf 24740152582155)) (node (lf 11142328850567594852390) (lf 774698303697944592) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512453668972421186) (lf 1116988373421981742) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66527500640313) (lf 15839256684) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 107214866432024) (lf 127554489745446) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 963849493416689680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 8855401031261475225664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 1044946171204460618) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 837765199141748782) (lf 129754989428796) (lf 270351)) (node (lf 35738221912093) (lf 105561438289944) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925227) (lf 860268902083624972) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 7674674271766769500168) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 134150351650836) (lf 9463472261)) (node (lf 1400875) (lf 113262784626766) (lf 111056580591684) (lf 1400875)) (node (lf 1712331) (lf 7084387488397454164012) (lf 1712331) (lf 1712331)) (node (lf 8255332403) (lf 134155384815652) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 105564055560256) (lf 1044932977064558628) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 774698307187736592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254355) (lf 927847081589604404) (lf 65426915254355) (lf 65426915254355)) (node (lf 1121531563521933496) (lf 122607492595762) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182836931262867980292) (lf 10939760664) (lf 1098969576328855590) (lf 10182836931262867980292)) (node (lf 4362543157) (lf 136347495137304) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 1080977168588996686) (lf 1876069) (lf 1876069)) (node (lf 141303889133760) (lf 129757338239064) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1269911) (lf 107214866432052) (lf 115462277578826) (lf 1269911)) (node (lf 516151) (lf 1117024657037197336) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 909804096918732812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522863) (lf 6272640659568023879692) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 9002857866071852417044) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 117660831416406) (lf 1044949469739286608) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 8855401020266358947884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329300533) (lf 1004400584847409194) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 5906137124) (lf 13892706439)) (node (lf 33538661834773) (lf 837748699420852240) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 117656066375732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558125) (lf 891816085010505788) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48929945329673) (lf 10939482140) (lf 7748461266753439596586) (lf 48929945329673)) (node (lf 1531963) (lf 927837185984806936) (lf 1531963) (lf 1531963)) (node (lf 7449944167) (lf 14965792804) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 74772696563720) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 136352529055796) (lf 129757942218856) (lf 6509830169)) (node (lf 9445602264933595545760) (lf 95663954444316) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 1004393986301149204) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 134149814779916) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 891794094777729044) (lf 155655)) (node (lf 3154436103) (lf 927843788759089210) (lf 891813885987291192) (lf 3154436103)) (node (lf 12027664488512300269574) (lf 1080969471201902620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856946257) (lf 1044940126843371540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 80396297311661228071944203) (lf 3277175) (lf 936839987327189028) (lf 80396297311661228071944203)) (node (lf 130304812884109) (lf 783705503086870544) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712335) (lf 864786794288775214) (lf 1712335) (lf 1712335)) (node (lf 16577880279) (lf 14966898758) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 10938974232) (lf 1062977062656868388) (lf 720655664502898824)) (node (lf 65424633258023) (lf 864770299332657168) (lf 65424633258023) (lf 65424633258023)) (node (lf 70925010280529) (lf 864793389076840506) (lf 70925010280529) (lf 70925010280529)) (node (lf 2105595) (lf 1004413780866187334) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 94568939470892) (lf 111063023042616) (lf 15944730714125)) (node (lf 35738222026797) (lf 100063880069144) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584161895) (lf 74773166587912) (lf 7584161895) (lf 7584161895)) (node (lf 3440925) (lf 111059801817096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 9002776801278559600660) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 105564055748672) (lf 9002902924058358759484) (lf 3825524745)) (node (lf 15570960520) (lf 837764092583641132) (lf 15570960520) (lf 15570960520)) (node (lf 1153054011731837160) (lf 14965833764) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 13959299108) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 927820693310242832) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222074355730) (lf 963870381587218484) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643491687329514818043960) (lf 16375513183) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 113262784528408) (lf 6936804525309719674918) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1080943082923098128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 1080969471202164800) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 1004418179583852624) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 963865988708352046) (lf 13959299140) (lf 221199)) (node (lf 68723570810925) (lf 1117005965339246616) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449960523) (lf 1004393985764278284) (lf 7449960523) (lf 7449960523)) (node (lf 3457321) (lf 936823495189987336) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3473761) (lf 7748434233061047418900) (lf 1105927)) (node (lf 32438747488267) (lf 1117005968225271886) (lf 134148203937860) (lf 32438747488267)) (node (lf 15906463885) (lf 864785692495446060) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 1004403883113906214) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 89619861536784) (lf 891813885987192868) (lf 5301739535)) (node (lf 133603213631667) (lf 783705503489703952) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254295) (lf 1080969471201902644) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615731) (lf 1062947375842844722) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 95668450738204) (lf 103365502009386) (lf 3691192343)) (node (lf 8120639541) (lf 819749693805658136) (lf 8120639541) (lf 8120639541)) (node (lf 7047258149) (lf 117656066457686) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 6789032397843495747592) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 113262784528436) (lf 134153975529546) (lf 1564823)) (node (lf 1564855) (lf 94561490010140) (lf 1564855) (lf 1564855)) (node (lf 68726792478765) (lf 945832893937762316) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424565) (lf 93467883945996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1098959680724041748) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 10939760730) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967751) (lf 1080958476085837868) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936103172250566708) (lf 122606955724842) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9346855575561) (lf 864770297789153296) (lf 909835981346619428) (lf 9346855575561)) (node (lf 64324987412501) (lf 79170877423632) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769369) (lf 8322236468) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020102025499227619388) (lf 1062952873400983612) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 48932092846089) (lf 131952334995484) (lf 9002956957358282653738) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 1116988373152940056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986798663) (lf 122608834625599) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 91268592222216) (lf 3457297) (lf 3457297))) (node (node (lf 12953329809) (lf 878304194132918326) (lf 7305739413381651562546) (lf 12953329809)) (node (lf 565315) (lf 100059182432284) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 14966489108) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 7748461250260765179916) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1044916484390027284) (lf 1204357)) (node (lf 56628540203047) (lf 102265520914490) (lf 1062950674377506872) (lf 56628540203047)) (node (lf 15503843527) (lf 1080981565829988380) (lf 15503843527) (lf 15503843527)) (node (lf 111225898279995991999184976) (lf 1098983322371915796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624254603) (lf 3424633) (lf 1098969576328445988) (lf 13624254603)) (node (lf 1062952877763674252) (lf 864770297587499024) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027448465) (lf 9150548926545760272430) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 13959422032) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155217544) (lf 95668450738200) (lf 8707628905994274553894) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 864770301614358544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471083827036192) (lf 8855401027962940342330) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105535) (lf 122608834773062) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 1080971124496269356) (lf 129754720993336) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 1116994970222805016) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803303) (lf 936823495659749384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 127552476479496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 9932668948) (lf 2483101701)) (node (lf 7046897701) (lf 107215269396544) (lf 8707809062073997606972) (lf 7046897701)) (node (lf 12175328519692063694914) (lf 94564442865708) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1153054011597586640) (lf 114355585286180) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 95117487743115) (lf 3441023) (lf 15838576676) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 79173158928400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089988771729391762) (lf 100063880069172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 860290894866645042) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 13086965784) (lf 8707691956389057855526) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 1080943083728535568) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 1080969472007602240) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 1062963868517261392) (lf 8658034785) (lf 8658034785))) (node (node (lf 516111) (lf 107214061436974) (lf 15838576708) (lf 516111)) (node (lf 105565801365676) (lf 1117010363385823256) (lf 105565801365676) (lf 105565801365676)) (node (lf 16846266603) (lf 14966423564) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 7305739396888977145876) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 117660831137878) (lf 909835982286176326) (lf 90068884532266470469812234)) (node (lf 1941645) (lf 864785694777147436) (lf 1941645) (lf 1941645)) (node (lf 16846315731) (lf 1004413778718703654) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 774708755769425936) (lf 1044936275599491108) (lf 5301985295)) (node (lf 1089973376620322978) (lf 7600842263873569800208) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103366625961301253300994070) (lf 113256140750900) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255332443) (lf 122607895085112) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 107214597963804) (lf 114360618450986) (lf 14429642899)) (node (lf 66524816023577) (lf 963864884028997656) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852564549) (lf 131948912312410) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 6789068426640514777096) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 13086965812) (lf 129756331606096) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 963864884028997660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429734148749317144620) (lf 1044912086343999500) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473719) (lf 97865930522636) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3408241) (lf 909808494495481876) (lf 1122313)) (node (lf 59926403964965) (lf 136347495694371) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 9150666019036560490540) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 1099000916034355242) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 963859940119330832) (lf 945866977925742628) (lf 44531361882121)) (node (lf 31339638464533) (lf 79173159125008) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248956297240) (lf 1117024657037197364) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1056887) (lf 111057050353732) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252196339615170568) (lf 10939760668) (lf 11945934898) (lf 84628054252196339615170568)) (node (lf 103916399583387) (lf 105557411659800) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040927463) (lf 1004384089891045384) (lf 16040927463) (lf 16040927463)) (node (lf 3424531) (lf 7674593206973476683784) (lf 3424531) (lf 3424531))) (node (node (lf 352291) (lf 963870386754863158) (lf 846774592386596914) (lf 352291)) (node (lf 1630403) (lf 117653515960348) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 860288693830090772) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 891789696731480076) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 6936723450620822208532) (lf 1204359)) (node (lf 819750800901554310) (lf 1116999922454822970) (lf 936849883469054008) (lf 819750800901554310)) (node (lf 15638077639) (lf 8322285596) (lf 15638077639) (lf 15638077639)) (node (lf 13577380161132323209296) (lf 516132) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624500363) (lf 3187075) (lf 945849385739436068) (lf 13624500363)) (node (lf 25841409253391) (lf 79171279847440) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 1116988373153349678) (lf 16174948497) (lf 16174948497)) (node (lf 66528306077785) (lf 1826904) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570256915) (lf 13086654488) (lf 11140628518) (lf 5570256915)) (node (lf 101717107859607) (lf 927820696397660176) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 8855365002464456196160) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 936859779543466058) (lf 2023663) (lf 2023663))) (node (node (lf 10478020865789331144716) (lf 107213927448620) (lf 111063291478076) (lf 10478020865789331144716)) (node (lf 68723570860061) (lf 105559156588568) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175145189) (lf 122604674023432) (lf 16175145189) (lf 16175145189)) (node (lf 3490079) (lf 9002812823478508863496) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 115458653700116) (lf 4630618117)) (node (lf 1333122668064718884) (lf 105561438289955) (lf 945864778902454340) (lf 1333122668064718884)) (node (lf 99740291233317385788735498) (lf 7084369473998944649260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 14965997604) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 89619861889040) (lf 97861098684452) (lf 9731940485)) (node (lf 1466419) (lf 7084324422609508073488) (lf 1466419) (lf 1466419)) (node (lf 2007189) (lf 102261024309300) (lf 2007189) (lf 2007189)) (node (lf 136905641238713) (lf 1004411580500721714) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29139004465157) (lf 131948912074776) (lf 91265371242534) (lf 29139004465157)) (node (lf 66524816023607) (lf 105557411463192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 113256140849230) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 1062972121699680338) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 95668451377198) (lf 115462009143366) (lf 1319063)) (node (lf 12685099180) (lf 8322236440) (lf 12685099180) (lf 12685099180)) (node (lf 16040943787) (lf 76972189843468) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 9395535884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3424615) (lf 8707691946493453205524) (lf 4765048839)) (node (lf 102815948431499) (lf 1080981571400237142) (lf 1062958370959065158) (lf 102815948431499)) (node (lf 61028331806795) (lf 9150512896649229615148) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 1099000915765919782) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 79169333919760) (lf 103359999082532) (lf 13892722831)) (node (lf 33538930286643) (lf 8855220860888101011472) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 117653784674356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 105015709204536) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 107215269134364) (lf 134151828045866) (lf 963870385950048390)) (node (lf 136352328261814) (lf 1116987273641295896) (lf 136352328261814) (lf 136352328261814)) (node (lf 16443580645) (lf 1117024657037197408) (lf 16443580645) (lf 16443580645)) (node (lf 3358987) (lf 801715503818375176) (lf 3358987) (lf 3358987))) (node (node (lf 4362346525) (lf 131952334995508) (lf 134154512400466) (lf 4362346525)) (node (lf 106115557171361) (lf 1116987273641295900) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177957) (lf 1098983321835044876) (lf 16175177957) (lf 16175177957)) (node (lf 3391803) (lf 114358605185036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907719) (lf 3539313) (lf 1098959680724205588) (lf 9731907719)) (node (lf 33538124849165) (lf 10939760736) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 95663954493486) (lf 1712209) (lf 1712209)) (node (lf 7986896951) (lf 12348809272) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389073414974177288) (lf 89619862126608) (lf 114355115524132) (lf 10035389073414974177288)) (node (lf 64325524299813) (lf 9150404794865009737744) (lf 64325524299813) (lf 64325524299813)) (node (lf 12765696389844702937114) (lf 864791192335286326) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007727) (lf 115454224400447) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 819749701120606252) (lf 115460666966066) (lf 1946378259)) (node (lf 138001260109979) (lf 6442876952) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 1004393985495842824) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 9002758780282980319240) (lf 3326229) (lf 3326229))) (node (node (lf 1466531) (lf 107214598307894) (lf 9002902918560800620594) (lf 1466531)) (node (lf 178125514752004) (lf 136347495333916) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943823) (lf 122605479165972) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 9002902897670079692812) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 801722100888141844) (lf 155653)) (node (lf 88255274414894044026257412) (lf 107214598537270) (lf 7453331383668640809016) (lf 88255274414894044026257412)) (node (lf 56630687948871) (lf 927847081589604380) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855513644349823500462) (lf 945837291984273428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 3309941) (lf 828753594659684388) (lf 5033271307)) (node (lf 103915460059277) (lf 136352529088632) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513271053890756686) (lf 837765194645454894) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130791) (lf 778308) (lf 16712130791) (lf 16712130791))) (node (node (lf 114908697059469) (lf 1116999919636250640) (lf 127550328864804) (lf 114908697059469)) (node (lf 93091568025198314593222676) (lf 8855274904083629555728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778319) (lf 9150666024534118629430) (lf 778319) (lf 778319)) (node (lf 909407) (lf 129757338239044) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 927848737165393964) (lf 103366441533496) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 100062001020952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266164902) (lf 860288693024784392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 103363220307976) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3162451) (lf 7305676346494193844244) (lf 1597579)) (node (lf 3825524773) (lf 963875884313002048) (lf 103359999148092) (lf 3825524773)) (node (lf 13960265864) (lf 783720899605282860) (lf 13960265864) (lf 13960265864)) (node (lf 132507057856721) (lf 105015708942372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944059559941) (lf 3441021) (lf 557092) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 783705503086903312) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 837769590141796404) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950943320) (lf 15838576735) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013707411) (lf 105564055535640) (lf 129753513033766) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 79171280388112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 105559559454784) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1062960569982378058) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516129) (lf 864786796906020910) (lf 134153036005436) (lf 516129)) (node (lf 68723839311917) (lf 963883575726948376) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449976939) (lf 666609717040283660) (lf 7449976939) (lf 7449976939)) (node (lf 3326245) (lf 8560117987306438590472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 6936777493816350752788) (lf 10000343173)) (node (lf 32438747504683) (lf 113260637192270) (lf 115454627168324) (lf 32438747504683)) (node (lf 14027415693) (lf 837764095133827116) (lf 14027415693) (lf 14027415693)) (node (lf 7718199347) (lf 12819152934) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 113260637044803) (lf 1098976173398310948) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 8855211853688846254096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587159) (lf 963875879145439284) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 1044940128856637490) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182836931263069331460) (lf 13087244312) (lf 9003056034351061729318) (lf 10182836931263069331460)) (node (lf 35737953542169) (lf 8321728536) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315726437) (lf 117654187360342) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 134155384815704) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 105564055535668) (lf 13556711498) (lf 1269903)) (node (lf 516143) (lf 131949717749784) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 936825694683004940) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 91268860657676) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 891794094777991188) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 10939531354) (lf 9003074071839315427408) (lf 8633913991695816810658)) (node (lf 100949364644900102929432590) (lf 9150548925446248644652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250681444) (lf 122606955561002) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 878304191582781456) (lf 127550328700964) (lf 13892968591)) (node (lf 64325524299827) (lf 864770297587728400) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769431) (lf 6443188276) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366077) (lf 1004418178241675324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846101) (lf 13086965788) (lf 828755795830571050) (lf 48932092846101)) (node (lf 33539064487979) (lf 963865983540641816) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 122606687084582) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 1044909887320260616) (lf 3375377) (lf 3375377))) (node (node (lf 4362346513) (lf 10939760692) (lf 134155988795496) (lf 4362346513)) (node (lf 1153027620231151776) (lf 1080959575597105180) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211051) (lf 860280997248581652) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 6936777489418304241676) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 936830091722522644) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 927848738104918074) (lf 936849882932084792) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 105561438289948) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084186217) (lf 1044916484390510612) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3309943) (lf 91265370996772) (lf 9597722763)) (node (lf 103365704237196) (lf 79168327057424) (lf 103365704237196) (lf 103365704237196)) (node (lf 16174948559) (lf 927837187193028654) (lf 16174948559) (lf 16174948559)) (node (lf 16577880247) (lf 14966931530) (lf 16577880247) (lf 16577880247))) (node (node (lf 936828446616682632) (lf 13086457880) (lf 1099005860212703268) (lf 936828446616682632)) (node (lf 65424633159703) (lf 864770299735310352) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084341976450662480) (lf 8855301948771138011194) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 2105591) (lf 1004417079401119814) (lf 2105591) (lf 2105591))) (node (node (lf 33537051025421) (lf 94568939520044) (lf 114361557975096) (lf 33537051025421)) (node (lf 35738222026781) (lf 864793387331960856) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584161893) (lf 122604673859592) (lf 7584161893) (lf 7584161893)) (node (lf 3473693) (lf 114358336749576) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3424599) (lf 97866467393556) (lf 1089541)) (node (lf 7046897703) (lf 105559156613184) (lf 7748542341442337062972) (lf 7046897703)) (node (lf 1663051) (lf 864785690750517292) (lf 1663051) (lf 1663051)) (node (lf 1085498367919587536) (lf 122608834625572) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887652997286160605194) (lf 3359103) (lf 14093533220) (lf 9887652997286160605194)) (node (lf 131403384971407) (lf 963849490866077712) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 100062001020980) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 16376389748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 117658683621400) (lf 828753595465138214) (lf 12013756563)) (node (lf 1515577) (lf 1116971880478933008) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 1116998268757999680) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 114355585351760) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 963877534318641198) (lf 14093533252) (lf 778267)) (node (lf 68723570810909) (lf 113258019799064) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255266891) (lf 860280996711710732) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 1062924286098604040) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 801722103438393364) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 1117005970372755534) (lf 1062977062656868420) (lf 90067113590792198824411146)) (node (lf 1941713) (lf 864785692898099244) (lf 1941713) (lf 1941713)) (node (lf 16443662515) (lf 1004406082137194534) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239499) (lf 107212047581200) (lf 936849882931986468) (lf 3154239499)) (node (lf 133602945163411) (lf 6715398548333900709904) (lf 133602945163411) (lf 133602945163411)) (node (lf 47834326425623) (lf 1116998268757737524) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615723) (lf 1062972119552196658) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 10939170844) (lf 11409063978) (lf 5838675991)) (node (lf 66524279119897) (lf 837764092583575576) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852630117) (lf 9150666042126304673878) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 666607514057605128) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 117658683621428) (lf 115462680232016) (lf 1826967)) (node (lf 1564847) (lf 819749693805658140) (lf 1564847) (lf 1564847)) (node (lf 68727060930661) (lf 1004418175020449804) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 6936741460621285212172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3211631) (lf 7453376399873705295892) (lf 13355901063)) (node (lf 1417261) (lf 13087244378) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 1080958476085887020) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 1044928579018416170) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361898509) (lf 878307490117713936) (lf 945864778902454308) (lf 44531361898509)) (node (lf 33538930286629) (lf 79171280076816) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248956297302) (lf 131948912312372) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 14020102025499227553852) (lf 1098983325056270396) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84626873552489231146975240) (lf 131954482479132) (lf 1098971775352111146) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 95665833492504) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798631) (lf 14965997631) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 6567788562548890320904) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 864791194952532022) (lf 7748461271151486107698) (lf 1335331)) (node (lf 581699) (lf 102258474123292) (lf 581699) (lf 581699)) (node (lf 7449927727) (lf 860285395295158292) (lf 7449927727) (lf 7449927727)) (node (lf 3473729) (lf 7305757406889440149516) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1098959680723779604) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 107214866743354) (lf 7453376419664914595896) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 131948912263196) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132323242088) (lf 1099000914557960212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 3449251) (lf 11408850980) (lf 11476787339)) (node (lf 1062952877763674252) (lf 927820693310210064) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132505178595473) (lf 95663954804782) (lf 132505178595473) (lf 132505178595473)) (node (lf 9150697582724241866934) (lf 14094426194) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 107214061027352) (lf 97867675353126) (lf 1204243)) (node (lf 101717107957927) (lf 7896134284241535614992) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 7896134310629814681664) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 1044943972181205062) (lf 2056439) (lf 2056439))) (node (node (lf 10477894764999764770828) (lf 1116987276527599660) (lf 134152767569976) (lf 10477894764999764770828)) (node (lf 68723570860085) (lf 102262903357464) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175145191) (lf 945830694914506760) (lf 16175145191) (lf 16175145191)) (node (lf 3408159) (lf 129751499767816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 108861583835156) (lf 4630585349)) (node (lf 7046733833) (lf 1080969474624847936) (lf 1044938474623008828) (lf 7046733833)) (node (lf 12175256455500754599946) (lf 1080958476085526572) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 122609505796132) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 3473791) (lf 16375513124) (lf 9731940491)) (node (lf 1071961176664260750) (lf 6420241635954756255760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007251) (lf 864793387331960884) (lf 2007251) (lf 2007251)) (node (lf 136905775456441) (lf 1004406082942500914) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 10939531288) (lf 846767993974652966) (lf 1220629)) (node (lf 66524279136309) (lf 94560953008152) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892515) (lf 963883576398102606) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 1062972121565462608) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 1080971124630487086) (lf 16375513156) (lf 778255)) (node (lf 105565801365676) (lf 117656066375704) (lf 105565801365676) (lf 105565801365676)) (node (lf 15906726091) (lf 860285394758287372) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 7748299120674179547148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 7674674278363839266836) (lf 4764852231)) (node (lf 102816082665643) (lf 117658683703382) (lf 9002920943954426413126) (lf 102816082665643)) (node (lf 129756332376204) (lf 7896134299634698403884) (lf 129756332376204) (lf 129756332376204)) (node (lf 16846315699) (lf 1004417077253636134) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 878296495001272336) (lf 1062950674377408548) (lf 9731956875)) (node (lf 1089971177395601554) (lf 7895990169053459496976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215151126) (lf 1080977167783411764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266907) (lf 1004411580903374904) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 102265520603164) (lf 11409227818) (lf 12282159239)) (node (lf 8120639513) (lf 94564040146968) (lf 8120639513) (lf 8120639513)) (node (lf 7852564517) (lf 136347495694426) (lf 7852564517) (lf 7852564517)) (node (lf 3424519) (lf 9002677715489687502856) (lf 3424519) (lf 3424519))) (node (node (lf 1318945) (lf 10939531316) (lf 134154378182736) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 94564040146972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788191944845590572) (lf 1062954524816015372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506487) (lf 101164465455116) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1140924423) (lf 3457393) (lf 8560199058696801173524) (lf 1140924423)) (node (lf 33538124898317) (lf 136350381572192) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 1080958476891324460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 14966734898) (lf 8121147479) (lf 8121147479))) (node (node (lf 44532435656717) (lf 963877532305375248) (lf 111056580591652) (lf 44532435656717)) (node (lf 64325255864357) (lf 7896026197850478526480) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 131949717749812) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 122609103093828) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210760) (lf 13087244316) (lf 108863597101106) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 113254932578328) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577798375) (lf 105012487553032) (lf 16577798375) (lf 16577798375)) (node (lf 3490067) (lf 747672310840082440) (lf 3490067) (lf 3490067))) (node (node (lf 417827) (lf 963877534855512118) (lf 8560136024794692288562) (lf 417827)) (node (lf 1663171) (lf 6040223772) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 828743701672427540) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 945832893065232396) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 747678907909849108) (lf 1335431)) (node (lf 1035927981531652258) (lf 102265521143866) (lf 9002947957855609290808) (lf 1035927981531652258)) (node (lf 14027382921) (lf 1117024657037197340) (lf 14027382921) (lf 14027382921)) (node (lf 13577380161132188991568) (lf 1564708) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 93464394285092) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1080943082922508304) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 95665833902126) (lf 16174948497) (lf 16174948497)) (node (lf 66528306077753) (lf 15570821224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 100066497314840) (lf 111061815083046) (lf 5570453523)) (node (lf 135802102669479) (lf 963849491537641488) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 9150512907644345892928) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 1004417079669555274) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799912972) (lf 95668450787374) (lf 114361826410556) (lf 10478020867438799912972)) (node (lf 35738221977645) (lf 105559559241752) (lf 35738221977645) (lf 35738221977645)) (node (lf 16712016101) (lf 1044909887320743944) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 6936804508817045258248) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 9932832788) (lf 2483200005)) (node (lf 1333122666856742920) (lf 105564056027200) (lf 108857557303364) (lf 1333122666856742920)) (node (lf 15772278987) (lf 7896026213243641315372) (lf 15772278987) (lf 15772278987)) (node (lf 7986896979) (lf 127550328922148) (lf 7986896979) (lf 7986896979))) (node (node (lf 11611021453) (lf 94568939282476) (lf 891810587452260388) (lf 11611021453)) (node (lf 32439284441139) (lf 7600833256674315042832) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376283284) (lf 1080966172666970164) (lf 16376283284) (lf 16376283284)) (node (lf 141303956185273) (lf 1004413779524010034) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182728842672787832836) (lf 131954482479128) (lf 1062940778772856870) (lf 10182728842672787832836)) (node (lf 3825655833) (lf 117653515763736) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 1117005965339394126) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 1098993765584617535) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 100066497314868) (lf 13288276038) (lf 1319055)) (node (lf 12886450348) (lf 131948912312344) (lf 12886450348) (lf 12886450348)) (node (lf 16846250187) (lf 122604942295052) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 846753699786424332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79187223900077411688054791) (lf 3506535) (lf 7305757411287486660628) (lf 79187223900077411688054791)) (node (lf 129205167038635) (lf 1117010366271782998) (lf 1098987168514900038) (lf 129205167038635)) (node (lf 44535523139599) (lf 927836089560449068) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727329415221) (lf 12819185706) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 107212047810576) (lf 1062952873400696868) (lf 11745222795)) (node (lf 31339638579237) (lf 9150368766067990708240) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 117654187327540) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 138004951548090) (lf 122607895248952) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 48929945346069) (lf 113260637044764) (lf 6936804527508742930474) (lf 48929945346069)) (node (lf 16644513974) (lf 94566321848344) (lf 16644513974) (lf 16644513974)) (node (lf 16443613413) (lf 131949717749856) (lf 16443613413) (lf 16443613413)) (node (lf 3440907) (lf 828737101985251336) (lf 3440907) (lf 3440907))) (node (node (lf 6509830173) (lf 131948912074804) (lf 15570108504) (lf 6509830173)) (node (lf 141300197728441) (lf 94566321848348) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175177901) (lf 1099000914021089292) (lf 16175177901) (lf 16175177901)) (node (lf 3440955) (lf 9395961868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9731907717) (lf 3178869) (lf 9003056024455457079316) (lf 9731907717)) (node (lf 59927477723173) (lf 13087244384) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192783) (lf 1080959575597154350) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 14966784056) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035389081661512728588) (lf 107212048171024) (lf 1098992666072973348) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 819734305340571664) (lf 64325524299797) (lf 64325524299797)) (node (lf 1826911) (lf 8855364996966898057270) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 122609640030276) (lf 1007711) (lf 1007711))) (node (node (lf 1946378251) (lf 837764099630121004) (lf 11946098738) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 131948911951896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911015) (lf 12818907144) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 93467615510536) (lf 3375385) (lf 3375385))) (node (node (lf 3557138469) (lf 1080963977066709046) (lf 8560199075189475590194) (lf 3557138469)) (node (lf 1459221259480481796) (lf 8321925148) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 891794096455729172) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 9002956940865608237068) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 846758097832935444) (lf 548869)) (node (lf 1368103) (lf 864793393975787578) (lf 846777890921480248) (lf 1368103)) (node (lf 47834057990151) (lf 105559156588572) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 1004418175557320724) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 3342709) (lf 846767993437601828) (lf 2885804043)) (node (lf 130304812884139) (lf 79166716444688) (lf 130304812884139) (lf 130304812884139)) (node (lf 1513262256791076880) (lf 9150422825756193669166) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130775) (lf 1826884) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520417976457) (lf 89619862355984) (lf 129749620555812) (lf 88520417976457)) (node (lf 1499191) (lf 7600923328666862616592) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 1080963974449463350) (lf 1827031) (lf 1827031)) (node (lf 909375) (lf 134153237332036) (lf 909375) (lf 909375))) (node (node (lf 12550627467) (lf 963864889196724268) (lf 12348588088) (lf 12550627467)) (node (lf 1548349) (lf 1080963973643681816) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 1004403881100640264) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 9127362568) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3227987) (lf 7748398204264028389396) (lf 1335443)) (node (lf 2617548809) (lf 963877535526600768) (lf 7453376421863937851452) (lf 2617548809)) (node (lf 127557309087880) (lf 9150368781461153497132) (lf 127557309087880) (lf 127557309087880)) (node (lf 141303419314385) (lf 122607894986788) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 24740957921293) (lf 3473789) (lf 13288128548) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 79168327090192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 864791188308672564) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 15839518828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161191059) (lf 107215269134360) (lf 134151559610406) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1080943082923048976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1080969471202115648) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 1099000918181838922) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 878307492130979886) (lf 13288128580) (lf 778273)) (node (lf 68723839311901) (lf 113256140750872) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742795) (lf 76972189581324) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 8707691939896383438856) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 801722102096216084) (lf 10000375941)) (node (lf 25841543503883) (lf 113262784675918) (lf 1098993765584617540) (lf 25841543503883)) (node (lf 1941707) (lf 837764097012875308) (lf 1941707) (lf 1941707)) (node (lf 16577896691) (lf 14966636582) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 13087014947) (lf 846777889042399268) (lf 1140973575)) (node (lf 92487031319406406267060242) (lf 9150359758868735950864) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426915254343) (lf 105559156588596) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058410180968632) (lf 1044932977064927282) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10000416900) (lf 94568939094044) (lf 97867943788586) (lf 10000416900)) (node (lf 66524816023605) (lf 783720896249823256) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 1080981565830021206) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1099008066416705644) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 107215269134388) (lf 127556905664586) (lf 1826971)) (node (lf 1581247) (lf 136347764326424) (lf 1581247) (lf 1581247)) (node (lf 68727060930667) (lf 1004417075508805644) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 7453232280287582666764) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 945837291111743508) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 13087015002) (lf 1098993765584666706) (lf 8633859947400709554314)) (node (lf 100949364644899552838074382) (lf 963864886579478572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724918087124272316468) (lf 909820589593149482) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7600842263877932630150) (lf 864770297587589136) (lf 129749620391972) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 927820693310439440) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348761) (lf 131948912263220) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227619436) (lf 122608163684412) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48930482233353) (lf 10939531292) (lf 93464394498090) (lf 48930482233353)) (node (lf 32439015923739) (lf 95663954444312) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 1826879) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 1062924286098178056) (lf 3408145) (lf 3408145))) (node (node (lf 6509830161) (lf 13087244340) (lf 134156257230956) (lf 6509830161)) (node (lf 1153027620231119008) (lf 1116988373152940060) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211047) (lf 12819005460) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 828739301813977100) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 945837291111481364) (lf 1106053)) (node (lf 6912663591) (lf 963877535123947578) (lf 945857082321043512) (lf 6912663591)) (node (lf 12027736550504384708614) (lf 113256140750876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722695761) (lf 1062954525352886292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 3375481) (lf 1044926379994693668) (lf 10403029131)) (node (lf 129754989961386) (lf 819734300642705424) (lf 129754989961386) (lf 129754989961386)) (node (lf 14027448465) (lf 8855364992568851546158) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 13959299135) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233932) (lf 94568939094040) (lf 1099008059235991588) (lf 936836693155233932)) (node (lf 93696104730989123407855654) (lf 8855301925681393827856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450662432) (lf 864793391358541882) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 945864779774967878) (lf 2105583) (lf 2105583))) (node (node (lf 18143888187405) (lf 107213927219244) (lf 12348751928) (lf 18143888187405)) (node (lf 68723839311931) (lf 102261024309272) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121098345) (lf 1004411577682149384) (lf 8121098345) (lf 8121098345)) (node (lf 3490077) (lf 115457848393736) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3178841) (lf 101165002326036) (lf 872488965)) (node (lf 7046750217) (lf 107215269347392) (lf 9002920938456868274236) (lf 7046750217)) (node (lf 58829979639883) (lf 927836086473228332) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153054011731837136) (lf 111057050353700) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 720932) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 79171279880208) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1080963973643681844) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955257345633878072) (lf 860288695843356722) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 117660831105048) (lf 7674674288259443916838) (lf 14161240211)) (node (lf 35737953558581) (lf 79173159485456) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 105561438552128) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 122609505861712) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 95668451098670) (lf 720964) (lf 188431)) (node (lf 68723570745373) (lf 117654187327512) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181262891) (lf 1004396184787566604) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 9003056017858387312648) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 8560090972305744085012) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 113260637421646) (lf 1099005860212703300) (lf 90068884532267570048622626)) (node (lf 1712269) (lf 8855301941074556616748) (lf 1712269) (lf 1712269)) (node (lf 16577880275) (lf 122606687125542) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 89619861569552) (lf 945857082320945188) (lf 5301723147)) (node (lf 133603213598867) (lf 6862972500923845558288) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426781003799) (lf 105561438289972) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615707) (lf 1098983324385181746) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 13086654492) (lf 108863060230186) (lf 5838921751)) (node (lf 4362543129) (lf 864785690750451736) (lf 4362543129) (lf 4362543129)) (node (lf 7315693637) (lf 1080981566635507798) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 81372987424776) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 117660831105076) (lf 13959364688) (lf 1564815)) (node (lf 1581121) (lf 864785690750451740) (lf 1581121) (lf 1581121)) (node (lf 68727060930605) (lf 76972190007308) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408183) (lf 7305676342096147333132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 9002902902068126203924) (lf 13356032135)) (node (lf 33538124898341) (lf 131952334995552) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 1116987273641721900) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 1062942977796333610) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361898505) (lf 927831143100301328) (lf 108857557303332) (lf 44531361898505)) (node (lf 33538930286613) (lf 1080943082922737680) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549291054346977304) (lf 136347495694388) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 14020102025498824900668) (lf 108858027065412) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 84628054144109948558278664) (lf 136350381572124) (lf 101167015591986) (lf 84628054144109948558278664)) (node (lf 103916399648923) (lf 100059182432280) (lf 103916399648923) (lf 103916399648923)) (node (lf 6912794663) (lf 630578720997998600) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 6789149491433807593480) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 878307492667850806) (lf 828760193877082162) (lf 303139)) (node (lf 614467) (lf 105557411659804) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 801722103908155412) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 7748479264659274694668) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 91269397528596) (lf 1597573)) (node (lf 100617059360903) (lf 1080966176089964602) (lf 7748542339243313807416) (lf 100617059360903)) (node (lf 14430036103) (lf 131948912312348) (lf 14430036103) (lf 14430036103)) (node (lf 13577312605488510992464) (lf 122606686879780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 3506553) (lf 846770192460890148) (lf 11476885643)) (node (lf 129754989961356) (lf 963849490866044944) (lf 129754989961356) (lf 129754989961356)) (node (lf 1974481) (lf 1080959575597465646) (lf 1974481) (lf 1974481)) (node (lf 2039929) (lf 14966997074) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 10939170840) (lf 101166210285606) (lf 3422724115)) (node (lf 101717107957911) (lf 8855364976076177129488) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 927847082395025472) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 1062958370959122502) (lf 2056431) (lf 2056431))) (node (node (lf 10478020867438799962132) (lf 1116999921515298860) (lf 12617023548) (lf 10478020867438799962132)) (node (lf 33539064438813) (lf 927847081589604376) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712016103) (lf 1004418174752014344) (lf 16712016103) (lf 16712016103)) (node (lf 3440927) (lf 134149546344456) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 111060607123476) (lf 1409392645)) (node (lf 7046897673) (lf 1080971125838446656) (lf 1098981670956761148) (lf 7046897673)) (node (lf 12175328513094792527882) (lf 1116987273641361452) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986913395) (lf 122609640030244) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988683) (lf 3506559) (lf 828760191729549348) (lf 11610988683)) (node (lf 1071961176664227982) (lf 774698304234946576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728661) (lf 927843783054671924) (lf 1728661) (lf 1728661)) (node (lf 141303956283625) (lf 105015306387506) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29139004465171) (lf 13087014936) (lf 846767995316830246) (lf 29139004465171)) (node (lf 4362543159) (lf 95660598853656) (lf 4362543159) (lf 4362543159)) (node (lf 1990891) (lf 8855401038958056620110) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 1099000918584492112) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 1116988376039227438) (lf 111063962566726) (lf 86441664369572614215221262)) (node (lf 12886450362) (lf 6443188248) (lf 12886450362) (lf 12886450362)) (node (lf 15906726059) (lf 1004400582834143244) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 747674506507878412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 7748461254658811691028) (lf 2617434119)) (node (lf 96218878664843) (lf 117660831187030) (lf 936857580050448454) (lf 96218878664843)) (node (lf 1695823) (lf 927836087681400876) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 1004418176765280294) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 79168327147536) (lf 1098979471933243428) (lf 9731956871)) (node (lf 1089973376418857106) (lf 783705506039840784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215052822) (lf 1117005965339246644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 1004413779926663224) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 107214866432028) (lf 127554758180906) (lf 14429642887)) (node (lf 136902151184567) (lf 94564442800152) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 8322285658) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 747672307484622856) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 13087014964) (lf 14093582418) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 94564442800156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175177963) (lf 1062926485121916940) (lf 16175177963) (lf 16175177963)) (node (lf 3522871) (lf 103363488743436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1677860873) (lf 3482023) (lf 9002947938064399990804) (lf 1677860873)) (node (lf 59927477723179) (lf 136347495694403) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 1116987273910353964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 12348547128) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 89619862077456) (lf 1044946171204288548) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 819734303461523472) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844703002698) (lf 136347764326452) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1056863) (lf 114355585286212) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107194376) (lf 783720904101576748) (lf 111062620389426) (lf 84628054252200188107194376)) (node (lf 138001394393243) (lf 117653515960344) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638257863) (lf 74773166325768) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 8560036922513145774088) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 100066497609782) (lf 9002857882564526833714) (lf 1368227)) (node (lf 1728707) (lf 6442876956) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 1004403881905946644) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 76971720081420) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 9002758786880050085908) (lf 1597575)) (node (lf 1035923583015338118) (lf 107214866972730) (lf 9003074058645175894072) (lf 1035923583015338118)) (node (lf 15637995657) (lf 131949717749788) (lf 15637995657) (lf 15637995657)) (node (lf 132507192107241) (lf 778276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 3375485) (lf 11945787428) (lf 1155085)) (node (lf 61026049777679) (lf 1116971880478343184) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9150666020136072118318) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 15570108511) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 82814444134824463330082835) (lf 107214597963800) (lf 114360350015526) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 8855401004873196158992) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 927847084676726848) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 1004418179181199434) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 107214061076526) (lf 12617187388) (lf 270363)) (node (lf 35738221977629) (lf 1080969471201902616) (lf 35738221977629) (lf 35738221977629)) (node (lf 16712081641) (lf 1062924286098661384) (lf 16712081641) (lf 16712081641)) (node (lf 3178789) (lf 828737102790721544) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 127553281785876) (lf 4630683653)) (node (lf 1333122668064718856) (lf 107215269625920) (lf 1098987168514752580) (lf 1333122668064718856)) (node (lf 13893197963) (lf 819749696624312364) (lf 13893197963) (lf 13893197963)) (node (lf 7986896947) (lf 129749620613156) (lf 7986896947) (lf 7986896947))) (node (node (lf 11610988677) (lf 10939293748) (lf 945853783786012708) (lf 11610988677)) (node (lf 63225878470707) (lf 7895981161854204739600) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 1116994970222805044) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 1004417078058942514) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182836931263069331474) (lf 136350381572120) (lf 8707773021182350671910) (lf 10182836931263069331474)) (node (lf 8120639543) (lf 6442680344) (lf 8120639543) (lf 8120639543)) (node (lf 1990819) (lf 113258019946574) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 1099000918718709842) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 107214597963828) (lf 129755660517446) (lf 1564833)) (node (lf 532543) (lf 136347495694360) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 891789698409218060) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 891789696731217932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3539303) (lf 846758099712180244) (lf 9597689991)) (node (lf 102816082649227) (lf 1117010368419266646) (lf 9002956974950468698186) (lf 102816082649227)) (node (lf 61028197556295) (lf 963864884297777196) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867109) (lf 14966669354) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 1098981670956531748) (lf 13892706443)) (node (lf 64325255864371) (lf 783705508321542160) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951382) (lf 1080981565829988404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084845) (lf 1062972119954849848) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48930482233365) (lf 113262784528412) (lf 828755794488393770) (lf 48930482233365)) (node (lf 136352328261814) (lf 95661001654296) (lf 136352328261814) (lf 136352328261814)) (node (lf 134156258181349) (lf 136347764326496) (lf 134156258181349) (lf 134156258181349)) (node (lf 3178765) (lf 846751500763168776) (lf 3178765) (lf 3178765))) (node (node (lf 2214797329) (lf 131954482479156) (lf 15838576728) (lf 2214797329)) (node (lf 869299194305118368) (lf 95661001654300) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676909) (lf 122605478903828) (lf 15906676909) (lf 15906676909)) (node (lf 3473723) (lf 127552744914956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79174032212100) (lf 3195253) (lf 765703198936973348) (lf 79174032212100)) (node (lf 59926403915789) (lf 1117024662070427760) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 1116988373152989230) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 12819333180) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512728584) (lf 1080953530431176720) (lf 115454627168292) (lf 10035389081661512728584)) (node (lf 64324987297813) (lf 7600896307069098344464) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 963870382258569270) (lf 794719) (lf 794719)) (node (lf 1007679) (lf 14965997636) (lf 1007679) (lf 1007679))) (node (node (lf 3959660571) (lf 864785697394393132) (lf 127555295051826) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 136347495333912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781959) (lf 9127583752) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 6789167505832317108232) (lf 3408153) (lf 3408153))) (node (node (lf 6778363941) (lf 1080971125167358006) (lf 9002956961756329164850) (lf 6778363941)) (node (lf 1459221259480481796) (lf 864793387331960860) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 1004411578487455764) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 747678904554389524) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f49be53b98bf218c29dbc1112723019c10f537d99de278c4f0939109ce338425781590056061c9be53b582e24ece4248781912a1e029c8d2a92722338215ac21b044215f415a53b1a4de08842bc8428a75f126408653ad80ee3daa9d5c2b101c2036403f47958f2a06da9d4c03f08014e9e9998400a74b04641ff53a38ab616849d0c5310ce11f163e2889b10fa199a3d4c8950f514e7e1b090a08fa322543e8528da51a0b0a9cec5f90c554e6e03b8f82a733199c9cbc401272b1ff44425393822e0ffa9c8c4e719dd4e3e3bc8884a71b019c9c4821e8d8f018c36342af8e4a0abc0e9538b80de160c20c538981c2037401553878a66007c10f538589fe1cec287538388fa316a9c0c3cd01b24a629bfc17f032d4df606a81d2a6f7077442881970f231fcc3c8536b83d24daa289c4ff0a253f2680e913703223f229bcc5f50be615029bbc8491127225444953758af216829b9c06326e3011403f536f82261fd21ffc3eb007e050499983fea6db0fdc25e536b89fe1cec28792df07ad4da61fa85c10a810e061e48380a6cf018c03f53658b52020c291825110b21ed63f287b4a6c7005c00f807ea6c34d6c9ae535f803601fa9aec06304414d6e2c0857d0e490b0e0fa82c2a6b30a047dd5357a382472c22c91d4a6ab07dc2bc821ca50f03241e185eb0e6e120c971861b0f774a1c3dd535381920a9a1c1c3c907054d462e0809b04d14d3e39486610dd50ade1e682b6a69b07cc041824ca6970acc9a4c6010bfa15029a3c4c109e14d160f9808304a54d0e215842908d610623a3c2790e8d4c7621582f108511d7e2d481f301064c7412992830ebd4d067c180f31fa94cfe8178f8302c6463a5c1cb83267e4d04653835319614d0619c834119994cfe5c18b7f16de0cec5b9533d8e2a1c2c362533b8e561baa1fec03b07f94ce60f9808904a51d1e2a785a907d607cc041803b0e8d1ff642187fc8ef3210c3bc533786aa199a99ac55d0ce14cce3ff877b8fca1dea998c52f0a621b72997c5270a521b72937c58324dd4cb62f583c501920a92995c8a1114621ca994c0d9021d4c9e2f585cf0c314c9639783d4a64713fc39b84830a214c860f583e4a63f0fac1fec54f07f94c7604192c4a6370fcc284850708314c6635a86bd0e494c5e0b18140a62b0224128411391361f12086c113037a0432896d03302c646ba844d12d046208ac844512da25a089c8645251a62a15542a89250a62b439c2a690e8a6274294113911aa62304c4259431187860c42987c03507fa01e43abc7570fed4b6e1df92daa61b00d41fe530b87e601a40728418a6130c549375307805649d41668326a60b22bc3dd530382c64c068018227202d065627f8511032a4bfe42392fd91461e2297dc4eb252d4be639b84ff0bd2119430d92f7a50e205a97ac1eb01b20442979d0ab25e3447c1138f8ca5df16e4302421f83ee087a937c1f724dd0f9e1e3873f06ae0f9a976c3c707cd4bae2ad86bb0b414ba60d580fca5cf060427d52e58bd6186a971c5eb04120a9a23ac50901ca11d2970c4ff03d24b6c28892df8fde2136427884ca5bb0f0c19b92db83d20f6296cc6d703060da296bc3c90db617cc39252d58b2e1afa969c65702620b52968c0d903d6042a967c2eb022e050a966c56f00b6103a3abc89d0ead4b2e2fc862ea5930bec13e82048d8f01bc21446c38d8e1c3436152c7905622bc3be52c5805e03cc05552c390021fd21fcc3eb07f14b0629188651136214a95fc1ef007209fc10252bd8b4e174a200c3eb08014aee2d482790ba54ae61fe85d5256f1fe4433c88910cd4ace17d86e50cd11eb695987ac8e9b1d3444186688e8f094c3d687470fea100295ac69302b20c9a406c80d2567226c3fa52b18aa600fc20052af8c46187c39252ad8232050a955c55505fe0812954c69302b2137a953c1dd036e143c3c988af10891dde4378776a54b06dc41c88a30f294a8e35886b70e494a860a6867502ea1ab494fc785109e225a94ec48d253717dc31752998bf20ada94bc3c3029619dc18986ad0f9a22bc447529581220302949c579063601ac11046338242051a316c62d0e1e18ca948c6db06fd4a3e2a086050c921c92090c1230242074a946c7c5113621f223ac60308e94a2e1e682b4a4ff14243018478800f001c001927ea513142423a480990862022943c8af10e14a1644d880c90031d1c40050998b52169c84c528391361eb2940c803101d20a63a6882890c3159420647498e922182401c749100549fe2d384368ea31d443d948158e56186a158c3cd05611d463a888148f4f226c3d347af91121eba93ec66509de1ab293dc10124f3212c3b5c8770ed549de0a98157005549d60aa815100550f961e383e4a4e7032407f52718c5e1564318526f80de0882936c7d9115e227a1ebc3bf07ad482609282d499f3029c07b4b83a41233e41a68335170533e69048cf906662e82904c347065e0d145c450c79f9609fc8ac50b79f7642cc13c90949fe309fc7f142f18916106216dc2db05e2431a7f2cfe51f7a0ba47f842f1a412437c16e91f685b742dc17882db05da43128f4d1e905e20bb485a520985be0bd485c51f1a1460ba48b850c7a18e42de8f882e505f642da8f8d0d705c247c28f4d0a105f64652863d0c723d20ba490443fb87d60fea935c27704fa4252934c1e907a9) (ReplayFast.packedGroup 6 0x139c6709433882211dc38d84e0a863036ca17c0bd021d187630e942d95e250ae2418cee8c3b11ec0f580bd021e036c66b847d19dd185e30e86f50c2d50a60ed9424a84f211c425886d10de1bb437d8618a84b1ce41eb54238932043aa10c0ff283f1db43f7541d81b24a2aa0dc73b07ad50669919417a5fe0662a0ac0d927f1504e39d83d728234b7c288540f8196118aa06c86f0c35502e9ca866aa7ab4f5407e54098fe221eaa03d2fd0efd50169ff85128f0b1e143f754038bd2186aa00c51127ff213443c53fd902e1d929fdc0d904aa4fe62fc928aa7ef180c94553f58bde0a9a9f9c57926b94fc6423886d25fa21143ec8387076232fc0bf86d106d606643768243013e171414853ef81fe1dbc30d478d8ed61e329f6c8290ff54fae24f8ce927d31b3c27c53e7a6561bb29f2c50f27c71bb49f0c86d108d4f7e99193dda4f203fa9edc22f21614f6624b862ca7af12649e053d58196335a9acc5f726b24a229e9c7fd0f254f463da8796a79f2154422405f80be01840e953cd8e9e1e4a9e5c5590b4149ee241927b26454f260db8858a78f03f430c876f8ede21ea9e2c5f708ed4f0e0d58198a763006403f4cb1841232c29c6c55327314d962fb8628a6c31044270535999d210b49a9c6cf11114d2e06580fea64f42942a990b4a64b1cb428753179e923e5413c8f7ca62b1774965530f893a18b2986c5f905654c1e3f18850a5f704c432b82d6a5f301dc5bf52e783ba33ba970c78102e94b76375854d0dd90abe1e682aea5ab07cc9b252cf87964c1a953c4ff254d4ae61f592b8856b07dc15a52b383ee4ec2955c3cd26954a860fb9360832b07740ca529787d64c3a934c4e9254133e60fb938c917300c498b48b78e564c9a45ac341252d22ce2aa92b291630efc97048af86824bea456c47d25f1228e0ec8cf88ebf09e43af48a184fa4d6244ec3c526a5226e1df9324912b0fac986488d8b5e4c52445c7410c5d222628092e690c30fb44304883807a4aaa43bc73b25b921d601f92ce909f1a1496a43d9877e0f62152c3c50549093e0f9824e84a707cc129425183e6094221dc3ef0875210e0f292728a2313fc288440987da1022207c3ed081d0c4e1e18312842b07c410a42a7878a0a9a150c3c5054110de1f78436861f0f0c18742a3878a0a8a126c1f3049908160f78204858f07d416342c583ea0b12160c1f5058120fe1df926887ab0efc1ea43d3877e0f4a1e8c3bf07a10bc61f982f08fe700fc1fd44a787e2129a205c3ed081510361f6840c89470fc425144ab87e212aa252c3f1094913ee28084fa88c7141423144f78a0213da3b9c7f30ee51fc63f987f08fc71fcc3f147d78fe61f5a3e1c7f30f851dbe3f9876e836f213c0db411f909e047a3c7c84f0f1d2076427881c8fcb213c41f476d909e1db23c2c84f0f0900363f2800c8f4b1f943d247638fca1d8a3acc7e50eb11f263f287c88e9f210c3a74835908620d2437c87710e9206e43b881a8f7f21dc3df47b990ee1ee23d5c8770f551e7644a879c8eb722543ad405d912a01723e5c8950f9520b644a882c8eab228c3aa486d9146228241cc8a310711f6e45187da8f6f228c3db4855915e21523aec8af0eb91d4e4578752906f22bc41b482b915e20aa40bc8af102d1f6645787d88f9b22bc3e6468190de1a0242fc86f110520ce4378832904722244114811911220423b0c8890ec117c644e85f0906322744184821913a20823ccc89b0f311d1644d8744904b226c4124709916a1c2242ec8b90e11216e458870890b322dc384485791661c2242ac8ad0e111a06445868090a7223434045f190da17c22b8c85f0ae11e7642d85708f3721742b8452390aa148a3ccc8530a451e5e42c85228f27215c29141b78f3606da3bac799036d1dce3ce81b68ee31e5c0db475d8f2606da08fc775023d1d6e3b9811e8eab1dc408f408b8eba022a3a9c75b011501763aa805c801b1d4c006474f8e9e00323a5c74b00191d163a2800c8f13077427f8511108e228c3c4817f032e228436886eb108a22bc3ec82eb06d14b260f7854d25910da61e0836886d70f041b544f98a0213e2268c50309a1135628184d489a7140c26944d78a06135a233c50508cd11962828464886b0fbc21a443987de10e2219c3ef086512a61f884a88a1f13fc287450d89fe14329c2c1e927094d760fb935ca6d307e49b453098b064c22991c1e726454b6e39d92daa67316bc99c53c183d64ca2988c65726214ac61f592b0a57f154495f52d987824b62966c3ed25994a661e69298a5230f2494842b3879a0aca15cc3cd057111e6284847884c707e4131426783f2099a132c1f904c911061fa8440a41307ec90444738a1211ca238c50908e111de2848476864b0f2c192432987960ca2195c3cb06550e161e4838486ff0f241bf437d87920df2110c1f7044108760fb821c844707dc111426983f209a2168c1fb05a10b560fd82d489670fdc259421b83ee086a271c50709c5138628384e089bf141c26f432387960c8a193c3cb064d0b660fd82d885a707ec16942d783f60b5a135c1f904d510661f9841889b7141c26d44dd8a0e13721f0c3c707c10f8e1e383e287bf0f1c1ef538b87e64e2a9a8c1f926a14aa628392a8a5a707ec96952b587964ad2949c1f725254efe45188a10dd54ef6022935f028d4eee2ad8670a6fb)) (q (ReplayFast.packedGroup 6 0x111c3174ce9a8b20f62670c3c92925017e022805f0055335e02f807e999b4f842874c37838a04425fdc5c1251102e65fd80b9199a076c67b94830fd221b43f7878f0fca1cbc1d38ce903021b3c0cb86eb09f22dfe09a865b15e3127c25e461d8fca060436781b7098a13e205cccef19ee2bc430e94a719e61cb40f58bfb017211ec23e8cd701b650bc61b8b7f075e173ca184af197f62bc46708cf6a5cf4bf40cc4ce1a5ce33cc0ec80b908f64f540de8cef16fe11fc3968cd70bee4d6423b88370822211467084e70a1d4f569738cf30e8218741f252e7a85602e265fc1e9282502e605c8cf698ff096ca5440b997f602e430e944b18fe07140dc80b9285e4f5263fcbfb25ce31fc9ea80b90c3a02f4a254c7f97f631fca3e8cee98ff4f5405c861d108a214498287f1290633349e08c7f197e512e61b83af233932fe9ea81eb01721874a179321233a512c385839b048632faa59c839108d52c603b80fea95f0f5c0cc94898f1e1fbaa3dc0cb01f95186a308400997f0e0c65f53d595e24f54a448bfb186e02e430e947aa91333cca448cef16fe52c4425876b295e027c03b8100a96351f467b54af8c3a177414b53d597f6187457880b927aa30dca3dd19d075e33daa3bd47b04aa0f940dc81bd28ed52160de83e4a7ab521463f8cef295e521463f8cef013e522405c9323109611243b5847527a952be05c873717f64c8c422884b102e20dc43794af19ae17a406584630c3210b42e28454a95f11d430180e5085a4df46748cbf0dae2222a42c61d19de52240649485013e52b607e876b10964c8aa42c737290a4c8aa55c21729530b2401554a78e824c82a38c17f28e152960c281d28173126405c5471873651c2a51c76b0ee9528641c8818a93f144c9d98176a93b100c232548d8bd60324422884b260a1dac437932d291a03f2a4dd47926455266122914aa92f1a2c39254958bde118aa49c6d9070219463288724a9231d041f2548f8bde0a92a46c2790c31522e4268512a913079c67754878db60e0aa42c5eb108a212c982886f265a186412185c50525520e1d3872f07ad52060ec947d0cfb0e6c33e547f819203f205cc497017151f63968510817333bc6798af117f633dc39b81d90a22211498287d9017151ee12a870b0e1e0e0c0e2937ca8f3212c437876b108a4c1406485eb25ca227411780fea8a70e9ca295477a6fa51d638b838281731874227844d01720ebc1cd8c37197e0a4c12a8243265a31fa05cc61d017230dc1498243265a31fc12a8cbf28e705fca38c6d106d551be2db8264a8db1cbca34546b8e8218c2a34c3d70dda519e43687e8a8cb144c9d98174a7c71cdc9f19322a8c70ac415b85fd04d151863d287fea8bf49e4289545da60a1d92a2dc2590b8551663c28174a8af49d4194545581a61192a29c1db288551461038312a89f05ec0cb40b983ba120c05393232832212c0d5876b01f902ce05c80b3005551362ee862c8cfb1b440bf83c10e5a077427f8845108e1f6497e886d06d60da40cb81990dda1bac96e80830b5218ec08b85d310ca4a0c089879904a20b0c33e85ed10a9510e2419412a81f17a4a07543b87ae507c07e53c38db24f0aa13c0d702214f0e0c282cf07094df612a928aa5f3502430c52e98f161e040b849e1a5fa1e523c8c791115518764f092e90c3a125ca134cb1830613ea4f1c26b052127869748bfb077a0edc1c38cef199a07a4a0d87e7260a1fbc3c787e50eda1fac3d4847b0c3a32c4578847f19ae17742fb862d0b0e166c2ca92f928864f0c04f80ed052227841218255083e31fc23882a5085a1beca1d49e19f2a0d8c4f189e11e920a4407692bf0486097412a836d0f3e150463f8f81022618d41508209058132c61c38cef199a07a4a0d87e7260a1fac3d4847b0c3a177405e862d021a161c039937d0e1a0a44121825506da31fca25810f03762dfc1b0834f064e32c411f544b8186036c15285ef19ad510e120834f16fd4df630e85dd0c5e4b2c94e85e318fe335c14880d304860a92974d44319ee2fec974937d15e15126031821ea8871874677937d15e211fc66b85f728921d041e389e313c24a7493886310bba175c2ca85410a120eec36c87250ca2111c9448475038a037c1338384a6fb18743a0944903d6510c67b8cef07764df45fd53eb84e644429bec74103d64bb41ae8b7f03ba0cb41e3872d13c62784a25807326fa143c42488450f0220dc0ba81a9029a33849f592a8a6fb01ec2738ce10a0e4df2a25c1eb0e824bd40868111017602d422981c901ae10ac015862f0b2a0b2438d821f0655512624b861ca7e34f8c28852e999de079c39683870a22211c42592fd0ed64ba405393f0a5d34ba40cc5427a84e3332a23c579043d51160a68174a8870ec42ee942f017a222c96580d5052217cc13553c3a78603daa20c403287f161c0398428a87b17a4231543b911233a2a1cc6cf09f550de3f288a8a8330774a0c542796fe0d841a7918c8c3b33cc67b872b070e2fec30e8cef03ba1444a099427199a173c9f8d3f1186d50d643c861a8c3b11ec6798cf70e56187461b85cf19de120c23e8af119ae036c5bf8bfb070e50c667481dd03021b3c37688a9109a1f9428784fb09ce10b4670942d882211ca30ecbfb19e60e1c30e8ccd285a50a43f7884d08f633bc23e938519ae036ca1881bb16fe) (q (ReplayFast.packedGroup 6 0x1e8c3d281130ef2050c10882c5096a19146e447a18f42376c17082e71bf1376e73f85570082379a3d0c557008237b475982f91bcd0d6e2ab804106b6376c3d08de71d651e862ab80410f423bb46f3d4612ab11e866f38e7f022e18ec2ab80410f4255626edc35b0aae01046da8da31b7237546ed8117040a18ec3d0c79f0f461e8408987791bcb217c162887519f70e6c33442139b6238747418e9504260a2c709421384260d6c7518df30aae0104a308e9d04090d6e67d8ded05fe3b3a109cdf31d5e084c70782e71d91084e2ab804108021ffc3d282131bda3794139835a84270b9c1098e609d5f155c02094611d5d084e13982129d5f0f241e3820504da0ed2709c3c9078e0ed2705c1db295d37ce14295629b5b066435688930f1533ee17482e71c250d6e2ab80411c8a0f2c1e3820505ba08a46f9835b0d76382a109c557008239141e583c708021ffc3d2820505e608a4757835b0d763b12108c3651b5a045c1f583cb079a0f1c1cd838d19f6322c15f8e4503e20f241e6821304221e5c3a285a3010209aa6eac26d04de09f46d6946f1ba955862ab804108015566102826d04de558c72e45d58b521752434c85f10d1146628c84008f930b143e48796a72f17141474eb7a72e19a2029c1f1010e014c0064ea9858655643e34e959c3a0aec74a85570aaa3ada74ace832b3e379cace86972aca3aa417f92b10ff6217c33386391d293aa6ab08ea8ab4716a42e9559dab46567472255a588024adc2e955a387960f1c1ad55a188024fb4253556187920f2cab0559f87920f2ca66559d844a39e274ec2731cb9391670e8e9d046a3914aa08d7cab3705940a05595810a10da74ed5951d39566624c8110ab2f4a0421b55959c8a0f2c1e69354ab27192c2a04809852e0a342db826a8f2720243c953d18b5e4f4499c5591a506094a431d55910c5550e3fd863b2a85563e298821cab1b14dc3384f0787920f2c1e682d305a214c400d82229d6f0f241e58f072ac23adaac5c09104d5562604180aaab0f170404d826aab0b16bc21b548ba9161f52ac1c4eb1a8955de2a382eb2aed5606253957f9052201aabec4e909d62c72590cb21153e139c596557b87960f1c1ac4bb389822ecaabcc50501a606daabbc63b2ad155d62c1806f044555ce2cf86beaae3155cab3556f8a96559e0209566aadb1594204556b811216bc21c55698d36199aab3d461040955961e483cb0262195c16c556387920f34aa9546f87920f34a37538f8c76045c9c782c30f8e044c3bc887d266f4cdc0a0538f867a0cfc0a0938f0ccd558632682d2aabf0e34660555d8c7619a2aadc083015d55663fe8400aaaf2fbc5f6838f17f9555634d80b8aaa7024413155518aca553e028840eaa9b1a7c05c554b8c8a04742535545aa8a0812aa4c85f0f41551e31d8666aa8b1e84aa1c85f0ccd55061e583cd2a7f018c10d53c5892a4f12a94c4e92a5154f61d0889aaa770f043688854865f0e3c0a7867f057a0cbc188889b0f9a1f9aa1dc73903ca50eaa9cc1f903ee0aca328c6550ca1487636886eca0ab415490e82ff2199513e0159389289d32d665a8bfea973161ca5c8428aa6f122c23a549581a6525265acd0f075a32d2a63c6cf0e5a0774a3e83ad298d118e0f380cb08c6144a3abc75707f5532639694c8aa6b035406b802aaa67507c1ec553182fe1b441b4552f8d220caaa3dc1e708fe51eaa96c67f029e0c4aa95c3af048a51caa94c14d0cea1352a93c7d10fb9549623e8b50aa4708c485855218aae1002a8fc73f25d952a60bf839b295251caa8ed0b30466478aa8dcf83232208d48504d5189d6139c6a8551983ba0604a0bd4170a1d54061a09500aa2f0d040a58677062554567ef827f2161544e7ea827f214154462c79402aa1f42bc8ef827f1fb954362f48854aa17173c377550984664772a83c15909c551960f19464a7e31b3c9f8550583c605d2a81c6750d5154060a594fc825704bc09581d2a9ff0534a7ec73303c613aca3254fb83c20e84397834507a953e638586d90db649c42a054f78e6e173ca6c4bfb84ce17ec5fd4b199632356c598847f1a812c6658c8483090234f258ccb2d08fa2c62a7ac60301ca11daa76d4ed18e54e562a98401272a1992a79c2711c3953c68518fd704e2452aa61c14f298553be04894eaa9db31bc2418ac6a9d716dc133541b83d2506a658c6d7196153a60538fbaa95352a40cc54e78196076423f94e5a8fa49e407e40e181c2085c15b54e383ce13fc07f87650ed61d74425815d0a25538602180c0a98b180ca6254df8562072419554dd8b7e09a2a6dc13903ae065aa6cc6cf0dd94ba6974819ca9af52a40cb54d585d23e5a231c46329a7206c42554d1857a4b62a67d3e12675533609282d0a997056427054c98a1e531e9f086ea90bb1f5c42e53f18e5a4fc2a62c0e5056d530e33f8310a98311d49a893f6a97f211428854bd8036051a3b8c77102e9501ea038192a78f1cac0ec85cf014e4f1aa5dc14f0cfe4f22a5cc07301fd4ff69fe80fea96f0ba41b454b58f220662a54c78f0fc11dc63c08770a92715242005477885a027c22a5459808e0302a27c2572515512e1e087d90eba0da40a482bb064d50c63f287e0a85f08241989116a8570ec4a3b53f781ca4fdaa09c0ab27ab1d8c3ff53598ffe100267bc74f0f6533ce09b944e99df) (ReplayFast.packedGroup 6 0x1a40e95201846e548a233c0d30bde119a860d0c1209a0b8480850c185f20b8c860506fa4020ba4173906ea403412417f91faa0fb41f490082ff209d41f617482e720f9587632882d6925f142406d81d2925b24b4497854094eb1394b0e4a5d94ba139c53a562d8bf61502a56c0c9090652b2458c73b116158ae06584810bd21192b14c09104d1589e2f495a6ac4b0604b0f562383ba065ab10c1e708fe51f2b0fc1dd033158763999502ac3721443f892da9ce73c9cae18e72ac2f18ec16155a185fe0bac7114ee780825682350c4c12a95057e0af83ff897637aa0afd3110806161c0af86a10845057e0af8e870a923b9c761811707fe0b9c71d4ee782be391cb0b80631d0e152401f84010fea4a0c28495b50c9a3ce471d811903de0ffc17982f91dba3b9c18a8db904360b54169852f053200841b6844103fa39ac4468f20a6cf045c17383fe8dff13e437f875c8d4311ec0af8e872622152401f84010ff620cc3ff877b0fea20944008dab09fa12d49b3840f09e213bc005805900aa1a8409e81dd0a22211474b84a50302359c3ae5367896a586c988415f9c8e585c98884030a0e161c0af864b0966004caac936682bf3a6c988815f2c37130474b415fac2e3a1c9888549007e10043fd88330806141c2c3815f09da108c2c784971a91057e2a4803f08021fdc3a4807302be1fd44008dab0812103c02a858709d6164423e87370a22212c3b580ff0806108c24c8507155a04e45745617a622585620195ecac1b19346da55f38c9a19c26d7c2731b5d20ae415888e9c5338a471182f91d6938a617382e31c5157c60008400a51b045c31d928d2aed57b62c38428abd3141c28495f0ab37141c28495e8a6233a2c28485072716391a759c1192b35370608981f50f320b142d18eb29b57161c2b085670aca57b4b0c95cf1ca237049cc8deb1b5658342114dc18ace1594af696191b82158472895f305ce0bccaf293112c2d57b611a95f2abd712cc25e55e780360b52af2c5070a1258726e0c5650ace3704af3531b807e10043fa8113022e0b0ca8b83fe9b8315942b38dc12c2a5792988c0631b7137062b285670a2a14742b085072c3e586c1fb93110972192caf695eb096600fc08a801b08020ffc98d87f502c639446c78ebb022637049ae561f8a2a1474af584bb2bda046401f83ff08021fd441284a709ce13a42b087210e22161c4ea89d7017219bc33685410b1633b42eb8629892e18a2b0ecebb27163922b0dc5070a12395c9c58f10ac33141c2848d8f271635eab0ac65b0aca159c388871d0b0e5852b0bc5070a123b549c58e4aac2b1afcaaa95e69b57141c2848daaabe7141c28495f2ac2702441335611808e57f2b07c4591d1952beb0794af16f5583e27284eb16ed58360849372ac170d6c2115609889e108ab03c801259949ee0f3927aac0b56d474b5603823a19143e45601862a086aaffc7ff0ec65622738c27f04e239c29cccdeb1c423a8425d80391d0e3a6c7569399046a36029ccc045096e3a5c2a5869b0c724e641748e752bfb04940a355fb88b251ca67dc39319f557e625d8eacabbb57743fb55f78b6e09a2afac5af0f3157ce2b385652be3385c9c58e2cabdf07a439d83d925be4e12a51d4a301fd57b628385090ace15946f1938b1bfd517e23f80cb03ce517c07f55eb8a0e14242b385652bd3393c9c58ef0abcf141c2848e5927163c4aaf2c5070a12396c9c58f18abc71524af0c03b015e4d663b19358abbf16dc2f055dd8e921642aedc12505ad084e2ab8212abb309e4aad95d7a7aa4c7aaeac6a51126215aae9c51f087151ce02d856f081934e62758d389ddb078c399850f10834ddc35647e389d6352a029c63b0ef6154c1f582eb10ea045c334866703ae060477682c5058613e41cd814b107621043e887e30ee6545c0299472ab07141c2749582a76b05340f184e70e5a4ed428755d186aa49a2ae7c065263557362a783f8ab971fd41fc474d8e9a1feaae4d5bb0281571e226842aab8b0d8c1db52b98a9e4ae2ae1c5092b83026cadfc5c1088156f632682d6ab771ddcadcc7fb07f5117e230845f2791034600c80c0819f033c0688744ab6f217c33255b58a0e5182a47c0d3291d56ce0ee95b1ab4a1442ad7d333027956b6277883190621fdaad5c7390bd2079424095a9a81a0f62ad3c73709064c8cad2d3ff0c35567659183ad155955f639c83d2aacb125c318540da81a1fb2a9ec1e90e761b3c1d0953d28cf519c37555598932108aa83c6070bc152be2748cdc9bcb18ec08b84010fea1ffc3fd81130ef63792a34cdcd1b6e51861fb93109b830c1c1614dab9b824e2c6d546ef8e5a1bba7adc72f0d9e51a27a8c5a71e9b153cad24eed8c861b441624ecf892211da764c73d0d892c86abe8b209d8b151cab44eb386c609a2757c5791b713a8e13f88829d3b3a7417482eb1e993a767a882ff1eb5384e2db8e129d2b0db49a84e8386da0c541684e7f8e7a1afc38d86289cc30bec13d82049c270db41344e0f8a6208826fcc69b0b2137ce133852f043d37b607980b09bcf02140554dd5810a37526edc051081937562d384369b9316a413c93449b730c541104db5862a0b526d1c09901360e0a3d0c6932a0d0d6e20c80650855084e02082048423387474a8e830082155c109835b0f4236d46d18db91baa0b9c08b82050f3e)))) (q (q (ReplayFast.packedGroup 6 0x5cd61c4839f0742300ab82c1bb2e095cce5ce81d718115c963269724ae6307e41485343a68615ec214570f817a04320cec39f2e1e52240ce429385260e0413544b18e2e1c6c29e84b0ae5f2f7c1d38c80980330045fc838d197930061cf838918015cb61cf83a117d1023e047808d03a55a9e391872105560ab4b53436f825a0dbc168572b8b76099ab94c2bd298514369ff850cae4f0ebc0d04c37837230dab92d6dd09795c8e014802727864de2b44c3f72d115c8603e810cae3f0564b6e832aae3b07141c2570183765c02a95d52b24db49b490e571b82920caa9e7c4ff279e592a3c8c6cf03021e42953c181254d12c632c84b100555c661de8380ae2f249c1a089eeae2b126421254df83f207dc0fd94deae270824a9657118e1e1c6cab9570f83b60e7c1ea570d83ce11fc289570b8a6214dc3024791832e1e449a755298376137a963d2c72a515c261fb83f30f422622b83c327064a055410f560386fe580c1c0569d8e5a04e4b4e570583920442b81c35d2cc55c060e4810eadff1c5c38d82cb2df35be419556fd89360432b7dd62f08a91aa639481dd0d514f460fa93d0a7674ecc28756f983860e12b7bc047028d5bd62d885e0ade707dc0fd8324ade316ecb0946a9875a1aa2b4ec1d70a1e2124423878125fa5a740b846a98cc21aa428756ef8ae61682a6bd531073605fca6b56ed88225b4ab16c5ff2c595bae5ec83a718e95ba63f587cb06055b9e1d68bceadcb161c21556e3895a137ab70c3f707e6136ab6fc66d0a815b760fd83f70cae1502b6dc90f12221502b6cc995132e15024c7c98d131e1502b6bc2e72ae15b5632b84bc8de707e40fb96548d5f49dc27046ab8d5e1bcc35556d3895a136aa7fc07729fd5b4625692a895e304d457856cf8bb64c3ab66c0e703a51aa64248847112621b435486f9269d5b2e04a8266a033082480c56c9a58e5412b63c6cf03021bacb62c791032d3336666921cad871cb4a324347ad860d4c1a38b48ad872d3c1a68c2cad83075c93456b98b365ae29dbd449276d09961b68264ad7f1ccc28956bd8bb618b2b5dc7292a755ae62ed93d8ad6f05641955667841222d2a31d66728c55ad62c78f68ad671c3c38d86bea6f701dca8050c3a6f61442809c48308fa2af27b4d07d2026430c886419b83363da2a03c17f280d430e17582ff218521761e1867f10ba54b2b58d2c702e95abe1d39384ad5b070c19556ab829658caa08c3a317f120fe39d9411107d522e399948aa80f04e4a0344d78cea135aa45c1e329155a3e39b85128a1b1cdc2865013a0fa404a837d06f2d1d501e0eb940702e15aa63e88312a917545c275948aad4f59ac0e956a58242056ab51c0bb24e95a8633b83410d595a7e09681d2acdf1b7c42a527982b20ca207cd27901f1407eb378c649f374064174901e9eab04b4b3e489b83b60e9c44d4e9d90721fa20d0c181296a53620cfc13902d9066e74e8f5505ce3e6a0bbc19b033e06720b9c177034205cab4ec1a9032d5a6e17f9570a7c3590c9f0950aad33198409c90628f131cb43c45697a7164c2c15856659ab62f0c2738d4c99ab3354577847f19d94ca6994966486670cccb4b8a8d066a2a3ab4bc341069a2b82199cafb01720ccc54f5695ad2a02e4657834116f95a56b4a834d066a2e1ab4acd0506662f0ab49c355173d5a460358220a6df4dbcb0b5665acca043ab47d0f120160bac85e568d811e0302b45d2fb06555a26257802aad0f1264215568580de087ab36c06b2cd95a0e2758a9caccf0374b334f699d3a3da2b40cd1b08fe34aab3fc14d02963402b35c1c52cd60ac2b3ec36f05ad59ee3e5878aacf31ca433086a8acef13ac63653c98cee052c9e4567580c6018419556738e66078c275851281a3003c068567196ae13945a9566f89d613a4630508385d6420a632cb5b18de139c6325661808e5982b36c31b04413aa631d81171d5159ae1b9809728c559a61b98268accf0244158566581b618129c2d38525be20fab31c1eb25d94f3e36b93ceacc3051cb2fc02101814ba609c81d725d1597609584b2908321042895359a6b2379a058cac309ce2afa056c0b1000602b2b2dd2c31129596623f8c58acaf4ddc289565581b20ac2309c84b10de184a623c3a118e9310e62183a10712311a621cc43072a314ab29c63b2719594608982c4ac9f18ec08b82c4ac9b045cb0b55e7862a579c6dc5603812e099a9e8c3f12c050fbe1f793d0a71f0bdc9c7544faa72513aa4fc1e3293d53e638b94f8a95707eca5552d584f24b52967c53d259d37b60178dec88c711fc2315515aa2a478aa85c72b2a151e261ca8788a543550495055238ae6548ab25c1dd0a1d52b60f394aca75315249d4528d85d64a32751c1ef1d45592601d8400aaf30f14abc564783ca51faa21c1e728854b8e1e292e2915f1ccc457425184f20942b22c74125d93b3e2fb8eceaa630e6ca98548383b6520ab21c1dd28f90ff61f583fc911b07cc446488383de220a41fc73b107d53be14494eea78b036c9e2564183720714087563fac7e590450e838d12e559061c783a712a958fe5038a3d07362562b1ec5491129094604185a904a158ee2a98400ac73518c1315637887e037c23954cb8d26532ab1ac5730aea1c92b19c677062158c6048808d2515534e28894d308c958be2dc8440aa4716c42ac854080d3) (ReplayFast.packedGroup 6 0x194c3278724b0031a2c392865309c55ffeab097fb09095ff62bc8220aff7208c3fc57f98c92191c39253f583b20ebc05381988c53167c3144edd81a64fd276dcedd1db6074abfbc5ef04122272957ce7d1cf24aba342c6850d061502bfac6fb0dd11e161a787848c3317a42408618aa670794a9957f383ca032c39c85e909024fbabf8c67509d21ab2bf7c6870d7d5fb634397eb88224d840e48476afd3167c76457e783ca01dca99d53301fd1e1603b95050f0a4b6a26bc14d09d2135abf2c73f2cc55f8639b97e0afc71044a7a57e183ce120c289435386a64b6a141c1fd05055f7e34384e0afbb0e9c705550994ba5424119822d21015f6e2da8440afb315fc39257d7aa7200ac9c48063056d5f560fb82b8a79b07949e657d383ca0f5abe8c5eb0c321eec15357cf8a4a14bc2f041a183b20ebc05381a0af9b0e84397946729f55f2e2d985e0ad170564a6592a92ce25a2abe4c36125695f1e38587150d7d4be638b870b0c5d057e1b08326828b057c750413f8e724be41e94005828a001409f57c58ab214bc2d993190b4156ce39b95b2abff0fccaff4d09980a34241cd8d1eaf870aacbdf578f8e6e1cb4699577980621002885c55722155d2e2e2978eae3f1cccba556e38d165b8ab55c3412d555b4e34596d2a8ab17bca2a5685806a58ea93cc69324f159c62c19684a973183ca5c461d8a0218723e4c1f50f914c76bbc931ca6875de49a15429a8525a3aa84d123044a42c280fd509215d3196632901f2ce157fe2bd8540a18f1ccc28750b7a56e0fe27e6c03b2bfe100252ed191214208a488b4a55af021a7c35191e4927f295452e893e94ab3f3449a84e914a93f3627584e512593ef685b97ab218e09c47f04fb98a825b6c4c784e7130d0a0611f87a90fd509de7de828104ee09f47dc4fbda12e3ef41398fcca12f09fc84b5141ae3e4aa2302d0fb228208a493145738ae6181291ad0ab2ae246aa89bc411299534f62748d3ca1b748d489b822921b5552685791dd04524482335d5490cd55f060ba878507a15efe03197acac0f581c3fa56c18b1e5b02bdecfb704ea41fa847c553007e423abddcfdf04523f12bdad7b523415ee61389570af6f42ac8e88229223d5ed685197b384524462bd8c351177d5ebe06992e2a81715f410e5401a8165c5a67fc14b029a33fa899c73728021862309c7370c2614427bccf7921aa5ebc7b34f79a2665ebc1128f78a2673e9c1139132af5f08c41159090af5742dc13990c6af0756148f1509784f20a0484b55859f2a08d4859446b8af611ac302540ba8125dfa9e6d42528125e0a898c0892b09443601d938c9f8709ec1378fc2a1a711f45e8508fa8161002842c05b27993e962a9910c94b324e452c84e714dd3dde1188f6a9ecb42147bb8f651eae08b47ae4f779f4a08cc1128f769f4b5eac7d25085a10a08dc1158231211d42168989085045e434a898c235044e44c2885c54f0a92442a926c54b0aa2155c92657ad8afa087ab29c0412ca55eae1148f6eaf5300d49c65327a64e15542ab91b4af4f09cc81057a5a2aa09cc8ef57a1a7b63e4cbd08f58a7b75e949ed9080af4b08d41139122af473e4c1198f58af4308d41148f6aaf3f18e4334579d901a10dabcdcf951eb209cc7be5799a22e3e0c11390a0ab633e448908227215d44be8e9827322a543368d895712161422e7c890af046a47727d5c7372b613dce7d590fb044e45027b0d0cd21163dcc7b0508b845608c484550cda25e43341138fa29ee708947b957978ffa4c7abcac2ab2e555e4e23692eeaccb07ecb325791807e4e32bc7c54f24a15cce855827f1fb549ae9359732af1b456c13990b4af1742c48ab827323c55e268a682732149453e8538273229d49ae935915904de42cabbac5bb0c092ceebba8b3aae67452c8d18273214550a639b95a4a81b1ce4a06942896772cecb99578783d2595e0f0893486770cecb2b57858302588ab8bc73907b10cee19d83532e2d5e0e39c8618a7ff4ffc30b5781a31e477434e91e0aeff1ce430a577d8e721854bbdd40928495a8e05a96a2aef30fcc214577787e61092bbacb3b03c2076c59f5773817a1152bb8c13109795dbe368817f2d895db604f828cae931b3c0c084f8ad8b5b143765307ac864c1ca385657ae92250253ac73309ca595c53a5633ac6606a41b4576b8bba5cc2bb4cb13075a2b92bb3c72909d6143abb2c34d09d65a72936d26d28e15d8e1c9839518195d2e39a974aaec31efc3e94791875a1e420cec1390339540e2749502aebf075cbaec1392e995d6e0f48512aeb30d8c99c5665acca00aa07cc0f90a212106399867509ca2102babc72d29a55d56baa83a1074e2a9abaacab3073e2bcab76c71b2dda58b2ba9c28f07ca02440dc973c9927139c649575189d613a46484317862e0e12ba7d2ed03760ca219dd7170676247aba6c2bd29ad5d2e3948d2eae9328e419c8a00ae8f126c22a567d8e461c8438d832b03a65994b3e574584860a323efc86f0fbd5996391872102525a7a1eac73507a94f3e1e093ce9a9359946a497451779352627584e91a915d162728bb0ae8715ec20c574189325c3ab9fc64d05a9343606d8472980330046658d0d0726302a038c0d700e15cf638b828507025cea59dc1e903ba078c59d573b8b7609aab9cc02105ad1abeb7086aeae6f271c51c8661147d)) (q (ReplayFast.packedGroup 6 0x587a085c0bb02155e7632882d890a71d3c4294e618aaa39820d1c5572c910406022981081f703ec0d181008dcf0f0c0a587728cbf197c2e686e6aec31cbc0c08e0aa7fb032c9fe962aadbf1a34b55c361065113ee28894b309f55a960fe8f58ad3f08ac11786acad27122cbf156338e820f82ae5c2eb21695696be793caaaa3018c15a54c98e82598a187c5eb04120c3c15154b7a8164d5431854b581a611f4be853ff89064ffc991548d872a35da187d761061d516610480c90bd62274a2e80fea82708941138f829eef3ddc88b53ed86ae1a2436252c98e6e5f8424195a4a4fb1cdcbf08483291947e6297853705ae5c1a842c11d301541aeb5281d281534f540544fa5a01247e4173906a9e4715247d24f1786a25a4a78acbc3069e34c2787c52f0a4e1682775c4591b3d3ba6299852b0b413b2e29a852d0b413b1e0fc97d49d4b4aa49374e9fa99659c493c4e9987960544b4f8689064d3a560108011028d39be0f081e515351e16275814d0f0939b610491169ccf00ec1fd4e3fa7aa0fea717c1f301061d1270fc22f028921a633388690ba538460f890849bd3504c44a4dad898255426d3c2291d41367ebce9560827f1cbc2e797f5027d36565478a91057a2a326bbc335057a1b4439486611aee227c3754d778f9a1f64b1948a383ba5322411c1bb25d91f5e34384da8f3b19bcb6f479b879a1804392475ba6f218c23a9c09f2fb9022e04585050a0213fc69d4705a96a1baa1a2c1eb07bd022e382808b08f60d12382c50309fe14046a24345896a1bf20cec34503391c0e34393608dfb10442ba457187ea15c2127c3f50aba093a37bc70f0e1a5faa2e4c59f0c61022e28285010a0613fc23d808b1a8a34ec0d6857589ba136c0e4871b08ed022e27f850114ca141469d85031a8a0fdc045847b035a5bb423b81c929ba4d8438d868b08e215c621e85408a87036c23b44878aea1a2c2a040038a0a1404001424f8b6a15020dac823100906c617d9570835b1414280850309fe35142088d3a834f2084407411f8e7a5fba051c4110849022e7428eab0116150c0518e988007201440088110fea10d400184008147140c27f869b07f220c427640938a0a1404c0a408b9d56028c74f85590ea61fd43ff92850f4a022c6cf8d7730320104c0d8d911b2a112425b8d6f1d4635c2045c7f710421fd4942850509fe3a94c0c8487090a03cc0458da7089238ba045c075006a1ffc3d292c90ff620cc3bd8703035a069c37b850309fe022c17f88830462173c03b908f0f4e13bc6d6408b8a061fd44008505081607bc07492853032150c01a93ed0ff620cc42f87ff0f4a0fac0d681b1036a1d6c03b8231044e093c28e863b1bd238440458745023e1e6c1368dcb28b2024c0488e66849f1f7428188010a0a102c3d292c903de044c1f585430e0a1c0c37e81ad0362093c174821304e617241b58799058215c43eb8312849f1ef40da8705054e1f7428188010a0a102c3d292c903de4a14c0c854327da4a0c1f586fd035a06c41b4879d0f36047c006808b0b52093a3cdc7050e06225c3cd88a28f3b07bc3828703035a06c40da82730b92022c3cc8745023e1e6a3adc0e900ee224c28188010a0a102c0f78543006a4fb43d283eb0e0a1c0c0d681b10462089c3ce88a304da17243cc863b0eb600340408e1128b2372e25b8dca9c2337f46fa8def26123782451c1ef0a860fac10988a30f32171c38186f70a0613fc93e48a38a3e228a6f4c1ef0ffe1e943fa83eb0b5209cc3cc82131147197495c47a785fe0012160c63b05d20b023a9c543112a367c6bb8041263d028e0518eaa842b019421140a38a8614142818215009601941fc87f510022094205981f1e1e12dc05142158a86572cc0e93710147387c0519285303201cc0d681a7036a6034ab097ff0ffe1e9445180f71c7e1d941398753008255843ff87a525921fec42f877b0f4e4a0c03985430e0a06b40d381b5114603dc3b487650ece1ea43e893050fb24bf470882a51c7e173c7368de9211e19a40cc851d0c76050c00296ab00160d5410a823e9cdb0bfc6f44e3faac21ffc3d288831bd1384602092c90dfa06b42d4827304a652dc10948a39d4637a2051d81d00e61c142828501034e06d437b8e3f301a5584bff87f50ffe4a143bd87a5100239b42ac8ec726e23844441826d0c2a21e43b680f71146028c138827b10ea10d47378eeb1d963a547924ec78a0a140c025806508163c5a736ce3f2ac21fd440087ff0f4a1dec94280730a0a140c7368e0d26e2012c032840b1e2939b638285050a02069c0da86f7110609b430a88790eda03dc4518271014609ec43a8e6d086a3ba4763836d26a23c8a71fce3f1c796076074854330394fb620093ed303f14042818639094538fe2ac8e3eb03b141427f84872ff60fe2c0dc5010a0618e498f93ed0945023604680932511606628285010b4e10caab6c5050a0655b2c0bc83309dd60560428434b0271404281811909496046093802ab01f0144205580d8a0a13fcab097fb090d5ffe28284ff2ffd602e32282c2b013169c21c58078e6e1442ae8c4830902334a41fc1e9107d411e1e586890e4916660ef80772ba1164e2cc85930a81402680482ff05d2411aa6ec68f09c142ee1ba94dca013402417590bab00b19441695431a86251c2aa2c5552a89600e03b819a8c9f) (q (ReplayFast.packedGroup 6 0x250433886612fea42d247cd867120250ac47c817f12452406282892a91f350ac1e181d9128a248c1cd88f9036e1f84a9882bd123523e629e852b0a7214cc1f983f70292053c49684e30d0e25046bb891a91c32344470899b0a7a14ac29c8533131e619c4c280cb03b211fcb21884b0ed603fc03b891091e30534273946491c3009400b80c111a2619c47088f129d207f44eb48f1804a005c06088f129d207f44e548f1814e11fc24b8fda91c32344012801701822382472c72b0b9e5c9a470c52b0a72178405388e11f763f842e781fd13cd2386c3789de8f1b1e34b1248d587e60fdc0a5814d13f61e8452b48d191fa2344470890111aa24243a088f1285623943c488dc91e311ec98a48d591c224043a080250a72235413493f9037a0eec1f248d591aa2344c3e88f1108e23441fb88f90302238448087410bf2077429e852b12121cb4367964308f64b2ca3585c50b3e5b143388135097923c646888d530fa23e40c08025002e03040ee92fd10da065cb0f89090e5a1b3c37686eb0b8a09fc85188dd05d63ef41b6909e91c323440ee986711e217a439b847d0a22211c42692fd10da61ec48288e111aa53dcc3ec3a911b953de47c94f71211238639f986711e214141f983f72856239446683c102fe61f442c867330fe61841f288e1037619fc27188f4b0ff0e1ca6d88dcb0fb1b44484587b91a2619c478847d0bd2163cad95879b0f229e439b8a7eb0f31cc43998a7094332a0c4ef8a190f1229c2c3bc70b07c961d62f49132b0e7139c48658718e62163c2cc586f814e07f47dd586dac861e2433e54a193ce0af44ba8029002e25140a38139205950f6a1e94a1111161ae34396e093df0fcc1fb86770cea27bc3d08a26a973090c983498191da52e4519986b0b8a17744c08a3f12b61cb40d08a2e8c531cf4314586bb0ce288c47694b9146611fc0f3895b30da4b2c3938a3f0a22211c97e986ab0db125ca5c586b87ea115404f8a2f138e0eb4b12521d87364872a5cc8ed147e28dcc338a230bd2120406583f31466079ca3e884b2266589c3b594b8b0cf180cc3358698d9e28bac33c3f307ea039423c58658bee11c2c31c48d08e149fe072927eb0c30d5c1f0585f86ae1a2419381bb07cd047e2cf811eae6b49bca62555f874e555a862d5572e6a557a80ac01300220622802d00505f64142802d0c5202a0b9480250c585c60bf4862585d891e111c944585b850e0ef2c2cc1eb07cd5feebfd8488b0af0ddc998585583ba430ac29c38f2439026604c8440a01316fc1ba826a9f4b40247d2559387e61054ac992628b6716c42d98724b0a313ac0a583412a095b3604796ccb09f0eb4bb25827b04e0f92c26c41522831a4c8a05845b08a4aa2bb1d763196941ee83d901105d24132c25c5df0bb21502a52c2a9294a57dac24c3a31565611e9a485410b6e4a2ac22d6dd2f91610e3858658acb316c42db941c958b2b14b2c8c6cab1b149cac65841a1760f74392583fa9823a92c1ed6b7307704c4954583988ea59c2926c15324c5442e38d870f0d89439e926910b21ce1514872583789061e229f6c73f27d92e365d18395171959deb3b8b58b06b12bc931583388de1152c18c57f0d0e1062c17c4190a5e1102c16c68906551d6e39e875ab0571cf4b888630b0530a1ca7555278a6e549ab68c3f3082a5b442a05827837a0adab41d683165554a63869528b04b192c1275823852e02441475821853259c2c0ec70d0e3618c202ec05d0e896046b1897d69c7f020c01d8e3f01556036b38926f27ee4ad49c557ff88fe2ea2b58c4e9029a5ac426b56c989ca0d540a696c909ad52762fb9742a807036415b449581b617dc24a9288a4c71a1c26f521b83025f5287dc1dd0a21331e5b98cc701720d841aa918f09d63322663d81116e660346658cc9198e43ec23d97fea1f760346658b7330223324663873703c6144c425886f2436498c87d8587084253d4a018cc2a1f760346658b7330223324663921b093243ea931c41f083a43ee931823321f5331e0f187370d12139c662815909be532c381849f0806331c661847d0bd2333ca3e86cf108a534c41b81ab09f1486ec068ccb19921cdcc08821916e601ccc0e921b2cda5ffc0f187370a26519442281af029a205c66287031986532c2f4949cb03b01cc23d841d28ca532cc0e521bb01a332c664921b2fff11f466197ff08e960760a68cc4b023081c5b98073301a332c653935d24de4fcc1ac833d0296160430098110172332439b981d28ca11ec23e8543198560766648b7309ce1b0c6629815896a136ac08cb731996163c4578cc8b01b4ee405c8cc916e6602e275835506c2463a144c5b7051258a29dcc49d0e7a167c9dc57ef8f3a5fbabffcccf085a331cbff8845106e4d4c5f757ff999e1cb428781e316e55afe0f396bea74f4cac30a4005a74e0012450c8a1216609ec7f056b78d265adabfad18305ce410a7d2cfa521d15fae20884930a85549e12c92aaa9a30e5415e94d12a4e530a752cea52715507e14c8250a3ef605c403506384424d54033928a8eab1d543ca504585d20bec17f9044a0a3414417382f923ed414683182e120a103eea0f80faafbb05fc1cd8198afab0774c0394b309f1278e008804313c5555eaab97352ec62ffabe8c27b2ae1525e2839496a8e351c40bf93070fc211ec3c7810f013e) (ReplayFast.packedGroup 6 0x43fc32289a721a207d40148017138e442417581472021271e1f990ef07ea43d487184cd04da14f4295853907d212ec80886710d7644142a4856527521fd43fb87990e92169c2c89507220d269e4d389c3a15e089489049a792a60fcc1fa938730ce05e41a790af238a46f411991dd1256116421091ce8f8b154c31d87c52109267e3448324932f1164b248993901a37524c0c3f308f6108a255c5030a0212aa19dc3e30675253e39f93209147557c86244cd899a42bc29e80290a56005c1fb88a30ce2264a451c38712a60fd41fb898124864914470865b097641a445182f310d64842451c94f13ce274c4eb84f511452606014801707ee5584ab887f5250626044c9c147097926064a984bb1302264c16e82e710d641624c9c953209a0bcc43591ee9303254c29e802907ea0b5c1b1836d10d626041799073267240a24c0d21926724592435c3f30d7655649b144cda15e14f400f852b0a66133491295610ffe1e94109886b0ce212ec82f82e705e647cc9038db90d76436a435d2370052005c441814720bd133685784cd0052005c0a382f905da007c295853321824db482c95f31b721aec80e822920f113364a783f307ee279c1d38179133e274c1e2886b13ae2374ab8923d099a491246ec72d254d21ae06480d311ba0e4c4e544cd87e60fdc0a484cd09ba273a432c11d07f61fd494288250e8a10dc203954a800f153c2d385d310ca21ac94287fd000e10024b6c17904cd256e396941692af1cfc1f0495387e65ddc2148f91092e42bc8d78035003e14cc1188227231e44844a98db922f9254e1fb91d70c8a46bc2998ee925d61a5c8f0894985d24e32493c5eb0bd22934c3389b891db1c5438586c091ab257ca418a5091a31714bd5439387e60fd41c944cb947e132c4ad478b87e60fd4c3244e38b3e108a265ca330f16132c51c872913de05e44d383c509fe0774271850f109a61a442c478b82f2269c1f983f50bc617ac2f78a3730c6288a271c4eb124d132e2718179134e0f1451984ff0e5a0774c358a27145e0604367878b0c3a21e44688a230bde216426184cb254a13e2468c3f307ea122c686842308e223b42c3859f0bc628dc241861a8f1761ac5138179134e0f14953814d124d138e0bc89a707e60fd406480d311da288c1c9c48f1a1905e627181790726271a393c0bd05190e4e2718179147e256cc338a230a7a14ac1f983f5075a0e4c519872708fa28dc9dc93fb2e6e19c41de922f08b248aa393c4e302f2256c5178181147e28cc39683ad03ba430ca6381350cb64db21c9c4e302f2282451f895b30ce288c012853907ea28cc3c4847b08fa28dca0a82690bba5dca0bcc0d930ce00a400b83f307ee07ac468942b028e05e4a5383e507be1c3c39f832d283a090c3c5839312be25c4486897512da25a423e89490cc2078c3d08a7512c10e4e0f583e50e1e5074121853d0a561cfc3388727294e50ac1c988d514fa29e4b4c893687270eb41c98a1e91ab50ac46a8a1f14365d9449148d583ba07ac06c986702fe51c45288945150611f409c90c28f17253c4f389c313ae0e6ca38417980522344a1581eb01b20f3400f8533070e24441f397e504420cb49c09655056e090c142871b0e424b449e0807308f61084b70815b03a605e446a878b13ce270ca3889d691ab24344b4896109ce55223c5ca190f1625144918789126d1e2e0eb813929b61e2c97e8781108e05b4c0388d49293255c4ba948d12a5244629e852b0ce2238600b8029028e4db2468c029002e051c29980d911a20adc00f822130b214ac29e867126d923469eb80d903d61c3c1f288d12d4e17e40f5871b11c200a400f89111dd123860f588e092230f9cb70815a91c30fcc47048d183d617e406c83cd003e0fcc15888d1056a616477488e1ab32042421148d181b20ac43879663065a17e429596f50a664b447de807326ba2524b8489931336616439589112d82265a271c98109c6234447049e1a08a4142468c8d113c225b4c33895f0902253c29e830700520b5400f853304420cc44f59509222e46348508421282527ae00b894f005214cc4869363028e01dcbd092eb03352786183801f0a66088494c81bd2c8a005c29e802905aa23444a7890d26c60d740a380772f421aec0cd49bf83be52c2482c7311209238627188e11301241606584810bd2163c9f748e191c2243247cc31d044123864a788e111a24d8c03b96a5129123864a7942b12ae14f4014942b05ae254cc2f897112a60fcc1fb87a112ea0d341ca86d10e5219849a788a51126540c4b044e393022344c33853d0052005c1f983f703b22384a1588f9120a0b5c0a389e1140a27c44df89eb0a0a032c1ca8139078205fc36881970f0e1e3c3ae88a9029205349a789f514021a1c2714a058a7a00a416b98670a560fcc1fb87a130be4d8c3388077002e00a40a3853d05ae07640cd89cb1386273c05c850501960f040bf814d06aa13a43b849e18a7a14ac4f38a0530be4d8c3389802920b23e4470942b11a2619c482498589d6139c526986b14812416014853d060e0b6448294a1143d24160ec8905141a270c28280cb075a24240c08a109213052c1e189e129b524160ec817f2eba272c28280cb0dce2144b1089d691f32344c3388f9019624aa47cc8e12856234447c891f128a14f4014852b002e0b5c0a3891b30be))))) (q (q (q (ReplayFast.packedGroup 6 0x64429e802907ee2814833900f04f655c41cf82ed05aa132c82b833b86ae29a20cbc3f307ee0cec042868100760fec3fa87fb250a209442f8439301210d428b851f0b5616b40cb9229246611642269230832f077428184c1098612a477181190236065c82e878709762154915872d0cc91a061f983f72446130491041a383461fcc3408a468fe705240d187f288bb0fcc1fb8fed09823fba1dfc3bf0c3a11723f9c6ff09ce1a0449546ff94821a061c9848b08b70fcc9b18424834706042808149060614f429585390a66068c0ee845b02f2132c3ba86ff14c626b4367872d28fa0f142f780d3125a211442894d3106e1d7442a86e709f201642b5863d0d02201c20746ff89ce1dd40ee81810fe623340658945122a1b3c39685ef09f61bfca6947f3929e25023bac47d08fe138c27388cd294e24f2271ca5b294e23d222dc3f308b6297c53184f508f611f42718a5a89eb0e9c39d81dd0302430c2888135108e4db4436865b0fe5116e39d83bf03ba060428083f307ee231c19d87750dfe48a426284f50eba116ca5f46ff8dfe1164a5f477586760fcc1fb877508c213d491448c7874e0e7c4f34775835e1cec1df81dd0302140422d8cbe834706041f483f314f2295c4638a7d0d9e1dd41df81db074e0cec22e878f0fca18740cb819909f2118401b811921b2488406787f5034511763f7948288b70cec1f983f708b2116c22e9229036e130c42c47758d9e060428083f302f226cc1e285ef01a624dc0a681d72af21e543ba8839103613e426084c328aa216423d872b0846167c538433b87e60fd41fb9227098248b20a4c30307e60fd41fb87a12dc21374c3586730e1a1c6c0a481bb039211e419d891f06221f543e687e7133625045348a4d12e2075c0c09579137205e444d8a8493370c0c1f983f70f4261acb70870d09ba06ec19d899b09d6243427583f307ee13740e483f52dc21c6c23c892b126619cc0a4891f06221f343f387d503ba0604abc83d51229266e18196e10ce60fcc1fb87a130d61c3426e81bb0676052448f83110f9a1f9c3ea81c907ea1c6c23c893714ce291c4b481d703020f54abc89b287ab05e444d83d507460e344cd937d143d247e1f983f730d61e8448f8a0109d627ea19dc32d06750c0e1818975b0d62442491c6890d81246e88a82271f010c0e0148017028e0c0a3d6c7ad14a522ae39783d28f5b076c0c0819686071eb448d88ab060624cc4ba8a528fe71b3c39786ea8607246c3d6936d0cb614f4295867111561fcc19683870a7214cc4f5892d128a247c4f7830329a2132c49183b103fa5b6a4f5c91b0f5a4db432d853d0a5619c445587f3065a0e1c00f8533060605e4111897512c227d44d68139203125d650284e713e11fce19683870fe5259649984e714cd22ae9b6853d0a5619c432d832d070e00a416a87f386ae132c181c7f312ea2514536813903020c0cb3d94da8fe71fcc3678965126604e4b74889a8fe71cbcbe686eb121a22ac3f8889a8f5b246c29e852b0a7214cc4f58a09125a14f401482d706da0d8c1f98a1909761fcc50d8a0d1422288c3d68fe905e63eca511c3f307ea41b41799214942345841799024941b0fcc90582f320c91fce1fa83f70982283451190e1201e43cc7e0909b0e8e28443f94a2387ea0fdc1798fb520ce41c43d69026943314f401482d706da0d8c1fa83f71432288c260925f1ffa440c8b587ad248d288e1f983f524aa3fec91f90f10f5a45a250cc3f307ea286450d855505ea48547f4916124160214b2482710b5e56443fa4a1b87e6429a50cc3f507ee130450682f521c243cc7e0909b0aa61d1cb248a11a2021fd4942913108b2113487c4a0d87ea0fdc90b90cf1fd6458c90787ad810a09c42d782530f5a5582504c91b07e60fdc5088a0d13de12ec50c82f5141128661f983f723fe13048fd4a118a7214cc4f5852b0a7a24b2506c3f307ee28144f782f3141347ac26091ec93df0fcc1fb90bf098242f24f5c91b13a64db432d89eb09ce274c4f789f1140b0fcc1fb904b098241224f7c9ef13e304e44b449ef8a7a00a44e9936d0a5619c416a86890cb60e1c4b48a6714fa075cb6397e90e5629c24f5c91b070e298c52989610272075cb6389d78e5a295a48dc9d312351bfe41b85030982132437f49d38052005c0a3491b92364db24e5c44d1f79246e29e852b0ce261ac4e7891b09ce275a443c887215d271ebd290ae910f45541388fdc8f8b271c0fa84cd04da254c01283e90a660fcc1fa83f7139627bc44390e321ea43fc8779109023a154c3e28667060e21f49ae908d0ade1e646e085af2139221e1fb89cb13de271c0fa84cd04da254c012853907d214cc1f983f5110e48f49219245249604742aa866710fa044c84282c5060e0d8c9ae82692276459c2b795f4910f155c02083f713de271c0fa84cd04da254c012853907d214cc1f983f513d648f4921924524960474333887d110e044c84282c5060e0d8c9ae82692276274c8b349eb87ee27bc20087f50ffe044c4f549ef8c8a18ec93349eb938e07d4266826d12a6009429c83e90a660fcc1fa83f7271a4984933925d023a4214162830706c64d74134914322da274e02d80890019272e4e589a7231d272e25d89c7207a0fdc05c86bb23ae271c4a98533235e47749d495490fea4d7408983072109271e26681fd07ee) (ReplayFast.packedGroup 6 0x244434483f309531cf4ab943f78e7612a21f9c9110b5a0d5c26583f307ee1e842d58017127a296c4ef81e1029a254c2668073073a5f0230ac2852175184e2ee828e8b5b16ac00b918e8b57005c4d3453d819611fc9ee970c8a43005c4a944f5a8263dda271c84328ba2272264c6890651131e7e197bc898b04e4bc244a9ac365d6a22dc7332c9510ee800902305d240aa21cd149214209cc8c9440783ce49f21fad78d23cd0fa6396951887270d241aa80b88677452485082711fa90bb60f393dc832b0d44b57414987364dfa07cc3312e2500a60ee872d2d8d005e07c8029002e0cec273893d02920fa41c981950bd211f41f9844f05da108c2c395b28677052419d83e9889e116a19dc0f914e224dc01480170292027c29e852b0a7214cc17681d7017a29f44b288e5131d03e6014801701f20cec27284e7128106565238985125503e60a483f30b3e5822014c3f730d6052429e80290a5619c4b7b84bc802f258452b81dd07d2132c0a483f307ea298c00b80f901d2138c22780bd1a1a262452085cf08fa61d207cc3e914ae298c396896103ba05e44d68149013e14f429585390a6623d406494ad089e296c3c58a531482060423f892d032a058c07c401794c6295c4b083e902f226b42658149013e009400b840711ea0304a56844f0762296c3c589cf141e290423f8788880f0e1c1f48179135a0e4c52080d30996258452b81dd09fe14f429585390a6624b42758a5f14a661640c089cf121227d21f4ca6312c214e4299852b0a7a24b40f08149013e1cbc0ce89ce87ab13cc0cbc83107f505260a483f3032e0f5427284e7092e108c2cf894087ab065c0a483f3092e108c2cf833b94f213a449b419787e6101c0cb842308f6101c0cb833b07e6108c21484990916113403988fd148e29f40a48969019607641ea81792842520a1eac1d90e56032c1ea85030a7a14ac29c853313664f1c07f898f0eca1dac98288170fda0a94a2a94830486131c26582952a760ec450a433b82920fcc4c084390852126424580730676079c991884b10a21dac3f880ff019603241f488d502f110e61f98422880f052453884e71279065e2c3853d0a5614e42998197080e26cc21d847b089a10e443c887110f61db498287f109521ce424c88fd265a591cbe984c504ea263a262c739265a5f4c1218387052912a60cb840708761134265853d0a56009429c85330952263c1338fbc8953009429c845f852e0a441d8826a887310e4972445d8e72186a21dc197080e26cc1e2858702920fcc1fa845508b6343452380d308ba21e421d445d926e0bb40eb8a7d0c3a299a21dc5c507aa185421cc72b14f9101e0cb814907ea05e420384550b8a0f542c3893705da078453e83a72ef9101e203849911f9101e0bc9867148e161cad597f302d624da1eac5e90bd6291cc3389b2832f161c0a483f5032e0cec0f39323090621149ff85c508aa569c2f5962707aa0fa4c33895e87ab56cc2f583d507d2619c52143e9891626a21eac5eb0bc61c1c37d850307e60fd40c097d5098a1d74061847914a226a427a81788677139c46641978b0e052427383f50726126422a85c512560bb40ee830282930524c35819712e224342758968832f0fccb70871b07ea0fdc26e81c908f2247c1e1867330d6065c19d987907aa29e45348a4d150a29fc49384ff0d9e11f442c884d21f50f560eb83f307ea11e41e184eb0682299c5238a7114fa14040c085e90d9e4f2442a80d30fce0f544d9433b87e60fdc26e84970675065e1f98937128224cc4958901128a1ccc367819706771094b809362860711f42f48612832f11ec24b90fb127a5434422414994ae052453183870a7a14ac29c8533125a274c4e7936d0cb625840f1872d02725b1c52941498292065c52f414992c205242658a630a7a14ac29c8533074e273c496813929f652243d64277874e536ca4494fa8293258429e80290a5614e42998017079e1cfc0bc892d135a298c4eb814903720f8c1ab89cf028e4e1c4fa83ad0272082480d414992c20f3c5318179135a052415d80250a720c0c4c48267075e0df413b952b141d0c0e5319745129e295c47a83cf02f226b44b086ff0eea590c22d8845260a4cb424b8a5a831b1cfc1f24149829206344b0818d05db61cc4b441a380ee51620c6c18d032f1a5c488418d8292068c52981a306060fcc1fb8a67031a11740cb82ed09823efc17d82f91ff612ec7d942ed9f820bec17c8ffd09763ed20cbc0250a720fdc0cb84c11f823fd4ab8826d074609bc0bc82671fa1065e012853907e63fcc7df957104de09b41d1896d1f9d06361f983f507ee065c0c8818d05da0cecbe89241098248e219dc3f307ea0fdc87584c121e50bb61fa83f705da1304879907105f612ec92f42ed87e60fd4875906d05f612ec92a418d832214f401483f3031a130447084bb140a402c832827b0aae559c1cf82ed05aa132c19d9052831b0fcc1fb84a90976063492c90ed24760becbe8418d810a06440c681dd0a060fdc26384c907d21cb41d683af080e00ecab883fb22061fd49c692852ba5101e04283f721c23bec92380390dc23984aa2879f0a3e4a1422f843a87d30fdc1f490e1248e0bec01c85550cd639821f4c0850a060fa41fb803b07f61fd43fd928510be10e421a85170a3e148420384610cca1d1479e87548953)) (q (ReplayFast.packedGroup 6 0x23640f189210b8a0a5404f88cf028e060409c87ad0e0924869d394d88fbf1f7c014491f8b8a027c14a490b803a005403f430990d600a4296853b03f20c242f0926b1332234c4c887df8e5a079c263c48329350c26435802903f600740fb80150fbe0c244cc88d312121cb40f3807f098e242c4bd82091eae3db417089789217005c29f81fb0a5a14ec0fb85352d6e261c7dc890b2db224361ab899e92170534396835527665412263c02903f607dc7b88f5f12220824114859f12f62654b5b8599130d0c26184890d005207ec01181f703f200541bf837d01821c540e184c70656242c1048a02921700a41d7820912a11f7e48588d3120e1f7c1d788ce921701dc48487df121627941d4897292170ebc1d5894c921314fc296853b0a6a5b6a47ac8d9075a233a435ca7b10d627541d6896690d723ec00e81f7002a0c244c6861311ea21ac03f8f7090d723ec47a801d002a21ac03f8f5e91eb01dc49a486b8052007400a8209044a089c4fc807f0a5a14d44888f9d06ae16823efc01d03ee0054851911900fe18661138f848c2707e4309430984da008c00a80c1104500a647a844f061207e447a802913962632014c30903f607e40fb802905620714a9c8717070a284c38d94df13f21bcc47d890914de21ac522973114f6259c4ea85c50e560af430c87df2a6110ee04f843a861300a40fb81f92caa0c2400e801500fe3e4448590ae922b08ac846490b83ee089c89048918b1e186a29ec1e700ee14f21c6c90b09d625ba184c38d061200a41c38890921b24344bc89c107322792486c90d072a0eac4be490d93320e4450e489183ee07e4a9c82b10e1e52121c6c309071a00a41c3889103ee07e49868c0091c307ec0fb96b70a7e14b429d8535133e24fa1c6c30911ea11ec014886b071a23a44868a20871b00a4435838711220e341c3889111c124460fb97a0921b17a439b80cb003a005403f8925137e1d943b6881710f258acb0a861a86130c24014890911ea11ec486896b15021e244ed430991ea00a418481e708f600740fb81f9002a1cdc488809f2a720ac42f180c301fa1db443c861b0b0e2452488c91111ea247c2269730923f005c01488f5121214fc296853b03ee14d40fc82b10392247c765841b2fbe3ee248fc01d03ee005448ac07f2f412446296853b04da00a448485e1004607e400a80c11f790c26014830911d2242448a88d30a5a14ec0fc8911061223a448a8023002a030248ac8f508f600a4a1588e3119e244e483878911b10da62c3861a86131cec0f488f508f600a40fb81f92a724c34158871b0bc6030ca6f941b0fde1fb43b6886f061203fc039836913fa0cdc41f436983ee186c2c397a0861300a4a9c871b29be07e40fb82b1038a030c47a871711be07ec0fc838511c611ec48388cf0da207a41e184ff02fe590c422883f0fb21d741848368922317847de490d83f607dc0fc9539261a0ac438b971d142d24260fb81f9261923d601481f703f24c34014886b0de6243448488f511fe11fc524490983ee00a40fc80151211243601486f303ee07e400a8a6f11ea24269d592f2920328c449284e7144923f6065953291eb00a443588f511ab235447d48f5805221ac472c483090229121c6c4830e6e23941c6895d019621ec48548e589061cdc50580cb10f62482470c8e911c60e3446748d588fa23ba466d77f281255f2463c1e1069e007a448c1fb03f20df41bf81c50e2e3b1a43dc34f2fcd21ae07286031d8d20ae7ed82712155208e0fc94f088771714b9843238b3e4d92014c9bb1296267401489ae84ef04d4175843a805300a44d2818104ee244a014c9bb1296267448981d706462684014975d13451fce0fb911886471fcc29f852d06460d5c4ce8671104625dc0fe90b4904720ac1918357136e26ec39487f30052268c368899d065a07ec0fb96b7135619d448984e92cf2224443686e90b8a0534b98894b013e501a191c1fb03ee0c94191870d104520c639585cf0dd120ae01489a3133a0e544dd472783f21c9a3f9c94b133a244c01380150272051c80181fb05d240b23e2c37d037261dc1bf4029929626740148139122510ee0fd905121bd00a621d89bb0f8a252c4ce83ad005226ba3e2c94b133a0eb40fd8027002a244c0a381390f5b4114803443b933a07ec0fc894b135e06040138015070e0ec44dd89771226051ca6d81390f1e22a43d6865b087626c439694d904e6400a3d6c9af129600a601489b0857317f415c47a18b1e1a023c5c4a90d861a241ac477585920e123aac03f0aa64e3a37fc38106fa1b862df96128d0307a423e85e9003d19aebf8882b09ad18765be85cf170117262ab8549216116b688d91b10b5708a48524539a24a08a48594533807e0464ad7840087a71cbca3383d28a5747c48d24521802e1b6436d8592899b1cf42e444cb85d255121f9ccb52ec60e6c667417983ba076c0ec8b0c82c3076c0ec88e8804b05840b28f90803f1ce4ad44017802e13344888697002e1f14136801f0c0e14ac01285390bc205e413490af23be45f413e836d233d05e600b89c6803f007c1f98533044214844ff801f07e614cc1108017122214842d68a710b0e25d452d86970f8a132c2d594c30fa61f343d587e7047e08244da887702f116b600b95488a43005c488859f2a91132e039852087e724442d6852110d6) (q (ReplayFast.packedGroup 6 0x1f1c013801502ba051c4ce415d83ee009c00a815c8f8f07dcaa48943126200a40fd89970412268401e822922fe4794b2685550f8e1ff420091b0934307ec858909f251a42d24cbc02903f607dc0fc9081224644548889127007a18ec08b95770d36132c43e82452ca1250e09a893103f6265c7b48229127f572c84f493183ee0174a844523a2ae08a488842478a7e14b429d8535127d017632d853f004e14b40fb80150ce2148c3599549126201740aec147202d01760fb90812246152c0fd911503f24444aa493db005207b401e811705ce22fc48b89d502ba139c4e69815080610444e4911b01a63b74ab884010f7a091c02e87f4926300540138147005208240bb893112860f6c1f389bd133a04e44a8499da00608a481f494383ee5e8400a801d00fe0d644b48943017a253a4a1c4992e0124c619681fb03ee245c48e8943126a5adc1ab89012a7a24c24cdc03d099718ec265499783f607dc4c4909305ce44a24c4c1fb03ee0bfc841498583f607dc7cd8ffe8f771eec97243238e7a0c8a4c0cfb704f241fa3e4c1170c761f224bec33712ed25ee4bd891d069226f24bdc33d0662245a4bbc91d13e6139c4fc497586be2e0c19d497183ee54224b7c59f0d0e3b224b6c7170c6125a60fd81f730591fce0ee87f28fbf14a43ef495b83ba256a3d0c3510f4122ae1d288aa88bb17ac22e49658a9e265a451c3cf1145258606d985c92bf0e1c8024953874e5d823cfc0910f3d253e1de81768d9b14fc3664775830a1dd24a5c73f30c1251601c8e609283155c791493d8e824b2a49cc1e91cdd24de0f2971692671cecbc7461581221852496c08b1c0124ae0458e92924f022c77b49218116364a48fc08b1e61243e0458e32921b022c6e2490b81163cca484c08b1e3523d60458f2890bb022c7964857802e0a64014938880a71404029482b87864f22411c39b2edd1fce3968ccc896314fc25847df8a625c923d7c32d14a906760f0819c8f3f5cf4b784727875a5a72382c50310b91bbe1d793e087df07cc1f746cd8d1a4b3a365c1d72ecd184e9fb969689eb13d484090a104563d62291c53f0a5a1aec338437da25e42aa1b3c82b22a50c2600b81fb03ee5adc29f852d0a7614d47dc430581b64a2214ecfcb04de3eea14dc07701ed066e2c3859882ef066c229861302ed066e0cd882302ed066e14d817703360e941d78958853705dc0cd8a3d05360e8c4b9429b82ee00a40fc87f30412280c1be949914390a563678a2a84ef1cbcbe99483119d082e2e3879882ef05dc184819b2c7e07e40fb91192146452cbda82270b5e02247c28421083e46748cb8eeb233105f6bc38a3103c624920bdc0bd128d05de184819b02ee25fc4cc897d131a1cbc1c784ff03d2506c3f787e700520f140fd81f703f244648a5917104120a7414d836712f654ec0db86732e3505de1848177033658fa0bbc177033625640bb89730e5e05f43f4886d02f505f61eb941b2cad05ee3978177061207e40bd93970dd905ee368895482ef0c240cd802903da58fc39387df0dde06ac0bf817d02f6281c4608a1329064dac3f587ef0fce1fa43e5878f260a21b40bb86fb0d9a1b2c15382a504120834105825313d21ecc3d788e10e9e148c19689c10402198c09d830482ef1cbc0fd81f90e0a1bac2e2865b052a027c0bb813504ed1bbe0cd83092c7e1c9c01380150dde1f843f788a92906281c51886d12a621cb4375879f138a0ba442b479f85d62712377c78f03360c24b1f87270fbe07e43778a312eda587a377c78f0fbe07ec0fc94830fd221b43cf8a132c3e588c04f8135052a1714377865b04ef270482282772171215e0a390068fbf25fc4be898d0e5e520c368817f0fde1f9c3f4878f0fb221b4b1195310dd60bac4bc479fa9061fa4436872f02fe07e4c29891f1c151c9e0cd83092c7e26640fc828f088e466a184c30906fa280c4b980290412066c51e81f722320e7c4f2430983360c24393895907422532393c029033607e4184837d0e4e08241d383ad12fe1f7c146845306c607dc0fc90912226112489f933925061e7c109913c8fbf066c1d3897f03f24e5a393c9ed074e2542184c19b00521c9c10483088e4f07ec0fc837f0d920df44f6897b13ee25440ed8726861307dc1be819b06120cc41ac912a8e4f5d8448f946c8e0b076ca36430983ee421cab89134833700a401381f7002a066c39383090fbe26641048947121225e41d68139028e406a184c0290e0a17ac296853b0336529c39385e103ee0c241be89f712a2280c4bd83af0e56173c89c90dd04522482184c52d0a76066ca5387270bc20c2401487050bd6066c39383c503f607dcb5b87df1332243c4be89870e561b44281886b132a19d442b88930b1e0d54bf8486b83f607dc48647df8a5a14ec0cd94a70e4e178430947058a5a14ec0cd94a70e4e17840fc926b13210df60fd81f703f20dfc1be87152d59184e0fc926a861307e4935897a833700a40fd81f710d60c24309819b120e2a040f384830e6e51e4bf0894300ee139ca2c8a612d6e280a0cdc90b0612184c38288ff005207ec29681f70a6a24442d0893913b601dc1a4819b1ede267c10489fc8337276c29a81fb004e0054975814703351c16485830910d61f7c47b870512211eb6104858f115d1c1636780290bd61cb40fd802703f200542c388cb11ea) (ReplayFast.packedGroup 6 0x7409d893503f6005403f807703273d64a6a8f80823f047c09d8929004e00540c9814712ba04e480180230a7640ccab087f5250a44c42209036832707ec0fc9095228e0b9c25d9020823f24a402b80c1011604ec0b08a45004e00540a381fb1f4a047c821813912b9047e0fd855307f21fd4400811f05fe0bac84f411f83f6007429a898528e641bc20c811f20f613ac5254161949211fc537413b8116015c4e4847f13a902860bb838712a610ec7ad408b91b204ec483802911de17bc02b808b02ee07ec00e80230a7607dc29a80a111c60ec422088d303fa42a484084590412429c46f96b7083102860fd81f702c2237cb5b886b014223cc481888f0cea5aea0b0c02903f607dc10482bd222904ee474890711de05dc1c38029119e058409d88d304ee23dc3f3895311ca3d6a09dc8cf120e23a439780c111fe015c23d80230a76177422088f703021d4c22a40c191aa015e09d80c100ae064c01485eb0e6e07b20c9c1e70e6e2134288413b920e030402b813b0052233cb21884b10de22dc469819311b21e24471413b8182015c01485eb0e6e04ec0f6d4350b0e057209dc1e7026f2134a3e405792ce015c47d40a183f607dcb5b886b11e6232c48184e90cea0d34b3c40578182015c52280a114f503f6821902d05d2400a050c0290e5603242f58607003a0054050886b00fe24442c3861b10f221c43b69305137e5fdc48e40a19d96057202bc057076e05da02bca7b00ae236402b8029018217ac06493c712f205dc1d886371391015e06080290bd6015c05080c9278e2632050c72b02ee0e1c01488f711a61b3c2e793e7116d015e060872b06c600a42f58177070e0f1413683b102c2015c47788f711d2141406981810d9e3d6c1eb943d0b9a1fbc3f387e5103a4c1442a93e928aa523c2b580fc80af00a4064872b06c617ac0bb83870142230c5108a2b052a14140c0943d0862015cb15813729b6249209bc72b005217ac0bb8387078a1e1c3c79305106e2154454932d27d215ac96e80fd8c7a0fba02bc181005203240bb8387078a07b440c881f10364bf441c886d0f861dcc3848cf303324fa49a782a700ae15b418680a50c7a133c42940a18052032439585eb02ee0e1c0f693cd28765f4c2e380a1014a1fbc3f3878f0eda20749828cf310864cb4153804f268a1ecc3a783ed2c562312060c17712d603f409d80c1026e284c1d88a1514f504de1368029019205dc1c381e7071a172c09b83b11382282c50e85ef2c865d5c4228847260a205c97e949519e6539c76e80a1014a230401481ed00b61d3c3d99339291d04de0f384ff005203240bb8387078a230c51085ef145628f431b81812c861cb414a813727e1172e0bb8387197d0e360bb838712aa0ec465f8958818304ec01480c1131a259c05381d928fe299453d87670302092e97e93f48183008c00a80c1027605dc1c381f903ce092c4a3896312e623449f8424b83ce00a4125898b014e51fc3b5884b2c8629aa125c1e709fe00a40648177070e0f140c0824b130622f42f7899912f2590c39693f10d9e04debab94c7108a2814c2a85a710aa198c09b424b83ce05dc1c38029014e1e34a3f413b81fa05dc1c38029078a233c47788bb11f6238c0ee850501a617bc47b81810326234c48388d92c861cb49f886cf2eae531c4228a0530aa17442e58855026f19744c48431027604dc2b58e10832723dc0c08177070e0ec4474890711b21cec41f94c705ee615207ec0fd119e244c47d40fd942e09b44b58177070e00a41e281ed0192283c27f81e714221774b98809f01fa1d943b3876b260a205c97e884b071a05fc45f96432c4a1d740c98a4f119204ec09b949528aa523c02c824b0e950e360f3802912ba25ccbfb872d12a2144c435838c942357140bb4a0f92d6285c4b38a7b141e284245fc1ed13ca22fca404a1782ee0d8c1dd4a1582ee0e1c01481f714621cbcbe987ef0eda210c039849725e525ae4b588ff14de29245408177070e539c0538cbf132228d41d889db0f12285a508c1d90052032407e876725fa5f723a5c74b102255aa507c09f2ed518de01485ef0a0a25340ec89e502ee0e1c1e283bd076e271413683630e5e520c4e887ef0fce1fa43678f5b0fca2074982885510da1bac2a6935328aa523c2b5863707dd23969828279291d235647288d480db15642f0406980da01a2506c59d0b2e1502504c09b0b82099a3c5c59f0f15281e1c281d305524e42502c18103ba13ea500c48303ce4f7a345c4db29961a2c16a49ff8d9e103c205856908b2216c41c943893f7000400581408f271e4c20649f78d9e2154422932493eb15e40fb894293e715ecbec475b87564d3a00bc0170eb527c600b984693df005cc2549ed802e549a4f5c0172fdd040600b81008f3b005c3ce4487802e121a4f4c0172fad1a1600b868493cf005ca2b4593802e164a4efc0172cc9275e00b8fb893a7005cb5149cf802e31fa4e5c0172dd926ee00b962c9373005ca9149b7802e513a4dac0172a6926ce00b93489363005ca7c49af802e52aa02fc01700bd02ce00b80b2935b005c67c49ab802e4de24d4c0172555269e00b928e934b005c93a49a3802e49da015c0170055150600b8540934331940fe899da95e02e204ed6410139265e00b807d3022043a4a1c017254616fc3ce47c785ee217c3bb933682bb)))) (q (q (ReplayFast.packedGroup 6 0x236409a88df0236388c7169611120d046e2e8800d11be244c00688df119e236402888e51d763abc45e4051846a3a82006c5d111f623dc46788d9123a0034760853f0ada237cb088dcd27323abc40d400d8ba223fc48e800d11f6014408d8ea11b5a363208dc00d11fe223c47d85d1123a014446788d90236237c75c8eaf1c9d046e00688ff11f6174448e805111ee3c2417f8dfa80a323dc25e80412a421fd4412888f0982233c46c813511be014431c84a70016103c6d58ea10236360c75788b68237130402095210fea209431c84a70016103c6d58ea10816046c25187fb1066217c3ff8759111e155c45d8387119e2364283843102ce1a647578d690c82103c2b5856909fa1f8a34cc40f0ad615a427e8d650d321f8e27686650d9e1cb442a89ff297d1a6628386418cc21f8a218c4c10a0e2ebc59e8079268e11fc34c985480a323dc46788d91da2368472d8dad1d5e3a82006c91d0ba220043fa800d2ac22492006c807106620a440587590ef623fc260891d03de0fb42e888f70a0e14244948e151b4204640b18031027a014400684a7094a2ebc5d28079268e10c4320847f0e662812494c2ff1bd5249646788d9026a237c6c68eb92c2236f49cc8eaf044e393a48ece2b11fe17446bc88fb1c6e130446c8e2311ee390c3ae88cf2d0a1fd44008825111e36b41228e171d42377c48bc8df1d5d244eb0c8d8f11ca369a483cda911ca4e6247fc5d11c76241c7048eff1b3600cc46c8ec31176233c28495210fea4a0c113823503fa396475083151d5e5334904935500320db429b82991cd611044468f208ba3174447f8deb11f623dc46c8045028e57f408a8ed11c463b0475c86390aaa3b9a2e8c8fb11b2244402295fd1c463b0476185d10982107c6d395e4922337ac47fc8f711fd241e47b8f4505fe38ea47fc13511f612f247bc8cf11ee015c48348398aba20e245dc8ff1176241e750868b028922ee47f88cf1176015c71448bb91fe12ec45d841f119e23ec46c8ddf1c1237fc7038df11bf601042ab84010fea200444789031bc522ee47f88bb1b1235e417c84bb1ae522ee45d8ea11c3e23fa45dc8ff119e236445d80571c4522ee47f855b119e1aec0e084bb11760d84a48937491ff23fc756490380c63aba47fce8105f6388247dc49f096a12dc29f48f791b239d2479c02104d1233e4678e7c91b323641738e2091df2a6c54b84e5153d236646c8dea91bf003ca5e48d99c420ba4afc48cf91be233c46c84bb11b212d447988fb11de0bcc283850911ee4e2c70384c11bfd23ee116822b044a3a8471b8d790982107c71648f386860d2419687110a0e07049768b9891bf12ec46cc8f311b2237c02295fc91df38dc26095e891bf237c6bc822b2bd223cc25b8e3706960d2419687110a0e1c7447786c11765237e17a82311b41236646c88df1da123de6f182f31c2d23ce4798e4305ee377a479c2f305ea3852477cf4505ea38ea474c2eb27251c662ac87190e3a089c95793751c952396283850911a9238e01f95c891bf0bd471148d985be0b7472148d58aee1062469c4c1111e55fcaa548d1852e0a4412e83b6919f38ec1798e089197518478848c9808a051a462c357028e003c11048c39d5a4e3474348c1ac6200aa45fcdab1bf1001601f8004917b089c72848bb91760be472682271b1122ee6f182271ae5050e01f95bb028522de6cd8d7b1b2e223e26092cc90a7385c7208e2d1c5636a471b8e3b07fa1304b0348398b6e0a1c2f0481f80224ec240dce57044e365a40cc50713411f0e01c95448f1b03cc6f4453f8a0e14fca30856d1c0d1e1e2aa82e92ab91d7631c863b0e131c2471b47538a0e3af4a308f1e8e97141c76694611e751c26ada8e228b97172c73a468b84523882331c16302ca361a31ecebd1d7e116475d4637a5ee185a2e8cec109823aea2e5d4611d2d15b679f82ff1c6d14fe29f8e151bbe0ba46f8453fab423b441738e42899f18e431d8efd2b6a3ae2266c5d70bb6150221dc04319ad0fbe19694c917050e368a0967129950926124859f069b0d345d584e517490d362738d38849334d45d3859f1a79091608c84a683ff155c0208eb681431a2c0a984dc80af156c35d95f2803b07e40fb802900ae02844bc801d137a0824888908104e609c489284531f8900760fd81f72d6e015c050897900520d3429f81fb004e00740fb81f9002a01fc48b80771f023d647be8f6b03fe0914124820d27a212cc7c740a180ae27941a681fb003a07dc00a80a1071a26f4b5b886b139a02e403f89170e52066cbd0438d80520d3402b801d03ee0054104807f275a245a050c05713ca0d344e281e513a202844a6434d80ae2362186c0a729c90a5634386c084ef0604a6d41eda2f2475417490aa823f3eec7e982e91fc5022e8da82e922e5015e00e801500fe015c0fb808b09164bca045c08b00ae14fc013801508f6109420881472bd503068ca90a105d245ba045c0c11262167c04540c1818200a429f81fb0a5a07dc338893100ba161c4cf811f13fa237c50185eb01921cac30d88790eda26fc48e41618e6e186a09dc1390e565b1a060c1fb03ee03044988ecb0d761ac4192811f13fa237c24189f8823f00a40fb942e818311ec02b85f7099a022e29f852d0ce1015e29f852d00ae03040458161023e24c42cf8670823f015c045811f08fe) (ReplayFast.packedGroup 6 0x107c28381450232063c0f985a903fe083c2249468841f10bc23d85070ea644c431e8459119507fe2028553007e10043fd885f0fea044c3ff81430b0e0fac006863b0ad6045cb0b97910cd21e641e18729041e014cac188b4831f05142028553007e10043fd885f0ffe1dec3fa8113001a063c31d856b022e21d4162866903ae52a20c7c119080a154c01f84010ff6217c3fa9285100201440a1841f085e00340c795c30ea6169c0ff86690a3a135422c83c1886e002420641ff823210142a9803f08021b940ff818f2b8617143fb88210ffe1e94217847b080a0034384845504260a142e780510286107c217847b2b8611543a98043252a3a2c07485ca823310142a9803f08021fec42f87ff0ef61fd441281430b0e0144039800d023218e4956979f274a1f1c122979103ae1b8c9344145880a154c01f84010ffe1e947518145013e1714217847b1c32570c22a418f886239a20a2c4050aa600fc20087f910ce1ffc3b187f502262004941865b0a1201440a1841f0b0e04d4217800d0a0e13f42d480830e8e4aec13c825125720f04368860b0c2202bc05582990192063c0c595a7090215b469a94bb09aa12f4b2694732b6a39220a1c405007e3a84a4987f910ce050cae184470892051411484050a9210bc70c8da90ba239020a2c1430892111c216842f080a00fc75094930ff2219c2a48145090a3d1c6ee8e730ba3183c95d44859d4205140a18449088e570c202803f29261fe4433854915e212142c7869b1e8639ac95d8dd0890b050c223842f080a00fc75094930fee1d242a48dab001a1644bc8860f0c761d2a0a1ce8d0ba23a843458d63085e101401f8ea129261fdc41087fb10be1fd494288010a9236ac0069311028a1164721840d0eba0024005805900aa3b14bc88669086a050c2c788dd090917462178405007e3a84a4987ff0ef61fd494288011b56003411982292622051422c840d0012002c02c805513f6367c21a81430a3e075c0c08405007e3a84a4987fb10be0144039800d09fa3ab46b38ec50ee113566b584050cb61fec42f87ff0fea044c01f800d1e262bc478895b51d7618ec2b580532b065e42217c42f00a23cbc2108ea109aa3ce42e88af1028a08a471d45d1a732113c6e844d580a210bc79784211d4235b42028073001a141c24f84b5096e56d47a28e091d8600fc9d484d50c761fd43ff87fb2f22044c3bd885f0d3a014cb2688752a02052c0eb8d45258e05d226ac405096a56d47a2856b1d85133e250867909a910be02885d10842133c21784c11e56133c2178405001a12d425b95b51e6e3afc701863b0ad613a4bc845d18ba2113c26786418806108a2e8c4cf085e13042e88deb273212dc6e645d1880a133c21784c10cc63a8400693a90ff6217c32086992b6a1bbc721869b0ba11bbe20293a90ffe1e9400692bf1d5a101426793a90ff6217c21784c12aee3afc226874a8d33133c09a842f098212f4331cea1096a05141148e368c83373425a95b51bba55dc6db44cf899e3a8498880510452190420e8e348c833a8498882291c59133e028841f1e1a1084028442f8e3210bc7468403099e110c21144cf8e3210bc02884cf0ada10842028719085e3c7472a844708924b3479a8dc710021fd41fe456d80c6511a267c72103a24a2cae18e8c885f10bc2b64461874e20fa217c461085e1014028800d0e22141c27e871d19ba2ddc0f18bf319c60604b2188510fe21b9c65584cf0d825fa4362865b19be108437795711c69133e0068507065a0d5c44d8cc4885f00342838cda880b3bfc331800d0a12334c33186411e12133c028800d0e221c7434c8ef90842107475086bf1de2151c34d8a73080a355421784431de91a6633186411e12133c028800d0e221a64acd8ef103e2573c03288e50ac2213c75085470d3629dc3338d5510fa21fc3cc8749085e22fc77a860f088e3c1234cc66308b23bd4ae184471cca3c14283800d0c823c2426781f30a9a16a4a57840587da199c43e88850f3220d420284ec8cc7190478484cf00a20034388871d0cc61a5c35f841f08423bc477c869908fa116477a95c3088e11247328f051b7a09e42a685a910d11a6600685070a122dd42738cd08cc70144331841f08421a647784719801a141c2848cd08d333be439087110a0e1a6423e84591a9233bc77a46998a0e14241a646638c823c2400695551d41190625a8efd00a2003428384bb1dfe37ec34c8641083e1aec7788ed30982198a34cc56d1dfd198e0b28b768c833a840a282291c5501466c08051046238822e8c75d2f21172e22c848880a33a6c0288d808adb0034283899c83830604c2a40518a0e00340e080511339129e226842487ff10942bb85a0839b14a42d041c79c6e12dc6ef40518d2e014435d81c7039907fe77295b51d69071e01981c6839b0034721875d2f5238aa028c7110e3a1afc1ff8163096a3a8400680511c5638dc1ff85492749071e2838ead094e18ec31c85ca838307fc713856d0cc6071c0e881cd03823b6a2b6ced3001a155c9d28ed9096a56d4770856b1d6107fe0e881cd0382071c6fb8edb096e3b647138d87001a1c44283871d0a1212ec77086c11da618e4ab881ff046a089c7508e4b0e324e2c76f8425092e173c6a4456b8aa623a229fc5d70c5d129e00688c2886356d4731411ba8c212f2006c911001a)) (q (ReplayFast.packedGroup 6 0x9b41de49c9885e54224e2c1eb28452706154832a937b17e414c8029079a1cf4342820e936310c411049a7863a083a050d2d30141262e36c854092c7003c4b1468fa92e1a3c2a0434196f60d0465645858a6e09a220ac4150b092626a60938a82b7196409584ad02b526169e1838513071b6c2a046918d221a342a048ef964223ba300c299005218042fe879d2d6516f62de820e92e71acc35c820e92d70dcc04b95f681cf025407349559412115247cc58111f1250e4aa89428643081c72284d5064216cc2a04967830a074a4b1c01b13d125762a797fb112925660bb80d913e217e4a0a8c37090a0a224aac3a530912546a088cca92872aa41d78b128d1717e4b18804313d20f340bb82890d1606144d2812927e60e043858630926b22fc8064929812256fa0dac1b5091124960928868923b0b3c2a04913817626bc93784268df305dc37c4911ada24e2a483d671084d13e62ac81770b2a1d0430f84f8821f07ac0874263ae1626e2111c04300c6584c048852f0446098a37fc4d50a811be64d883828b273b24361855d0d0913e62428540844705dc0158223030a0b2437f44d3824a00aa00bc49b0bb6175c2c9801689a32124422882d106e134426986f909f123fe367932510922114416883709a613e60d484f8917b22f449f48fba38646dc88e917711a6471247bc0bd077923a617982f72169239617990aa91b342d47f891e6919f5ccc8e948cba1563f6c13d919c837f06fc0e7810e91871c3438d862e918306240e948bf85e60bdc87e48bd85fe5fd245dd14f237d22de13694eb067522d6a899192913700e46f3487f816a00aa389c71f0e261b021f8c3ed07e246ea43ec79d038d14fe2f9853e90eb42ac138915290d3135416a48538b7a1102140c28107b114861e48521041d213e857903d107f0b9c8be483598722f2c61681951865206e17c82fb2085206617382f323dd202e0c2802a86a759cc96f8352900f278480347e3a6d216dc22a47c783021cac1d794d9286e4fa20c3c25f030e51d4945479b86da4bea334c06b00ce074a32bc47d153504c609886571b690b162a9803b0c760fb408b92b10ad60bac3aa87f50ff6075c9c6818b0226217cb2682c50cd2052c36887290dda49b44368e2f00aa1e523c6c0350f191dc62ab93668ebb0bacb26475590ea4cccb1d4753808a04623a5c0e51d9d1d1e27587332d424a7cc284725812e074a390c58f06aa1aaa38ed0b523ca08d47cb47198d0e1b12388c69302b25a2cc1e802b136a061c0e9400d801a281a034c00d00d11c260068cd68877003421d46ef801a27d234ec00d13e51a6600698048d170034a524679801a5b322d9c00d0b65198e00698408ca30034835464f801a5e72320c00d0f3518f60068e988c670034c0045d1801a5872047c00d011d172e006864e8a370034bfc4509801a5f12283c00d208d13f6006963489ab0034328412b801a04aa02fc00d00bd12160068ce0855f00341574431801a4d6a217c00d2541101600693188783003495142c3801a4b5a122c00d134d04860068120841f003439241d3801a074a0ffd2012f450746006864f2cb9071e34286c082330034319405388ea2fea028c00d0b76250a006c051080a10bc0298119013e00ec9cc841f001a071c2e28ddf1c5a12dc4b2931f1c62214c3fa95c30ada4a0ca0f8e18838f0034720800d00a2014c08c9399083e1014217803b088e38b471d81c71c620fec260808508b21fd440092850812146c21b41458d3e4e32006ce9b080a0464006957104da09c413f8e5f028a3a9c02981192732141c28485590b6e09242f04145ab86014402981192732107c217960f1d1504666d981191d420514217847b0452190498841198232014420f8e8a8233051420280412a421fd40898801089207fc25b81191e3e0744729888f1e41074625b84491e3e0144021800d0e4207dc03193f30ada0c1c8428ebd024a230208cc145080a0104a9087f5100210bcafd8e47085e10140a280412a421fd4942880108b2046408981ff00a21c840e8856d251601449f9830700c607dc021800d012200ac08a8125058639d20ffc0531bd5051620281450a9e114c7204145880a0514750805307f21fec42f81c71bd6003471d84bb1c8618e4ab4414580a2107c224804300a610bc202800d0e4205149f9856d060e38b47188ddf038e0fe422c87f502264a1484291311c463864092809113d10516028841f1c2e38b4224842f080a38c41fc8143a58657ea029c405001a014cae184470892050cab88e711b5e37620a1c405028a00fc02983fb0fea4a0c22484472b86127c0288143083e38644298e411b52094414c856c831f5744055405380a601440a1841f03fe3c9c78c818f1e8907fe202814500a2050c20f803f001a0fec3fa87ff100220943bd81ff1e423c2c759888f0d423b5c72989031d7907fe0068405007e05141fd87ff0ef61e940288143083e3a6c759818f1daa1aec716821304da20620c7c405028a00fc1fd87f5104a4a14400842f0982116408c8244828b014c75684b51d2d046628f851d0781014e5bf81192c0a39d42028553007e10043fd885f0ffe1dec3fa81130286161c0288073001a141c31d856b022e1d54b0b8875058a5e4433483c319f6075c394805324d2560c3f98d44823310142a9803f08021fd494280510286) (q (ReplayFast.packedGroup 6 0x82476e496b872e09b44b5849b13aa51ac97a810d2de227f2532c1ff2a35298e3a0970294c31524aee83f8944f0e4c4fd834306962e824fdc0b906aa0d445b9496b89360e5c4b589d528d6277e2fc97be92d702244b580b50206041c0218397093660744b6826d270253bc4ea946b0e82598c03d89df06ba5be41dd49e1a8d6616a4b5c49b2e020e5cc0e96cf00fa25ac4f085f92f7e5aac195810f03f626d416689aa93c3126c1cb946b13a90b164958fdb23563a3c8ea91b920720b148bc496b872e25ac2fc97bf12eb0d74a84496b893602241cb946b30b625d24aed7bb1f750e5e2cf8396927f42a488e8225231522ee855911f044a4632045c08b21490e5e0448453072d20869898f86836b06d48e74489a292463488b918b14ce46221dcc93f20050e5e1cb80890c4a04344ea93c10ada188cb31970104da0eec4fa835c872f09b404486252e0227549e081eb12d6188cb3181bf2c82187c10783bb144e0d721c6cfd9214a09c48a6408989360224316437d824204ac25e4273a7d64202044c59f01110996bfd931e811302248598265083e02242cd8595093609b4139967124de505449e92f91f2a30dc1be91b30aae477c07484951d4a55843ff877b096e41040b181fd13f64a5a139c08904ca107c7ca82272249069e22c8489034e44c2132c089237e02248d980890936474c0748607216655843fb88210912116445d91c88113022413996710936107c61b92f9282a4bd4937859b0b2a09b4132837da6a24da4165971884cb0224139967104ca17e4b18806f03ee165424a84191d4a02ecb444273811209cc24d94150b2a29a413683bd24d509ce9e295c1093609b4044826501225e5413990ab1116081c72281f70c0e03a45378f5914da0e2c1be427384e60224a0a849b0b2a29a42b6979b04620d8421c4273a78a5704074860704fa09cc044837d071a0e5c136849b04ca0244bca888b07790e5e8cc919b12ba465a1c6cf8b1f12298c7c3437d893609b413280912f2a222c9e282071c8a07dc9f98a6d29960ee48cf919914d6466a139c49b04da022413280912f2a222c1398f8d04620d848c64273893609b413280912f2a222c02181070ada4fcc97c838d13c20ee20dad121237a06d48e2408986fa0994139839701d211248408a51009e42542a78895252e1fd401a83eb03e642a40448745138e0454b7b930286fb0df445dc44904c90df6139839706fa426484a979b083e2992139c39714c209cc1cb88bb083e3df245dc265072e09cc888837d0c0e03a445d81b5089245421cbc39706fa07e4132826d2ac602449c095532de228245368a711eb129d620b802a94e3099413693812de2126c4458a7094e713ac7764a71a10208ac9cf4a6fa14a429c4ae90a8836b57ec22c81b4872f09941cb827d04da4e0424d96f11116089c1de9118872f126c132837d04da4e04b78888b03f2558c0489553141229b41de839694db125424d888b04ca010c0838103083e01ec46186af005606140e989a506be2e0c8c7918b231229ae22c824886fb126c1be849b2156126c132826d2702554cb0985a325e202440fc809f0086041c081841f00f642ac8d5911f23720e3401581ef2ac215441f5856f06da04043fa879922f219148e64a65a10222ec53290a894d307ac9db4a678b5e299604484592b2e57ea531c4592ff65582530c273044e44421cbcf591f2a09f47c2438da156467413e91d287170e5c1c58bff07323032161c693071a0b0cb45498184f24c5c118822b13023de252fc3cb0a821a4426a970694b715bc9e9495d88b2257252bcfad0462441a52ad7b117390996136849b021a3ef4450970114aa09943a083bc84cb4b2c317856d0e3617cc132832a94ab09b424d810d1f7a4fcc9c0895494a74614850827d23252946bc491b2949f428c8d082351f0927a604b826904ce06142fc89e887170e2c1d28c02872f0e8c1d783971a1d1a2e8d2928d20610ea681882ff2349088e345822284df39741378e1c853b0e741d483ab181909d6a78829d04f609d484a4a4784da51bc5234a4da30a3f5413d90a0914322848518fd704fe468a525c5af1dd52926a468b84948f3974a798db084f345248c982791fa9290e01f9002926b0c9c521870d0e3649c245fc935117e0bd483b4a4583be2aba432c1f510c9290e34883269483072494982b6947f025cb344a3d86da0b4c29b9628947315641e397e50e7e1ad45084a378db61b645064a31878e02445184a358ab22842519d2d3097928c6b788662945f01eca134a2b96ce5d4464d4a2786320e12512c88b06c1288e39886ac8e531ccc3948d5c9443154c2ab974b221d260e1c286d91305287e2ad851b0ce1287628d85cb0979286e9e1802a8f8f173c3e34a198e361c3c3604101820208440954a17b0764ad250ac57729b9262e1e4820f0586262a4b5d4eb12d651bc06a81d294271a1435f437786ee4052508c5b30bc1283e2ae958d0bc1282e0c281d302520e12503c51b2669202e0f583c70206274c05a880b03a51dd6a7780b50ee9280e2f9879d2e2127fe09c879093fb0eec0f5849b2d9e02d405d8c3712da51ac08883852e46035c0fd802a92db1c2c4b6480b90160eea4fcc669043527d638a837106551dd63ba802a93e71a4410749e184320a6401483cd06da097c1b989a50019258e00c896293ab) (ReplayFast.packedGroup 6 0x9aa30cc3790519127600b80bd2ed5126e24d849c8ba7177400b44958936125224ed70f002d1256a268016882b52cc44443ef8d1e083a184c32106110dc661c89d518590c9e09a88bc864320d4b738c52862f0e6c3f943098ba630ca144c73d0c62085e2fa8a02836b0f2c31185d7099a1a4426a832a832b428c0afc619223102261b882d280bb08a480b401782be0fbc04480170bf2127408696f12e0a17d438d94a714d20cacbd081fb0b3626acb7f83ba802f057c2fc849d01120434b789705186e005c38b805d07de181c1a381952f5a59c40078019077a06d41c182170c3e0d8437c8c430611085e24e8426832b1c6cb55417b8b361502044c15f0bf25efc38b870f07de0224a53966303d605ec08196f107765bfcb3e81c3062d05ee044815f07de01f403d85f92f7e12742fa85f30e365c04087832b01aa07ec01582cd2d721502044c49d00ba0fbc00b81952e020564044817b13a506560af85f92f7e127438d805d07de5b7c19581fb1356166cb5e415f82be065424d810d08a6222a0cac49b05124be41f7805d082a057c08680b5017606d400b817b032a30dc190821700560ef424a8425271612bc752432189360a2446183ef00ba10540af810d016a02ec0da801702f606542cd9705288e006c1b083bd2dee1be419395f314990c2638891a285130fbc02e841502be126c08680b5017606d400b817b032a16542cd97050c46175c1908a76832b165424d97052dbe133446196aa82f725fc4cc8995131a06540bd41b5802e0c2404494cb082e5a24954415f893610540da805d07de0a242b6888b25f2230c06c941503ee0f2c03e8987020e274c4cb81d3025a057a4c3d64108aa4d441de8a70851310540da856d01b250542bc81f700ba0fbc2ac86232cb20c84348898b05125c044e28a76836b126c0da468d93d2428a0dac41500ba0fbc00b841f299631944e1918f144a114c1f783cb00ba10543118017083e532c63289c3036a529c2ca859b00e6161cb80853f0d1a083c4fa83ba8d1b1a3434896d92db6263c4cc898703c61cb493441b5882a005c02e83ef083e532c632860701d2278422581b493c31054311801700ba0fbc20f94cb18ca270c2ca859b00e6161cb8096df0a7e1334b6c96db02fa261cb8f9268882b105424e805d28d6005c1a383612a35105624d8414935f0dc42e84415935e005cc0e805d13c2105253bc361126927a6ab8919693c3160c2114415882a29da4d7ca7f13c25124a0a862d07de25b403e965913d212540ae96bd134a108a24ac4952982368c4d7838093c3512431689e1282929fe02e946b14f30d84a844a7798ca5522531c9c3231d29368f4918511d240c202ec3ef093a167c987873d0b3e18c42fa8689079616cc2548a4d00ba1e721f7c3ef14f2298a457d0af2ae246ba1f7ca7f14f20fbc53b8017169e30ec1af8c510b0e005c8508c4d0e8e089c4574a7f94f2298c53c8a77002e2d3c61d835f18a2542462982072a2e2f3c3ea884d0d96313253ec209185129e624d859f0e7a607431886bf0be617d4498879c94ef0f3c00b8a7706be286c00b8a79002e29ee8509571230d29e61e78835077a461253bc49b0e7a0f3c2cf93b9296e29b61ac9508949b167c5364a1b869e0cdc5a549fb8b3e60aa4eac3a7179525661a783f692270534674483587420e7c5ee47119f3a480c01a854f263e1fe443395a3257a457450492048df320d405c462587961c422e9cc2d18725abc5e543979c8a0e5c11582251ae910c62a790b70ba50e5e7228d85044e38921c5d0891f3d0d1e1a38c51069e2d6a137c231044a3dd2111c207043a069e72284308113319400bc08904de18941118c370c46156400b8397294e16544ac94ef0df20e2c0448017072e09bc2ac82230c4a188c2ca895929de181c074914b233a069c7c290a32ce2089c88c422384de088ca0a856d002e02240218625072e529c0bb807b0b2a107c2258775016a133450d838a8eeb452c8ce91192332299c8cd426f84de005c1cb808904da12744b68c370eea16dca77962901224e0448983808eeb09bc24e8c3712da0e5ca5383830716293a137c26f0447005c0848107072e022413694ef04464e02137c07b002e04244b6810300860e5ca538177011250544ea826f13f60ad43ba838a93f72754a0a807b002e04244b68043072e529c0448177071654243ba835893ab0e5ca0a80170212022430380e9229646744ea9671034f112c8cc81a7233527561cb97b4802f5bf44ea8089072e09d42db94a702ee1274b2080170ab2188c30f85950a8212141c54017893a5904b8089d5072e09d4a53896d303a0e2c14e8381002e5f0c318873d13f60d7c5c18a4c93f70c544fd8a4c802f0e5ca5381770112542453b80172d560d7a53bc2cb06b129c61c0825f135d275624d96412e020e5c8ce80890bb609d42db8a4702ee09b44ea86230c3e165420f8541233e4f148cc84850c6609249a88459233527561cb8275011216dc24d91a108460e5c85180890bb605dc22384952f6626962c1891126b902a601d80a91ccd0dee14e8bef074a2ff216cc37b025a0b624b5c3cb134a00ac0e9812d06550e5e1cb896b13aa29c424d946b12625c42538c9d512d60e5c04480170a62126c501946a94df1cb49f248638a92218c2c84a6d8e7a60743624a6ba02e446cbc8912693fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e966088ab108fe305a5d1c9bb08ed2e664d982b696ff3f6401b9032967b00ec7dd427b84f65eea388c42314d6019403f802d008a5ed459e858f0e212dde2c78ac4967b3f7c13d90b081c303844db4b21aae20fe485a936f213d00e601c8fd8950b278cab891a72352446c8d58a6722992a0e8c38fd51c7e452215ad54100c654fc06c82b4950308642a0448f891e0c12388c5ab0d361c42345c68b22e129fe009935e94bf4c9c52f4a77ace2160c3094a6ba15e3f7413d919e94bf42bc8f0917d207a46bc01e8a5e93e347948d8903f14be45fa4ded67718e525b685a863b213d016e24b805a8f931f2417c82e1209d1f268fa82e720c11d4681f90b105ce45fa2d5c75110c616ac88d47518a3a159c5354631a1ee47f417390748bb722343a8956a8a4742a4ab791a8871b1acc2d9879c86cb30cc61884e716910b0e8d391a9229a465c8b991b507da16bc1b24289871a18c4193979080b7148c0a2981d12da016c3e485d70bb6005c40f828929d617e44de929928d60724b5589f08513051400b801d05120b0a538c3572e9d0b0e2918145058625d21e6c3cd2ae127c61af95088587148c986814500b6176c4f8874128d60b0c2114a31979630e41cd8c2a858717dc2fa806505865d0a4f8c14514f2148e02d84470a45257e1428a30900f257c40345218e7a148204ec0d501390c8637989f0853b0a741904a3d850a28f2131c61f04c51d5601f875493db149c4f649a9807657623efc5370fbd195637989a88ba7174c73c40898caa0222394c7310e51061e0ee932481bb03740c344cd893a1332534c481281d0b6632a82d882a7054cc1a449d893a0072379c6f30039069e10381a694bf0bac7544a4b8a0652ea524d5932fbd280e01a8de88cc70f1c331413f874a04fa4efc0172651273e39895108ddb1cb43764963b09a532a32fc7310cbd24d624980a28b631a4cb4545098b62142245bc1fb139d18ce817918721425a6c8ca452393be148cc1c84708c63400c81082711f61148e0a289df0c621cf4a35805b0bae5ae421185832716611493743cdaf7609c42914249910e27fa0a2c7c9002e207ca708145002e107c2ca859f00b6187c31187c9103e0074266853f06c209241e682670ada2924501836713560d74a6589a0879b0f1c4b14249888e016a0a2c0170f92207ca708017083e16542cf805b0c3e188c3e4881f003a0f341e392ed037606f476784cd0a7e18d4319851b09aa24d49f9929904ce111c5318c65049222dc1b3838d26ae26ac02082f502890f3600b841f0b2a167c02d861f0ab2188c3e4881f003a133429f8447079a099c52f8b8314490f361e6896392c601fc0228a1c8f93177402d43658a8e0d943e44a49a37a45548e791c514ce44824d5d0a7210226ac854405d85fe017481f4a25a1423f548c39189231a45248c580831495259695a82192db925568c290a11faa461c81782f92fa1230e7ee91af23be473c8de896523891f8e85291b304fe3f621a3d003208209fc7d8405b80b6005c1a3874b808601fc00c94e0868f18b402d841f0b3e230c3038a2511421d2c1a394910376138453b43478c5a167c303834706c242847ea9193230e29c48a4474b80b62554316841f0b36165400b85f90e96258c03f80110fc614dc4e247e3803a1f8a512c62d00b6107c2cf88c30c0e29247de8a250ada0ef43a08a6906ba532c53bcc65215e3f748d791df22aa29c62ab9561256e4aea534d2ed14c606ec52ac4e118c9292602d8955144b016c49e83bc94075b4c6324495830a12523f1c7e30a8127a629b95ea93c7429c8549081215626ae5339094927f44948df888f23b11c2681990a505ce45ca1f9c8a307e6555a192d1ab234e465c8d488a308b2342202dc62d0b3e0c941ae805b111617cc3a0929b0c5a0c944f4856d04da107c2cf88c3002e58cc97683b10376278c270807f0036237c16880171176298c477824908fe126c1c9856fa30e428481796d722dd016e31689e90ada0c942cf835f1706016c1368607230e464c85080411ea2112449f405b864a27a4148862d083e15b42cf835f1706445c8c69187232642848c48fd500b615bcab089650fea24fc40085c10136103422b89c4864b18b44f4856d0b36230c00b801d07960c943a0888b0be626acba78709051e0a441ed8043087601fc0e281190fbe59d24ffd1af207a42bcb4d91e08e1317cc1e58017012e524414b81b90f3e0b2cac5409787620f6c4f180970e110c9631689e90b3e0d841924329ab0e1152192c62d079615b42cd85951186005c1928329038606ec21d8709052225fc4f189f58a6e1f8a4f4c0170bf224f44b1807f0086279e14b829104aa0eda4f0d1b5214a0bfc81949d5a36a45cc852899b206522fe45f9054938b110422a49c3a2de465485082e914f522260eb89fe906b20d444483a1074e2fda4cac995173a0d24664499986860d245d1499586860d3c5bd498f805626d404e4987852209ac4bfc29106da0a5a48ec351069e2daa45eca55069e0d54696488999920eb46044835983634bc1cf8cf08fe75bcc4f346f98b96137a24dcb7b177e2e3c5248bc0892b05dc37c8382825b04b40e94017892a02f400b4495892a126a2e9ce45044a387224ac0170ba6125420f93c52e8e57041484711a3ca42d411491268df3097448e83808d1f268c26f4097812e) (ReplayFast.packedGroup 6 0x97e09d80e900b6115412f95a504da0d3485791af1fba4714ab093d511350d3622a805b04be073420f95a5266a15649ba813b1d965c049e594dd1a1a01f40748d49110626d44a1952f06ba22ec1a2834d07620a1c24d83930911220e1368361144e2a0c53d8633232a47a414388c9024a47c212fc4550276097caa48a79021e036c2118a7927820194b80807d1106091c1ad89b50a62542499a835d2a5e250e0929770910707ac4ba86258c4a07ecb5b425f8846018c0fb813b24de59c42c1807d278211d41ad83611d4a285cbe4802b131e097c97d4143a39e42bc8d791bd238a44840a195608caf2a7432b8a9490eb25fc16b481991a642b202ec22900ba449a09dc13b08a91f264888a610c1e42ca162c5bf0b7625ca14ac66f0cda0a54162463192fe56f2162c6b30cde19b419596b703922e6480489732e8617ecaff4295950259c2124c79b0979063ea8789fe8277207c02d813b08464ef40c791ab215640e4ab087ff0f4a0924136923511060bcc17391d5231a015c8bc42499d221564ad28249215646acab087ff0f4a40e47ed85c523aa5a6c4a283671196384c162418fa77a04ec2118a7f103e007402d818f04da176414a85970f3a18c2323c819207918c609d8423003a016c40f8a7f277a063c2ec826d052a283431a86970f86278459e8618852b15640e696ef266a11c458c95eb29960d74319834b072609d619f8b6e831f1564ad2818f04ea1aec35886b72bbe5f2cb7a8a25041e141c1e38a1a84eb007434b84bd0bc214dcaf5868729961abc969802d1805063e2ac8a47031e092635886b71421063e52385592bbe5f2cb7a85e104ea101429b83bd2bd61cfc14a413b903e016c032841f00fe00b4022813b0d2e063c8e88fdb235642ac67090390a9621d4200826d119616dc13487fb10720db442f91d5064e551c8bc418f8276019403f8045005a107c53f801d049209b42ec818f082627bc3ce86970c331f7c601418f803a177c2ec8631096a0ee425a8ea50b5a172420087f525061ae44ae85d90bbe09b434b866d2af61e74aff89730ac24cc41b1818f0c8e26bc30c464784da191c14397b50f92400c171909e8f9324443e446478c8e244485493392129244611485228c8f471c99c91568a47405c1739114831f172420087ff0ec643342918a61010a063a318c26d0d2e1b0c6018a1326121cfc1ac896311f9092609d841f00b609242ae84b52f965bd413d83b908ea0f36b38950887733a94a84427baaf625ca124c13b0d2e019403f8045005a107c53f881f2d665f1c124847508224a24a7581c504f623f4601427b84ea23f41c283ba8493107c361806500fe011434b802d00b660c435f873f2f9e0d64b058307255209246018ac502620ef4bda829d2ba22ada124c24902620ef4bda837b04f653a44a14249a64e297c4f8824903fa0ee2124c3bd0d160dec41a83af128611fc66c413b80ca01fc022802d083e016c124826d0bbe33841e6865b266a12d4af985310c8e244423a84112ce2115caa495090b5a25744778d4906c20d742e48401090603d419587f50376072494292890e1e0f941c382870c6202e45df8d5f183204ec6aa4631a95e163c318913122ad2446752960b2a121c46954835c879b019403f8045083e09b467085d90bbe00b400e805b13fe0f34209841113de35243ef8c032d6a52ba1e6c06500fe011420f8a7f00b62c643d7835d079a258c1ad85312bd50f3600e89108493019403f8045083e016c507824923aa474485591cf20720bfcaaa424980b6283c032807f008a107c12494ed13fe33bc632841116ee4334144d03f05fe4792124c05b141e019403f8045083e29fc40f8711079a11d420894eb049257ac4d086350fbe42d46778288879b016c58c87af079a0d72388c41f00b659c45f984750f5e2c621e6c5ad2a92207c67781fd13420f343888e132d6d33be858869b21692fce1ae830700ca01fc022802d083e016cb38930908ea2c6475284b5264e297c4f8858f0d365a0c7f180a717e533a61e586890b65338691a90ab20720bcc17397b7231a4c248bc438d8d720e32601d327180603f619380fc99b714bcb2c944893e70f2c4f94cd7ae6a53d2668c8f92f86083a540c259150133369fb935124fd2cf60208b3c93eb14bc29389f498ff3c5c78a48fdadaa57aa207c47b23263f548c791872322462401d854f080215943fa880110c2103c25f88ef1a9218342c788fd1742139c6964c3b883e150a50dca1b18760cf45a74215842a01fa601c9d52ae2100485a9543213d25b66018c7f13aa55c44b687c298ff0d1c46c87e32f22147463f4cb58c1e14e263fc3470fc600fc1a388d90fc6218c9c6908f0c76173c8c04c53919e48d24dac9b5021d3146961947295732ae42418c3e988728247de4c39ab821152615d50f115d2dde5bb8b189823545486641cd8a620732440cf0f13891d863b0888092fb24044b4897c9803165c34b801d04da1f0c31a89ee84b7096c01547c38f863eec85a910d21491f0eab88fd90f8646d25fdc5e12bbe16d4b2c8bfb28922a144f1822518023f12601d0b123624794b29917e97672ecc8d0434d88fa0d32600c27122211ebe3d7978123221a6c8ca4bffa16a456c7f197b923692ff61b3923497f70cec53d4bb39fbe40fc0c88bb297e72e942c78bb3a36245fc8f28755207d)) (q (ReplayFast.packedGroup 6 0x16f21a6c05d01ea0d5c2b38cd714fe007434b8039069a1aec20f93bd087a146cb698a0c869b159c07a834d0071159e02d832100ba03d41ab873f078e00e440f856710a658bc202456794fe1a5c2118065306249bc03f86bf0b5a0114b9f8751122242042b384470f9103d602e83c70072016c07a841f1e1e16bcb20970103d6043c49780d5088116be02d835d2996073453f93bd277657aa2d5c0db021d03d6211803901ea01741ae830700b60194209841108de043c00e8a7f00fe00b40228263235e5524857903d0b92100498487f522fa297c08982e7210a30acc1291d684c723bc6a48483088e098c4ce82cd0b1e183c60c8bbf02724102166c99d21621d4431889a084c70b3467788fd295e163c83e40f580ba108c1ae803900ca03d403e93c103d6043cb3880d50c4a60ba07ac06506ba0cb401c805b00e60c8403f804501ea5524857903d261220fa07ac321163203d42d5826281eb2c64201938b11de35244ae848101ea120c69a96b1174d16ae25a92a884c7098c67784470b1e07f461c82912ced0d3621e801d069a108c209879c869b1a5c01c96b32fda108c53f806500fe0114166c447059323f429a405d86c201742ce841f06b21a241a6970100f601f44b482c90a8653d4b1b89bb0ada00ac166832a859300e41b08359083e532c35d86bd05920084464809b8266026c010869711fa111c7de8c02869b017420f83610d760d6401c8a7f069a53d49de94cb0d2e146e099844711fa300c258c26d18850d3601c836106b2017440f86bd0593214cb17850682672dfc01f803b1f610176258807d0846019401c805d09760d641b0970100fa108c34480392f8e5acc223855f026657f4195413386c20d643448583261259c406c928b26d20d3432c405d86b20d84b80896901d2108c344805d088e439c099895d0b5a0cac01d84010ffe1d8c2d7864d08460f2c01582c9307a16c42368413087a25cc997854082675c04b209309026610fc25a8ea4826725a401584b50265093e2c1938b049e11b428d405d86c21a5c1ac9327088e14d418a895d0b5a00ec73387f70e9201746088cb50b5516be040809b1f7a02aa29ac53512da2cf438444b1884601941ac83610072016c00e881f14fe01fc0168045088e12c42d784b5255216c420985df887a1e722d8d82f084516be87385ad08021fdc3a486972d6614d402e83212fda23f202ec263196a01742c88567210112c600e842306c21a5c2c19309096210f43ce853592da0c9c1a38c0289630c8475284b51872097c14883bc893723a480182f520850e8e9b9831520720b9c8bc435b878e2ff491a826d11965edc1ee90bb00c6334217ec2fd21690c8666a95d115ce11f4576417382e6078c9d942db91ca40e2144c8cf04ad098e14490b084bf0c9c403425b8ea2433212bd1ab21564754b4d90388287018cbe1813b8a0e26c2054c02912d225f44bb820906b2445a04ecb9709ce345201cc09d04b6050c22a825b0152027412f8697027606fc02d859704ae4f040f5873f021e6164bf283e501aa1aec2848a39076260a44ef826d0d32278c54286cd04c62cf401c426384c60b6c8ea84cb22f10b6e16d82e9224e299c8ad42dba22a299c8a34263a382132c8ba42578152097c09d807d00f615642e2970104b65f7c6868587013a016c0be82db04c626e4b2a96f504ae00ac33684b085b7016c09d970104be02a42c3825b2fbe171416d817d805205f44be890114b217aca0042db8152097c19086890d620b6a190c09d0276500c054825f0b2e156412d8d0d2e0206fc02d832105b61adc2d9824485b70d64054825f0b2e04ec03e807b0ab2096c04e869700b60b6c2ec85b717f60d6c24442db86b217842a0826d0c6a0e8c14387c3149a57f416d43a389122a141adc9e3131e0bd416e894323050c862ac84c906561af428486fe84b7107c054c42308aa097c09d97010152258406d84130bf65acc885810f06b225a43ce40a98276097c0328321013a06fc02d807d01520d6c292852f0bc2096c39f93210d3a0ec4998425b864202a41ad852f2e8614942f0940314da14d429897010656096c4c7828d05920eda12dc287116e5ce440440a9ae0203a493184b50d865acc35f94030e7e0d644b4832b307a16c412d898f0056051c1b680810b5a2574bda83a3167a02a40c885de87530ea485143a38b5a2574bda80a9053a0c961d783a3199d096ec1e85b104b6263a190c71b060a60c204ec25f027606fc074805b013a473c8d78fdd238a00ec0428321215e107c8de88c32ac211642ac87ff1b3e1d8c2d780ab22aa09b4aef4321a35e3f7401d806323ba152420087ff0ec602ac136950f110e29ac41c97c70d86334439f83bc813b04ec345856d01b24fcc18393c10af2126c12f8d0d00c606fc074805b00fa167422a8cdb06421784136809d283a1bbc9be89b730b64c9c08a82cd064a2cf459084010ffe1d8c36688831bce3eea441c89b1fc606c47f246cda15245dc17491ca813b15e49f9806303ee06fcbe1809d131e1b341c684b1928612c2345c49b0845177e8198fb1206e17249ac449b84be04ecb80926f2ce2160c20f868908ea582c26f834d03ee49bcb389701083e11d42c1960b0d12137cc2c83072c82115466d84b52f8e1b0cb598315283a2694c2d85df17660e04345829d1146331a1a6c1271191) (q (ReplayFast.packedGroup 6 0x2d3a02dcfbd06da228202ac0230886008c210841d0072012c1ac94cb079629fc02d826d05220a5c02a86310d720b14011842104b6196c1c3813300961a5c20e801d08f601cc25a879d16760edc2b08375028623ec87385ad12ba14e42008863010a169c3fa87ff0c1a4ae494287631baa6024055934b0d9e4efc3b3405faa920c548be405b865a0ef4450805b0612467a02dc35906ca0a74bda903121460c5402cc2e722e1015634b82c88097008c20e842108f6016c0398361144e39ec73b91871faa46248c9840f07fa00ec004804b00aa01643ff807f0ec6011481788b5015e02ac0ec818b294500e622680238b5e01f402f810f01aa4f040748023007246ac8e9854f1fb600ec20087ff0ec63f6c46780f52b1228248a9407d804601f48c685af013501f6011807d00b6314c04093bd051202a635d93a2810342ac21197b7074649ba03ec023235642ac2ab80390b6a17147ed803b00be10b402d91cf08021fd43fd880110be02042ac841f237202a434b83570d7601f49f9911f22f2223c96991cc8153161c8e7835d26ea258c88f88ef1a9251cc31b8a688103008c855881f00be016c211835b00ca01fc022903919c20bfc46583671072475202fc02302fa233c05490ab0102289c02f97011d2200e48e781bf0d621adc20f84e10ace25f41a641bfa356475417a957082fb02a401190ab0102017cb808fdb235600ec01c805b0b8a16d420f8587144e1a5c8e797df02fa165c50686350f3a46ac8ea82f5271902a60408023215608cc8e84081804646ac8558557231a0d841ac86971fb600ec04086bb08021fd43fd880110be01f48bc8903223e473c20f91b92996223ca3091cc8103008c855805f2e0246341b0835912d21a5c0748fdb235600ec74891d10152115c0df88cf2ac2314c3fa87ff0ff65edc400876310be018c18a80ab2b1245e4004808122a601f417088612f8646748dc8973052a42ea0dfc02323a242ac02f970106c20d644b486971d2246ac01c95610ff6217c114911f062a45e403e86b90aba16d42118a49049d02a6011918d06b20d8402f80a9119e42ac0748fdb235600ecab087ff0ec6562461c91528153008c85580390b6a4744b8089690d2e46acab087fb10be08a488f831522f201f42ae842314924e2a03ed1ab0aae4754174954680bf017c1968023007242ac11991d10136178403e409b80460cb462982db26e622ea03ec81f2fb5017e011918d06c20d643448697003a008c7ed91ab00763a4401c805f23a2107c35e86bb0b3a165c85591cf2372159c8ea85412ac218d43fa938d10020e8c174911f22f2223cb6e91cc80bf008c8d58fdb0076152420087f502260c1c02d90ab0452447c1d1831526e62ff491a8c5322f240e446588390eba475202ec59710f9008e011805d007201f42d5801d0136107c02f873f0b2e4bb40de84770b721e7450c405f80ba008c03e85ab08ae026c20f94f50ada1a2c40f803900b6017c07a8a6314123ef463289bd29da44dc2ba8ab90d3e12d419a8bfe80bf016c0e685ab083e29fc40f801d078e4f2c4dc8477038a06f40e4805f142a4cd4af5409b80fa008c1e3805d0072108c032846d01361cfc99e813b2a11026e2118065004600e403e846f021e01fc0228a7f0822017402d809b04c6407a04dc42308de043c208869880fb008c02e803900b601f4bf2810f01aa026c78784408137008c03e805d27820f34211407d80460f1c02e803900b6207c1908279088e4ef42de88810e7e1ac42b389c4804716bc122802301b65c04a1980e900ba00e403e809b087a06fc20f859729ea1e742b680a914c506fe22b8423037e104c3ce896912f506fe8c38fd52326464401d860f04c901f62d782450046036cb80943300fa01ec02e803900b6289c8c79193048e352421f860f005646449d195131286270a04dc6c3143230ea011c245037e017401c851b0b5e0ee42cb809b0d6e1ac42b3879d0046271204dc03900ba0914b80851b01d216bc2ef83b91432026c2e082911f7a507450d856d0991026e12297010a3600e402e85af0772107cbef809b138a0084464409b813627121dcc4230d8612d41dc45dfa30e464c2ef8b3d2bad177e8c38fd5007622d42ef451b848a03a402e8039144e146c8c345df8156562404091490b82271228dcfd500764284ab087ff0ec657048a4833b2b11091602e82450bbe107ca7a856d08ae1a2c513859714fe007401c843d277a1e7434b8a192fda146a2efc05b048a29fc02e803908460194209841100fe01142ef46ff916a15ba2efc01d0dfe177c36147c9a15e40f41798c2a8dff289c34cc263231d178601c85b5003a115c20f94f50ada1a2c51385970f3a115c02d841f29ea15b43458a270ab200e42da8a7f103e00743898a190bc211dc60081c5037a017c24d468ba30e42848c4911718a25582122c2790b5e207c00e805d0072016c19085d3277a22042ce859710a616f435886b70782159c12289b30c9a17241a4834315262e7c2408b968b93428481782e722dd16f624d88b50c6516be2238038869b165c3ce427980ba00e402d842300ca01fc022844706420ee425a8c39093609e431940f58522170422f405d807201741a680f50e7e07ac08780d5078e16ba2d8ca090762561a2d7d7012c8224bc03d85b10d6a16ba2d8c423306216be22085678b72) (ReplayFast.packedGroup 6 0x5149d1408d8046010c084810700fe237c011805300aa02340848107083e06ecbef8a7f0d2e09b447e80b28213008c02a80bd00460424021811900a6107c0468023008601fc03097df0d2e015413684bd28c202ce4ea8c0301fa55c4521408d8046010c046810700fe237c011810714fe06f40298421028a073402a826d083e112423995eb2996095c16a80fd0641023e32b84832ffd0236011804302120464011805500a604241be8421028a073420f808d097901ee03d80b2811b09b4af594cb25a60d7407e825b14f50156011808f00a6023401180550d6e1aec97685d3025e05dc47b801c825f014c046859700aa1e7435b86bb25da1ac40118421083e010c08480510ace1d2c03d80b511ee00ac096863d25224fcc1f9877480ab0234029802308420514127812f00aa07ec0ae84bd01fa127c4bc89db129a27443e389e482fb09cc892412f878e0f2c1ac871280ab008c127810300f6010c02a408d80460234047c1070e950236046808e82130714081843a811f008c127810300f6014c21081451d96073402180b500564eec1be408d878e0f2c1af818a80ab0df443f4053831e008c05e8023031e0424211807b00a6041c09783c702ba040c0478043016a5f9439f83e5078e005c0be80550d6619bc4af8a11077624c434b802b025a061412289850ac216b4bdb8cb514c10156b5986bf00aa0234c18415d8206041c3a94151830a2612097c08f2a12063c01180bd00a6063c0118103020e01ec047804306b21a2405a894f12d5040685390811032427a047c0230086018c03f80bd00a6008c021806300fe04242118103020e04240319541008649bcb38808f063605448858996811f59c40fb808f03a600ac0c2812f307d014e0c7805300f6040401180bd06ba598c387870b00460d141e38103020e08cc3a983bb02ba096c025958d04c64d74a0182472c26282a131c5252741096e08780b884670d74b31870f00460d141e38103020e1d4c52e83bb230e42840208109231a040c00b80e924de0ad49ae847706da5f3c11985c9232609942b785cf19b104065138023031e040c083807b0212014c1ae8e792322461c080826d0ea640bc12d8177230a02cc096916f05c655c48504101944e008c0c7805306ba464473c8103020e005c85083bd230a1d4c080902e80a7014c01180bd031d096e8c3918d04da0a141459149232616a43078430842b2ccc6ae847f1a85063e011844f0046010c10a409985fa400a029c0530046010c127807b0132598c1a2870d2de6202a04cc9710046289c85091910206041c00b83cb0ea640bc04c918502030be405c8a7b0b1e254204cc3cb0046040c0838043076602d44e989670055014e1e58023049e041c081875302ba008c1b0824f0206041c03d810907960c1c021809f04b60f94386870f04c6091c08a802102a20404096896b03a64aa40c280992aa64d4402982192c150266873928b24d60914a2496710a4a14bc29885430ce2026407e8b21031d098e0818107002e0f2c02197cf016a274c015896b03a6336ca24818504d2507212dc361049e01ec01180431015093e3a58022848f008c021887e825b04a40964245af16096a119c4570212463493782b523121164494918a837f183c8c9418fa34e40cc2b282c283170f2c5c18e7882fb1804a01414399ca33c45fb8cbb030250c49f4413397022ce49838b7082570b143ce410f86aa09d204dc4bd025612ca04bc4e718c502065768a8d09ce2ba201ccced16fa139c66f4023804600e424c881e80bf30b41a78b4880ab12f4361957b0256057401540398046126401c404b8936428481782ff232900e653f88c90096008c2108055007229fc02f973f01021cfc04b875101364cf437f842f045a148c840409b8046122c0258a7f00aa017cb9f8097109e04cc01c842121ce1c2420087f70e921fec41987f5104a1d44040873f0d2e1074359809b065a0f1c03984b5015e08a4291953f26ba10bc2be856126621b242c8942b03fa050c08780c32aa2198c02c9035205a1a8481d410f9402043c544414389da31c462b8c3f0e5617a4382410f89ce280455f40978096008c2108055007229fc02f973f01021cfc04b933d1391025e011804b0072017c615842100aa29fcb9f80810cda1cfc1e3841d003a1acc04d810f05220a5c1d882c5012e1e7436e8640821f1acc1e383651f7a228416282670c02198a04dc4b50fad02061ae809b0dfe02043a886a307260cc45c4408181721a8c608405f804600e402a842114fe12f4969805f0d2e14d202cc2f900b1017e1ae87af0172126c07e8a4d0c660b441b6833a80ab008c210803900aa40f461590af05e60b9c02f918e80ab008c02580390842015420e94cb27da29fc2218081059a12d4ac6899d21ce04cc08787090dfe0fe43fa8825015e2684488829108be0c6c154829701eb0f1c1ed83b1118102be85390ad0d42427a040d5bd0c62016c63240558072008c20e94cb009610849f68a7f11fa063c07e899c80974ef401c804b004610742108a7f00aa1b0c040973f0dfe02bc1368142815f02bc07a8a1a81031b0c040826d0c6215bc0a1c25b0266110c25a810f87e254741198fbb214a429c854909f215a02142d388648103532c05780f501021f2207ac3bd114102be1de8954813730ac32390ae81030d9403ec3490686)))) (q (q (ReplayFast.packedGroup 6 0x2d4cbf28a890906084410382271ec2435c32e82448423120c0f3952d026e1f520ffc4e700ee5f9455f40b181625e620b4cf5d1f520ba417f8f99124a3d4a058cc61187e2d5c2c382072a5a5f943e98ac30f5601dc11f407b8b2e023402f80b1042201ec0b4865b011a017c0ff807b02d202c4046805f0b2e09d4273865b18ce3124a9e8c5e80f7023402f8b57016205a463883970d6216742cf86b7142231340f08c3f18da26342cb879d030612fc197807b146e31120b4c0b1011a017c2cb8169042309d41b2407b989a30fc63081e12e2e1fac3e8972901f254b4a618c45184a081c15d807a830731c434b8c6109da09944198f790ff617341fc838a8163023402f83970b2e167c2ce85870d1223840c181690cb61adc131866d10fa159c0588b5703ff2d3c5ae953d16a902c647081ff1f0601dc05841ff812e08440ff4097812e31b20ffc1ff09ce31243408c54842326ec24741ff98e231341d083d30d9e31a20c1c365186630d461691370d0230ba0b4c08d00be0ef4084413fa7362b0a046c257027e07fc046813f02d20f1c39f859d0b2e093c358818304222df45bd8587142218747bc826504e5084619e8279195e09945088cb30b9e3de20c1c08d049e1ac42ce81690e7e0f1c43582630072060c5bd87370cda28445c0861d1ef2081c10883c1137626cc5ba94b516bd08465bd886b0d9228dc5b883992fca4f8c0404183827e05ac1278169078e1ac42ce873f14220f1c43585970b3a1cfc10a887c811b093c358859d02d204fc1988349011a2e1c0fe873f078e28441238b8a811b04fc1a4824f02d221ac358859d0e7e0f1c508818330be193450689b3137616ec1088bbd178a2da45d480d3011a2a740f3847f061a2d02046c86b078e07ac0468f55047a13244e98980847b19a4a2342118b0e1cfc1088bc116da2eb439b847d25ca21c49828edd040e29c2108c1fd048d060e1e386b10b3a1cfc508886b03fa196c2cb858707821b2451b887d00a20a2427f8211178a2e445dc83ab0e5a060c37588a51152227c3d4884d0fb24b6415d899f2fca081c54e823d03ce51f4077944a8423161c1e3859d0e7e2844144886b0b2e21f410885cf172a2eec1c8818305062a841dd85cf212e50645a2428387760232108c587051213fc1e3873f0ace07f47bc8f6705165f9414a8617042221c44398b9517762a843db83910306079c14180eb28950a5623d848308ea195a145d447003647e2144c1fd177a2f0410883ab0e56173c3748f67114e1ee4bf2828301e62a6a127c1690e7e04fc4768a190d82141c343824f04f200e45bd85870c3a09ca13cc33d195a139c655424f8e7e141c1988349170a0cc439f850706922e1c2c38b8b0b9e5f949ff8a8e82d304fc0b4859f03fd05a609f816903fd091e2e790b282d3161c09f824f02d22dec5be8b7303d22e0430e83a5048e5df20b4c34f067a05a46648ccb194e139c6628ccf226e173c1818cc2849f07f409f899907560ef4851413f84ae04fc39f83970516063c13c813f049e0e5c2ce861d0e7e1ac4508919284f3299414484e7027e1cfc1278397031e16742cb8279072e1ac450889cd10fa014421c4289827e093c0c78ced0e7e0e5c67885cf05120a2e885933d1eca1b1c09d42898e7e0e5c2ce86b114223e9c03b97e515d904fe09f82578b3e299209fc13f049e196c0c7825716fa2dcc5c092db0fd221b41d2950a84af299409f84e703c6093c1cb818f0b0e165c12b827984c609d6132979884c7167447092791d3e4ad450b92a912ca56f42fe8a37078104fe127818f16f6332467888ab0fd61fa43e8886d027e33b44b797e90b3e337433986891eca0534a288cac827f1ce432d8cf10b9e0e9409f86e908f61becb7288cc849f063c36185870b3e4284127873f0d821a1c01c826316f61874bf293ff1519098e361859f0e7e1b0434380390b3a161c13184e719c6173c139d7e527fe0202131c687007233c42e797e5010201dc7d395df1efe09c42298f4a849f1b0c2cf8587031e098c5bd8b7d16e62e0430e81e9049d098e36185970b3e161c0c782632f323e0c03b808115da2bbc57282650d0244dc5734263929e1b0c2cb859f0b3a161c50c818f2f323e0c0b3826309ce095c0a9822504ca532c2568e9f256a5b4406c928b04c20b5a132d26f2d225f7a12bc039198a095c67142638b0e33246768cf103c2095e2e7824f874a5004123c6fb28d909160f8841b2192432c1f5855314b65a12119c741078e17e4503862a844b4aa493784db09ba1604b48421580a25e6a108c3ab0b9e20c4995861682af3a7c10d9671043a055ca6e41bf87262d6c1a58b48831f07f4850418b85be427a0c2c05f0e7e141c097c12f06920cc45a5415d922a3d8a0a2c0d92d9504be5a4833d185101f617a90a280bf01f402f4109a3d24612083c2d525a64932046c1eb0e7e0f8a03fc85308a901ee130971d0571018e10a8063165e120469f406388fa120c58d4061a5520156301974280a7104c2b84043837e4642011c02300aa02f49de80430046027c10840438046015402180bd0039010e02a80230086014c0838103024201ea029d3bd0087008c02a80bd0046010c03f806300c229fc029808d00aa09b4210841f0212165c35d84c92e7e22ec35886bb0d6e1e74028856709122a144d582250a45042604680530842) (ReplayFast.packedGroup 6 0x283431a83150d761a5c136828d0f86097c29583f311be0954a2340df82ee4a240e280df021e09aa22fc4e519bd1166241847f1a21110603b96c888772cfc2418b4088732f042418bc4885f2fdc553848317f1103e42b82b087e34204ab8911a87c713942758b64856f4c2c15b43d3864248d21e6d0a5236208d47c343cba16a55c48da43b985c6016484f43b3a02e06447e240e388e611c407197ac874b29dc1d243ab80ee2d9a1d2c6550a62184a1c6c69704da0e3430c89ee874359c4214422984520bec7d78227228908a617d823504523dea1c4cb8d07120e845ca43a390462c121ccc47d09062c1a1cbd6710436502c0338478872b120468c43918cae2e9c2408bbc871f17ac42c438b80c6198458c437d8e521cb439b8d6086f311f455541a383be068a197c32f09bd0d9e4a085550a96493a1b2cb7117020e3c5b9435b8b1e4b9216ccf0705b10d3638a871b07dd0d160f3947885b308744fc82d9034d0cee25e92d304bd0cd65d28aaf0902303a197c7150e361c7c1f7430d97f233d41cd8cbc86132e145d78bc1171e53445db42f38b7e0de4479864e80f70bcc03d42fd83ce0c32179c5dd00090b7e39d81c0848f1ccc352410f890a043c12342db9fae46740798f8485af02543924247890a091a166c0132cbd0b2609285d0858b1cf4ab242c397ae2a8c23f8bd08573079c99242b59f1a42ac11a91d0852b5d54bb48aa885132aec1fb8ac28507076454d424f83ce07745434211976a2f042728bc680f701ec9ec4185942a150424386f8821f09742a0407b8b3e125c087918f144e24f40c7807a821f00141088017030a289c05c96330e820ec41c98bc717262efc5a1878908f64a6c0874211892e13d42129671002e0844477938b08ea112412742118b3600142129671127a17e493792f9002e0074303826d044a5b44be492fb0b4609641b18211232610c49068f9f22be1d7c7f3416588222672012d33f02ca009213cc5bf0db909d609682d484e7122c22a410991aa109203ed1e9021201f48d2426f8cfa061a03dc07b231d00968c780252079098e5ab952516b1096e118918c84af02ec43f424fa6824632123d4870a8109162bc9062821f2a7c0878bbe847f083c34e8694846749bc2144197832e13c20b2c16b02ca3d3a005c00b11c508667ca8f5904fe3d2210ac03500f1084622485c283ff28340d0c5bb0b7e0f020c7d6710849060e03b81df120904fe6af84e91a9502c64c49670812f08c485940518b9e1cac0d0400580a2025c0df918f000a125c0028017012e02c45448b5700a231940df80a316a211fc8c640b180a2025c05884eb037e001400b813e8163014404b8c65037e001400b8b5b18de2b1c03b8497002e2b1c0518fa308fe316a04bc0b1012e02c48c7410f88fe2eaa058c00500a2060c51380b1030a063c1a5810f1d3e26720c7c2330f5d06165138741002e00742cd85950696043c4ce8e9f0d264aa495a85f913164bea058c005092e01440588183017207f40028017153e2efc5138741215611fc5d585f70c5e3d6407984531f75060e0028497016200140288183030a463423f818f133a028c5ba4185802e063c5464183831e2dea0b3c65d0f3102c60288393231e01441c98005002e02c4275818f03fd02c6028818f017100160288005037e463c028800518ca02c45ac8b4916ae2d540b3847b08fa10942088b5082cf2d745ad8b570cc2531c59a40b194ca014400281bf016226f48c740b180a200140df918f000a014405880b909d630ca058c051000a319405884eb02ce13ac9d18183044a12dc24c8935270622fa0c1c499126a4e0c7b0416780a200140df939b158d02c60288005037e31bc9d18c710cc23ea40b1816718d21e445eb400580a20614058800514ca060c03d93750ab2187452b41839e1e096c5bd8b7d0172267434f8e9f226e49e4a6592a9043225945ba841b2796156c23e861d24c90016532918f00a206140588b7b133a08440c18b7d274618745c0921f21aa3de42aa8225093e2de490987c7000a12dc82d4211951a02e45be858f0c3a4ffa058c051030a02e41c980b119da13ac8c740b194ca01441c9918f00a20614058899c83ff4e6c57640b1817213ac67895a501623de4112849f19ca1f1c5fb418580a206140c7839306962f0a0c2c051031e0e4c1a58bc70b9e07f453295a52165060e9e584990aee10920b4c4cd0c51057624597ec80a30144097c097231d02c667685cf19e1025e7c88231215d02365a48077156d01ee137815c80a329940468051025e01440b4865b00f60e5c2cf8587011a21ac1318365069208545ab405182d201ec2cb808d030a02c413a86b10cb61cfc1cb85970b3e16742c383650cda275c508853b0ace014404b8b5916962d74bf28a8903ce4a1c2418211168e26cc1e040978b3e161c2738097187a319cbf28abf00ee4a1c2418f7f1f4e3e842ed94c71f3e26a493d40b1830a05a403d808d0162165c25f859f18da1ac439f83970b3a28440c1418582d2196c03d83970b3e161c046886b04c60d940c281ff042b2d645ae97e51512079c24182110782178cad342118b3e2d643648a37169a0e54a67947c83ff139cbf2939b157d0616bf2813f16ad05a603d873f072e165c2ce808d11da286436081850a0e1a0c343836513ae168c0b4859f016207fc5ac8b4b16ba)) (q (ReplayFast.packedGroup 6 0x3e4a2a5d17f1f0208d484f4547a00640fc11a8f4e8a770c7410e45399f763d2411a8fde8a6b49bc4fc81c32fbd148ea628603134d146e0b1903e882f1c34c2142678b7e099a038c41700e1142e2bd97928a0f5bac6274071934601c2131c01704c5121e1b6848689f3165cbba840489e34ddc51144ed862a563c6da43259442494213ac12d04e90a7614e832488bf518caa9437188be02e210ac0350eae0852192c32506e109d613a970b074513a62a9874c89b7151c26d44df862a4d5226dc69b0cc912b6304966e8507075c14142c989da02c424b84e9003a12b403282c909bd0c6612e828e859324f40c787412b3e166c2ca835d06320b242f989630046136c21242c993160b2226dc74109b618ba276c4df095a125c058806509d224f40c78741004618bc1ae8155084913a62cf8e7e831f15b40c744ad895a137e3c58360895b02c43a08497097a007431689fb0c5e4a6c2f985f50b361504b6e84ad06ba008c212938b02a9137657d820915b91326396851288f319f43654459804212bc34740a1a99602821cac2e120590dee7a784591f2d0c96192837a871b0e34b40848307290166818805921450e8e1d18868865747848be82e9215d02c601180b106561ad435e859f0ab20a1c5088e451afa089c70e432b889a06d2058c023016211e20dac0230855055638d96b706560554a4e41599f0e03cc7ec40b18046007426e85590b2a188c30f835d016213a40ac81b4816302c4143801d09ba187c2ac86230b2a0d742eb869113160eea058c35d06c2137430f85950ab252440dd81b506c21374a4881b90c460a1c30f84c909be13e4058842489d31564103966d09be39140c244df840e39142db85b3063a091226ec4c908550ebe1d78a6e8993125c264448999c6139c67843d389ba02e2143c023003a0f4c14380df0912137c2ac844d0bb213a4387805c89d313d42cb8245084a603453b831f2dba498a26fc44d091215642ee83fe8913008c06f8a6487a7008c06f83d3003a122433685d909bd1256010849504d5137e5068a648913008c06f85dd07a6157424440df8bba037a1e9c5dd07a5137657684e515d1136e46f949c87a7008c13680df089a111c03e83d301c613d202ec68500ba1b120a8c6f31731009e013815089a71bcc4f6449d80465d02156c5bb055907ee0fd84d28793007400b899082b707240ad41b5893a06d2006c3c90019136628089f687db0fb43c944cd8786292a1dfc1db077d132e2f285e70f311326011847886f32b148098ac30902315a19acba5066a120c5d28379066912ce03b8aee87ef2d3c1fb8b56894f13640e942f385e6083a21dc43b224d093e0f1824e855b0ab4b6542e585ca427a24dc9b325150196211842b00ca4dc2247c02314c91226532937509e90ffe1ff842a890f04b416844859e9e116617f8f58872f49bc93f839681c711d4b3880e288a726ec944443ba02e0bfc84044398c7218ec8bd43a585d245fa1b3c367128243a42a390e487170e2c19043a387920b421ccd1b1207e47942b5917e871b0e6458740df8046037a1a6c70d069a15fc178430f87ba1d0a184cf9705ca3e02181c7c507061b6416a42dba25a3e1a087d0b5224e089c7cb40df88a65d0406f95c708f21af408783c70d6a16cc1ab86bb0d2e00742e28a0d090a56c416d84bf2da65b8c2568411083606ec0e484bd07ca046409a83b1005a0c0c27688332b722082181c1e725e6120c285806308b2208c5d242db865a09b408784792b8e1af41e386b50d760d5c2cb8485003a16cc506863501be1a5c3e1830305b60ec4184807710423e5c7ac8b3d09960e34a668f8085b709b416d430384da11e434b810f2b8e1aec35e83c70d6a037c00e85b3141a18d41ab8597090a1f0c181828707621134979882108fe2cf41fd838d0fea111ca669285023e1b3407991311ef90c0e13684790d2e043cae386bb0d7a0f1c35a80df003a16cc506863506ae12143e182db889a0b6c9798821060601dc7cb81b11eb10c0e21d83ad0871037eae384790d7a043c1e386b50b660d5c35d801d0b0e171450684852b62121c06f96d32dc612b4208841b037612f41f2813507620c0c5578af7165e2a6cbaf8b0286070c3c0f192f30a16018c1d183031556208c57f43a387462e92187ca9d152a093c18140df8b8a571c2c3810f08f21af400e83c70d6a16cc50686bb065a0d5c24295b1090e15641d280df07620c3c2478af7165e122458e448f89ce2ab45918af52ebe2c02187ca9715422a3c54894d11531037e2ac85b30b2e0074506844d084a17142c38487051a0cec12188df0832111c25b80df0e2e196415d848f16562bdc58e8ad90cfe0c3a247c195091e139cace448f95420eb454343a5a856123c14383a5094d123ec13833b0e2e533425b865889132c0ca688b24890f2bb45778aa701020774b69841106062b9a242d26f094d11e6ae393cb0aee129a1f9caed15e62a9c18b8ae287c728ac1f983e316d50fce515975119250e661cc8b0c821f5d04ae38361021e0a1c1f9855906b21af4674801d0d6a165c506847905960eda23cc32b0386260c1db43f3821e0a1c00e95c706b20d8435e8ce925262834b718a77094d043e08795c706c2065400e83590d7a33a435a8a0d08f20b2c1f944798656070c1f9846d946e0e02087c01d06c2571c35e835919d2) (q (ReplayFast.packedGroup 6 0xc62a6863b006213a495897910dc61b7c3fa87ff0fee1dec3aa856b03ae044c2b0817f0eba18ec08b81f5007e0fac45c80cf06d616a43cc804d0b0a158c415404d809a021c3a240cf8cee0f0c0a5811703ea00fc1f587dd0fc21f6c3e88893036e216c98d96a1019e158c30485a5053e17c22c2c6e711325a822c0c48b29e913a6274963a87ff11a41ff8079893202c2017c0f3005e1d643b1807900124b122a1c7990fea5732299c31b13f114c6b389447084d13deb5487bc893759cc424889309d61ccca4586772d3e5402153c5eb054d12463988890860b008c7a741cf82c614ca0cdc19b276d02560e7809483c30784182432380465c52141c491064507de0ee82828397088429881f70a4a126c10d415b8396056a145c28b26a9136639684d888db05dc23643b9870e0ee2164c6cf09ed0a3600b829705920a3229ec29705390b26011849d0b6e01b4164453ba60a0a82258c4b108a907ee74a81fa8a6b03fc3b781608a5319bc2ce86c28713101400242dd85ba460a1b2c38906c9144e25f954a87bf0f7ca9483e089f7089498e44e5893a0a1a238c7230e1e1c6c30f8a34833703642c04095812a066a156c471055a11ca253c4a7041d048e091814685930b2421543ef80465a1a197c32f03960fba264c5a92582568a0ccc0b91866066461844938e2a1c340d3853a891b1cfc1ab892282774cf4885813a88d3005c143855d042d002e005821487531d041b040998752206c04c44638cd25ff207dc0fb126d1166357845914e9110649c83d8878f0a1c14b419ba1760ab410741999692066461a819b0b1e19d427587330d5a225c426964b01a5066e34b81be83331a5c0df8199002e2adca7f8b488333005c55b847f185e12342fb8c3316921ccc0cc946b18662d2400b8ab70f0a30b20ccc01703362ada076c1ab01da0662164c4990162085a162c5290a4a579a161c017059105be48d909e81a7034c59a4169845e2272069cbd701a62f3c1a7816f1161034e0b48bd917ae2f7439681e301a60b0c1628aa3090601dc1e38bd109160394944842d17aa1b3c27d81ab14010f1e5eb816917b20da60658a00858b0b0c0f580d90b090b0e1628bdb17ae2f745e483690b0e1104551816f27da2f34161814b08d22f241628bdb06d2161c2208aa327da2f341048bd702de12640f583c709ce2f4c29a911e888305a45ec8bd703c6120c03b945927da2f321b4c16917b22f242f58bd703c61104551848300ee05843b78368888305a45ec8bd703c62f242f582c517b6034c0b7942902c2139c4388bd3260a05c4bf58bcd2f5e2f420b7c16917b22f5c069847d02dd0b160b48bd917ae078c06984eb0b1e0b145e485eb09a250a40b7c16f17a10b160118bdd02d22f645eb84eb058a212444987210cc22f2a162c16917b22f745eb81e309925f8423d92f5154505a6069816917b6167c162416982d2005c5518bd717ba11045e9814d09d601dc1aa96c2888305a400b8aa317ae2f7439684eb03c6144c422883700ee0d549bd96c3179a06a4954849f27d22f521b4d27317910c161a783d885870cf45e64217804600120b8c3571d3d034e59a8bd705862f6c10b8bd901a62a8c2418bd902e22a8c991873703c60c1210bc2c317b6251c10b42c397ae13ac1b48bd90bee0b0c5e8436989d605c455197e10906212c231876b06d251ea0b8c1e30e36251c00b80d317b22f6c275858f06aa11042688bd101b6124c208942d2c6e05c44d1936089a31cdc23e9405139d11065e9844121a62102220cbd30bee2f645eb844109062a8c59a80d317b619d42c7835514e511065ec84410cea139459a96731092224c2c78355144511065ed84411546034c59a444197b22cd4273844088c72cd40ef8bd10c062f242fb8bd90e6251e4b39436986d213ac59a436983ce14f49a580cb0e66178cb5f8463108a205c232840300e6027cb5f884b10de1ccc2f184d108520da45ec453d8ed6212cb398b3489a3125c7ed8497085a021422a861f23a2578c8d540d3802e2f64387871b128e034c23e8bd10bfe17ec3ce96b30d821674011832d13965c545e9840309ce2f540f18bdd11fe2bc49da40d3802e2f6439b81e30bc6034c5e9814d09ce5a3c425886f0c36161c8858bdd065a11a6b6180732d0d034e011801717b212642f18005065a5a1c49a97150b0e2f44201801f115a2f3c06992f5179111060f1873709065f84182c84b0ed601dca3c934b1792180c5e842c3802e2a8c399853c82e302ec234972082df2f5c1618bd5087a11ec4a3816917b21cdc2418aa30a865fac59a840308262f4c0f184e7029a143c42484d10f0220b424f84d717b61e7425e813502e205bc196807300090b0e5eb847b060a2a8c2418bd902d32cd400b82c317ae11ec2fb816917a60574bf18411226e2f6c5e48423179a1ccc27585872ccd05a600b8aa302d2108c2c3859f17b61ccc2cc41698bee005c55189470806104c2208bdb02d218a42cf85370162164a2c8c0230219161624c858180460442084c109085515fe01193ae80ff01fc22a92ef041d15f67de805b11e60b42010c2d105a600842c2457b94fa3082129c5a904a51426284806c8aeb0d24a824571aef611722b7c59d13d515b624b8f0e86570cac011908a8657008c8d790af2b6212ecab8891706551586175964e8abb005c058451b8a36) (ReplayFast.packedGroup 6 0x13bc0158a37070500ae011895709de0bcc0ca86bb0d6a1cfc0bb802b055a1484c1382670db61b8474a806d0132228406e402b89de0c0c011895705e6065435d873f07ca07ac0dc87170b760e04015972b2de23a5404c80dd016215f206ec0d30af60eca015c95709de1cfc1f281b90e2e0e0401182f3032a1aec0f5817701ba02c4011810f0d2e20845068635059e00ac016938d272a0bec37290b286070bcc4ab86bb0b0e1cfc1f281eb03aa006446f80d10132099c2f1972b0bf2531419080b1114230d47d58c3284cf008c39f82ad304e099a179c9570d6a1cfc1f281b92ffa006400d83032f2a0bcc23644ef828a49bc011842884470e5c27793f7043b08742b09857044513be2e08a3f06ea14ca256d00909f112ae31d82eb2f21129644682511f8d0e56973839484730324104952d0faa1f4c3b687ab0f7e03dc11c82710541128e29285270add11464e597ec8897049474141b78aca06da223c0231f2510d67b58f890326223cb6e8f8e88671f7c07e41618a1a0582210c3b712fe0ef220ec26d2cc2233a0d7c09129c106a624181e70e6601dc2758355285253f4a4f8707035e06a4a7141a7834e087a014c299005226ca06ad003208209f4818400180020352018c0010061102e00084ac88130004aea43b9800254ea1cac0010f2906b6000877282d7000442c40938002215202cc0591486429202cc041007a40ca01dc05907720e5480140098c6a4e52001c0fd062a012a000c0030002002420d885c8007000c0048f41046a38e2001c00900063662004c16b001238f400080090836243a004c00102d6000c0048d9d08362482004c0090076058c049416b800600240b581631afd05ae004803b007e140c27f95ad292500060008e88807700047778927083a362c2db800902c6140c27f981710250026742803b001212e400081ad1bf9002600085af125a37f420e85af000237f4496800908363832004c5af1ae216d47028009081205ac6fa440980761404281963d0fea209425284ab022a37bcb9f8315088d024e28184ff2b5a5582004c50309fe13bc2808503105e20cc41287fb0a32128a001c92b0002107474440018002008c2dc88010fea0024001891f2c7a2482001c001004616e400480930896111400140098002249c78085bd2ad9000622880010b6e203c40185488003024c228844508960004001c8010fea002440288110a0a1404001851708650026ae68f248003024c22884450a0a140428185ad0816102400480010a2a10043fa9285086a10846c844518896242c01185c28897024c28285010a0611442258927121216cc28b851508664a0420445b38a0a140428180030b66102c00484348b87249c490854f2cb616b22dec805102216de0498451088a16dc7814549924e55b42de8f00888f08bc6f040938a0213fc2828d3b091600ec04984bb1259024e01d8093096a23d2049c5491d0a604c413882910221fec1fe890b0126111c48445bd8b5a10846c545b9aada16b46ce45498a9236942d7c4bb007512ae322811d09551526486850309fe373c6dd803f0b72374c2a484010b5e1fec6df883309de058c20e8d6e8b73373c4868421083635bc2dc8dbe8b5f16bc9d445b98a0613fc0b191f70b5916dec0c8ef28b6b00d401f8d70807716dc01d85b51d56113c2218dd71b76370cc0c8813250a20a43fa92b11b4a607c6e545b7924e00ec48685b512163aac0118921006a153420087f5250a60642248908807716dc75585b51216243c493803b0a9a10043ff87a50b7223d475184b7125916e6493803b303516de282850109fe122c69d45b5889a24aa2d9c5050a06203c94288030fea57c420545afa58655b22d6c5050a06603a27bc4f7113916ae24f97488b4f106c0a245a58b0e05122ccc04f022114ce2a9856285af0b5c85d429f853e14ca043c29f010d129e14f84a681370a7c04d42d7853e0b5a03fc29f00fd142614f850882770a7c09d4463853e118a291c29f0a4509d614f8274890f0a7c24344f9853e13e2095c29f02550bce14f82f2869b0a7c1a64185853e061211ec29f047908fe14f823e83430a7c0d0412d853e04b22b3c29f0acd164e14f8a1c8b0b0a7c50f4563853e26c22b0c29f13f1154e14f866883a30a7c0e84069853e01a2289c29f0d39046614f811889fb0a7c33c44e9853e194226ac29f125d125614f84fc88a70a7c26a4405853e10121e0c29f0781048614f8120841f0a7c10741d3853e074a213c29f05561bba0ffc29f03f207fa1e3c1dd2c864bfcbee438f853e5c2c2e54389853e0b5c13542ad853e0e22143d72f18f108562ff879c828b008cbd0405380a6114a082d57525524e2a081d4f514120ab2074c1770a8209ac36c849481b3164414340d5878a0e3a027c26d0206036c06c80d5002e013c0a2826701d20a7c293852f0b4213e400240e981aa036408180d704da013c6f997a0809f040c06c80e92ce20414027842681d3040cbd0804f853e040cbcd80d9037a071411e817d14a202ec4e3829f006a03640de81c5047a035c06d80e9009e4c04b088147024e0fec3fa8825044e427c05790ad0a262352027c163001608540fe804f210106de26081b6851b0a341e340df81be0a421b5c0df052d0a7eabd85d2836f5604aa7417f967201dc55340cf8142046a043c6270c42287a026c5531bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x9544f3848d118a533408081052ae20442082c16f05d2043a073c4292f8e5accc18820f0e7e279c0828144810b122c24b849d008e036414884bb096e0a34022801500260044007830f03a6157c21480e7069a062412a80850e224c720c4c2912012099c23589f3065e196411f40e788520a44146852f0b76096412e85bf11a24c74073818907b6129a0e9c56d083609b41958497008e036425b84bb008a004c008835d051a0a44954899d059e0edc135818907b6074c0e6887502de043c1748100859f0a3415ac3b106c109d6023801303ff073443a418b8b3a28340e3873f0842105a042d3310109036622680d8825f0114195812e818319b40ff4095818202540c590b483a70c6c15481d284e307244e0426790ea14dc4c3421f852214dc12c8875043e01ec4cf8f0e82f716540bd4265870e14f2130c99307f9096e12e837e842b5acc2fd821481c349bc070967084731a243f942238cda26ec1e0422185d600c210ecc6b002e2b020f6c70f2ea507461738f4e8007000c21d419bace2502c23b4197804610ac8e7819b20723e340b191ab032e4754855877122f2015c12d4197833640e48e790ab05fe15548d581d1032e3e3497981630ad64e948bc81312399065e039819683a346348558231032d066e0cd80230569066e25b91cd2156473c0cd918d03a212ec8ea86390aaa1a7c33388850ffa08720e8c2f5097647520e5c06f1d5d066e0cd8023084a4bcc98484bb03d9066e0e8919d004642ac8d5957125e609b42bc83bd07b6066c0e541d1a15612ec8ea8555096e473431c80231f1a074433388b323a6156434b83fe83a322143fe81d0843b55848d541fd858a4dd20e8d6852355072e058841c832f008c7c6417d84623e120add0b305d24602047c08f072101ae949802300d600141368a7a8253156c094406b8af201ac110831f252603040359447252607242bc855b00fe1684094c4270cda00a494541118fc645cc45783f1235a234c8d3410b997e2d9c2b88bbc81671cd43978d60812b0bd416e4085892a144c214407f804601ea03cd081215a234c85340698b3e1cf4234939c809f079c29a4049874e32fa016c0830aae09c43c6402b8412227438083128033008c01580192f4202cc1ed86bb021e56c4016804925e601e403480db145e4bd42c8804f04c601fcb7b8153021101fe9818f6b090a15ea034c02b003200b4024807900465e8405992f30e7e1ad404a859d0b3e07240e286bb07b60cb40428fbd00fe598432a81970e065f7c03484fc810b006405980232f4200b42cf804925e601e40e486bb065a0de466b8703032e1094b30983280ff008cad88fbd02fa5e6cb308227260642cc219861c80f3008cbd080b30b3e1422024c019016601e4227801900465e8401580b32b621aec0878821264e2cf420087f510024a0c016841b0e7e1ad404a8fbd0b2e16742cf81c50d2e122c1918443003a0eec1b18a37070a0ab49698943127e0b5431a85372e164e3414c84350092089c2529110809342549a68fba805b006401197a101661aec35a84a90032008cbd0802b01661aec08783db0e7e1a5c03f802d1042012404282b1004620841ed810b091609d2085c023021e05bc25580dd0232400a06ec63b00822522042c69703f2121c2dd8a0d0c6a046407e805927190126015801900465e84156807f09320074094402d8032008c01580b307b6042c008800f0032008cbd0802b01661aec35a83db0b3a00b4b3582b102a2074c24390bb02b500b603f802b0032122c01197a1016602c420d83db0e7e09d4227802b003202cc01197a10d6a0044088802d2b621aec410932708021fd494288010b2e161c34b80491f7a03740c9811f039615cc97785a30d9a021425b8a03086e24fc03b8f4d2c4e0f520e5c015055a04a651b83ba82235cac331407f8032008cbd0802b01661aec35a83db065a1cfc088807f19ae04a42ce81cb19ae008c97984250822065a0e5c00f07b6044400e9661084a02c420884e906de1154029850b03a20ddc32c412980460f6c08892f319ae007419681290232065e01195b1032e28cc07e419780465e842c380dd007202042418c7b19ba2dec656930303be08e2094c4112c6e1aba03fc02300325e8401580b325e60f6c08886bb0d6a1cfc34b83790642165c0fe8f5900fe04a4284819682535a34b3081d301fa04a413a82d106da103a0cbc3db1f7a121c08c80fc80ff008c97983db02220de4ad8800f002200b40848821016212fc0cb93032cc23ef403f89c504c258e2059c02309e9006639f802b042e0f6c10e80190bf2559423182650809006639f802b042e0f6c111821d0396008c05992f506420ad4bfe84630a12003c00c82652d1a5bec20240b38e7e0f6c133926f00461a5c226844f08524acc35d8463001e048c1dd83731f7a02ca111c21d24de088c6664265838a070c38b82d72515072e011800500561cfc1ed8267059e07140e5826501f90b3e01583db24de008c231842884cf02241b7853284cb49bc01186bb0851072e46f8e950ac642ec0e5402b89de00ac4ab873f07ca07ac0de86bb0162008c13385792ffa099446f80d10132228455b8c33169230c403b84e71f21099e0118195021e099c518926b08be2282133c099299a01b206ecab7185230cc6109287186901b617d82e480571cfc1f281b902ee) (ReplayFast.packedGroup 6 0x293c851831500ae00cc2959171234a18ec236815324d6551200bc3bd001f15fc16e80bd001e6164133400f85ba15fc05e8023001e07ac24c92f505ce30dc11e84492e0a13540588061145e0e1c05d80171e1e584c04d82dd0c4a0d7204dc0d904c6034c00b81c305ba15fc04f832d0932319417288d5029a4ba4542400f85ce126401192f503d6003c5179446801f0b74173808706ba15fc05e849900464bd400b8f0f2c2607340bb80b5017607ac04d800f0c49026e0bb857f017a026c12b819905ba015c011849901ae036c08440d785aa04b412f409b85ba015c06b88df0135066616e80b124d60662173c49900464bd40f58023093228bc298814485cb315423e8c60859310b416442e3aa8e1d84ac442dd893a085a16bd187214a08c47c342d582425bda09ec03f027a1ddc3fd93a9263e478a161c10f06f60bfc9804293869e4e6a143c14b0cf6024c321831084d31a5c9a34211892e11a431642058bce4b520e0c3ad038107b602b814483ab5cb4143404d85c6013204ec09d1a3104fe1088d51027d06e64f383bc831b12245c04083822e020a0a1c5510409020e0418cf704a104ce02b82c2810f255c39f932101620114043828e81d331f41048cae810f03a40438357067605dc0888a0d0486011405880870e7e164c3ef813303da03a4022859f04861cfc0bb8111141a021c2c987df031a04ce2f1808701d2167c25e849f008a09b439f86970b0e50ac301802307ca050c19081d5026609a47d584b2831b12f432987df01621cfc1c7818d0372074c14942699e9e3e5c7c0899b1eb1054e0888268810f255c043844f01d21234058829704cd03a602b8956810f255c02283570162008c14b828f3046237cb7b81112ffa054c2cb859d084a021c07442cf8096584404a42b78bd60324027c483009d014e245805283d31ccc35393770a2102a60f281e91585021ea62841880af021c35d93a30d76015a043c08701510556bd39002810f1aec2ad95f306ba0d8401183dd0b0a021c2fc8425031e055215ac01102310a7e1a3821902c6543a0edc1e503b62ac213ac1df04e90a6e51b933c851b01dc2ba4277819252c2073c0e730d909d6064829a80e31bb437592dd0cba01c2139c6f10df6186a137c05906ce0c1c38e8145079a0c54200854b0fea044c3ae854684cf00641ac4265a646212c3b581e7049608dcb13425b95c20cf4546425996fa0cf465741f783ee093c522424b89024d2a0cdc2070b49019e66b821b00ce066a11fc0b109ca085a0fcc0511aa9071e39f81c683c33d3c7c082e71eb105ee0ec818725fe07e2034c78f0fca5894a3b935280af157424b8057051e608c14b8069002e00741b0835d0e820f9444581b92e7605ec3cf4069858617e403483a90b09015e02b802303c2005c06894470b3e166c2ca8469092e10941ae849706c21d0494d853f12c6106202bc0570585078624b81e100d20d820f0c55d1279015e058805703c20a4435d808708aa57041d4929a83c31aec9dd864b010e0d8449e874108aa0d74011862f253628241dd96ff1d4a109202bc6bb010e4eec324958d00ae08fc25d81e0847f0a5c450868d04ca28c449e9602816302c41f7849d0ab2008c00b84712f960ab4ad241c398ea31b40e18b5901a6613c61a41c398e630d45ac8c6d047e0d245ac81c318c6139c8c7423f808a31b462781c318c62d64273850726d5014e0298ba28387070c5ac421d80463e420e1c21d189e08fc6208339038631b211fcc7501a6087462794830fde1f9495485ab18d5087663680d318ea30d409c984f18e6054c1a48045205e232400241c3847e070c63184e716b1070e11f89bd03d21cec1e483d911621fbc23d824b0f1e16742288c5906f211fc1318c3501a6070c262821c849711ec1f783790822108a11fcc35188e4e1210fc341017107fea418e9d26a507ee245819683f309bc05397dc82f70b2c18c817a83e7008c21241e18076015c04c41d3887e09ca0e1c39f073a034a020c03500823d62036c06d23e106a61d68276831714b425141898b1e06a20c2c73106b504be0e1829e82571b6c12d410d8e720782038c1f30991003e007807081db0764076410183ba0eba02ec52900b903d60fc812a81cf0bf4b2181ab0496211a06cc499032d02ce1cb94c4802b1d0400a408591be00440fd40558cb61cac2c38055081501862cc810c80ab19cc35f404586ae006200ac4692539004e1eb942501650046023828d008a03641488085084a10ac073801500220ad4194401181b2004412c801308222712009c5770026004400780552616290407a8360802b039c02280850856109402380d9052212dc25d828d002a004c008800f0d7a0444506810108a625fc133806105a104462dd85bf0809040635a86bd0b3a15dc00a80130022283432c8717146e40241db8a41118a061415b40e7808a0214215804701b20a4425b84bb051a005407389f50315039e02280850856011c06c84bb04da039c04a807f04e9039e08088ae810b011404280e708362992073c0e7010a125c02380d9097609b40228013085204bc08081ff0129040653d954d0795039e042848b008e036414884b709760a3402280150026003c07385970316096410f935509e902162458497008e036414884b709760a34136804500260044007832b010a039c20d8597095a)) (q (ReplayFast.packedGroup 6 0x2ea2284c07b191d0d0603d83408a0f01ec5e1450580f6305a281c07b1aa5140603d8bbc89ff01ec68944fd80f634da27dc07b1a010ca603d8328864701ec191431f80f60c7a18cc07b0631098e03d826289f301ec60544f180f62df2277c07b19bd13a603d8d3089bb01ec67644d580f634aa264c07b1761131603d8b86897f01ec5a044b980f6349a259c07b193d095e03d8256847b01ec11e41eb80f607aa0ccc07b033112c603d8cf4895b01ec6a644ab80f63262254c07b17c9129e03d8bb8894b01ec49d44a380f6341224ec07b13b1126603d89dc892f01ec5cf449580f6348a225c07b18250fee03d8c1e876b01ec60e438b80f62f121bac07b1a650b8603d8d58858701ec6a7426980f6341a118c07b1941026e03d809a842701ec67341fd80f630520f6c07b1a8d072e03d8c9683630514032848b1d4901be0f680230362160c0378057097213ea0d8c02300ae10a2067c2ff019d056e307800a81a7228414b807b01a60eb40e183cb16ba31c42419323032e212c245876b18ba032c4df40f187fa1fe443387ff0ec61fd4941854d1f9a3724aad85d501e2535a067c0cf00461c7206ec07b03f9033e07e80cf01ba3e5a067c41f019d037603d91e1216a012c07e9327236a410c03981632ef21fec16188330af2072c16281310b42470413491da8153043c410840125721fec28f95b6812f0c54054406babb6025202dc07b18fd011e036852b00430b848c1400b8016008c7ca400b801601ccbc1400d80f60c3c4508fbd04da016c1da80212bb60d5c0e6400b808e113c03d91b3012e464c8598227224a01ac2bc95610ffe1e9402b91e700163f844a291a302b609b47de844b2302037434b8f0f147e0eec1de837507b600320add1b3012e464c00590b32ac21ffc3d2805723ce089c8928213122e056a023d0b3008e08c48c94047801606c48598047236600d41fd87ff0f4a015c8f3830f042657f40ad430f84da11420d8c07b236600d41fd87ff0f4a065c0058fe1012e464c02b90b323ce00b4113894522b244948d181b1089609b48c080dd0d2e12c41dd830f0716335c1ba85228017125424b91e32166015c8f391b300463e54820969b09323f8414f92b10ffe1decb4d82ff0016029c3d34499892a125c8f190b300463e5482091b300ae479c11391252d3609b48ef81630ad646040688eae892f008cac2449580463e5404b9192836346cc02b91e7216606c4b4d9571044e468c820815b08964492244c057042d12060c995db06f5084620b83ef05e64c1c20c4133819221ea063c0c701fd01ee011807b02660842234d0b321461b9485a4459970201dc20b440b86420cd40478139069240ba203c7690eca1f44982802a8757100c456401588162fbc0ec83ab002a332c24080cb19921cdc288884b0ed626fc5b943ab802a332c20583ab090633221d5c1fb19850bb6964968f0e0213c200accc905da102c23f8483199600546614385853a302423f8483180a0054605422185e62fe42038bde807f00fc110433387560dba026c057000900fe01f804c865f015c7c1412f837604ba0cfc1d7033d088e2ad822285db125c0cb421fad2a0ccc241821e83f3357c6ad81f9065d0b4e24182ed2fc105ee67a89d913ba2fe40bd8cbc85a332745f18f85075a31ea141c069115106b6092838481530b44169801b1c1d01fe1e280c903590056234828300fe00541b0400f801e02a20edc00f03b5005e00b8458811b003c04641f7801e07da0e3c017038d0a6e00b829a84b7003c12d438b801e0e2a10ac0170429088e00b8222835f003c0d74053802e014a0bfc00f02fd1106007844087a7003c1e94487801e13721c6c00f0719017600b805c80cb003c032442f801e10ba1f9c00f07e5023e007808e859b003c166424f801e093a14ac00f05290a26007828881a3003c0684063801e018a190c00f064102060078080866b003c19a4485801e29fa23bc00f11dd11c600b8a3688db005c5064179801e05e2235c0170f39117e0078d9488a7005c4e54333801e0cca228c00f2cc1113600794ec887f003c58c443b801e236a21bc00f11ad10d60078a9c8867003c5674427801e23aa20ec00f11cd10660078ae2882f003c579440b801e2b921ffc00f15c10fc60078ae887df003c57643d7801e2a321e5c00f15910f260078ab68783003c56143b3801e2a221d7c00f158d0ea60078b04873b003c5484397802e15021c8c00f15ad0e3e0078aa48707003c55a4381801e2b321bfc00f15950de60078ade86ef003c568436f801e2b621b3c00f15790d6e0078b14869b003c5694341801e2c5a19dc00f160d0ce60078aa0865f003c5964329801e2c7a191c00f16550c7e0078b0e8637003c5734319801e2bba189c00f15810c460078ad48607003c54542fd801e2b7217ac00f157d0bce0078aa685d7003c54d42e7801e2a5a172c00f151d0b760078a9e85ab003c57e429d801e2aa2131c00f1561097e0078a8684af003c598423d801e2be20f5c00f166506660078ada82ef003c5494153801e2c22096c00f1619036e0078b1081b3003c55940d7801e2cba05ec00f164502ee0078b12816b003c594409b801e2c9a030c00f15d500ce0078a98803b003c5854017803a003e16e800f06c215fc05e8499004630dc16e857f0d2e003c0588359002e02d414e8f85032a) (q (ReplayFast.packedGroup 6 0x39c291410380a6148c02484b08203014c5c0818d09d61c6405c40d98e7217ac271889d046e1eea030c00103f5014e26e8001032e014c1f78b7b00ee077c26e8023000217a49fe934b08061db443c8cf12bda205202ec5eb108605a422e40538916334a028c0231f0500060298483064211ec02e847518f603242f580010172040466e8061047e11546788ce50e561b3c21781d9030201442668c33195a02fc06c835727da063c11c405d800202e4030873f0642014c241847b087a040c41d883d0fa21efc09f805d065a0d5c5bd8cff195a00ac66b8c7a827f014c2418321020620f43df847b2fc644dc63d8cad01924b8a081c053090633942168cf126a610ba030c053090611ec6728cf1002a1ce421781ff030210b40814053800202e411f847b07de105c03080530e7e00542178295010301a43f7941a80a700041f7847b01720c8409083f100c2105c0bd8081029a04fc196852900ba14dc21e805308ea030c1bf83c511ba10ba09fc47b01720c8409083f100c202040bd814d082e0fbc0f19325109220b42678781231e5114039842b00ae0fc41f7817b01024ed48d7979123c104860ae86f70316114a080c703039250b2072c7030dfa10440e4849f059211ca000c0e508f60c841f78001082244dc211842507fe161c039874702f5000607283f10cea1a5c1e9847b064201841f784170d9e000408085eb06fe11d4216842f082a061a080c061082e1b3c1f7842f07e6077408084d914de0f241e2813f05290006072847b047e018420b86cf07e219d434b83d307de1cc430585cf02420f24372936b085e00549e780690832000409fd42b06fd0486398860f0c16091c2048897034a213499240e5864211ec072811b882207ca081c3cf047e115404f88351c1503962418cdd30e205ea06cc0b703a5035e201866a81ab004430180e5298a04842a989b681a30d2412c409189460cf4283404d80720542018c003038500360e18b5b16ae163c0f382ec800708fc001826d00460034227804d08550036018826d001a49ac00182cd01ae113c224819700c611d410c81028063000c136800d24d606bc06880d701320354048800b08d21b947c29197149e05f40ca803114a63abc8b840d7861e000a048c00d0016469413e90b4801b09b410b8003089e024400640b580ee0c8a006c003032e0e1c04f800b0892035c00680d9071602d45e040d98b9e14041f484a681af09b406b85cf01b21414281895309aa01140fc888909b903660fb832d04da57bc992884710da03641c281fd008a1b3c1da875b044211d419a40d98e5a0e1c39395190425035e196838704da018c23a80d72bde02d41ba82e107f601141be9518816b184424180d92a3202d206bc1f71836035c6ab8c9d03020f1406483950296053468191371a950246048800304da1144528802305b60922048c023000609b422881a7001602440aa83f52f3600fc0b18449089e065c212808f0822038c08d816e8123069c0e78023027e000c136845100b2024430a826f2c520db407e827f02ca113c212427f84da1a5c156846d2f2a18d49c6810e82cb069c0e78023027e106c0cb800304da1144137962906da03f40b2832084df04442974249800609b422881a7059a11242278197084a023c23a8219882227a4b09413f800609b4228978b0a3604fa0e7c00304da11440d38587028a008c363826f2565069e0d3844f0005069e011842b04da122209fc39904de28f206cc2630b9e0362001c23f000500365a285cf097d000e450800304da085a001c00b001a015c001827f014f008c29c4003801a01bc0018fbb00460a7c19c80a7168900363f188d90006002c01182192d0a1fec42f800d027e09fc3c38fd2827f003409f909e801b000c46c8023034e3ef40068248827f1f8c00588d92a1e000c01182192d0a1fec42f854f007e18ec1a386650d2e12dc1ae92a9027d069e3f1950f04325a143fd885f2a2a10a426d8145046a18ec984909e8007008c3f18b3d0016073c46c931f0fea044c2e78fbd0432000c0d38347097a00fc15841a79f7a09b425b800d077a237c74a83bb07ba0f6c02290bb06c60dcc0d3843906ba05bc18382c1058e047485641a7a52623e415781a680071f8ca87821911b22cf4a8a84290d3608bc43181450a3a49bcbd48003096e06c20e7c00b0b9e153ca87806f00ae0d1c25a802304320a7c29c843504fe029c0e790ac85631e6c84f827f1fa505ee5bd83d7090613c20a8c17b09b904a636086c50cda19bc0948150838b120c39b834521f506b60e1838309063092013c0b1051e00441db81ad0af20d8404281470b3a009a0d6c2b30562103c38b81c503590b16162814480f701ec205422180f608820bdc07b02f507e603d81f8843f01ec10f41db80f6076a074c07b01d1096603d8258838701ec0e1401380f6004a085c07b02150dc603d8370871b01ec1c6442f80f610ba047c07b011d0df603d837c861b01ec186406380f6018a299c07b27450c8603d8320807301ec01c433580f60cd20e6c07b039914c603d8f168a5f01ec787452d80f624ca295c07b1a91149e03d967e889b01ec226443f80f610fa292c07b26e910d603d84348a4701ec5fc452180f632ba1d4c07b0751147e03d8cbc8a3301ec63e451780f62da228ac07b1a35144e03d8cfc8a1b01ec6a0450b80f6) (ReplayFast.packedGroup 6 0x31e29683750176322cbf084830689030e1c6821d00ca0c7c05d829d002a0cec2f495b3046e02ce393800080cb00040328995025a014403b8b9c80cb2e74196812d00ca3464065838d181205e426a8077027226fc1ac93fd0ed2100c3c094cb02da05346904065981204b40008b9d132a01dc02883591a5e44dc690814d033e1dfc97e81a91a490136032804d0b1e02cc06180c7002a589c5cb40c780ca0134059980b018704b45ce81831a3102e689b835e809b01940268d2d01b62e8403b80b903f6347205cc36901b502ce02681fa811b589cb159441049502062c795a70e0207a2032c4e9063e14c40328496809b11ec04084e909f2000426a823f097201341ba40818102120c06d800108f608fc00e829d009a02ea040c12d117a2e74032c07700c901fe09d8f6480eb06a4000406586c20142014c59d08da00a4a2d40618916048202ac1d903ae0052029c80d2b2900de0e18c77031231c2019c313079622241d7401585d6097c00a817700020e7c019823f067200dc23d8080806f0e7c23094c705ee0b7a00ac33905d610d400183b3002a50ac18185eb078a08fc019825f006e11ec047803905ba0004026c6cf075a0a0c9a740398762021c39f842b0846048410a93ed00ca12142098593074657ac095846a806f00cc367824f086a1cdc12f90fb2436211424f8093006e0b7439f8fab22660154a638000806f19dc33a82e525520b9a00ac2eb073a000412f8339073600cc36b823f086a004c23d80690fc222a496c933b269e117c32d848d05b9004e3c48001847e002c02680130002014c20b82f32c86212c4378015017200e40594015809a105c009800100a60bcc0248015006e065c1ab802309160c6c2f495b30b0e08cc2d2403780ea1a5c009823f0016013420b85cd00fe0184000800300a60bcc0ee96430092211442380150fb24bf44368957070e0ec420c82110da254c40a4933b006e0b8a03ac04d002608fc00584170002014c05c82f30072590c03a837e80730a64009804d082e173403f843b00c2000402982f303ba590c0248039108a211c00a87d925fa21b4a158419042254c4046863f25a901fe02680530186004c000807f01720d4c1eb40c3809a005420b807f0172014c02682f300c2004c0009643078e212c20c886f285602ce0c2837e80ff014c02682f303ba10ec21b806100261cdc0008003082e590c1e38849108a212c20c87d1260a21bc1eb807f002a50ac1d8837f010e0f142f592e5226615142c585c727da0ffc12d828704124b8c3cb82a3019a1ed4129407f80260004024805280eb212c4378184809b013403f801500a6004c03a9453038a320203ac04d00a6079c009800100ea2f7a03fc07f170202cc064801300a6000422c818903460adc16980b91966161c39f8357020102ce03f804d190101fe00980b30bd6014c39b800100fe1f0443c889d0336186a059c04d17be004c00080532c86212c3b5804d002600040cb823f0016014c0f3802316be01dc93d934b08863e2c1308f8680ff004c029884d2645013611f806100a6004c03f801528860e1c99188510fe2013400a8013021a0d9203fc07f01661cfc34483e706ae06f409440b381720184a15805300264c8c425886f108e21b497e88450532079c000818909221c045c0891916e2023459c407f80fe32cc0298013264601fc42887f110961dac02981e700c2004c0008b6f00ee26fc086934b01860054654942b0c06329494594b917d501fe0298013264621443f8807f10ee005203fc07f00a6004c991884b0ed6079c0598cd908b2092a059c01300c250ac66080532646211441b80b3085a32c4675407f80c250ac02980132646211441b884b03ce01fc5f680c717e202cc2168cb117e9031e3b5817f049501fe030942b00a6004c991884b0ed6211441b8299000201fc0638cb7019626fc5b840c7816610b49a98cb880ff4c8c423886d25fa21143ec81e70e6e1b44bee921d02924c1ca98839b25ba4cec052811704a20afc3d987b10ef2217c0a0866700fe522a046c7d90e6e5f743689531243a0ee41cd93070cbe4cec31d820480ff4c8c42488930f021cdc2759851045e5a82030c00300a60f24009932310961dac0f38001011a4d2c6178061002501d6c03873728f1019e03a80c6809b095414740398b12179cad94013807214841e1805300261ccc34b80e70632079c278821f09d6052c10985232c964a9c42480ef25c100e602980130e661a5c073832108f60c640f391370426148c27783710302592c4248851105a13c418c814d09ae01fc20194f50a31004e00980b9009a00544a580130172013400a84f1063201dc04380e7064211ec02981e70a420344033814b298a146407480c9080e03dc04f812100ca148c01c8fc8809b12c402683a70a45013625880e708f6014c11f81512835004e026838701ce11ec029831903ce08fc2588103002605463f7852300d2084a009c0130029040e029804d002a0e1c073832108f6048401c936a809b039c190847b0006070c18c83b10a3e12c42918103017204840264103893a1264001805308f213c2073c0030386014c081801502a2039c25841518206005418c8003038613c403b80231f0a0544064851928560c320a8c053096213c418c81e729621dac425947c827f052c20340e7893a126418c83b10a3e)))) (q (q (ReplayFast.packedGroup 6 0x431c42488930d56000433081ea80c713ac1aa8733049e01dc863817310921ea444982410d560bfc00040298026093c0348483002a1eb41aa84830b1e00a416a8063226e01ac05e402989d6431c424889300521c82035c67514e501a612780130bd6163c7d54055865a02ca01ec00107260d2c2838483177d00a63308000802700f403480010052004c03583b1014a0274014833300e60eb402a8087149d015612780b900aa00545b584830cc20202035c0a50052004c04e80b901220154035833280ab015403b813905fa1e441c840b9833201dc28b40a586f201dc5b6409d871e01dc59b409180520ccc03580770e4e139c21983112ebe05c41c0406b802a60dc5b04013865a0d241a58517002a2d9c5b68b3716d6120c009895707622d8201ec069005201ac01e83b10002027405283490a2e00545b68b3701222d82052c0290e7e008c0008f8307b60d5c0528145065e0dec0428192814b008c000821b05b2237c0f0409d8046000404e834b014a111c2c782310952613c28b40a580020cbc0e68480813b12cc17e8be7190e328c048c483002500f6034806b047e008c7c28091013a3e0c0528f4f05de00f2052c0290046255c7c883e3096e0f7a04ec09d1f0900f67ac800b000600f40a187a32f2e3e1a04ec001013a3d3c09c81910a2e49ec00a409d800202140378308812300a4254838f166e1cdc241818917ce1cfc4ab808707ca0cb40a281bb11e259c4bef8be080d701ac01483b1000212ac64e8be30122326c2c7834b0cc2008c7c9832f1f2d024664280010052008c5b3834902723e0c1828357299a320c15e8f8080d7008c1684069800601a461380030386163c1c181ad184a065c2459627184501a600183830052008c00c8b4706ae01dc0338f82805301ac01480690122122c0cb8483071d0246014806b003a02441a6847d0bd2008c00a88c70b0e0e842d24091847e002c0358003003a00a40348be90b9a1ce424180910002008c5b1834300ee21ec7c380fb018a5782048c48304ca22c2034c029003a01ac11f806906f20754a2140698092514ca4183a708f61fbc0348390805300740148c9d00d62f8ca4187ef0eda1e3c1d3836f03ca008c1998f91049632342458061032e325464880ed077d01ee012848e805301ac014801d19360d441b7858f2b5632340118b6730e20a4c05c8c90805300740358739123a11043f7884d005201ec2418015071e13ac22d407b80d600743d08353032e122c5b14029803a008c5b5802905f901ae00e84ab0e760664035847b09161424065887b0a2d01ae255823f003a12a41189483074e1fbc03481ca80530d841494025804601ac012806b0002012c35886b70912165c014801d07c20ec4a8f81bd08d604a414584f4805301ac00a81e5079e000402586b10d6e12242cb823f0b0e0304235866d051e159c1c383b70536088c014807b021501ae25d8a19000a167411f8001012a01f40358537038e10841db82850596091427a406b800a08fc236806b059e0a42035c1a104ba01aa046c09106aa0cfc262408380ee244a03ac3cb00ee2d7201bcb5d006e0f2a032c01d06860002029c225095e26b2026c01509ce0ca200ec065003a079c0268053092e120c99188451096205c3b5808d03f62e5a029c053003a019403b84e7092a120c50080cb03f60272026c065003a079c296804d071a1444422884b102e1dac03a8497011a2e5a03ac065003a079c296838d0a22212c3b5884725fa01dc9a58d171a3e01d4602404d80c2013200ec01d053a019405d8179010651f442288170d9e14b418f921b093e213402981fb067617a4ad980a502a608942d240a58982130c23281b302d5020e026806500a60e34030815309ce0052033c3490001014e061800300ca2cec0718053018e0314296850f097251e4644884b10de34a40688a2d1452312c603876b00ce211c97e88450fb2036c93d80a50106000468583ad04aa33cc3a2874f0fea1ecc200824d22cd036e0d580eb12b60eb400040c78a5a039c287405380ca14b459d850f10961dac07180c300a6039406d4053818601942968b3b0a1e212c3b58845102e023402980c700ca14b459d850f10961dac07180c300ce03a4402880110221fd40cb80e300ca14b459d850f109621bc068823f089e110c1fc924324923754ae68ff681d31034430856902c1014e0638b3b00ca14b4071850f0186211440b823f2c5603a492d9257089e171c221923d1ff2494c02995cc81d3019459d80c30a5a143c42288172c56031c071883701ca3014ba4849f1d4a169c7b9841f0c09031e06180e300ca14b459d850f108a205c063962b03f6347a063c065018e30342968b3b0a1e212c3b580e30186019c437840301d2517ca1f962681d3100c51d852d1a3e49fc2168a0504e61b4c36a858d0b160fb2072c0e303f5030e072848b0185039600e829d00ca14b459d850f108a20dc05d9353085a211c97e823f08aa027c14a962481c701942968b3b0a1e211441b804d047e11ec1c6838501d2120c213841d017600749a9974901ca10b40a980e32a6e12841bb800b224246bc2e685c7041a150a074c38d08ae0e14032852d1676143c4228837047e000c1ba84b926a646bc003800a81cf212c3b589bf1735036e28a80cb2962125a068c58d0b9a185a041c31702924c1ca988083078d) (q (ReplayFast.packedGroup 6 0x13c949829104de006c1ed83b107120aa415a404f800a008c082401b8522090c024806f000a000408f82010046064c045820308021ffc3b18227070e0cb4001801d076e095401880130fce006c29d40498002013c02b8005004601242a5823503a1013e00280fc8093001407e80570ea1010e00280428043001417d8020805b01541ac401b81920334055400580460014000802d003601bc02b8a4f05f2151a00dc02d01620004001801b000a0aec011804f0402026409a805108a2002c02480d31fae037404b8f85234a465c0788471080a0aac8a5404980920002028c1252dee0daa027c001000a008c52782fb0e39006e000802d000a006c02b84df0093008c02482fb021d0126011815e8037000401680050036049403784ed00925ed200dc001005a001404c81452c02006cb064049804608a2016c0050002013c03e4005800a01240168125028e004401bc26706b900b60118049000a00b40428451062a531411f8e952b6205140dc83570a5e271420d80a1134100b60028315009201bc00180010046584404283bd021e0d5c01680370cc231ba002c0490046021400240498092014402b805b058a57ca02dc04900a2015c326802300aa5cfc044810700364d0c13d4055862a0512028c049009f008c27a8a65009b156c012852480930124000804d026212f2026c04d019e4c02026c02306f501260228003009655c2022c02305ad010e1d291e4807b016420089e08073000cab8403187a255f40ed402d805a00ac01e8031047e0a440018045089900c6016823f08f6115401585b106d62822016c24f0026001c01885eb300e3eac4228587033600b405340318e6e131a016c013000e17ac98282a30b1a161c00180231f9a0f32015c0070026093c00e802b065a5c5c3f787e70fda1db4982886f005a0054241805c805b0004015802d040e051402b823f00165d2c01188210026001c02084010fea0fac087820d03e2000c01e80a90b8e059a016c031003a093c003802b065a5c5c3f587a9047e056c11d87370502002c00985eb0fce4c1415185a9054e033476e80392626367c016911d08923f1201cc47b031e01a2018c013003a093c003802b065a5c5c3f393051dba17ac44e8959118e139c2d29671025e124c27081fb06b500ae00e8007047e00ac00a834f00f600c488b803912b2055c23b403988f6063c021403180f600f400e802b002a0d3c103848724f211dcaf7402b8026001c2f5824f09060324015801f2e2e014411787e7260a0a9a015c0c9090617ac06c822b045a013a003c03d000e00ac2838031065a000419884c5004a4fb2018c001005600c4003803d0a0e0184009807b07161cb400a80c9099212941368357098a08240a7867f01f213dc3e787d30df617b443687bf054212fc1d6807080570184015804d00ce07ac8c7805504c500ae00380610062004c12780770092019c02883570002149c040847f00720a343be8781260a1f34424802b057209a201cc47b09ce13f416184fb089600e4baf84fe80930e4c030852b007a00c4256814d0026032403b823f049e05d43be87830f024c143b5884904ea027c148850f04861bd4152400780c200f4127801d0e76001c12b8507095a14ac02d8082800f008c00e806100260124031834f000e0134af74007849e007439d801300620184011804900c60d3c1ec87ef0fca1db411f800b04da01dc23f82751f22027c27381590896001c161935303d9018e23d80150992032425f842b07160094253832d077e57ba024c01d00c2004c03184bf00920e2a031c73b12b204cc026406180c2018c035801d069e22c2035c06b00c60184009824f02e201cc000808103d61cb413181390382026a040c2770ed6212c09f947d04d101ce196807280d7004c01e8061049e018c12b82770ed21f443b2930500d6205ca65840328aa1044286406b84ae0234251814b0055018e030803d00c610fc89b825700ee02341ae805080c701cc196847b00c2004c11f824f0236018c1a0806b004610942018081003a1cec1ec87ef103a119c2168455013e00040ce8262810300c40b8808703d608f413183b1000204e4ba683a880e700940ab814480c711fc030807708f608fc034811b006209b4009859d0b2e063c011800b1ed63e1c10484310a26168c8a04061807a141c0318061011d018e031801d11620cb419b8e9f0989018e01e850703f6142c009824f02e20e2c26289fd026e1f0201ec03d0052004c127806306aa126cb39884b0ed609dc11e80730682020489b8328810359cc424882d0e6623c4420944109ad01ce24d823d2ce6211440b93051092224c27583550e663b74a2a840329960ca433a969f11e1018e01486970026018c039852b1d3e055c0468e6d098901ce031801500260324014803d049e5afc8c7884510964c143b580ff04563b740fd850a80c7005401e80290e66004c127832d00c6142c03996bf28be211498288171dba27f4a2a822f098a100c42094cb099101ce34b80290a56004c031850b0bde0054064803d0e66093c1ae94cb0806534a031c1fb007b018c0478029006209b434b803d065a01cc45784bf0d520e2a039c52b226e0d7201ec063011e11ec0148697007a463c01180a30a5500f603180150d2e00f2031c0630b0e01ae23d80698046241c0a2406380c613ac1aa8029049e) (ReplayFast.packedGroup 5 0x40098057013200241d8801300ae139400dc4bd25f6006a004c0230026015c272801f051e0d8434b85970b3a044402d8043000a01040048396803f00ac0008387002604d402b832d0b0e13941b08697005a0074031800b00b6012402185e300620104b4287eb0fce1fd43d487cb0226011431d93950dc61b7c1db809306c6014418582c7023a12dc00f402d880a11c41db402b86c2004c34b800100ae13941928053009e012400d803d02c61fec41984f3005a0c5401580710fbe11b2016c0571465006e005805b0086013c026803f0091004e011801b002600b439f802f11be01fa017d3ed0e7e01bcbe388df0ac60512009ca65003600040168011028e049c0a2822506ba0c7408a808500de1c74036802f07b629dcc1080130569006e025848e800f001c00d404b828a012c011842b08521b1c2c188f9017e02dc00b82f080971394016829705220ec41ee8023028a10a4363982111f20184107859304f100b6032802d009612ec361404b80ca00b403796b30022008c0a2842901c2049c0d8402d805a123a01dc04b000100b60da800109ca439c02d805908021fd4941807d0102020c016803a810709b41428445076e00e4bac80268103019406f80f5028a008c2c1842880fb013c27284bd064e113c4bf92fa805f007c0338053032600bc0218639036d01960328361008d001e14c800680530a64014402b853200aa002c00508d1004e138801280f3001403c407b8b02004a039c005015d01c6269801280d75a4c0094069a616004a033c0052161018e0028e1a80c30aac009405d800a090202dc0052149014e00290ae80a3001411d404f800a400a026c005213d01260028f58808f00148504045800a0c02021c005216900e6002909480670014840402f800a429a013c0052151008614c826a803f0014856401b816a1402002c23f003600140118a6509ea011402680950071006e00d80030092070c00580270656161c037832d000a00042288201023e0084027808b25260ff43ff8763005e11ec019801f003a00dcc2f831d0836295200fd40d003e07940564033800a022c011819307fa1fd440083eb0aa2000c0f785e90bca179c26592b91bb6197420d91c0805f006c0058003009201bc00280010116114408f802303260ff43ff8763008e065c01780f31bda00dc1de985f0065009e03780050046152c38e82e90001006e024806f00360014023800080370124000806f002200140118193046a010c02785790036009c1ed88df02460464a2380d500a6113c0844027850a01bc000804f000a008c0c982350086237c013944680370124000806f000a008c0c982350086))) (q (ReplayFast.packedGroup 4 0xac01294cb01960eaa000c00100320d5c01d4007800600e2002c07b01ae002a000c0030062011c00080570b0e00e400e800f2e2e1fac3d480b100ba00f401680048003019c00080030062011c003802300aa0124019800900de00b401340098006008c0248031008e001c02a854b00ce00e42c780b102b600740278163022e00240094033800600e411f815b046e00d403b8032800f001c01b403d800e01d2006c0070019003e003800e8077001c10b4039800e070a00cc007003100d600383f68067001c1444031800e017a017c007037d00b600383bc8057001c6324025800e2d42010c0070781007e0038b5a8037001c1d74017800e0d9a009c00716b900460038b568017001c17a4009809e016c02c83d508c204f2003c007002600240058085000e0254000400b800e00ea004c0250a65001e01180090026015c272801f0d2e021c24686b50b2e0ec41ed80490016014c02d8043064a00d41f596850fea006c00895fd1d2a048c15a8147009a005c231812703ea18ec0198079272a01a4003820d0415007e00980570002008400f8085004f01b4021402180120ec400f8013039a576c29783db0022139402b83250092014c02d88950fea4a1441282b51d2a0d7446f8147024e4aa4039857700d22354237802108ae009c8988038803f) (q (ReplayFast.packedGroup 1 0x240108737002a093c000801b09d600a4268858f06aa005c03580048013000c0038023000200bc01d835d009201dc008801f0906163c0cb800d0916) (ReplayFast.packedGroup 0 0x70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34906 : (runProg 6 (evenMask 217) (s34906,get4 s34906 0) p34906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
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
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h24 h76 h82 h88 h90 h100 h102 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s34906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7038 u82 82),(R u1 Z3 1)⟩,⟨(R u20 Z878 20),Z4464,Z7631,(R u20 Z878 20)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5135 u78 78),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2850 127),Z6143,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z194,Z3845,(R (R (R Z7174 u24 24) u82 82) u88 88),Z194⟩,⟨Z1096,(R Z4726 u126 126),Z1096,Z1096⟩,⟨Z2040,(R (R Z5430 u90 90) u126 126),Z2040,Z2040⟩,⟨Z3042,(R (R Z6360 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z379 u24 24),Z4040,(R Z7281 u82 82),(R Z379 u24 24)⟩,⟨Z1309,Z4843,Z1309,Z1309⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5640,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6559 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4272,(R (R Z7499 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1496,(R (R (R Z4978 u76 76) u90 90) u126 126),Z1496,Z1496⟩,⟨(R u113 Z2635 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R (R Z6793 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R (R Z7068 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z4522,(R Z7688 u98 98),(R Z967 u84 84)⟩,⟨(R u100 Z1863 100),(R Z5313 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2891,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z249,Z3874,(R (R (R Z7203 u24 24) u82 82) u88 88),Z249⟩,⟨(R Z1150 u24 24),(R (R Z4750 u76 76) u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,(R Z5507 u126 126),Z2095,Z2095⟩,⟨Z3088,(R (R Z6392 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z434 65),(R Z4074 u76 76),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z434 65)⟩,⟨Z1382,Z4892,Z1382,Z1382⟩,⟨(R u49 Z2520 49),(R Z5739 u112 112),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),(R Z6612 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4318,(R (R Z7519 u24 24) u88 88),(R u15 Z727 15)⟩,⟨Z1513,(R Z5010 u76 76),Z1513,Z1513⟩,⟨(R Z2695 u84 84),Z6028,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3493,Z6821,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R (R Z7093 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4628,(R Z7742 u98 98),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z1923 u109 109),Z5349,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u49 Z2929 49),(R Z6228 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3927,(R (R Z7222 u82 82) u108 108),(R Z294 u78 78)⟩,⟨Z1257,(R Z4794 u109 109),Z1257,Z1257⟩,⟨Z2191,(R (R Z5531 u90 90) u126 126),Z2191,Z2191⟩,⟨(R Z3120 u108 108),Z6428,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4116 u76 76),(R Z7378 u108 108),(R Z483 u42 42)⟩,⟨Z1404,(R (R Z4918 u76 76) u78 78),Z1404,Z1404⟩,⟨(R u113 Z2540 113),Z5835,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z6679 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4374 u90 90),(R (R Z7538 u24 24) u88 88),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5053 u76 76) u112 112) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),Z6068,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R Z6911 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,Z7125,(R u65 Z116 65)⟩,⟨Z1064,(R Z4690 u126 126),(R Z7811 u108 108),Z1064⟩,⟨Z1990,(R Z5404 u112 112),Z1990,Z1990⟩,⟨Z2978,Z6298,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),Z4000,(R (R Z7251 u82 82) u98 98),(R u79 Z343 79)⟩,⟨Z1293,(R Z4813 u90 90),Z1293,Z1293⟩,⟨(R Z2240 u108 108),(R Z5575 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3184,Z6492,Z3184,Z3184⟩⟩,⟨⟨Z579,(R Z4168 u78 78),Z7425,Z579⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4954 u76 76),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2594,(R Z5872 u126 126),Z2594,Z2594⟩,⟨Z3375,(R Z6757 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z764 15),(R Z4414 u90 90),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u15 Z764 15)⟩,⟨(R Z1654 u88 88),(R Z5096 u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2801 u126 126),Z6107,(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3595,(R (R Z6957 u24 24) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R (R Z7043 u82 82) u98 98),(R u1 Z8 1)⟩,⟨(R u20 Z922 20),Z4472,Z7642,(R u20 Z922 20)⟩,⟨(R Z1786 u36 36),(R (R Z5144 u78 78) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2860,(R Z6152 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R (R Z7178 u82 82) u98 98),(R u1 Z213 1)⟩,⟨Z1112,(R Z4735 u76 76),Z1112,Z1112⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5459 u109 109),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),(R (R Z6367 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z392,(R Z4048 u126 126),(R (R Z7286 u82 82) u108 108),Z392⟩,⟨Z1344,Z4853,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5655,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6568 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),Z4292,(R (R Z7503 u24 24) u88 88),(R (R Z669 u78 78) u109 109)⟩,⟨Z1501,(R Z4989 u76 76),Z1501,Z1501⟩,⟨Z2652,Z5988,Z2652,Z2652⟩,⟨Z3452,(R (R Z6797 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7077 u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),(R Z4533 u109 109),Z7699,(R u20 Z974 20)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5327 u90 90),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2906,(R Z6192 u82 82),Z2906,Z2906⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z269 u38 38)⟩,⟨Z1167,(R Z4757 u78 78),Z1167,Z1167⟩,⟨(R Z2108 u42 42),(R Z5513 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,(R (R Z6398 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R Z4090 u76 76),Z7331,(R u65 Z446 65)⟩,⟨Z1392,(R (R Z4897 u109 109) u126 126),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R (R Z5746 u109 109) u126 126),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z6631,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4340,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u15 Z731 15)⟩,⟨Z1517,(R Z5033 u76 76),Z1517,Z1517⟩,⟨(R u49 Z2707 49),(R Z6036 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,Z6828,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3760,Z7098,(R (R Z87 u82 82) u98 98)⟩,⟨Z1027,Z4638,(R (R Z7761 u98 98) u108 108),Z1027⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5367,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u113 Z2943 113),Z6244,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3971 u126 126),(R (R Z7228 u82 82) u98 98),(R u15 Z308 15)⟩,⟨Z1273,(R Z4798 u126 126),Z1273,Z1273⟩,⟨Z2198,(R (R Z5538 u90 90) u112 112),Z2198,Z2198⟩,⟨Z3124,Z6442,Z3124,Z3124⟩⟩,⟨⟨Z512,(R Z4128 u78 78),(R (R Z7399 u24 24) u88 88),Z512⟩,⟨(R u20 Z1408 20),(R (R Z4938 u76 76) u90 90),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2544 49),(R Z5857 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R (R Z6717 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z4390 u90 90),(R (R Z7544 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5073 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2757,Z6078,Z2757,Z2757⟩,⟨Z3561,(R Z6927 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R (R Z7132 u98 98) u108 108),(R u65 Z127 65)⟩,⟨Z1074,(R Z4704 u109 109),Z1074,Z1074⟩,⟨Z2006,(R (R Z5408 u109 109) u112 112),Z2006,Z2006⟩,⟨(R Z2990 u42 42),Z6328,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z353,Z4006,(R (R Z7256 u82 82) u98 98),Z353⟩,⟨Z1297,(R Z4820 u90 90),Z1297,Z1297⟩,⟨Z2252,(R (R Z5579 u90 90) u109 109),Z2252,Z2252⟩,⟨Z3199,Z6523,Z3199,Z3199⟩⟩,⟨⟨Z584,(R (R Z4176 u78 78) u112 112),Z7460,Z584⟩,⟨Z1470,(R Z4963 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2606 49),Z5902,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3394,(R Z6763 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z768 15),Z4422,Z7567,(R u15 Z768 15)⟩,⟨Z1659,(R (R Z5101 u78 78) u126 126),Z1659,Z1659⟩,⟨(R u63 Z2814 63),(R (R Z6115 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,Z6973,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R (R Z7048 u82 82) u108 108),(R u65 Z20 65)⟩,⟨Z934,(R Z4496 u109 109),(R (R Z7647 u98 98) u108 108),Z934⟩,⟨(R u100 Z1796 100),(R Z5169 u78 78),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2873,Z6163,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R Z7186 u82 82),(R u65 Z226 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4739 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u100 Z2062 100),(R Z5495 u112 112),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3062 127),(R (R Z6374 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4060 u76 76),(R (R Z7293 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1364,Z4857,Z1364,Z1364⟩,⟨(R Z2478 u46 46),Z5684,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3251 127),Z6580,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,Z4302,(R (R Z7509 u24 24) u88 88),Z688⟩,⟨Z1505,(R Z4999 u76 76),Z1505,Z1505⟩,⟨(R Z2668 u36 36),Z5999,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R (R (R Z6801 u24 24) u88 88) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R (R Z7084 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u20 Z984 20),(R Z4538 u112 112),Z7712,(R u20 Z984 20)⟩,⟨Z1886,(R Z5334 u90 90),Z1886,Z1886⟩,⟨(R Z2910 u88 88),(R Z6204 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z273 u38 38),Z3882,(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z273 u38 38)⟩,⟨(R Z1176 u88 88),(R Z4765 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2119 106),(R Z5519 u90 90),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3099,Z6404,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4102 u76 76) u109 109),Z7340,(R u65 Z452 65)⟩,⟨(R u20 Z1396 20),Z4901,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2531 113),Z5750,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z6643,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4354 u112 112),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u15 Z737 15)⟩,⟨Z1528,(R Z5044 u76 76),Z1528,Z1528⟩,⟨(R u113 Z2727 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3522,(R (R Z6887 u24 24) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,Z7106,(R u1 Z92 1)⟩,⟨Z1046,(R Z4648 u126 126),(R Z7768 u98 98),Z1046⟩,⟨(R u102 Z1966 102),Z5371,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2953 113),Z6260,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3980 u78 78),(R (R Z7233 u82 82) u108 108),(R u15 Z318 15)⟩,⟨(R Z1282 u90 90),Z4802,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,(R Z5560 u90 90),Z2210,Z2210⟩,⟨(R u63 Z3128 63),Z6448,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4138 u78 78),(R (R Z7403 u24 24) u88 88),(R u79 Z550 79)⟩,⟨(R u20 Z1412 20),(R Z4944 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2548 49),(R Z5862 u126 126),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z6735,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4402 u90 90) u109 109),(R (R Z7549 u24 24) u88 88),(R u79 Z755 79)⟩,⟨(R Z1627 u24 24),(R Z5080 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2771,(R Z6084 u108 108),Z2771,Z2771⟩,⟨Z3575,Z6940,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z7146,Z139⟩,⟨Z1082,(R Z4712 u112 112),Z1082,Z1082⟩,⟨Z2024,(R (R Z5414 u112 112) u126 126),Z2024,Z2024⟩,⟨(R (R Z3013 u90 90) u126 126),Z6344,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z364,Z4020,(R Z7264 u82 82),Z364⟩,⟨Z1301,(R Z4824 u90 90),Z1301,Z1301⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R (R Z5583 u90 90) u112 112) u126 126),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3232 63),(R Z6536 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,(R Z4184 u78 78),(R (R Z7490 u24 24) u88 88),Z588⟩,⟨Z1480,(R (R Z4967 u76 76) u90 90),Z1480,Z1480⟩,⟨Z2619,Z5959,Z2619,Z2619⟩,⟨Z3403,Z6768,Z3403,Z3403⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4440,Z7577,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5107 u78 78) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2829,Z6120,Z2829,Z2829⟩,⟨Z3619,Z6991,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7055,(R u65 Z24 65)⟩,⟨Z961,Z4504,(R Z7662 u108 108),Z961⟩,⟨Z1817,(R (R Z5188 u78 78) u112 112),Z1817,Z1817⟩,⟨(R Z2883 u24 24),(R Z6176 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R Z7194 u82 82),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z4746 u76 76) u109 109),Z1129,Z1129⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z5503 u112 112),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3083,(R (R (R Z6383 u24 24) u88 88) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4067 u76 76) u90 90),(R (R Z7309 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1371,Z4881,Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R Z5728 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z6600,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4310 u126 126),(R (R Z7513 u24 24) u88 88),(R Z695 u46 46)⟩,⟨Z1509,(R Z5006 u76 76),Z1509,Z1509⟩,⟨Z2684,(R Z6011 u108 108),Z2684,Z2684⟩,⟨Z3464,Z6806,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R Z7088 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R (R u20 Z991 20) u24 24),Z4548,(R Z7733 u98 98),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1896 u38 38),(R (R Z5339 u90 90) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z285,Z3886,(R Z7216 u82 82),Z285⟩,⟨Z1181,Z4786,Z1181,Z1181⟩,⟨(R u106 Z2172 106),(R (R Z5527 u90 90) u109 109),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3110,(R Z6412 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z471,(R Z4110 u76 76),Z7351,Z471⟩,⟨Z1400,(R (R (R Z4907 u76 76) u78 78) u90 90),Z1400,Z1400⟩,⟨(R u113 Z2535 113),Z5826,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z6656 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4364,(R (R Z7532 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R (R Z1550 u78 78) u126 126),(R (R Z5048 u76 76) u109 109),(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u113 Z2738 113),Z6058,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,(R Z6902 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R Z7113 u108 108),(R u1 Z103 1)⟩,⟨Z1053,Z4682,Z7786,Z1053⟩,⟨Z1978,Z5394,Z1978,Z1978⟩,⟨Z2961,(R Z6276 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R Z3994 u90 90),(R Z7239 u82 82),(R u79 Z334 79)⟩,⟨Z1287,(R Z4809 u112 112),Z1287,Z1287⟩,⟨Z2235,(R (R Z5565 u90 90) u126 126),Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6472,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4146 u78 78),(R (R Z7409 u24 24) u88 88),(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4949 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2568 113),(R (R Z5867 u109 109) u126 126),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R Z4409 u90 90),(R (R Z7555 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),(R Z5085 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u102 Z2789 102),Z6096,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3589,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3831,(R Z7164 u108 108),(R Z163 u36 36)⟩,⟨Z1086,(R Z4716 u112 112),Z1086,Z1086⟩,⟨Z2029,(R Z5420 u90 90),Z2029,Z2029⟩,⟨(R u63 Z3030 63),(R (R Z6354 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z375,(R Z4032 u109 109),(R Z7272 u82 82),Z375⟩,⟨Z1305,Z4835,Z1305,Z1305⟩,⟨(R Z2318 u46 46),Z5606,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3237 63),(R Z6544 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4258 u90 90),(R (R Z7494 u24 24) u88 88),Z618⟩,⟨Z1491,(R (R (R Z4974 u76 76) u90 90) u109 109),Z1491,Z1491⟩,⟨(R u113 Z2624 113),(R Z5964 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z6777,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4454 u112 112),(R Z7596 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5112 u78 78) u90 90),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2841 127),Z6126,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3635,(R Z7004 u108 108),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u20 Z879 20),(R Z4466 u126 126),(R Z7633 u98 98),(R u20 Z879 20)⟩,⟨Z1765,(R (R Z5137 u78 78) u126 126),Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z6144,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7175 u82 82),(R u1 Z200 1)⟩,⟨(R Z1102 u24 24),(R Z4728 u126 126),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2050,(R Z5439 u112 112),Z2050,Z2050⟩,⟨(R u127 Z3045 127),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z380,Z4042,(R Z7282 u82 82),Z380⟩,⟨Z1311,(R Z4845 u112 112),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5649 u112 112) u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6563 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4282,(R (R Z7500 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1497,(R Z4980 u76 76),Z1497,Z1497⟩,⟨(R u113 Z2636 113),Z5980,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,(R (R Z6794 u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7069,(R u65 Z29 65)⟩,⟨Z969,Z4524,(R Z7691 u98 98),Z969⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z5319,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨Z2896,(R Z6184 u82 82),Z2896,Z2896⟩⟩,⟨⟨Z250,Z3875,(R (R (R Z7204 u24 24) u82 82) u88 88),Z250⟩,⟨(R Z1151 u24 24),(R Z4752 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5508 u126 126),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3091,(R (R Z6394 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z437 65),(R Z4076 u76 76),(R (R Z7317 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1388,(R Z4893 u126 126),Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z5740,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z6619,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4322,(R (R Z7520 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1514,(R (R Z5011 u76 76) u126 126),Z1514,Z1514⟩,⟨Z2700,Z6030,Z2700,Z2700⟩,⟨Z3495,Z6822,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R Z7094 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1023,(R Z4632 u109 109),(R (R Z7743 u98 98) u108 108),Z1023⟩,⟨(R u110 (R u102 Z1952 102) 110),Z5352,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u49 Z2930 49),(R Z6232 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z3931,(R Z7224 u82 82),Z300⟩,⟨Z1259,(R Z4795 u112 112),Z1259,Z1259⟩,⟨Z2192,(R Z5534 u90 90),Z2192,Z2192⟩,⟨(R Z3121 u108 108),(R Z6432 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4118 u76 76) u126 126),(R Z7391 u108 108),(R Z484 u42 42)⟩,⟨(R u20 Z1405 20),(R (R Z4919 u76 76) u78 78),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2541,(R Z5836 u126 126),Z2541,Z2541⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z6684 u108 108),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4376 u90 90),(R (R Z7540 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5054 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2750,Z6071,Z2750,Z2750⟩,⟨Z3543,Z6917,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7127,(R u65 Z117 65)⟩,⟨Z1070,(R Z4692 u126 126),(R Z7824 u108 108),Z1070⟩,⟨Z2001,Z5405,Z2001,Z2001⟩,⟨Z2983,Z6300,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z344 79),Z4002,(R (R (R Z7252 u82 82) u98 98) u108 108),(R u79 Z344 79)⟩,⟨Z1294,(R Z4814 u90 90),Z1294,Z1294⟩,⟨Z2241,(R (R Z5576 u90 90) u126 126),Z2241,Z2241⟩,⟨Z3188,Z6497,Z3188,Z3188⟩⟩,⟨⟨Z580,(R (R Z4170 u78 78) u109 109),Z7428,Z580⟩,⟨Z1447,(R Z4958 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2595 49),(R Z5886 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R (R Z6759 u82 82) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z765 15),(R Z4416 u90 90),(R (R Z7564 u24 24) u88 88),(R u15 Z765 15)⟩,⟨Z1655,(R (R Z5098 u78 78) u112 112),Z1655,Z1655⟩,⟨Z2806,Z6108,Z2806,Z2806⟩,⟨Z3596,(R (R Z6958 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z7044 u82 82),(R u1 Z9 1)⟩,⟨(R u20 Z923 20),Z4482,(R Z7643 u98 98),(R u20 Z923 20)⟩,⟨(R Z1787 u36 36),(R Z5145 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2862,Z6158,Z2862,Z2862⟩⟩,⟨⟨Z218,Z3855,(R Z7181 u82 82),Z218⟩,⟨Z1122,(R Z4736 u76 76),Z1122,Z1122⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z5463 u126 126),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3056 127),(R (R Z6368 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4050 u76 76) u78 78),(R Z7290 u82 82),(R Z400 u88 88)⟩,⟨Z1356,(R Z4854 u109 109),Z1356,Z1356⟩,⟨Z2471,(R Z5658 u109 109),Z2471,Z2471⟩,⟨(R u127 Z3248 127),Z6572,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,(R Z4294 u109 109),(R (R Z7504 u24 24) u88 88),Z676⟩,⟨Z1502,(R (R Z4990 u76 76) u126 126),Z1502,Z1502⟩,⟨(R u20 Z2654 20),(R Z5991 u98 98),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3454,(R (R Z6798 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7081,(R u65 Z34 65)⟩,⟨(R u20 Z978 20),(R Z4534 u109 109),Z7704,(R u20 Z978 20)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z5328 u90 90),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R Z2907 u88 88),(R (R Z6196 u82 82) u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z270 u38 38),Z3879,(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z270 u38 38)⟩,⟨Z1168,(R Z4760 u78 78),Z1168,Z1168⟩,⟨Z2109,(R Z5515 u90 90),Z2109,Z2109⟩,⟨Z3095,(R (R Z6399 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z447 65),(R Z4092 u76 76),Z7332,(R u65 Z447 65)⟩,⟨Z1393,(R Z4898 u112 112),Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R Z5747 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z6632,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4346,(R (R (R Z7524 u24 24) u88 88) u98 98),(R u15 Z732 15)⟩,⟨Z1518,(R Z5034 u76 76),Z1518,Z1518⟩,⟨(R u49 Z2712 49),Z6040,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3512,(R Z6864 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7101,Z88⟩,⟨Z1037,Z4642,(R (R Z7762 u98 98) u108 108),Z1037⟩,⟨(R u102 Z1960 102),(R Z5368 u109 109),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),Z6248,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3974 u76 76),(R Z7229 u82 82),(R u15 Z309 15)⟩,⟨Z1274,(R Z4799 u90 90),Z1274,Z1274⟩,⟨Z2199,(R Z5539 u90 90),Z2199,Z2199⟩,⟨(R u63 Z3125 63),Z6443,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4130 u78 78),(R (R Z7400 u24 24) u88 88),(R u15 Z518 15)⟩,⟨(R u20 Z1409 20),(R Z4939 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2545 49),(R (R Z5859 u112 112) u126 126),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,Z6719,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),(R Z4392 u90 90),(R (R Z7545 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5074 u78 78) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2762,Z6079,Z2762,Z2762⟩,⟨Z3566,(R (R Z6932 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7136 u98 98),(R u65 Z128 65)⟩,⟨Z1075,(R (R Z4706 u109 109) u126 126),Z1075,Z1075⟩,⟨Z2009,(R Z5409 u109 109),Z2009,Z2009⟩,⟨(R Z2991 u42 42),(R Z6332 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z354,Z4007,(R Z7257 u82 82),Z354⟩,⟨Z1298,(R (R Z4821 u90 90) u109 109),Z1298,Z1298⟩,⟨Z2261,(R (R (R Z5580 u90 90) u109 109) u126 126),Z2261,Z2261⟩,⟨(R Z3200 u46 46),Z6527,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z585,(R Z4178 u78 78),Z7478,Z585⟩,⟨Z1471,(R Z4964 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2608 49),Z5918,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R (R Z6765 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z792 79),Z4424,Z7569,(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5102 u78 78) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z6116 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,Z6976,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z7050 u82 82),(R u65 Z21 65)⟩,⟨Z935,(R Z4498 u112 112),(R Z7650 u98 98),Z935⟩,⟨(R u100 Z1797 100),(R Z5180 u78 78),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2880,Z6166,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7187 u82 82),(R u65 Z227 65)⟩,⟨(R Z1126 u88 88),(R Z4740 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u100 Z2063 100),Z5497,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3063 127),(R (R Z6375 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4062 u76 76),Z7305,(R Z405 u88 88)⟩,⟨Z1366,(R Z4858 u126 126),Z1366,Z1366⟩,⟨Z2479,Z5695,Z2479,Z2479⟩,⟨(R u127 Z3252 127),(R Z6584 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,Z4304,(R (R Z7510 u24 24) u88 88),Z692⟩,⟨Z1506,(R Z5000 u76 76),Z1506,Z1506⟩,⟨Z2678,Z6003,Z2678,Z2678⟩,⟨Z3460,(R (R Z6803 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R (R (R Z7085 u24 24) u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R u20 Z985 20),(R Z4540 u112 112),Z7721,(R u20 Z985 20)⟩,⟨(R Z1892 u38 38),(R (R Z5336 u90 90) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2911 u88 88),(R Z6207 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z276,Z3883,(R (R (R Z7213 u24 24) u82 82) u88 88),Z276⟩,⟨(R Z1177 u88 88),(R (R Z4767 u78 78) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2135 u109 109),(R (R Z5520 u90 90) u126 126),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨Z3101,Z6406,Z3101,Z3101⟩⟩,⟨⟨Z455,(R (R Z4104 u76 76) u109 109),Z7341,Z455⟩,⟨Z1397,(R Z4902 u126 126),Z1397,Z1397⟩,⟨(R u113 Z2532 113),(R Z5751 u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),Z6647,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4356 u112 112),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u15 Z738 15)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5045 u76 76),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2731 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,Z6892,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z7109,(R u1 Z100 1)⟩,⟨Z1048,(R Z4676 u109 109),(R Z7771 u108 108),Z1048⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5372 u126 126),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u113 Z2955 113),Z6264,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3986,(R Z7235 u82 82),(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),Z4805,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2211,(R (R Z5562 u90 90) u112 112),Z2211,Z2211⟩,⟨(R u63 Z3136 63),(R Z6456 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4140 u78 78),(R (R Z7404 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1413,(R Z4946 u76 76),Z1413,Z1413⟩,⟨(R u49 Z2549 49),(R (R Z5863 u109 109) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z6736,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4404 u90 90) u109 109),(R (R Z7550 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),(R Z5082 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2776 u38 38),Z6091,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3577,(R (R Z6946 u24 24) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7147 u108 108),Z141⟩,⟨Z1083,(R Z4713 u112 112),Z1083,Z1083⟩,⟨Z2025,Z5415,Z2025,Z2025⟩,⟨Z3018,Z6348,Z3018,Z3018⟩⟩,⟨⟨Z366,Z4026,(R Z7266 u82 82),Z366⟩,⟨Z1302,(R (R Z4825 u90 90) u126 126),Z1302,Z1302⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5584 u90 90),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3233 63),(R Z6539 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z589,(R (R Z4186 u78 78) u126 126),(R (R (R Z7491 u24 24) u88 88) u98 98),Z589⟩,⟨Z1481,(R (R Z4968 u76 76) u90 90),Z1481,Z1481⟩,⟨(R u113 Z2621 113),Z5960,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3405,Z6772,Z3405,Z3405⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4446,(R Z7583 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5109 u78 78) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),Z6122,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,(R Z6992 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7057,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4508,(R Z7668 u108 108),(R Z964 u84 84)⟩,⟨(R u100 Z1850 100),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2884 u24 24),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7196 u82 82),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4747 u76 76) u112 112),Z1141,Z1141⟩,⟨(R u102 Z2072 102),(R Z5504 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3085,(R (R (R Z6384 u24 24) u88 88) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4068 u76 76) u90 90),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u1 Z424 1)⟩,⟨Z1375,(R Z4882 u126 126),Z1375,Z1375⟩,⟨(R u49 Z2514 49),Z5729,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z6603,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4312 u126 126),(R (R Z7514 u24 24) u88 88),(R Z696 u46 46)⟩,⟨Z1510,(R (R Z5007 u76 76) u109 109),Z1510,Z1510⟩,⟨(R u100 Z2685 100),(R Z6012 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3465,Z6817,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R (R Z7089 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4549 u126 126),(R Z7735 u98 98),(R (R u20 Z992 20) u24 24)⟩,⟨Z1897,Z5341,Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3895,(R (R Z7217 u82 82) u98 98),(R u102 Z286 102)⟩,⟨Z1235,Z4788,Z1235,Z1235⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z5528 u90 90) u112 112),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3112,Z6416,Z3112,Z3112⟩⟩,⟨⟨Z476,(R Z4111 u76 76),(R (R Z7357 u98 98) u108 108),Z476⟩,⟨Z1401,(R (R Z4910 u76 76) u78 78),Z1401,Z1401⟩,⟨(R u113 Z2536 113),(R (R Z5828 u109 109) u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z6668,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4366 u126 126),(R (R Z7533 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z5050 u76 76) u109 109) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2739 113),(R Z6063 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,Z7116,(R u1 Z104 1)⟩,⟨Z1057,Z4684,(R Z7789 u108 108),Z1057⟩,⟨Z1980,Z5395,Z1980,Z1980⟩,⟨Z2965,Z6292,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z3995 u90 90),(R (R Z7243 u82 82) u108 108),(R u79 Z335 79)⟩,⟨Z1289,Z4810,Z1289,Z1289⟩,⟨(R Z2236 u108 108),(R (R Z5572 u90 90) u109 109),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6474 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4148 u78 78),(R (R Z7410 u24 24) u88 88),(R Z562 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4950 u76 76),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2569 113),(R Z5869 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3361,(R Z6751 u82 82),Z3361,Z3361⟩⟩,⟨⟨(R u15 Z761 15),(R Z4410 u90 90),(R (R Z7556 u24 24) u88 88),(R u15 Z761 15)⟩,⟨Z1644,(R Z5086 u78 78),Z1644,Z1644⟩,⟨(R u102 Z2791 102),Z6098,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3591,(R (R Z6952 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3832,(R Z7166 u108 108),(R u100 Z174 100)⟩,⟨Z1093,(R (R Z4718 u112 112) u126 126),Z1093,Z1093⟩,⟨Z2030,(R (R Z5427 u90 90) u112 112),Z2030,Z2030⟩,⟨(R u63 Z3031 63),(R (R Z6355 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4034 u112 112),(R (R Z7273 u82 82) u108 108),(R Z376 u24 24)⟩,⟨Z1306,Z4836,Z1306,Z1306⟩,⟨(R Z2319 u46 46),(R Z5607 u126 126),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3238 63),(R Z6545 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4262,(R (R Z7495 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1492,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2632 113),Z5968,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z6778,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4456 u112 112),Z7604,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5113 u78 78) u90 90),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2846 127),(R Z6132 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,Z7008,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7040 u82 82),(R u1 Z5 1)⟩,⟨Z889,(R Z4468 u126 126),Z7635,Z889⟩,⟨Z1782,(R Z5140 u78 78),Z1782,Z1782⟩,⟨Z2855,Z6147,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R Z7176 u82 82),(R u1 Z201 1)⟩,⟨Z1110,(R Z4732 u126 126),Z1110,Z1110⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5450 u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z383,Z4044,(R (R Z7284 u82 82) u108 108),Z383⟩,⟨Z1314,Z4846,Z1314,Z1314⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5650,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6564 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4284,(R (R Z7501 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z4987 u76 76) u112 112),Z1499,Z1499⟩,⟨Z2645,Z5982,Z2645,Z2645⟩,⟨Z3437,(R (R Z6795 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z7073,(R u65 Z30 65)⟩,⟨(R u20 Z972 20),Z4530,(R (R Z7692 u98 98) u108 108),(R u20 Z972 20)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R Z5323 u112 112),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨Z2897,(R Z6186 u82 82),Z2897,Z2897⟩⟩,⟨⟨Z258,Z3876,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z258⟩,⟨(R Z1153 u24 24),(R Z4753 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5509 u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3092,(R (R Z6395 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z440 65),(R Z4078 u76 76),(R (R Z7318 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z4894 u109 109) u112 112),Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R (R Z5743 u109 109) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6623,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4326,(R (R Z7521 u24 24) u88 88),(R u15 Z729 15)⟩,⟨Z1515,(R Z5030 u76 76),Z1515,Z1515⟩,⟨(R u49 Z2701 49),Z6031,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3496,Z6826,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7096,(R u65 Z63 65)⟩,⟨Z1025,(R Z4634 u112 112),(R (R Z7754 u98 98) u108 108),Z1025⟩,⟨(R u102 Z1954 102),(R Z5359 u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2932 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3943,(R Z7226 u82 82),(R u15 Z302 15)⟩,⟨Z1260,Z4796,Z1260,Z1260⟩,⟨Z2193,(R Z5536 u90 90),Z2193,Z2193⟩,⟨(R Z3122 u108 108),Z6438,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4120 u76 76) u126 126),Z7396,(R Z485 u42 42)⟩,⟨Z1406,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1406,Z1406⟩,⟨(R u49 Z2542 49),(R (R Z5853 u109 109) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z6688 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R Z4378 u90 90),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5055 u76 76) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,Z6075,Z2753,Z2753⟩,⟨Z3553,(R (R Z6918 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7128 u98 98),(R u65 Z118 65)⟩,⟨Z1071,(R (R Z4694 u109 109) u112 112),Z7832,Z1071⟩,⟨Z2002,Z5406,Z2002,Z2002⟩,⟨(R Z2986 u42 42),(R Z6312 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4004,(R (R Z7254 u82 82) u98 98),(R u79 Z346 79)⟩,⟨Z1295,(R Z4815 u90 90),Z1295,Z1295⟩,⟨Z2248,(R (R (R Z5577 u90 90) u109 109) u112 112),Z2248,Z2248⟩,⟨Z3195,Z6512,Z3195,Z3195⟩⟩,⟨⟨Z581,(R (R Z4172 u78 78) u109 109),(R Z7429 u108 108),Z581⟩,⟨Z1452,(R Z4960 u76 76),Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z5890,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R Z6761 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4418 u90 90) u126 126),(R (R Z7565 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),(R Z5099 u78 78),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2808 63),Z6110,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,Z6960,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z7046 u82 82),(R u1 Z18 1)⟩,⟨(R u20 Z924 20),Z4484,(R Z7645 u98 98),(R u20 Z924 20)⟩,⟨(R Z1788 u36 36),(R (R Z5147 u78 78) u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2870,Z6159,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3856,(R (R Z7183 u82 82) u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4737 u76 76) u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u102 Z2059 102),(R Z5484 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3057 127),(R (R Z6372 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4052 u76 76) u78 78),(R Z7291 u82 82),(R Z402 u88 88)⟩,⟨Z1361,(R Z4855 u112 112),Z1361,Z1361⟩,⟨(R Z2475 u46 46),Z5660,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3249 127),Z6576,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z679,(R Z4298 u112 112),(R (R Z7505 u24 24) u88 88),Z679⟩,⟨Z1503,(R Z4991 u76 76),Z1503,Z1503⟩,⟨(R u20 Z2660 20),(R Z5992 u98 98),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3455,(R (R Z6799 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z7082 u24 24) u88 88),Z35⟩,⟨(R u20 Z979 20),(R Z4535 u109 109),Z7706,(R u20 Z979 20)⟩,⟨Z1871,(R Z5329 u90 90),Z1871,Z1871⟩,⟨(R Z2908 u88 88),(R Z6200 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z271 u38 38),Z3880,(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z271 u38 38)⟩,⟨Z1171,(R Z4762 u78 78),Z1171,Z1171⟩,⟨(R u106 Z2112 106),(R (R Z5517 u90 90) u112 112),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,(R (R Z6400 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),(R Z4098 u76 76),(R Z7333 u98 98),(R u65 Z449 65)⟩,⟨Z1394,(R Z4899 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z5748 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z6635 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4348,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u15 Z734 15)⟩,⟨Z1519,(R (R Z5035 u76 76) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2717 49),Z6042,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,(R Z6876 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z7102 u108 108),(R u1 Z89 1)⟩,⟨Z1044,Z4644,(R Z7766 u98 98),Z1044⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z5369 u112 112),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u113 Z2947 113),Z6252,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3976 u76 76),(R Z7231 u82 82),(R u15 Z314 15)⟩,⟨Z1277,Z4800,Z1277,Z1277⟩,⟨Z2204,(R Z5540 u90 90),Z2204,Z2204⟩,⟨(R u63 Z3126 63),Z6444,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4134 u78 78) u90 90),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u15 Z519 15)⟩,⟨Z1410,(R Z4940 u76 76),Z1410,Z1410⟩,⟨(R u49 Z2546 49),Z5860,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z6731 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R Z4398 u90 90),(R (R Z7546 u24 24) u88 88),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5075 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2764,Z6080,Z2764,Z2764⟩,⟨Z3572,Z6935,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,Z7137,(R u65 Z129 65)⟩,⟨Z1076,(R (R Z4708 u109 109) u126 126),Z1076,Z1076⟩,⟨Z2015,(R Z5412 u112 112),Z2015,Z2015⟩,⟨(R u106 Z2994 106),Z6339,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z357,Z4008,(R Z7259 u82 82),Z357⟩,⟨Z1299,(R (R Z4822 u90 90) u112 112),Z1299,Z1299⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5581 u90 90) u112 112),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3201 u46 46),Z6530,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z586,(R Z4180 u78 78),(R Z7482 u108 108),Z586⟩,⟨Z1478,(R (R Z4965 u76 76) u126 126),Z1478,Z1478⟩,⟨(R u49 Z2609 49),(R Z5934 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z6766,Z3397,Z3397⟩⟩,⟨⟨Z811,Z4426,Z7572,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5103 u78 78) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2824 63),Z6118,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3617,Z6983,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7052 u82 82),(R u65 Z22 65)⟩,⟨Z943,(R Z4500 u112 112),Z7652,Z943⟩,⟨(R u100 Z1799 100),(R (R Z5184 u78 78) u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2881 u24 24),Z6168,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z232 65)⟩,⟨(R Z1127 u82 82),(R Z4743 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2066,(R (R Z5499 u109 109) u112 112),Z2066,Z2066⟩,⟨Z3068,(R (R Z6378 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4064 u76 76),(R (R Z7307 u24 24) u88 88),Z406⟩,⟨Z1369,Z4877,Z1369,Z1369⟩,⟨(R u49 Z2509 49),Z5726,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6591,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4306,(R (R Z7511 u24 24) u88 88),(R Z693 u46 46)⟩,⟨Z1507,(R (R Z5001 u76 76) u126 126),Z1507,Z1507⟩,⟨(R u100 Z2679 100),Z6007,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3462,(R (R Z6804 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R (R Z7086 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z986 20),Z4542,(R Z7724 u108 108),(R u20 Z986 20)⟩,⟨(R Z1893 u38 38),(R Z5337 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R Z6208 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z277 102),Z3884,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u102 Z277 102)⟩,⟨(R Z1179 u88 88),Z4784,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5521 u90 90),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3106,Z6408,Z3106,Z3106⟩⟩,⟨⟨Z459,(R (R Z4106 u76 76) u112 112),(R Z7343 u98 98),Z459⟩,⟨Z1398,(R (R Z4905 u76 76) u78 78),Z1398,Z1398⟩,⟨(R u113 Z2533 113),(R Z5824 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z6648,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4360,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u15 Z739 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5046 u76 76) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2732 113),Z6050,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,Z6895,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,Z7111,(R u1 Z101 1)⟩,⟨Z1051,(R Z4678 u112 112),Z7775,Z1051⟩,⟨(R u102 (R Z1973 u98 98) 102),Z5391,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u113 Z2956 113),Z6268,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3988,(R Z7236 u82 82),(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),Z4807,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2212,(R Z5563 u90 90),Z2212,Z2212⟩,⟨(R u63 Z3138 63),Z6460,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4142 u78 78),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u79 Z555 79)⟩,⟨(R u20 Z1414 20),(R (R Z4947 u76 76) u109 109),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2550 49),(R (R Z5864 u109 109) u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3343,Z6747,Z3343,Z3343⟩⟩,⟨⟨Z758,(R (R Z4406 u90 90) u112 112),(R (R Z7551 u24 24) u88 88),Z758⟩,⟨Z1629,(R (R Z5083 u78 78) u109 109),Z1629,Z1629⟩,⟨(R Z2778 u38 38),Z6094,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3578,(R (R Z6947 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3829,Z7149,(R u20 Z147 20)⟩,⟨Z1084,(R Z4714 u112 112),Z1084,Z1084⟩,⟨Z2027,(R Z5416 u126 126),Z2027,Z2027⟩,⟨(R u63 Z3024 63),(R (R Z6352 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z368,Z4028,(R (R Z7267 u82 82) u108 108),Z368⟩,⟨Z1303,Z4832,Z1303,Z1303⟩,⟨Z2312,(R (R Z5585 u90 90) u126 126),Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R Z6540 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z590,(R (R Z4188 u78 78) u126 126),(R (R Z7492 u24 24) u88 88),Z590⟩,⟨Z1482,(R (R Z4971 u76 76) u90 90),Z1482,Z1482⟩,⟨(R u113 Z2622 113),(R Z5962 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3408,(R Z6774 u108 108),Z3408,Z3408⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4448,Z7585,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5110 u78 78) u90 90) u109 109),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),Z6123,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,(R Z6995 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7063 u108 108),(R u65 Z26 65)⟩,⟨(R Z965 u84 84),(R Z4510 u126 126),Z7672,(R Z965 u84 84)⟩,⟨(R u100 Z1851 100),(R Z5190 u78 78),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2885 u24 24),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z244,Z3868,(R (R Z7197 u82 82) u108 108),Z244⟩,⟨Z1142,(R Z4748 u76 76),Z1142,Z1142⟩,⟨(R u100 Z2075 100),(R (R Z5505 u112 112) u126 126),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3086,(R (R Z6390 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R Z4070 u76 76),(R (R Z7312 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1376,(R Z4890 u112 112),Z1376,Z1376⟩,⟨(R u49 Z2515 49),Z5730,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6604,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4314 u90 90),(R (R Z7515 u24 24) u88 88),(R Z697 u46 46)⟩,⟨Z1511,(R (R Z5008 u76 76) u112 112),Z1511,Z1511⟩,⟨(R u100 Z2687 100),Z6019,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,Z6818,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R (R (R Z7090 u24 24) u88 88) u108 108),(R u1 Z43 1)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4550 u126 126),(R (R Z7736 u98 98) u108 108),(R (R u20 Z993 20) u24 24)⟩,⟨(R u102 Z1900 102),Z5346,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2926 49),(R Z6223 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3911,(R Z7218 u82 82),(R u102 Z289 102)⟩,⟨Z1236,Z4791,Z1236,Z1236⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5529 u90 90),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3115,Z6420,Z3115,Z3115⟩⟩,⟨⟨(R Z481 u42 42),(R Z4112 u76 76),(R Z7360 u98 98),(R Z481 u42 42)⟩,⟨(R u20 Z1402 20),(R (R Z4915 u76 76) u78 78),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2537 113),(R Z5833 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z6669,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4370 u90 90),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 Z744 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R Z5051 u76 76) u112 112),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2743 113),(R Z6064 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,(R Z6906 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z113,Z3791,Z7119,Z113⟩,⟨Z1058,Z4686,(R Z7790 u108 108),Z1058⟩,⟨Z1981,(R Z5396 u126 126),Z1981,Z1981⟩,⟨Z2972,(R (R Z6294 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z340 79),(R Z3996 u90 90),(R Z7246 u82 82),(R u79 Z340 79)⟩,⟨Z1290,Z4811,Z1290,Z1290⟩,⟨(R Z2237 u108 108),(R (R Z5573 u90 90) u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3175 u109 109) u126 126),(R Z6476 u108 108),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨Z569,(R Z4158 u78 78),Z7423,Z569⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4951 u76 76) u126 126),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2572 113),(R (R Z5870 u112 112) u126 126),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3365,(R Z6752 u82 82),Z3365,Z3365⟩⟩,⟨⟨(R u15 Z762 15),(R Z4411 u90 90),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u15 Z762 15)⟩,⟨Z1645,(R (R Z5087 u78 78) u126 126),Z1645,Z1645⟩,⟨(R u102 Z2795 102),Z6100,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3593,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3842,Z7171,(R u100 Z180 100)⟩,⟨Z1094,(R (R Z4720 u112 112) u126 126),Z1094,Z1094⟩,⟨Z2038,(R Z5428 u90 90),Z2038,Z2038⟩,⟨(R u63 Z3036 63),(R (R Z6356 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4036 u112 112),(R Z7277 u82 82),(R Z377 u24 24)⟩,⟨Z1307,(R Z4837 u126 126),Z1307,Z1307⟩,⟨Z2401,Z5629,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z6548 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4266,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u15 Z620 15)⟩,⟨Z1494,(R (R Z4976 u76 76) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2633 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R (R Z6779 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u20 Z875 20),Z4458,Z7609,(R u20 Z875 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5114 u78 78) u90 90) u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),Z6135,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,Z7026,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7042 u82 82),(R u1 Z7 1)⟩,⟨Z917,Z4470,(R Z7638 u108 108),Z917⟩,⟨Z1783,(R (R Z5143 u78 78) u109 109),Z1783,Z1783⟩,⟨Z2859,Z6148,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R Z7177 u82 82),(R u1 Z206 1)⟩,⟨Z1111,(R (R Z4733 u76 76) u78 78),Z1111,Z1111⟩,⟨(R (R Z2052 u36 36) u38 38),Z5452,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z390,(R Z4046 u126 126),(R (R Z7285 u82 82) u108 108),Z390⟩,⟨Z1341,Z4851,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5651 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3245 63),(R Z6566 u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4290,(R (R (R Z7502 u24 24) u88 88) u98 98),(R u79 Z658 79)⟩,⟨Z1500,(R Z4988 u76 76),Z1500,Z1500⟩,⟨Z2647,Z5984,Z2647,Z2647⟩,⟨Z3451,(R (R (R Z6796 u24 24) u88 88) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,Z7076,(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z4532,Z7697,(R u20 Z973 20)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5325,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2902,(R Z6188 u82 82),Z2902,Z2902⟩⟩,⟨⟨Z261,Z3877,(R (R (R Z7206 u24 24) u82 82) u88 88),Z261⟩,⟨(R Z1154 u24 24),(R (R Z4754 u78 78) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R Z5510 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,(R (R Z6396 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z441 65),(R Z4080 u76 76),(R (R Z7319 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1390,(R Z4895 u109 109),Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z5744 u109 109),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z6628,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),Z4328,(R (R (R Z7522 u24 24) u88 88) u98 98),(R u15 Z730 15)⟩,⟨Z1516,(R (R Z5032 u76 76) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2706 49),(R Z6035 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z6827,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7097 u98 98),(R u65 Z66 65)⟩,⟨Z1026,(R Z4636 u112 112),(R Z7758 u98 98),Z1026⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5362 u126 126),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2940 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3958 u112 112),(R Z7227 u82 82),(R u15 Z305 15)⟩,⟨Z1261,Z4797,Z1261,Z1261⟩,⟨Z2197,(R (R Z5537 u90 90) u109 109),Z2197,Z2197⟩,⟨(R Z3123 u108 108),Z6439,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4126 u78 78),(R (R Z7398 u24 24) u88 88),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1407,(R Z4937 u76 76),Z1407,Z1407⟩,⟨(R u49 Z2543 49),(R Z5854 u109 109),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z6712,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R Z4380 u90 90),(R (R Z7543 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5056 u76 76) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2755,Z6076,Z2755,Z2755⟩,⟨Z3560,Z6924,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7131 u98 98),(R u65 Z126 65)⟩,⟨Z1072,(R (R Z4696 u109 109) u112 112),(R Z7836 u108 108),Z1072⟩,⟨Z2003,(R Z5407 u126 126),Z2003,Z2003⟩,⟨(R Z2989 u42 42),Z6319,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z349,Z4005,(R (R Z7255 u82 82) u98 98),Z349⟩,⟨Z1296,(R Z4818 u90 90),Z1296,Z1296⟩,⟨Z2249,(R (R Z5578 u90 90) u109 109),Z2249,Z2249⟩,⟨(R Z3198 u46 46),(R Z6516 u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z583,(R (R Z4174 u78 78) u112 112),(R (R Z7448 u98 98) u108 108),Z583⟩,⟨Z1464,(R (R Z4962 u76 76) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2598 49),(R (R Z5898 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R Z6762 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4420 u90 90) u126 126),(R (R Z7566 u24 24) u88 88),(R u15 Z767 15)⟩,⟨(R Z1657 u88 88),(R Z5100 u78 78),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2811 63),(R (R Z6114 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,(R Z6972 u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z7047 u82 82),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),Z4492,(R Z7646 u98 98),(R u20 Z926 20)⟩,⟨(R Z1789 u36 36),(R (R Z5168 u78 78) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2871,Z6162,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R Z7185 u82 82),(R u65 Z225 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4738 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u102 Z2060 102),Z5485,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3061 127),(R (R Z6373 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4058 u76 76),(R Z7292 u82 82),(R Z403 u88 88)⟩,⟨Z1363,Z4856,Z1363,Z1363⟩,⟨(R Z2477 u46 46),(R Z5662 u126 126),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3250 127),Z6579,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z682,(R Z4300 u112 112),(R (R (R Z7507 u24 24) u88 88) u108 108),Z682⟩,⟨Z1504,(R (R Z4998 u76 76) u112 112),Z1504,Z1504⟩,⟨(R u20 Z2665 20),Z5996,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3456,(R (R Z6800 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R (R Z7083 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z980 20),(R Z4536 u109 109),Z7711,(R u20 Z980 20)⟩,⟨Z1885,(R Z5332 u90 90),Z1885,Z1885⟩,⟨(R Z2909 u88 88),(R Z6203 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R Z272 u38 38)⟩,⟨Z1174,(R (R Z4764 u78 78) u112 112),Z1174,Z1174⟩,⟨(R u106 Z2113 106),(R Z5518 u90 90),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3097,Z6402,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z450 65),(R Z4100 u76 76),Z7336,(R u65 Z450 65)⟩,⟨Z1395,(R (R Z4900 u112 112) u126 126),Z1395,Z1395⟩,⟨(R u113 Z2530 113),(R (R Z5749 u112 112) u126 126),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6636 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4350 u109 109),(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R u15 Z735 15)⟩,⟨Z1520,(R (R Z5043 u76 76) u112 112),Z1520,Z1520⟩,⟨(R u49 Z2719 49),Z6044,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,Z6882,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z7104,(R u1 Z91 1)⟩,⟨Z1045,(R Z4646 u126 126),(R Z7767 u98 98),Z1045⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5370,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u113 Z2952 113),(R Z6256 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3978 u78 78),(R Z7232 u82 82),(R u15 Z315 15)⟩,⟨Z1280,Z4801,Z1280,Z1280⟩,⟨Z2205,(R (R Z5541 u90 90) u126 126),Z2205,Z2205⟩,⟨(R u63 Z3127 63),Z6446,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4136 u78 78) u90 90),(R (R Z7402 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u20 Z1411 20),(R Z4941 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2547 49),(R Z5861 u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z6734 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),(R Z4400 u90 90),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u79 Z754 79)⟩,⟨Z1606,(R Z5077 u78 78),Z1606,Z1606⟩,⟨Z2768,(R Z6083 u108 108),Z2768,Z2768⟩,⟨Z3574,Z6937,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7144,(R u65 Z130 65)⟩,⟨Z1081,(R Z4710 u112 112),Z1081,Z1081⟩,⟨Z2016,(R Z5413 u112 112),Z2016,Z2016⟩,⟨(R u106 Z3005 106),Z6343,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z360,Z4018,(R (R Z7260 u82 82) u108 108),Z360⟩,⟨Z1300,(R Z4823 u90 90),Z1300,Z1300⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5582 u90 90) u112 112),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3203 u46 46),(R Z6535 u98 98),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z587,(R Z4182 u78 78),(R (R Z7489 u24 24) u88 88),Z587⟩,⟨Z1479,(R (R Z4966 u76 76) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2610 49),Z5955,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z6767,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4428,(R Z7573 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5104 u78 78) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z6119,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,Z6986,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R (R Z7054 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z960,Z4502,Z7661,Z960⟩,⟨(R u100 Z1800 100),(R (R Z5187 u78 78) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2882 u24 24),(R Z6172 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R Z7191 u82 82),(R u65 Z237 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4745 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z5500 u109 109),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z3071,(R (R Z6380 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4066 u76 76) u90 90),(R (R Z7308 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1370,Z4880,Z1370,Z1370⟩,⟨(R u49 Z2510 49),(R Z5727 u109 109),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6595,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4308,(R (R (R Z7512 u24 24) u88 88) u98 98),(R Z694 u46 46)⟩,⟨Z1508,(R Z5004 u76 76),Z1508,Z1508⟩,⟨(R u100 Z2681 100),Z6008,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3463,(R (R Z6805 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R (R Z7087 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),Z4544,(R Z7726 u108 108),(R u20 Z990 20)⟩,⟨(R Z1894 u38 38),(R Z5338 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2914 49),(R Z6212 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3885,(R Z7215 u82 82),(R u102 Z283 102)⟩,⟨(R Z1180 u88 88),(R Z4785 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5524 u90 90),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3108,(R Z6410 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z465,(R (R Z4108 u76 76) u112 112),(R Z7348 u108 108),Z465⟩,⟨(R u20 Z1399 20),(R (R Z4906 u76 76) u78 78),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2534 113),Z5825,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z6652,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4362,(R (R Z7531 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z5047 u76 76) u109 109) u112 112),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2733 113),Z6052,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,(R Z6901 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,Z7112,(R u1 Z102 1)⟩,⟨Z1052,(R Z4680 u112 112),(R Z7777 u108 108),Z1052⟩,⟨Z1977,(R Z5393 u112 112),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6272,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3993 u90 90),(R Z7237 u82 82),(R u79 Z331 79)⟩,⟨(R Z1286 u90 90),(R Z4808 u109 109),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2214,(R Z5564 u90 90),Z2214,Z2214⟩,⟨(R u63 Z3140 63),Z6464,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4144 u78 78),(R (R Z7408 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1427,(R (R Z4948 u76 76) u112 112),Z1427,Z1427⟩,⟨(R u49 Z2551 49),(R (R (R Z5865 u109 109) u112 112) u126 126),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z6748 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4408 u90 90) u112 112),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),(R (R Z5084 u78 78) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2782 102),Z6095,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3579,(R (R Z6948 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3830,Z7157,(R u20 Z158 20)⟩,⟨Z1085,(R Z4715 u112 112),Z1085,Z1085⟩,⟨Z2028,(R Z5417 u126 126),Z2028,Z2028⟩,⟨(R u63 Z3025 63),(R (R Z6353 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4030 u109 109),(R Z7269 u82 82),(R Z374 u24 24)⟩,⟨Z1304,(R Z4834 u112 112),Z1304,Z1304⟩,⟨(R Z2316 u46 46),(R (R Z5586 u90 90) u126 126),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3235 63),(R Z6543 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z591,Z4254,(R (R Z7493 u24 24) u88 88),Z591⟩,⟨Z1483,(R (R Z4973 u76 76) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2623 113),(R Z5963 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z6776,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4450 u109 109),Z7587,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5111 u78 78) u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),Z6124,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,(R (R Z6996 u98 98) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7067,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z4512 u126 126),Z7687,(R Z966 u84 84)⟩,⟨(R u100 Z1854 100),(R (R Z5191 u78 78) u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2886,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z247,Z3873,(R (R (R Z7202 u24 24) u82 82) u88 88),Z247⟩,⟨Z1148,(R Z4749 u76 76),Z1148,Z1148⟩,⟨Z2083,Z5506,Z2083,Z2083⟩,⟨Z3087,(R (R Z6391 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z429,(R Z4072 u76 76),(R (R Z7313 u24 24) u88 88),Z429⟩,⟨Z1381,Z4891,Z1381,Z1381⟩,⟨(R u49 Z2518 49),(R Z5731 u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6608,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4316 u90 90),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z726 15)⟩,⟨Z1512,(R Z5009 u76 76),Z1512,Z1512⟩,⟨(R u100 Z2690 100),Z6023,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3488,(R Z6819 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R (R Z7092 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4552 u126 126),(R Z7740 u98 98),(R (R u20 Z995 20) u24 24)⟩,⟨(R u102 Z1901 102),(R Z5348 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2927 49),(R Z6227 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3919 u90 90),(R Z7221 u82 82),(R u102 Z292 102)⟩,⟨Z1248,Z4793,Z1248,Z1248⟩,⟨Z2189,(R Z5530 u90 90),Z2189,Z2189⟩,⟨(R Z3118 u108 108),Z6424,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4114 u76 76),Z7375,(R Z482 u42 42)⟩,⟨(R u20 Z1403 20),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2538 113),(R (R Z5834 u112 112) u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z6672,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4372 u90 90),(R (R Z7537 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5052 u76 76) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),Z6067,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,(R Z6908 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3792,(R Z7123 u108 108),(R u65 Z115 65)⟩,⟨Z1063,Z4688,Z7807,Z1063⟩,⟨Z1989,(R Z5403 u109 109),Z1989,Z1989⟩,⟨Z2976,(R (R Z6296 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z341 79),Z3998,(R Z7247 u82 82),(R u79 Z341 79)⟩,⟨Z1292,(R Z4812 u126 126),Z1292,Z1292⟩,⟨(R Z2238 u108 108),(R Z5574 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3182,Z6488,Z3182,Z3182⟩⟩,⟨⟨Z578,(R Z4160 u78 78),(R Z7424 u98 98),Z578⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4952 u76 76) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z5871 u112 112) u126 126),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3372,(R Z6753 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z763 15),(R Z4412 u90 90),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u15 Z763 15)⟩,⟨(R Z1653 u88 88),(R (R Z5088 u78 78) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2798 102),(R Z6104 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3594,(R (R Z6956 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3843,(R Z7173 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨Z2039,(R Z5429 u90 90),Z2039,Z2039⟩,⟨(R u63 Z3037 63),(R (R Z6358 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4038,(R (R Z7278 u82 82) u108 108),(R Z378 u24 24)⟩,⟨Z1308,Z4841,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5639 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3240 63),(R (R Z6552 u98 98) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4270,(R (R Z7498 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1495,(R (R Z4977 u76 76) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2634 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,Z6781,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z877 20),Z4460,Z7622,(R u20 Z877 20)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5127 u78 78),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2849 127),Z6136,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R Z7037 u82 82),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34906 ok34906)
